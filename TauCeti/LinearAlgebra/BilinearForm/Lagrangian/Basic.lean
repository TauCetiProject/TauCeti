/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.Algebra.DirectSum.IsCompl

/-!
# Lagrangians of bilinear forms over rings

A Lagrangian is a direct summand equal to its right orthogonal complement. For perfect
forms on finite projective modules this condition survives arbitrary scalar extension,
including reduction modulo a prime. This is what allows extension of scalars to respect
metabolic relations without assuming flatness of the coefficient algebra.
-/

public section

namespace LinearMap.BilinForm

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {B : LinearMap.BilinForm R M} {L : Submodule R M}

/-- A Lagrangian for `B` is a complemented submodule equal to its right orthogonal.
Over a ring, complemented means a direct summand. No symmetry or nonsingularity of the
ambient form is part of this predicate. -/
structure IsLagrangian (B : LinearMap.BilinForm R M) (L : Submodule R M) : Prop where
  /-- The submodule admits a complement. -/
  isComplemented : IsComplemented L
  /-- The right orthogonal complement is the Lagrangian itself. -/
  orthogonal_eq : B.orthogonal L = L

/-- The two conditions defining a bilinear Lagrangian. -/
theorem isLagrangian_iff : B.IsLagrangian L ↔ IsComplemented L ∧ B.orthogonal L = L :=
  ⟨fun h ↦ ⟨h.isComplemented, h.orthogonal_eq⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- A vector belongs to a Lagrangian exactly when it is right orthogonal to it. -/
theorem IsLagrangian.mem_iff (h : B.IsLagrangian L) {y : M} :
    y ∈ L ↔ ∀ x ∈ L, B x y = 0 := by
  rw [← mem_orthogonal_iff, h.orthogonal_eq]

/-- Two vectors in a Lagrangian pair to zero. -/
theorem IsLagrangian.apply_eq_zero (h : B.IsLagrangian L) {x y : M} (hx : x ∈ L) (hy : y ∈ L) :
    B x y = 0 :=
  h.mem_iff.mp hy x hx

/-- A Lagrangian is recovered by contraction after any injective scalar extension. -/
theorem IsLagrangian.comap_mk_baseChange (K : Type*) [CommSemiring K] [Algebra R K]
    [FaithfulSMul R K] (h : B.IsLagrangian L) :
    ((L.baseChange K).restrictScalars R).comap (TensorProduct.mk R K M 1) = L := by
  rw [← h.orthogonal_eq, ← comap_mk_orthogonal_baseChange K B L]
  exact (Submodule.baseChange_gc R M K).u_l_u_eq_u _

end Semiring

/-- A Lagrangian of a perfect bilinear form on a finite projective module remains a
Lagrangian after any scalar extension. -/
theorem IsLagrangian.baseChange {R M : Type*} (A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
    {B : LinearMap.BilinForm R M} [B.IsPerfPair] {L : Submodule R M} (h : B.IsLagrangian L) :
    (B.baseChange A).IsLagrangian (L.baseChange A) := by
  refine ⟨?_, by rw [orthogonal_baseChange A B h.isComplemented, h.orthogonal_eq]⟩
  obtain ⟨P, hP⟩ := h.isComplemented
  exact ⟨P.baseChange A, (DirectSum.IsInternal.baseChange (S := A) _
    hP.isInternal_pair).isCompl_fin_two⟩

end LinearMap.BilinForm
