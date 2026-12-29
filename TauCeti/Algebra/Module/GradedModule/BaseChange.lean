/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.Algebra.Module.GradedModule.Internal
public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.ScalarExtension.Submodule

/-!
# Scalar extension of internal gradings

An internal grading extends along any homomorphism of commutative semirings. Its pieces are
Mathlib's scalar-extended submodules; their internality is `DirectSum.IsInternal.baseChange`.
Thus no flatness hypothesis is needed.

Homogeneous projections commute with pure tensors, so the scalar extension of the projection to a
homogeneous piece is the projection to the extended piece
(`TauCeti.homogeneousComponent_baseChange`). Scalar extension preserves homogeneous linear maps,
both for arbitrary submodule families and for internal gradings.
-/

public section

namespace TauCeti

open scoped TensorProduct

/-- The scalar extension of the projection to the piece of degree `i` is the projection to the
scalar extension of that piece. -/
theorem homogeneousComponent_baseChange {R M ι : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [DecidableEq ι] (ℳ : ι → Submodule R M) [DirectSum.Decomposition ℳ]
    (S : Type*) [CommSemiring S] [Algebra R S] (i : ι) :
    homogeneousComponent (fun i ↦ (ℳ i).baseChange S) i =
      (homogeneousComponent ℳ i).baseChange S := by
  ext x
  simp

end TauCeti

namespace TauCeti.InternalGrading

open scoped TensorProduct

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (G : InternalGrading R M ι) (S : Type*) [CommSemiring S] [Algebra R S]

/-- Extend every homogeneous summand along the coefficient homomorphism. -/
noncomputable def baseChange : InternalGrading S (S ⊗[R] M) ι where
  piece i := (G.piece i).baseChange S
  isInternal := G.isInternal.baseChange

/-- The pieces of the extended grading are the scalar extensions of the original pieces. -/
@[simp, grind =]
theorem baseChange_piece (i : ι) : (G.baseChange S).piece i = (G.piece i).baseChange S := (rfl)

/-- The homogeneous component of a pure tensor is the tensor of its homogeneous component. -/
@[simp]
theorem coe_decompose_baseChange_tmul (s : S) (x : M) (i : ι) :
    (DirectSum.decompose (G.baseChange S).piece (s ⊗ₜ[R] x) i : S ⊗[R] M) =
      s ⊗ₜ[R] (DirectSum.decompose G.piece x i : M) := by
  have hd : (inferInstance : DirectSum.Decomposition (G.baseChange S).piece) =
      DirectSum.Decomposition.baseChange G.piece := Subsingleton.elim _ _
  dsimp only [inferInstance] at hd
  rw [hd]
  exact DirectSum.coe_decompose_baseChange_tmul G.piece s x i

end TauCeti.InternalGrading

namespace LinearMap.IsHomogeneous

open scoped TensorProduct
open TauCeti (InternalGrading)

section Families

variable {R M N ι : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddMonoid ι]
  {f : M →ₗ[R] N} {ℳ : ι → Submodule R M} {𝓝 : ι → Submodule R N} {q : ι}

/-- Scalar extension preserves the degree of a homogeneous linear map between submodule
families. No decomposition or flatness hypothesis is needed. -/
@[grind =>]
theorem baseChange (hf : IsHomogeneous f ℳ 𝓝 q) (S : Type*) [Semiring S] [Algebra R S] :
    IsHomogeneous (f.baseChange S) (fun p ↦ (ℳ p).baseChange S)
      (fun p ↦ (𝓝 p).baseChange S) q :=
  LinearMap.isHomogeneous_def.2 fun _ _ hx ↦
    Submodule.baseChange_apply_mem_baseChange (fun _ hw ↦ hf.map_mem hw) hx

end Families

variable {R M N ι : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddMonoid ι] [DecidableEq ι] {f : M →ₗ[R] N} {q : ι}

/-- Scalar extension preserves the degree of a homogeneous map of internally graded modules. -/
@[grind ←]
theorem baseChange_internalGrading {G : InternalGrading R M ι} {H : InternalGrading R N ι}
    (hf : IsHomogeneous f G.piece H.piece q) (S : Type*) [CommSemiring S] [Algebra R S] :
    IsHomogeneous (f.baseChange S) (G.baseChange S).piece (H.baseChange S).piece q := by
  simpa only [LinearMap.isHomogeneous_def, InternalGrading.baseChange_piece] using hf.baseChange S

end LinearMap.IsHomogeneous
