/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.ScalarExtension

/-!
# Quadratic Lagrangians over rings

A Lagrangian for a quadratic form is a split Lagrangian for its full polar on which the
quadratic form vanishes. The vanishing condition is automatic if doubling is injective,
but not in characteristic two. For instance, over the field of two elements the coordinate
axes are Lagrangians for the polar of `x² + xy + y²`, but not for the quadratic form.

For nonsingular forms on finite projective modules, arbitrary scalar extension carries
quadratic Lagrangians to quadratic Lagrangians. In particular this applies to reduction
from a dyadic local ring to its residue field.
-/

public section

namespace QuadraticMap

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q : QuadraticForm R M} {L : Submodule R M}

/-- A quadratic Lagrangian is a Lagrangian for the full polar on which `Q` vanishes. -/
structure IsLagrangian (Q : QuadraticForm R M) (L : Submodule R M) : Prop where
  /-- Polarization takes a quadratic Lagrangian to a bilinear Lagrangian. -/
  polarBilin : LinearMap.BilinForm.IsLagrangian Q.polarBilin L
  /-- The quadratic refinement itself vanishes on the Lagrangian. -/
  isTotallyIsotropic : Q.IsTotallyIsotropic L

/-- The polar and vanishing conditions for a quadratic Lagrangian. -/
theorem isLagrangian_iff : Q.IsLagrangian L ↔
    LinearMap.BilinForm.IsLagrangian Q.polarBilin L ∧ Q.IsTotallyIsotropic L :=
  ⟨fun h ↦ ⟨h.polarBilin, h.isTotallyIsotropic⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- When doubling is injective, the full polar detects quadratic Lagrangians. This applies
in particular to integral forms over a domain of characteristic different from two. -/
theorem isLagrangian_iff_polarBilin (h2 : IsSMulRegular R (2 : R)) :
    Q.IsLagrangian L ↔ LinearMap.BilinForm.IsLagrangian Q.polarBilin L := by
  refine ⟨IsLagrangian.polarBilin, fun h ↦ ⟨h, isTotallyIsotropic_iff.mpr fun x hx ↦ ?_⟩⟩
  apply h2.right_eq_zero_of_smul
  rw [ofNat_smul_eq_nsmul, ← polar_self, ← polarBilin_apply_apply]
  exact h.apply_eq_zero hx hx

/-- Extension of scalars preserves Lagrangians of quadratic forms with perfect polar on
finite projective modules. Neither flatness nor invertibility of two is required. -/
theorem IsLagrangian.scalarExtension (A : Type*) [CommRing A] [Algebra R A]
    [Module.Finite R M] [Module.Projective R M] [Q.polarBilin.IsPerfPair]
    (h : Q.IsLagrangian L) : (Q.scalarExtension A).IsLagrangian (L.baseChange A) := by
  refine ⟨?_, h.isTotallyIsotropic.scalarExtension A⟩
  rw [QuadraticForm.polarBilin_scalarExtension]
  exact h.polarBilin.baseChange A

end QuadraticMap
