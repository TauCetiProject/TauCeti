/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Lagrangian.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.MaxIsotropic.Basic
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

/-- A quadratic Lagrangian is a maximal isotropic direct summand. -/
structure IsLagrangian (Q : QuadraticForm R M) (L : Submodule R M) : Prop where
  /-- The submodule admits a complement. -/
  isComplemented : IsComplemented L
  /-- The form vanishes on the submodule, which equals its polar orthogonal complement. -/
  isMaxIsotropic : Q.IsMaxIsotropic L

/-- The two conditions defining a quadratic Lagrangian. -/
theorem isLagrangian_iff : Q.IsLagrangian L ↔ IsComplemented L ∧ Q.IsMaxIsotropic L :=
  ⟨fun h ↦ ⟨h.isComplemented, h.isMaxIsotropic⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Polarization takes a quadratic Lagrangian to a bilinear Lagrangian. -/
theorem IsLagrangian.polarBilin (h : Q.IsLagrangian L) :
    LinearMap.BilinForm.IsLagrangian Q.polarBilin L :=
  ⟨h.isComplemented, h.isMaxIsotropic.orthogonal_polarBilin_eq⟩

/-- When doubling is injective, the full polar detects quadratic Lagrangians. This applies
in particular to integral forms over a domain of characteristic different from two. -/
theorem isLagrangian_iff_polarBilin (h2 : IsSMulRegular R (2 : R)) :
    Q.IsLagrangian L ↔ LinearMap.BilinForm.IsLagrangian Q.polarBilin L := by
  rw [isLagrangian_iff, isMaxIsotropic_iff_orthogonal_polarBilin_eq h2,
    LinearMap.BilinForm.isLagrangian_iff]

/-- Extension of scalars preserves Lagrangians of quadratic forms with perfect polar on
finite projective modules. Neither flatness nor invertibility of two is required. -/
theorem IsLagrangian.scalarExtension (A : Type*) [CommRing A] [Algebra R A]
    [Module.Finite R M] [Module.Projective R M] [Q.polarBilin.IsPerfPair]
    (h : Q.IsLagrangian L) : (Q.scalarExtension A).IsLagrangian (L.baseChange A) := by
  have hB := h.polarBilin.baseChange A
  rw [isLagrangian_iff, isMaxIsotropic_iff, QuadraticForm.polarBilin_scalarExtension]
  exact ⟨hB.isComplemented, h.isMaxIsotropic.isTotallyIsotropic.scalarExtension A, hB.orthogonal_eq⟩

end QuadraticMap
