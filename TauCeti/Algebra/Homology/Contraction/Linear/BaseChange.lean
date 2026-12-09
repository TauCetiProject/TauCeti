/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import TauCeti.Algebra.Homology.Contraction.Linear.Basic

/-!
# Base change of contractions

Let `A` be an algebra over a commutative ring `R`. Extension of scalars `f ↦ f.baseChange A`,
from `R`-linear maps `M → N` to `A`-linear maps `A ⊗[R] M → A ⊗[R] N`, is additive and preserves
identities and composition (`LinearMap.baseChange_comp`). Every defining equation of a
contraction is an identity between sums of composites of its maps and the differentials, so a
contraction of `(M, dM)` onto `(N, dN)` over `R` base changes to a contraction of
`(A ⊗[R] M, dM.baseChange A)` onto `(A ⊗[R] N, dN.baseChange A)` over `A`, and a special
contraction to a special contraction.

This is how a contraction found over the integers, for instance a Gaussian elimination of a
complex of free abelian groups, gives one with coefficients in `ℤ ⧸ n` or in a field. The
homological perturbation transfer along contractions then commutes with the change of
coefficients (`TauCeti.ChainHypercube.transfer_baseChange`).

## Main definitions

* `TauCeti.LinearContraction.baseChange`: the base change of a contraction.
* `TauCeti.LinearSpecialContraction.baseChange`: the base change of a special contraction.
-/

public section

namespace TauCeti

variable {R A M N : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {dM : Module.End R M} {dN : Module.End R N}

namespace LinearContraction

variable (A) (c : LinearContraction dM dN)

/-- The **base change of a contraction** `(i, p, h)` of `(M, dM)` onto `(N, dN)` along an
`R`-algebra `A`: the contraction of `(A ⊗[R] M, dM.baseChange A)` onto
`(A ⊗[R] N, dN.baseChange A)` whose maps are the base changes of those of `c`. -/
noncomputable def baseChange : LinearContraction (dM.baseChange A) (dN.baseChange A) where
  incl := c.incl.baseChange A
  proj := c.proj.baseChange A
  homotopy := c.homotopy.baseChange A
  dM_comp_incl := by rw [← LinearMap.baseChange_comp, c.dM_comp_incl, LinearMap.baseChange_comp]
  proj_comp_dM := by rw [← LinearMap.baseChange_comp, c.proj_comp_dM, LinearMap.baseChange_comp]
  proj_comp_incl := by rw [← LinearMap.baseChange_comp, c.proj_comp_incl, LinearMap.baseChange_id]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_add,
      c.dM_comp_homotopy_add_homotopy_comp_dM, LinearMap.baseChange_sub, LinearMap.baseChange_id,
      LinearMap.baseChange_comp]

/-- The inclusion of the base-changed contraction is the base change of the inclusion. -/
@[simp]
theorem baseChange_incl : (c.baseChange A).incl = c.incl.baseChange A := (rfl)

/-- The projection of the base-changed contraction is the base change of the projection. -/
@[simp]
theorem baseChange_proj : (c.baseChange A).proj = c.proj.baseChange A := (rfl)

/-- The homotopy of the base-changed contraction is the base change of the homotopy. -/
@[simp]
theorem baseChange_homotopy : (c.baseChange A).homotopy = c.homotopy.baseChange A := (rfl)

end LinearContraction

namespace LinearSpecialContraction

variable (A) (c : LinearSpecialContraction dM dN)

/-- The **base change of a special contraction** `(i, p, h)` of `(M, dM)` onto `(N, dN)` along an
`R`-algebra `A`: the special contraction of `(A ⊗[R] M, dM.baseChange A)` onto
`(A ⊗[R] N, dN.baseChange A)` whose maps are the base changes of those of `c`. The side conditions
`h i = 0`, `p h = 0` and `h h = 0` base change because base change preserves composition and
zero. -/
noncomputable def baseChange : LinearSpecialContraction (dM.baseChange A) (dN.baseChange A) where
  toLinearContraction := c.toLinearContraction.baseChange A
  homotopy_comp_incl := by
    simp [← LinearMap.baseChange_comp]
  proj_comp_homotopy := by
    simp [← LinearMap.baseChange_comp]
  homotopy_comp_homotopy := by
    simp [← LinearMap.baseChange_comp]

/-- Forgetting the side conditions commutes with base change. -/
@[simp]
theorem toLinearContraction_baseChange :
    (c.baseChange A).toLinearContraction = c.toLinearContraction.baseChange A := (rfl)

/-- The inclusion of the base-changed contraction is the base change of the inclusion. -/
@[simp↓]
theorem baseChange_incl : (c.baseChange A).incl = c.incl.baseChange A := (rfl)

/-- The projection of the base-changed contraction is the base change of the projection. -/
@[simp↓]
theorem baseChange_proj : (c.baseChange A).proj = c.proj.baseChange A := (rfl)

/-- The homotopy of the base-changed contraction is the base change of the homotopy. -/
@[simp↓]
theorem baseChange_homotopy : (c.baseChange A).homotopy = c.homotopy.baseChange A := (rfl)

/-- Base change preserves the identity contraction. -/
@[simp]
theorem baseChange_refl : (refl dM).baseChange A = refl (dM.baseChange A) := by
  ext : 1 <;> simp

end LinearSpecialContraction

end TauCeti
