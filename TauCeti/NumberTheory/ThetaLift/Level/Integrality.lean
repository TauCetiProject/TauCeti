/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ThetaLift.UpOperator.Basic
public import TauCeti.RepresentationTheory.Coinduced.IntegralAt

/-!
# The level operator on shifted integral source forms

The operator `Up` is written using integral matrices in the coordinates at the direct base
point `a`. If `a * i D = b` is the mirror base point, its summands are right translations by
`b * i g_y * a⁻¹`. Thus the effect on integrality is tested by the integral matrix `i g_y`,
not by the right translation itself, which can have a pole at the level prime.

This is the change of base point in `New.Data.upOperator_mem_integralFormsAt` of
[grh-lean][grh]. The inclusion supplies the lattice input to the iterated colength bound;
it is separate from preservation of the source level.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Divisibility/ColengthAtLevel.lean
-/

public section

open Matrix Matrix.GeneralLinearGroup

namespace Representation

variable {O k A F R m G H W : Type*} [CommSemiring O] [CommSemiring k] [Algebra O k]
  [CommRing A] [CommRing F] [Algebra A F] [Monoid R] [Fintype R] [DecidableEq R]
  [Fintype m] [DecidableEq m] [Monoid G] [Group H] [AddCommMonoid W]
  [Module k W] [Module O W] [IsScalarTower O k W]

/-- With the action in the direct lattice coordinates, `Up` carries forms integral at `a`
into forms integral at `b = a * i D`. The residue coefficients must be integral, and lattice
preservation is required only for the representatives in the sum, indexed by `y` with
`IsUnit (y l)`. The conclusion concerns the whole shifted integral submodule, not only ramified
forms or a selected set of generators. -/
theorem map_upOperator_le_coindIntegralAt {j : G →* H} {τ : Representation k G W}
    (σ : Representation k H W) (S : Submodule O W) (i : GL m F →* H)
    {a b : H} (D : GL m F) (hD : a * i D = b) (l : m) (g : (m → R) → GL m A)
    (ψ : R → O)
    (hg : ∀ y, IsUnit (y l) →
      Set.MapsTo (σ (i (map (algebraMap A F) (g y)))) (S : Set W) S) :
    (σ.coindIntegralAt (j := j) (τ := τ) S a).map
      ((TauCeti.ThetaLift.upOperator ((coind j τ).comp ((MulAut.conj a).toMonoidHom.comp i))
        D l g (algebraMap O k ∘ ψ)).restrictScalars O) ≤ σ.coindIntegralAt S b := by
  rw [Submodule.map_le_iff_le_comap]
  intro f hf
  rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, TauCeti.ThetaLift.upOperator_apply]
  simp only [map_sum, map_smul, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, ← mul_apply_eq_comp, ← map_mul, Function.comp_apply]
  simp_rw [algebraMap_smul]
  refine Submodule.sum_smul_mem _ (fun y : m → R ↦ ψ (y l)) fun y hy ↦ ?_
  apply σ.coind_mem_coindIntegralAt hf
  have heq : b⁻¹ * (a * i D * a⁻¹ * (a * i (map (algebraMap A F) (g y)) * a⁻¹)) * a =
      i (map (algebraMap A F) (g y)) := by
    rw [← hD]
    group
  rw [heq]
  exact hg y (Finset.mem_filter.mp hy).2

end Representation
