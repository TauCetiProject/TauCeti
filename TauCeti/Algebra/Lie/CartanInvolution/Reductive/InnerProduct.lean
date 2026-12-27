/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import TauCeti.Algebra.Lie.CartanInvolution.Decomposition
public import TauCeti.Algebra.Lie.CartanInvolution.Reductive.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Lie.CenterProjection

/-!
# Inner products adapted to a reductive Cartan involution

Let `θ` be a reductive Cartan involution of a finite-dimensional Lie algebra `L`. The twisted
Killing form `(x, y) ↦ -κ(x, θ y)` vanishes on the centre of `L`, so it is not an inner product if
`L` is not semisimple. This file shows that it is positive at every element which is not central,
and that over `ℝ` adding an inner product of the central components gives a positive definite form
for which the adjoint of `ad x` is still `-ad (θ x)`.

## Main results

* `LieEquiv.IsReductiveCartanInvolution.twistedKillingForm_apply_self_pos`: the twisted Killing
  form is positive off the centre.
* `LieEquiv.IsReductiveCartanInvolution.exists_posDef_forall_apply_lie`: an inner product for which
  the adjoint of `ad x` is `-ad (θ x)`.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI.
-/

public section

open Module LieAlgebra

namespace LieEquiv.IsReductiveCartanInvolution

/-- **The twisted Killing form of a reductive Cartan involution is positive off the centre.** -/
theorem twistedKillingForm_apply_self_pos {K L : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] {θ : L ≃ₗ⁅K⁆ L}
    (hθ : θ.IsReductiveCartanInvolution) {x : L} (hx : x ∉ center K L) :
    0 < θ.twistedKillingForm x x := by
  have hc := hθ.isCompl_center_derivedSeries
  -- only the component `x - z` of `x` in `[L, L]` contributes to the Killing form
  set z := centerProjection hc x
  have hz : z ∈ center K L := centerProjection_apply_mem_center hc x
  let d : derivedSeries K L 1 := ⟨x - z, (centerProjection_apply_eq_zero_iff hc).1 (by simp [z])⟩
  have hd : d ≠ 0 := fun h ↦ hx (sub_eq_zero.1 (congrArg Subtype.val h) ▸ hz)
  have hzy (y : L) : killingForm K L z y = 0 := by
    rw [killingForm_apply_apply, TauCeti.LieAlgebra.ad_eq_zero_iff.2 hz, LinearMap.zero_comp,
      map_zero]
  have hκ : killingForm K L x (θ x) =
      killingForm K (derivedSeries K L 1) d (θ.derivedSeriesCongr 1 d) := by
    have h1 : killingForm K L (x - z) (θ z) = 0 := by
      rw [LieModule.traceForm_comm, ← killingForm_of_equiv_apply θ, hθ.involutive, hzy]
    -- a restricted bilinear form is evaluated in `L`, by definition
    have h2 (y : derivedSeries K L 1) : killingForm K (derivedSeries K L 1) d y =
        killingForm K L (x - z) y := by
      rw [LieIdeal.killingForm_eq]
      rfl
    rw [h2, coe_derivedSeriesCongr, map_sub θ, map_sub (killingForm K L (x - z)), h1, sub_zero,
      map_sub, LinearMap.sub_apply, hzy, sub_zero]
  rw [twistedKillingForm_apply, hκ]
  exact neg_pos.2 (hθ.isCartanInvolution_derivedSeries.killingForm_apply_apply_neg hd)

/-- **An inner product adapted to a reductive Cartan involution**: there is a positive definite
symmetric bilinear form for which the adjoint of `ad x` is `-ad (θ x)`. -/
theorem exists_posDef_forall_apply_lie {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] {θ : L ≃ₗ⁅ℝ⁆ L} (hθ : θ.IsReductiveCartanInvolution) :
    ∃ Q : LinearMap.BilinForm ℝ L, Q.IsSymm ∧ Q.toQuadraticMap.PosDef ∧
      ∀ x y z, Q ⁅x, y⁆ z = Q y ⁅-θ x, z⁆ := by
  have hc := hθ.isCompl_center_derivedSeries
  let e : L ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)) := LinearEquiv.ofFinrankEq _ _ (by simp)
  let f : L →ₗ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ L)) := e ∘ₗ centerProjection hc
  let q : LinearMap.BilinForm ℝ L := (innerₗ (EuclideanSpace ℝ (Fin (finrank ℝ L)))).compl₁₂ f f
  have hq (x y : L) : q x y = inner ℝ (f x) (f y) := rfl
  -- the sum of the twisted Killing form, which vanishes on the centre, and an inner product of the
  -- central components
  refine ⟨θ.twistedKillingForm + q, ⟨fun x y ↦ ?_⟩, fun x hx ↦ ?_, fun x y z ↦ ?_⟩
  · rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hq, hq,
      real_inner_comm, (θ.isSymm_twistedKillingForm hθ.involutive).eq]
  · rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.add_apply, LinearMap.add_apply, hq]
    by_cases hz : x ∈ center ℝ L
    · -- at a central element only the second summand contributes
      have h0 : θ.twistedKillingForm x x = 0 := by
        rw [twistedKillingForm_apply, killingForm_apply_apply,
          TauCeti.LieAlgebra.ad_eq_zero_iff.2 hz, LinearMap.zero_comp, map_zero, neg_zero]
      have hf : f x = e x := congrArg e ((centerProjection_apply_eq_self_iff hc).2 hz)
      rw [h0, zero_add, hf]
      exact real_inner_self_pos.2 (e.map_ne_zero_iff.2 hx)
    · exact add_pos_of_pos_of_nonneg (hθ.twistedKillingForm_apply_self_pos hz)
        real_inner_self_nonneg
  · have h0 (x y : L) : f ⁅x, y⁆ = 0 := by simp [f]
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hq, hq,
      h0, h0, inner_zero_left, inner_zero_right, twistedKillingForm_lie_apply hθ.involutive]

end LieEquiv.IsReductiveCartanInvolution
