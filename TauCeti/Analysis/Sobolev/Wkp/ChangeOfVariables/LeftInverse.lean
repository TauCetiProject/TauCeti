/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
import TauCeti.Analysis.Normed.Module.FiniteDimension

/-!
# Sobolev precomposition by a map with a differentiable left inverse

Let `Φ` be a `Cᵏ` map from `U` into `V` with derivatives through order `k` bounded by `L`.
Suppose `Ψ` is differentiable on `V`, with `Ψ (Φ x) = x` and `‖DΨ (Φ x)‖ ≤ L'` for `x ∈ U`.
At positive order, differentiating the left inverse identity bounds the Jacobian of `Φ` from
below by `(max 1 L' ^ finrank ℝ E)⁻¹`. At order zero the pushforward estimate gives a bounded
pullback on `Lᵖ` even when `Φ` is only continuous.

`TauCeti.Wkp.compOfLeftInvOnL` is the resulting precomposition operator on `W^{k,p}`.
`TauCeti.Wkp.exists_norm_comp_le` gives a bound uniform in the exponent `1 ≤ p ≤ ∞`, the
domains and the maps with the given derivative bounds.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.2–§5.4.
* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Theorem 3.41.
* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Chapter 4.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.6.
-/

public section

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology ContDiff

namespace TauCeti.Wkp

section Hypotheses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U V : Opens E} {Φ : E → E} {k : ℕ} {L : ℝ}

/-- **A `Cᵏ` map with a differentiable left inverse is a change of variables.** If `k ≥ 1`, `Φ` is
`Cᵏ` on `U` with derivatives of orders `1` through `k` bounded by `L` and maps `U` into `V`, and
for every `x ∈ U` the map `Ψ` is differentiable at `Φ x` with `Ψ (Φ x) = x` and
`‖fderiv ℝ Ψ (Φ x)‖ ≤ L'`, then `Φ` is a change of variables of order `k` with Jacobian lower bound
`(max 1 L' ^ finrank ℝ E)⁻¹`. -/
theorem IsChangeOfVariables.of_leftInvOn {Ψ : E → E} {L' : ℝ} (hk : 1 ≤ k)
    (hΦ : ContDiffOn ℝ k Φ U) (hΨ : ∀ x ∈ (U : Set E), DifferentiableAt ℝ Ψ (Φ x))
    (hmaps : MapsTo Φ U V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (hL' : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') :
    IsChangeOfVariables k U V Φ L (max 1 L' ^ Module.finrank ℝ E)⁻¹ := by
  have hdiff : DifferentiableOn ℝ Φ U :=
    hΦ.differentiableOn (by exact_mod_cast Nat.one_le_iff_ne_zero.1 hk)
  refine
    { contDiffOn := hΦ
      differentiableOn := hdiff
      injOn := hΨΦ.injOn
      mapsTo := hmaps
      norm_iteratedFDeriv_le := hL
      pos := by positivity
      le_abs_det := fun x hx => ?_ }
  have hΦx : DifferentiableAt ℝ Φ x := (hdiff x hx).differentiableAt (U.isOpen.mem_nhds hx)
  have hev : Ψ ∘ Φ =ᶠ[𝓝 x] _root_.id :=
    Filter.eventuallyEq_of_mem (U.isOpen.mem_nhds hx) fun y hy => hΨΦ hy
  exact hΦx.inv_pow_le_abs_det_fderiv_of_comp_eventuallyEq_id (hΨ x hx) hev
    ((hL' x hx).trans (le_max_right 1 L'))

end Hypotheses

section LeftInvOn

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {U V : Opens E} {p : ENNReal} [Fact (1 ≤ p)] {Φ Ψ : E → E} {k : ℕ} {L L' : ℝ}

/-- **Precomposition with a left-invertible `Cᵏ` map.** For any order `k : ℕ` and exponent
`1 ≤ p ≤ ∞`, if `Φ` is `Cᵏ` on `U` mapping `U` into `V` with derivatives of orders `1` through
`k` bounded by `L` on `U`, and `Ψ` is differentiable on `V` with `Ψ (Φ x) = x` and
`‖fderiv ℝ Ψ (Φ x)‖ ≤ L'` on `U`, then precomposition with `Φ` is a bounded linear operator
`W^{k,p}(V) →L[ℝ] W^{k,p}(U)`. At `k = 0` no differentiability of `Φ` is assumed (`C⁰` is
continuity on `U`), while for `k ≥ 1` it agrees with `compL` (`compOfLeftInvOnL_eq_compL`). -/
def compOfLeftInvOnL : ∀ {k : ℕ}, ContDiffOn ℝ k Φ U → DifferentiableOn ℝ Ψ V →
    MapsTo Φ U V → LeftInvOn Ψ Φ U →
    (∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) →
    (∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') → Wkp mu V p k →L[ℝ] Wkp mu U p k
  | 0, hΦ, hΨ, hmaps, hΨΦ, _, hL' =>
      Lp.compOfMapLeSmul ℝ (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet)
        ENNReal.ofReal_ne_top (map_restrict_le_smul_restrict_of_leftInvOn_of_norm_fderiv_le mu
          (hΦ.continuousOn.aemeasurable U.isOpen.measurableSet) V.isOpen hΨ hmaps hΨΦ
          fun x hx => (hL' x hx).trans (le_max_right 1 L'))
  | k + 1, hΦ, hΨ, hmaps, hΨΦ, hL, hL' =>
      compL (IsChangeOfVariables.of_leftInvOn k.succ_pos hΦ
        (fun _ hx => hΨ.differentiableAt (V.isOpen.mem_nhds (hmaps hx))) hmaps hΨΦ hL hL')

/-- For `k ≥ 1`, `compOfLeftInvOnL` agrees with `compL` applied to
`IsChangeOfVariables.of_leftInvOn`. -/
theorem compOfLeftInvOnL_eq_compL (hk : 1 ≤ k) (hΦ : ContDiffOn ℝ k Φ U)
    (hΨ : DifferentiableOn ℝ Ψ V) (hmaps : MapsTo Φ U V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (hL' : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') :
    compOfLeftInvOnL (mu := mu) (p := p) hΦ hΨ hmaps hΨΦ hL hL' =
      compL (IsChangeOfVariables.of_leftInvOn hk hΦ
        (fun _ hx => hΨ.differentiableAt (V.isOpen.mem_nhds (hmaps hx))) hmaps hΨΦ hL hL') := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

/-- The value of `compOfLeftInvOnL` is `u ∘ Φ` almost everywhere on `U`. -/
theorem value_compOfLeftInvOnL_ae (hΦ : ContDiffOn ℝ k Φ U) (hΨ : DifferentiableOn ℝ Ψ V)
    (hmaps : MapsTo Φ U V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (hL' : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') (u : Wkp mu V p k) :
    (value k (compOfLeftInvOnL hΦ hΨ hmaps hΨΦ hL hL' u) : E → ℝ) =ᵐ[mu.restrict U]
      fun x => value k u (Φ x) := by
  cases k with
  | zero =>
      rw [compOfLeftInvOnL, value_zero, value_zero]
      apply Lp.coeFn_compOfMapLeSmul
  | succ m =>
      rw [compOfLeftInvOnL_eq_compL m.succ_pos]
      exact value_compL_ae _ u

/-- An element of `W^{k,p}(U)` is `compOfLeftInvOnL ... u` if and only if its value agrees with
`u ∘ Φ` almost everywhere on `U`. -/
theorem compOfLeftInvOnL_eq_iff (hΦ : ContDiffOn ℝ k Φ U) (hΨ : DifferentiableOn ℝ Ψ V)
    (hmaps : MapsTo Φ U V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (hL' : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') (u : Wkp mu V p k) (w : Wkp mu U p k) :
    compOfLeftInvOnL hΦ hΨ hmaps hΨΦ hL hL' u = w ↔
      (value k w : E → ℝ) =ᵐ[mu.restrict U] fun x => value k u (Φ x) :=
  ⟨fun hw => hw ▸ value_compOfLeftInvOnL_ae hΦ hΨ hmaps hΨΦ hL hL' u,
    fun hw => ext k (Lp.ext ((value_compOfLeftInvOnL_ae hΦ hΨ hmaps hΨΦ hL hL' u).trans hw.symm))⟩

/-- `compOfLeftInvOnL` increases norms by at most
`compLBound p k L (max 1 L' ^ finrank ℝ E)⁻¹`. -/
theorem norm_compOfLeftInvOnL_le (hΦ : ContDiffOn ℝ k Φ U) (hΨ : DifferentiableOn ℝ Ψ V)
    (hmaps : MapsTo Φ U V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (hL' : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') (u : Wkp mu V p k) :
    ‖compOfLeftInvOnL hΦ hΨ hmaps hΨΦ hL hL' u‖ ≤
      compLBound p k L (max 1 L' ^ Module.finrank ℝ E)⁻¹ * ‖u‖ := by
  cases k with
  | zero =>
      rw [compOfLeftInvOnL, compLBound_zero, inv_inv]
      conv_rhs =>
        rw [← ENNReal.toReal_ofReal (show 0 ≤ max 1 L' ^ Module.finrank ℝ E by positivity),
          ENNReal.toReal_rpow]
      -- At order zero the Sobolev norm is definitionally the restricted Lp norm on each domain,
      -- so the Lp pullback estimate applies directly.
      change ‖(_ : Lp ℝ p (mu.restrict U))‖ ≤ _ * ‖(u : Lp ℝ p (mu.restrict V))‖
      apply Lp.norm_compOfMapLeSmul_le
  | succ m =>
      rw [compOfLeftInvOnL_eq_compL m.succ_pos]
      exact norm_compL_le _ u

/-- The operator norm of `compOfLeftInvOnL` is bounded by
`compLBound p k L (max 1 L' ^ finrank ℝ E)⁻¹`. -/
theorem opNorm_compOfLeftInvOnL_le (hΦ : ContDiffOn ℝ k Φ U) (hΨ : DifferentiableOn ℝ Ψ V)
    (hmaps : MapsTo Φ U V) (hΨΦ : LeftInvOn Ψ Φ U)
    (hL : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L)
    (hL' : ∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') :
    ‖compOfLeftInvOnL (mu := mu) (p := p) hΦ hΨ hmaps hΨΦ hL hL'‖ ≤
      compLBound p k L (max 1 L' ^ Module.finrank ℝ E)⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _
    (compLBound_nonneg p k L (by positivity))
    (norm_compOfLeftInvOnL_le hΦ hΨ hmaps hΨΦ hL hL')

end LeftInvOn

/-- **Uniform `W^{k,p}` precomposition bound for left-invertible `Cᵏ` maps.** For a
finite-dimensional real inner product space `E`, order `k`, and derivative bounds `L` and `L'`,
there is a constant `C > 0` (depending only on `E`, `k`, `L`, and `L'`; see
`TauCeti.Wkp.norm_compOfLeftInvOnL_le` and `TauCeti.Wkp.compLBound_le_compLBound_one` for the
explicit bound `compLBound 1 k L (max 1 L' ^ finrank ℝ E)⁻¹` depending on `E` only through
`Module.finrank ℝ E`) such that for every additive Haar measure `mu`, every exponent `1 ≤ p ≤ ∞`,
open sets `U, V ⊆ E`, `Cᵏ` map `Φ : E → E` on `U` mapping `U` into `V` with derivatives of orders
`1` through `k` bounded by `L` on `U`, and differentiable left inverse `Ψ` on `V` satisfying
`‖fderiv ℝ Ψ (Φ x)‖ ≤ L'` on `U`, precomposition with `Φ` carries each `u ∈ W^{k,p}(V)` to an
element `w ∈ W^{k,p}(U)` of norm at most `C * ‖u‖` whose value agrees with `u ∘ Φ` almost
everywhere on `U`. -/
theorem exists_norm_comp_le (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (k : ℕ) (L L' : ℝ) :
    ∃ C > 0, ∀ (mu : Measure E) [mu.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
      {U V : Opens E} {Φ Ψ : E → E},
      ContDiffOn ℝ k Φ U → DifferentiableOn ℝ Ψ V → MapsTo Φ U V → LeftInvOn Ψ Φ U →
      (∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (U : Set E), ‖iteratedFDeriv ℝ i Φ x‖ ≤ L) →
      (∀ x ∈ (U : Set E), ‖fderiv ℝ Ψ (Φ x)‖ ≤ L') →
      ∀ u : Wkp mu V p k, ∃ w : Wkp mu U p k,
        (value k w : E → ℝ) =ᵐ[mu.restrict U] (fun x => value k u (Φ x)) ∧ ‖w‖ ≤ C * ‖u‖ := by
  set c : ℝ := (max 1 L' ^ Module.finrank ℝ E)⁻¹
  have hc0 : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left 1 L'))
  refine ⟨compLBound 1 k L c, compLBound_pos 1 k L hc0,
    fun mu _ p _ {U V Φ Ψ} hΦ hΨ hmaps hΨΦ hL hL' u =>
      ⟨compOfLeftInvOnL hΦ hΨ hmaps hΨΦ hL hL' u,
        value_compOfLeftInvOnL_ae hΦ hΨ hmaps hΨΦ hL hL' u,
        (norm_compOfLeftInvOnL_le hΦ hΨ hmaps hΨΦ hL hL' u).trans
          (mul_le_mul_of_nonneg_right (compLBound_le_compLBound_one Fact.out k L hc0 hc1)
            (norm_nonneg u))⟩⟩

end TauCeti.Wkp
