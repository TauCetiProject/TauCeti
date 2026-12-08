/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ConsumerTheoryDuality.Roy
public import TauCeti.ConsumerTheoryDuality.Slutsky
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Topology.Order.Lattice
import TauCeti.ConsumerTheoryDuality.Shephard
import TauCeti.Data.Matrix.DotProduct

/-!
# Worked example: Leontief utility

The Leontief utility `leontief x = min(x₁, …, x_ℓ)` of perfect complements is continuous but,
with two or more goods, not differentiable where the least coordinate is attained twice, as on the
diagonal where demanded bundles lie. So it tests the statements of consumer theory that assume no
differentiability of the utility. At prices `p` with positive coordinates, write
`P = ∑ i, p i`.

* `marshallianDemand_leontief`: at income `m ≥ 0` the Marshallian demand is the single bundle
  `leontiefDemand p m`, with every coordinate `m / P`, and `indirectUtility_leontief` gives
  `v(p, m) = m / P`.
* `hicksianDemand_leontief`, `expenditure_leontief`: at a level `ū ≥ 0` the Hicksian demand is the
  single bundle with every coordinate `ū`, and `e(p, ū) = ū P`; the formula for `e` holds at all
  nonnegative prices.
* `hasFDerivAt_expenditure_leontief`: Shephard's lemma applies with no differentiability of
  `leontief`, and the gradient of `e(·, ū)` is the Hicksian bundle `(ū, …, ū)`.
* `fderiv_indirectUtility_leontief`: at income `m > 0` the indirect utility is differentiable in
  prices and income jointly, with `∂v/∂pⱼ = -m / P²` and `∂v/∂m = 1 / P`; so
  `-(∂v/∂pⱼ)/(∂v/∂m) = m / P` recovers the demand, as Roy's identity says.
* `slutskyMatrix_leontiefDemand`: the Slutsky matrix of the demand function `leontiefDemand` is
  `0`, matching the Hicksian demand `(ū, …, ū)`, which does not depend on the prices. For one good
  this is the Slutsky matrix `-m / p² + (m / p)(1 / p) = 0` of the demand `m / p`.

## References

* Kim C. Border, *Traditional Derivation of Demand Properties*, Caltech lecture notes (2016).
* Kim C. Border, *Duality Approach to Demand Properties*, Caltech lecture notes (2020).
-/

public section

open Set Filter Topology

namespace TauCeti.ConsumerTheoryDuality.Examples

variable {ι : Type*} [Fintype ι]

/-! ### The demand function -/

/-- The Leontief demand function: at prices `q` and income `m`, the bundle with every coordinate
`m / ∑ i, q i`. -/
noncomputable def leontiefDemand (q : ι → ℝ) (m : ℝ) : ι → ℝ :=
  fun _ => m / ∑ i, q i

/-- The Leontief demand function is the bundle with every coordinate `m / ∑ i, q i`. -/
theorem leontiefDemand_def (q : ι → ℝ) (m : ℝ) :
    leontiefDemand q m = fun _ => m / ∑ i, q i :=
  (rfl)

/-- Each coordinate of the Leontief demand is `m / ∑ i, q i`. -/
@[simp]
theorem leontiefDemand_apply (q : ι → ℝ) (m : ℝ) (i : ι) :
    leontiefDemand q m i = m / ∑ i, q i :=
  (rfl)

variable {p : ι → ℝ}

/-- Where the total price `∑ i, p i` is nonzero, `(q, m) ↦ m / ∑ i, q i` has at `(p, m)` a
derivative sending `(w, s)` to `s / P - m (∑ i, w i) / P²`. -/
private theorem exists_hasFDerivAt_div_sum (hP : ∑ i, p i ≠ 0) (m : ℝ) :
    ∃ L : (ι → ℝ) × ℝ →L[ℝ] ℝ, HasFDerivAt (fun r : (ι → ℝ) × ℝ => r.2 / ∑ i, r.1 i) L (p, m) ∧
      ∀ w s, L (w, s) = s / ∑ i, p i - m * (∑ i, w i) / (∑ i, p i) ^ 2 := by
  -- The total price `r ↦ ∑ i, r.1 i` is a continuous linear map.
  let S : (ι → ℝ) × ℝ →L[ℝ] ℝ :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)
  have hS : ∀ r : (ι → ℝ) × ℝ, S r = ∑ i, r.1 i := fun r => by simp [S]
  have hSd : HasFDerivAt (fun r : (ι → ℝ) × ℝ => ∑ i, r.1 i) S (p, m) := by
    rw [← funext hS]
    exact S.hasFDerivAt
  have hsnd : HasFDerivAt (Prod.snd : (ι → ℝ) × ℝ → ℝ) (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)
      (p, m) := hasFDerivAt_snd
  refine ⟨_, (hsnd.mul ((hasFDerivAt_inv hP).comp (p, m) hSd)).congr_of_eventuallyEq
    (Eventually.of_forall fun r => div_eq_mul_inv _ _), fun w s => ?_⟩
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_snd', Function.comp_apply, hS, smul_eq_mul]
  field_simp
  ring

/-- Where the total price is nonzero, the Leontief demand function is differentiable in prices
and income jointly, and its derivative sends `(w, s)` to the bundle with every coordinate
`s / P - m (∑ i, w i) / P²`. -/
theorem fderiv_leontiefDemand (hP : ∑ i, p i ≠ 0) (m : ℝ) (w : ι → ℝ) (s : ℝ) (i : ι) :
    fderiv ℝ (Function.uncurry leontiefDemand) (p, m) (w, s) i =
      s / ∑ i, p i - m * (∑ i, w i) / (∑ i, p i) ^ 2 := by
  obtain ⟨L, hL, hLws⟩ := exists_hasFDerivAt_div_sum hP m
  have hd : HasFDerivAt (Function.uncurry (leontiefDemand (ι := ι)))
      (ContinuousLinearMap.pi fun _ : ι => L) (p, m) := by
    have : Function.uncurry (leontiefDemand (ι := ι)) = fun r _ => r.2 / ∑ j, r.1 j :=
      funext fun r => leontiefDemand_def r.1 r.2
    rw [this]
    exact hasFDerivAt_pi.2 fun _ => hL
  rw [hd.fderiv, ContinuousLinearMap.pi_apply, hLws]

/-- **The Slutsky matrix of Leontief demand vanishes.** Where the total price is nonzero, the
Slutsky matrix of `leontiefDemand` is `0`: perfect complements have no substitution effect. -/
theorem slutskyMatrix_leontiefDemand [DecidableEq ι] (hP : ∑ i, p i ≠ 0) (m : ℝ) :
    slutskyMatrix leontiefDemand p m = 0 := by
  ext i j
  rw [slutskyMatrix_apply, fderiv_leontiefDemand hP, fderiv_leontiefDemand hP,
    leontiefDemand_apply]
  simp only [Finset.sum_pi_single', Finset.mem_univ, ite_true, Pi.zero_apply, Finset.sum_const_zero,
    Matrix.zero_apply]
  field_simp
  ring

/-! ### Demand and value functions of Leontief utility -/

variable [Nonempty ι]

/-- The Leontief utility of perfect complements: the least coordinate of a bundle. -/
noncomputable def leontief (x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty x

/-- The Leontief utility of a bundle is the infimum of its coordinates. -/
theorem leontief_def (x : ι → ℝ) : leontief x = Finset.univ.inf' Finset.univ_nonempty x :=
  (rfl)

/-- A level is at most the Leontief utility of a bundle exactly when it is at most every
coordinate. -/
theorem le_leontief_iff {t : ℝ} {x : ι → ℝ} : t ≤ leontief x ↔ ∀ i, t ≤ x i := by
  simp [leontief_def, Finset.le_inf'_iff]

/-- The Leontief utility of a bundle is at most each of its coordinates. -/
theorem leontief_le (x : ι → ℝ) (i : ι) : leontief x ≤ x i :=
  le_leontief_iff.1 le_rfl i

/-- The Leontief utility of a bundle with all coordinates equal to `t` is `t`. -/
@[simp] theorem leontief_const (t : ℝ) : leontief (fun _ : ι => t) = t :=
  (leontief_def _).trans (Finset.inf'_const _ t)

/-- The Leontief utility is continuous. -/
theorem continuous_leontief : Continuous (leontief : (ι → ℝ) → ℝ) := by
  rw [funext leontief_def]
  exact Continuous.finset_inf'_apply _ fun i _ => continuous_apply i

/-- At prices with positive coordinates and nonnegative income, the Leontief consumer demands the
single bundle `leontiefDemand p m`, with every coordinate `m / ∑ i, p i`. -/
theorem marshallianDemand_leontief (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    marshallianDemand leontief p m = {leontiefDemand p m} := by
  have hP : 0 < ∑ i, p i := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have hcost : p ⬝ᵥ leontiefDemand p m = m := by
    rw [leontiefDemand_def, dotProduct_const, mul_div_cancel₀ m hP.ne']
  have hmem : leontiefDemand p m ∈ budgetSet p m :=
    mem_budgetSet_iff.2 ⟨fun _ => div_nonneg hm hP.le, hcost.le⟩
  refine Set.eq_singleton_iff_unique_mem.2 ⟨mem_marshallianDemand_iff.2 ⟨hmem, fun y hy => ?_⟩,
    fun x hx => ?_⟩
  · -- Every affordable bundle `y` has `P · leontief y ≤ p ⬝ᵥ y ≤ m`.
    obtain ⟨-, hym⟩ := mem_budgetSet_iff.1 hy
    have hcy := dotProduct_le_dotProduct_of_nonneg_left (leontief_le y) fun i => (hp i).le
    rw [dotProduct_const] at hcy
    rw [mem_ofPred_eq, leontiefDemand_def, leontief_const, le_div_iff₀' hP]
    linarith
  · -- A demanded bundle is worth at least `m / P` in every coordinate and costs at most `m`.
    obtain ⟨hxb, hmax⟩ := mem_marshallianDemand_iff.1 hx
    have hle : leontiefDemand p m ≤ x := by
      have h := hmax hmem
      rw [mem_ofPred_eq, leontiefDemand_def, leontief_const] at h
      exact le_leontief_iff.1 h
    exact eq_of_le_of_dotProduct_le hp hle ((mem_budgetSet_iff.1 hxb).2.trans hcost.ge)

/-- At prices with positive coordinates and nonnegative income, the Leontief indirect utility is
`m / ∑ i, p i`. -/
theorem indirectUtility_leontief (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    indirectUtility leontief p m = m / ∑ i, p i := by
  rw [indirectUtility_eq_of_mem_marshallianDemand
    ((marshallianDemand_leontief hp hm).symm ▸ mem_singleton _), leontiefDemand_def,
    leontief_const]

/-- At nonnegative prices and a nonnegative level `ū`, the bundle with every coordinate `ū` is a
cheapest bundle of Leontief utility at least `ū`. -/
private theorem const_mem_hicksianDemand_leontief (hp : 0 ≤ p) {ū : ℝ} (hū : 0 ≤ ū) :
    (fun _ => ū) ∈ hicksianDemand leontief p ū :=
  mem_hicksianDemand_iff.2 ⟨fun _ => hū, (leontief_const ū).ge, fun _ _ hyu =>
    dotProduct_le_dotProduct_of_nonneg_left (le_leontief_iff.1 hyu) hp⟩

/-- At nonnegative prices and a nonnegative level `ū`, the Leontief expenditure function is
`ū ∑ i, p i`. -/
theorem expenditure_leontief (hp : 0 ≤ p) {ū : ℝ} (hū : 0 ≤ ū) :
    expenditure leontief p ū = ū * ∑ i, p i := by
  rw [expenditure_eq_dotProduct_of_mem_hicksianDemand (const_mem_hicksianDemand_leontief hp hū),
    dotProduct_const, mul_comm]

/-- At prices with positive coordinates and a nonnegative level `ū`, the Leontief Hicksian demand
is the single bundle with every coordinate `ū`. -/
theorem hicksianDemand_leontief (hp : ∀ i, 0 < p i) {ū : ℝ} (hū : 0 ≤ ū) :
    hicksianDemand leontief p ū = {fun _ => ū} := by
  have hc := const_mem_hicksianDemand_leontief (fun i => (hp i).le) hū
  refine Set.eq_singleton_iff_unique_mem.2 ⟨hc, fun x hx => ?_⟩
  obtain ⟨-, hxu, hxmin⟩ := mem_hicksianDemand_iff.1 hx
  exact eq_of_le_of_dotProduct_le hp (le_leontief_iff.1 hxu)
    (hxmin _ (fun _ => hū) (leontief_const ū).ge)

/-- **Shephard's lemma for Leontief utility.** At prices with positive coordinates and a level
`ū ≥ 0`, the expenditure function has gradient `(ū, …, ū)`, the Hicksian bundle. No
differentiability of the utility is needed. -/
theorem hasFDerivAt_expenditure_leontief (hp : ∀ i, 0 < p i) {ū : ℝ} (hū : 0 ≤ ū) :
    HasFDerivAt (fun q => expenditure leontief q ū)
      (∑ i, ū • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) p :=
  hasFDerivAt_expenditure (continuous_leontief.upperSemicontinuous.upperSemicontinuousOn _) hp
    (hicksianDemand_leontief hp hū)

/-- **The derivative of the Leontief indirect utility.** At prices with positive coordinates and
income `m > 0`, the indirect utility is differentiable in prices and income jointly, and its
derivative sends `(w, s)` to `s / P - m (∑ i, w i) / P²`. In particular `∂v/∂pⱼ = -m / P²` and
`∂v/∂m = 1 / P`, so `-(∂v/∂pⱼ)/(∂v/∂m) = m / P` is the demanded amount of good `j`, as Roy's
identity says. -/
theorem fderiv_indirectUtility_leontief (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) (w : ι → ℝ)
    (s : ℝ) :
    fderiv ℝ (Function.uncurry (indirectUtility leontief)) (p, m) (w, s) =
      s / ∑ i, p i - m * (∑ i, w i) / (∑ i, p i) ^ 2 := by
  have hP : ∑ i, p i ≠ 0 := (Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty).ne'
  obtain ⟨L, hL, hLws⟩ := exists_hasFDerivAt_div_sum hP m
  -- Near `(p, m)` the prices stay positive and the income positive.
  have hev : ∀ᶠ r : (ι → ℝ) × ℝ in 𝓝 (p, m),
      Function.uncurry (indirectUtility leontief) r = r.2 / ∑ i, r.1 i := by
    have hq : ∀ᶠ r : (ι → ℝ) × ℝ in 𝓝 (p, m), ∀ i, 0 < r.1 i :=
      eventually_all.2 fun i =>
        ((continuous_apply i).comp continuous_fst).continuousAt.eventually
          (eventually_gt_nhds (hp i))
    have hm' : ∀ᶠ r : (ι → ℝ) × ℝ in 𝓝 (p, m), 0 < r.2 :=
      continuous_snd.continuousAt.eventually (eventually_gt_nhds hm)
    filter_upwards [hq, hm'] with r hr hr'
    exact indirectUtility_leontief hr hr'.le
  rw [(hL.congr_of_eventuallyEq hev).fderiv, hLws]

end TauCeti.ConsumerTheoryDuality.Examples
