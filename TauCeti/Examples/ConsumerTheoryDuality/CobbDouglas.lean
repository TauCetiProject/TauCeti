/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.ConsumerTheoryDuality.Slutsky
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.FDeriv.Div
import TauCeti.ConsumerTheoryDuality.Duality
import TauCeti.ConsumerTheoryDuality.Shephard

/-!
# Worked example: Cobb–Douglas utility

The Cobb–Douglas utility `cobbDouglas a x = ∏ i, x i ^ a i`, with weights `a i > 0` summing to
`1`, is the standard smooth example of consumer theory: the consumer spends the share `a i` of the
income on good `i`. Its value functions are governed by the weighted AM–GM inequality
(`Real.geom_mean_le_arith_mean_weighted`): at prices `p` with positive coordinates, writing
`C = cobbDouglasUnitCost a p = ∏ i, (p i / a i) ^ a i` for the cost of one unit of utility,
every nonnegative bundle has
`u x · C ≤ p ⬝ᵥ x` (`cobbDouglas_mul_le_dotProduct`), with equality exactly at the bundles that
spend the share `a i` of their cost on good `i` (`cobbDouglas_mul_eq_dotProduct_iff`).

* `marshallianDemand_cobbDouglas`, `indirectUtility_cobbDouglas`: at income `m ≥ 0` the Marshallian
  demand is the single bundle `cobbDouglasDemand a p m`, with coordinates `a i m / p i`, and
  `v(p, m) = m / C`.
* `expenditure_cobbDouglas`, `hicksianDemand_cobbDouglas`: at a level `ū ≥ 0`,
  `e(p, ū) = ū C`, and the Hicksian demand is the single bundle `cobbDouglasDemand a p (ū C)`.
* `hasFDerivAt_expenditure_cobbDouglas`: Shephard's lemma, `∂e/∂pᵢ = a i ū C / p i`.
* `hasFDerivAt_cobbDouglasDemand`, `slutskyMatrix_cobbDouglasDemand`: where no price vanishes the
  demand function is differentiable in prices and income jointly, and its Slutsky matrix is
  `m (w wᵀ − diag(a i / p i ²))` with `w i = a i / p i`.
* `hasFDerivAt_cobbDouglasDemand_expenditure`: the Slutsky equation, `q ↦ cobbDouglasDemand a q
  (e(q, ū))` has derivative the Slutsky matrix at `(p, e(p, ū))`.

For weights `1/3, 2/3`, at `p = (2, 3)` and `m = 5` the Slutsky matrix is
`[[−5/18, 5/27], [5/27, −10/81]]`.

## References

* Kim C. Border, *Traditional Derivation of Demand Properties*, Caltech lecture notes (2016).
* Kim C. Border, *Duality Approach to Demand Properties*, Caltech lecture notes (2020).
-/

public section

open Set Matrix

namespace TauCeti.ConsumerTheoryDuality.Examples

variable {ι : Type*}

/-! ### The demand function -/

/-- The Cobb–Douglas demand function with weights `a`: at prices `q` and income `m`, the bundle
`i ↦ a i * m / q i`, which spends the share `a i` of the income on good `i`. -/
noncomputable def cobbDouglasDemand (a q : ι → ℝ) (m : ℝ) : ι → ℝ :=
  fun i => a i * m / q i

/-- Each coordinate of the Cobb–Douglas demand is `a i * m / q i`. -/
@[simp]
theorem cobbDouglasDemand_apply (a q : ι → ℝ) (m : ℝ) (i : ι) :
    cobbDouglasDemand a q m i = a i * m / q i :=
  (rfl)

variable {a p : ι → ℝ}

/-- At nonnegative weights, nonnegative prices and nonnegative income, the Cobb–Douglas demand is
a nonnegative bundle. -/
theorem cobbDouglasDemand_nonneg (ha : 0 ≤ a) (hp : 0 ≤ p) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ cobbDouglasDemand a p m :=
  fun i => div_nonneg (mul_nonneg (ha i) hm) (hp i)

section Derivative

variable [Finite ι]

/-- Where `p i ≠ 0`, the `i`-th coordinate of `(q, m) ↦ cobbDouglasDemand a q m` has at `(p, m)`
the quotient-rule derivative `(p i)⁻¹ (a i snd − (a i m / p i) proj i ∘ fst)`. -/
private theorem hasFDerivAt_cobbDouglasDemand_apply (i : ι) (hp : p i ≠ 0) (m : ℝ) :
    HasFDerivAt (fun r : (ι → ℝ) × ℝ => a i * r.2 / r.1 i)
      ((p i)⁻¹ • (a i • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ - (a i * m / p i) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ))) (p, m) := by
  have := Fintype.ofFinite ι
  exact HasFDerivAt.fun_div (x := (p, m)) (f := fun r : (ι → ℝ) × ℝ => a i * r.2)
    (g := fun r => r.1 i) (HasFDerivAt.const_mul hasFDerivAt_snd (a i))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)).hasFDerivAt hp

/-- **The derivative of the Cobb–Douglas demand function.** Where no price vanishes, the demand
function is differentiable in prices and income jointly at `(p, m)`, its `i`-th coordinate having
derivative `(p i)⁻¹ (a i snd − (a i m / p i) proj i ∘ fst)`: so `∂xᵢ/∂m = a i / p i`,
`∂xᵢ/∂pᵢ = −a i m / p i ^ 2`, and `∂xᵢ/∂pⱼ = 0` for `j ≠ i`. -/
theorem hasFDerivAt_cobbDouglasDemand (hp : ∀ i, p i ≠ 0) (m : ℝ) :
    HasFDerivAt (Function.uncurry (cobbDouglasDemand a))
      (ContinuousLinearMap.pi fun i => (p i)⁻¹ • (a i • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ -
        (a i * m / p i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ))) (p, m) := by
  have := Fintype.ofFinite ι
  exact hasFDerivAt_pi.2 fun i => hasFDerivAt_cobbDouglasDemand_apply i (hp i) m

/-- Where no price vanishes, the derivative of the Cobb–Douglas demand function at `(p, m)` sends
`(w, s)` to the bundle with coordinates `a i s / p i − a i m w i / p i ^ 2`. -/
theorem fderiv_cobbDouglasDemand_apply (hp : ∀ i, p i ≠ 0) (m : ℝ) (w : ι → ℝ) (s : ℝ) (i : ι) :
    fderiv ℝ (Function.uncurry (cobbDouglasDemand a)) (p, m) (w, s) i =
      a i * s / p i - a i * m * w i / p i ^ 2 := by
  rw [(hasFDerivAt_cobbDouglasDemand hp m).fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  field_simp [hp i]

/-- **The Slutsky matrix of Cobb–Douglas demand.** Where no price vanishes, the Slutsky matrix of
`cobbDouglasDemand a` at `(p, m)` is `m (w wᵀ − diag(a i / p i ^ 2))`, with `w i = a i / p i`. -/
theorem slutskyMatrix_cobbDouglasDemand [DecidableEq ι] (hp : ∀ i, p i ≠ 0) (m : ℝ) :
    slutskyMatrix (cobbDouglasDemand a) p m =
      m • (vecMulVec (fun i => a i / p i) (fun i => a i / p i) -
        diagonal fun i => a i / p i ^ 2) := by
  ext i j
  rw [slutskyMatrix_apply, fderiv_cobbDouglasDemand_apply hp, fderiv_cobbDouglasDemand_apply hp,
    cobbDouglasDemand_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same, Pi.zero_apply, Matrix.smul_apply, Matrix.sub_apply,
      vecMulVec_apply, diagonal_apply_eq, smul_eq_mul]
    field_simp [hp i]
    ring
  · simp only [Pi.single_eq_of_ne hij, Pi.zero_apply, Matrix.smul_apply, Matrix.sub_apply,
      vecMulVec_apply, diagonal_apply_ne _ hij, smul_eq_mul]
    field_simp [hp i, hp j]
    ring

end Derivative

variable [Fintype ι]

/-- Where no price vanishes and the weights sum to `1`, the Cobb–Douglas demand costs exactly the
income. -/
theorem dotProduct_cobbDouglasDemand (ha1 : ∑ i, a i = 1) (hp : ∀ i, p i ≠ 0) (m : ℝ) :
    p ⬝ᵥ cobbDouglasDemand a p m = m := by
  simp only [dotProduct, cobbDouglasDemand_apply]
  rw [Finset.sum_congr rfl fun i _ => mul_div_cancel₀ (a i * m) (hp i), ← Finset.sum_mul, ha1,
    one_mul]

/-! ### The utility and the AM–GM inequality -/

/-- The Cobb–Douglas utility with weights `a`: the bundle `x` is worth `∏ i, x i ^ a i`. -/
noncomputable def cobbDouglas (a x : ι → ℝ) : ℝ :=
  ∏ i, x i ^ a i

/-- The Cobb–Douglas utility of `x` is `∏ i, x i ^ a i`. -/
theorem cobbDouglas_def (a x : ι → ℝ) : cobbDouglas a x = ∏ i, x i ^ a i :=
  (rfl)

/-- For nonnegative weights the Cobb–Douglas utility is continuous. -/
theorem continuous_cobbDouglas (ha : 0 ≤ a) : Continuous (cobbDouglas a) := by
  rw [funext (cobbDouglas_def a)]
  exact continuous_finsetProd _ fun i _ =>
    (Real.continuous_rpow_const (ha i)).comp (continuous_apply i)

/-- The Cobb–Douglas unit cost with weights `a` at prices `q`: `∏ i, (q i / a i) ^ a i`. For
positive weights summing to `1` and prices with positive coordinates it is the least cost of one
unit of utility, `e(q, 1)` (`expenditure_cobbDouglas`). -/
noncomputable def cobbDouglasUnitCost (a q : ι → ℝ) : ℝ :=
  ∏ i, (q i / a i) ^ a i

/-- The Cobb–Douglas unit cost at prices `q` is `∏ i, (q i / a i) ^ a i`. -/
theorem cobbDouglasUnitCost_def (a q : ι → ℝ) :
    cobbDouglasUnitCost a q = ∏ i, (q i / a i) ^ a i :=
  (rfl)

/-- At prices with positive coordinates and positive weights, the Cobb–Douglas unit cost is
positive. -/
theorem cobbDouglasUnitCost_pos (ha : ∀ i, 0 < a i) (hp : ∀ i, 0 < p i) :
    0 < cobbDouglasUnitCost a p :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (div_pos (hp i) (ha i)) _

/-- The product of the Cobb–Douglas utility of `x ≥ 0` with `cobbDouglasUnitCost a p` is the
weighted geometric mean of the numbers `x i * (p i / a i)`. -/
private theorem cobbDouglas_mul_prod_eq (hp : 0 ≤ p) (ha : 0 ≤ a) {x : ι → ℝ} (hx : 0 ≤ x) :
    cobbDouglas a x * cobbDouglasUnitCost a p = ∏ i, (x i * (p i / a i)) ^ a i := by
  rw [cobbDouglas_def, cobbDouglasUnitCost_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ =>
    (Real.mul_rpow (hx i) (div_nonneg (hp i) (ha i))).symm

/-- The weighted arithmetic mean of the numbers `x i * (p i / a i)` is the cost `p ⬝ᵥ x`. -/
private theorem sum_mul_mul_div_eq_dotProduct (ha : ∀ i, 0 < a i) (x : ι → ℝ) :
    ∑ i, a i * (x i * (p i / a i)) = p ⬝ᵥ x := by
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp [(ha i).ne']

/-- **The AM–GM bound.** For positive weights summing to `1` and nonnegative prices, every
nonnegative bundle `x` has `u x · cobbDouglasUnitCost a p ≤ p ⬝ᵥ x`, for the Cobb–Douglas
utility `u`. -/
theorem cobbDouglas_mul_le_dotProduct (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1) (hp : 0 ≤ p)
    {x : ι → ℝ} (hx : 0 ≤ x) :
    cobbDouglas a x * cobbDouglasUnitCost a p ≤ p ⬝ᵥ x := by
  rw [cobbDouglas_mul_prod_eq hp (fun i => (ha i).le) hx, ← sum_mul_mul_div_eq_dotProduct ha]
  exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun i _ => (ha i).le) ha1
    fun i _ => mul_nonneg (hx i) (div_nonneg (hp i) (ha i).le)

/-- **The equality case of the AM–GM bound.** For positive weights summing to `1` and prices with
positive coordinates, a nonnegative bundle `x` has `u x · cobbDouglasUnitCost a p = p ⬝ᵥ x`
exactly when it is the Cobb–Douglas demand at its own cost, `x i = a i (p ⬝ᵥ x) / p i`. -/
theorem cobbDouglas_mul_eq_dotProduct_iff (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1)
    (hp : ∀ i, 0 < p i) {x : ι → ℝ} (hx : 0 ≤ x) :
    cobbDouglas a x * cobbDouglasUnitCost a p = p ⬝ᵥ x ↔
      x = cobbDouglasDemand a p (p ⬝ᵥ x) := by
  rw [cobbDouglas_mul_prod_eq (fun i => (hp i).le) (fun i => (ha i).le) hx,
    ← sum_mul_mul_div_eq_dotProduct ha,
    Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' _ _ _ (fun i _ => ha i) ha1
      fun i _ => mul_nonneg (hx i) (div_nonneg (hp i).le (ha i).le),
    sum_mul_mul_div_eq_dotProduct ha, funext_iff]
  refine forall_congr' fun i => ?_
  simp only [Finset.mem_univ, true_imp_iff, cobbDouglasDemand_apply]
  rw [eq_div_iff (hp i).ne', mul_div_assoc', div_eq_iff (ha i).ne']
  constructor <;> intro h <;> linarith

/-- At prices with positive coordinates and nonnegative income, the Cobb–Douglas demand attains
the utility `m / cobbDouglasUnitCost a p`. -/
theorem cobbDouglas_cobbDouglasDemand (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    cobbDouglas a (cobbDouglasDemand a p m) = m / cobbDouglasUnitCost a p := by
  have hcost := dotProduct_cobbDouglasDemand ha1 (fun i => (hp i).ne') m (a := a)
  have h := (cobbDouglas_mul_eq_dotProduct_iff ha ha1 hp
    (cobbDouglasDemand_nonneg (fun i => (ha i).le) (fun i => (hp i).le) hm)).2 (by rw [hcost])
  rw [eq_div_iff (cobbDouglasUnitCost_pos ha hp).ne', h, hcost]

/-! ### Demand and value functions -/

/-- At prices with positive coordinates and nonnegative income, the Cobb–Douglas consumer demands
the single bundle `cobbDouglasDemand a p m`, with coordinates `a i * m / p i`. -/
theorem marshallianDemand_cobbDouglas (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    marshallianDemand (cobbDouglas a) p m = {cobbDouglasDemand a p m} := by
  have hC := cobbDouglasUnitCost_pos ha hp
  have hp₀ : 0 ≤ p := fun i => (hp i).le
  have hcost := dotProduct_cobbDouglasDemand ha1 (fun i => (hp i).ne') m (a := a)
  have hval : cobbDouglas a (cobbDouglasDemand a p m) * cobbDouglasUnitCost a p = m := by
    rw [cobbDouglas_cobbDouglasDemand ha ha1 hp hm, div_mul_cancel₀ m hC.ne']
  have hmem : cobbDouglasDemand a p m ∈ budgetSet p m :=
    mem_budgetSet_iff.2 ⟨cobbDouglasDemand_nonneg (fun i => (ha i).le) hp₀ hm, hcost.le⟩
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨mem_marshallianDemand_iff.2 ⟨hmem, isMaxOn_iff.2 fun y hy => ?_⟩, fun x hx => ?_⟩
  · -- Every affordable bundle `y` has `u y · C ≤ p ⬝ᵥ y ≤ m = u (demand) · C`.
    obtain ⟨hy₀, hym⟩ := mem_budgetSet_iff.1 hy
    refine le_of_mul_le_mul_right ?_ hC
    rw [hval]
    exact (cobbDouglas_mul_le_dotProduct ha ha1 hp₀ hy₀).trans hym
  · -- A demanded bundle `x` has `m ≤ u x · C ≤ p ⬝ᵥ x ≤ m`, the equality case of AM–GM.
    obtain ⟨hxb, hmax⟩ := mem_marshallianDemand_iff.1 hx
    obtain ⟨hx₀, hxm⟩ := mem_budgetSet_iff.1 hxb
    have hle := cobbDouglas_mul_le_dotProduct ha ha1 hp₀ hx₀
    have hge : m ≤ cobbDouglas a x * cobbDouglasUnitCost a p :=
      hval ▸ mul_le_mul_of_nonneg_right (isMaxOn_iff.1 hmax _ hmem) hC.le
    have hxcost : p ⬝ᵥ x = m := le_antisymm hxm (hge.trans hle)
    rw [(cobbDouglas_mul_eq_dotProduct_iff ha ha1 hp hx₀).1 (by linarith), hxcost]

/-- At prices with positive coordinates and nonnegative income, the Cobb–Douglas indirect utility
is `m / cobbDouglasUnitCost a p`. -/
theorem indirectUtility_cobbDouglas (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    indirectUtility (cobbDouglas a) p m = m / cobbDouglasUnitCost a p := by
  rw [indirectUtility_eq_of_mem_marshallianDemand
    ((marshallianDemand_cobbDouglas ha ha1 hp hm).symm ▸ mem_singleton _),
    cobbDouglas_cobbDouglasDemand ha ha1 hp hm]

/-- At prices with positive coordinates and a level `ū ≥ 0`, the Cobb–Douglas demand at the income
`ū · cobbDouglasUnitCost a p` is a cheapest bundle of utility at least `ū`. -/
private theorem cobbDouglasDemand_mem_hicksianDemand (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1)
    (hp : ∀ i, 0 < p i) {ū : ℝ} (hū : 0 ≤ ū) :
    cobbDouglasDemand a p (ū * cobbDouglasUnitCost a p) ∈ hicksianDemand (cobbDouglas a) p ū := by
  have hC := cobbDouglasUnitCost_pos ha hp
  have hm : 0 ≤ ū * cobbDouglasUnitCost a p := mul_nonneg hū hC.le
  refine mem_hicksianDemand_iff.2 ⟨cobbDouglasDemand_nonneg (fun i => (ha i).le)
    (fun i => (hp i).le) hm, ?_, fun y hy hyu => ?_⟩
  · rw [cobbDouglas_cobbDouglasDemand ha ha1 hp hm, mul_div_cancel_right₀ ū hC.ne']
  · -- Every bundle `y` of utility at least `ū` costs at least `u y · C ≥ ū C`.
    rw [dotProduct_cobbDouglasDemand ha1 fun i => (hp i).ne']
    exact (mul_le_mul_of_nonneg_right hyu hC.le).trans
      (cobbDouglas_mul_le_dotProduct ha ha1 (fun i => (hp i).le) hy)

/-- At prices with positive coordinates and a level `ū ≥ 0`, the Cobb–Douglas expenditure function
is `ū · cobbDouglasUnitCost a p`. -/
theorem expenditure_cobbDouglas (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1) (hp : ∀ i, 0 < p i)
    {ū : ℝ} (hū : 0 ≤ ū) :
    expenditure (cobbDouglas a) p ū = ū * cobbDouglasUnitCost a p := by
  rw [expenditure_eq_dotProduct_of_mem_hicksianDemand
    (cobbDouglasDemand_mem_hicksianDemand ha ha1 hp hū),
    dotProduct_cobbDouglasDemand ha1 fun i => (hp i).ne']

/-- At prices with positive coordinates and a level `ū ≥ 0`, the Cobb–Douglas Hicksian demand is
the single bundle `cobbDouglasDemand a p (ū · cobbDouglasUnitCost a p)`. -/
theorem hicksianDemand_cobbDouglas (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1) (hp : ∀ i, 0 < p i)
    {ū : ℝ} (hū : 0 ≤ ū) :
    hicksianDemand (cobbDouglas a) p ū =
      {cobbDouglasDemand a p (ū * cobbDouglasUnitCost a p)} := by
  have hh := cobbDouglasDemand_mem_hicksianDemand ha ha1 hp hū
  obtain ⟨hh₀, hhu, -⟩ := mem_hicksianDemand_iff.1 hh
  rw [hicksianDemand_eq_marshallianDemand (continuous_cobbDouglas fun i => (ha i).le).continuousOn
    hp ⟨_, hh₀, hhu⟩, expenditure_cobbDouglas ha ha1 hp hū,
    marshallianDemand_cobbDouglas ha ha1 hp (mul_nonneg hū (cobbDouglasUnitCost_pos ha hp).le)]

/-- **Shephard's lemma for Cobb–Douglas utility.** At prices with positive coordinates and a level
`ū ≥ 0`, the expenditure function has gradient the Hicksian bundle, `∂e/∂pᵢ = a i ū C / p i` with
`C = cobbDouglasUnitCost a p`. -/
theorem hasFDerivAt_expenditure_cobbDouglas (ha : ∀ i, 0 < a i) (ha1 : ∑ i, a i = 1)
    (hp : ∀ i, 0 < p i) {ū : ℝ} (hū : 0 ≤ ū) :
    HasFDerivAt (fun q => expenditure (cobbDouglas a) q ū)
      (∑ i, (a i * (ū * cobbDouglasUnitCost a p) / p i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) p :=
  hasFDerivAt_expenditure
    ((continuous_cobbDouglas fun i => (ha i).le).upperSemicontinuous.upperSemicontinuousOn _) hp
    (hicksianDemand_cobbDouglas ha ha1 hp hū)

/-- **The Slutsky equation for Cobb–Douglas utility.** At prices with positive coordinates and
every level `ū`, the Hicksian demand function `q ↦ cobbDouglasDemand a q (e(q, ū))` has at `p` the
derivative given by the Slutsky matrix of `cobbDouglasDemand a` at `(p, e(p, ū))`, computed in
`slutskyMatrix_cobbDouglasDemand`. -/
theorem hasFDerivAt_cobbDouglasDemand_expenditure [DecidableEq ι] (ha : ∀ i, 0 < a i)
    (ha1 : ∑ i, a i = 1) (hp : ∀ i, 0 < p i) (ū : ℝ) :
    HasFDerivAt (fun q => cobbDouglasDemand a q (expenditure (cobbDouglas a) q ū))
      (LinearMap.toContinuousLinearMap
        (slutskyMatrix (cobbDouglasDemand a) p (expenditure (cobbDouglas a) p ū)).mulVecLin) p := by
  -- Every level is reached, by the Hicksian bundle at the level `max ū 0`.
  obtain ⟨hy₀, hyu, -⟩ := mem_hicksianDemand_iff.1
    (cobbDouglasDemand_mem_hicksianDemand ha ha1 hp (le_max_right ū 0))
  exact hasFDerivAt_hicksian_slutskyMatrix (continuous_cobbDouglas fun i => (ha i).le).continuousOn
    (fun _ _ hq hm => marshallianDemand_cobbDouglas ha ha1 hq hm) hp
    ⟨_, hy₀, (le_max_left ū 0).trans hyu⟩
    (hasFDerivAt_cobbDouglasDemand (fun i => (hp i).ne') _).differentiableAt

end TauCeti.ConsumerTheoryDuality.Examples
