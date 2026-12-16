/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.ConsumerTheoryDuality.Slutsky
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Calculus.FDeriv.Div
import TauCeti.ConsumerTheoryDuality.Shephard

/-!
# Worked example: Cobb–Douglas utility

The Cobb–Douglas utility with exponents `α` is `cobbDouglas α x = ∏ i, x i ^ α i`. For exponents
`α i > 0` with `∑ i, α i = 1` the consumer spends the share `α i` of the income on good `i`, and
every value and demand function has a closed form. At prices `p` with positive coordinates, write
`K = ∏ i, (α i / p i) ^ α i`.

* `marshallianDemand_cobbDouglas`: at income `m ≥ 0` the Marshallian demand is the single bundle
  `cobbDouglasDemand α p m`, with coordinates `α i m / p i`, and `indirectUtility_cobbDouglas`
  gives `v(p, m) = m K`.
* `expenditure_cobbDouglas`, `hicksianDemand_cobbDouglas`: at a level `ū ≥ 0`, `e(p, ū) = ū / K`,
  and the Hicksian demand is the single bundle `cobbDouglasDemand α p (ū / K)` demanded at that
  income. Both are read off the Marshallian side through the duality `v(p, e(p, ū)) = ū`.
* `hasFDerivAt_expenditure_cobbDouglas`: by Shephard's lemma the gradient of `e(·, ū)` is the
  Hicksian bundle.
* `hasFDerivAt_indirectUtility_cobbDouglas`, `fderiv_indirectUtility_cobbDouglas_apply`: at income
  `m > 0` the indirect utility is differentiable in prices and income jointly, with
  `∂v/∂pⱼ = -α j m K / p j` and `∂v/∂m = K`; so `-(∂v/∂pⱼ)/(∂v/∂m) = α j m / p j` recovers the
  demand, as Roy's identity says.
* `hasFDerivAt_cobbDouglasDemand`, `slutskyMatrix_cobbDouglasDemand_apply`: where no price
  vanishes, the demand function is differentiable in prices and income jointly, and its Slutsky
  matrix has entries `α i α j m / (p i p j) - [i = j] α i m / p i ²`. It is symmetric, and
  `slutskyMatrix_cobbDouglasDemand_mulVec_self` shows that it sends `p` to `0`. For two goods with
  exponents `1/3, 2/3`, at `p = (2, 3)` and `m = 5`, it is `[[-5/18, 5/27], [5/27, -10/81]]`
  (`slutskyMatrix_cobbDouglasDemand_two_goods`).
* `hasFDerivAt_cobbDouglasDemand_expenditure`: the Slutsky equation, the Hicksian demand function
  `q ↦ cobbDouglasDemand α q (e(q, ū))` has at `p` the derivative given by the Slutsky matrix at
  `(p, e(p, ū))`, for every level `ū`.

The demand is computed with the weighted AM–GM inequality and its equality case
(`Real.geom_mean_le_arith_mean_weighted`, `Real.geom_mean_eq_arith_mean_weighted_iff_of_pos'`).

## References

* Kim C. Border, *Traditional Derivation of Demand Properties*, Caltech lecture notes (2016).
* Kim C. Border, *Duality Approach to Demand Properties*, Caltech lecture notes (2020).
-/

public section

open Set Filter Topology Matrix

namespace TauCeti.ConsumerTheoryDuality.Examples

variable {ι : Type*} {α : ι → ℝ}

/-! ### The demand function -/

/-- The Cobb–Douglas demand function: at prices `q` and income `m`, the bundle with coordinates
`α i m / q i`, which spends the share `α i` of the income on good `i`. -/
noncomputable def cobbDouglasDemand (α q : ι → ℝ) (m : ℝ) : ι → ℝ :=
  fun i => α i * m / q i

/-- The Cobb–Douglas demand function is the bundle with coordinates `α i m / q i`. -/
theorem cobbDouglasDemand_def (α q : ι → ℝ) (m : ℝ) :
    cobbDouglasDemand α q m = fun i => α i * m / q i :=
  (rfl)

/-- Coordinate `i` of the Cobb–Douglas demand is `α i m / q i`. -/
@[simp]
theorem cobbDouglasDemand_apply (α q : ι → ℝ) (m : ℝ) (i : ι) :
    cobbDouglasDemand α q m i = α i * m / q i :=
  (rfl)

variable {p : ι → ℝ}

/-- With nonnegative exponents, nonnegative prices and nonnegative income, the Cobb–Douglas
demand is a nonnegative bundle. -/
theorem cobbDouglasDemand_nonneg (hα : ∀ i, 0 ≤ α i) (hp : 0 ≤ p) {m : ℝ} (hm : 0 ≤ m) :
    0 ≤ cobbDouglasDemand α p m :=
  fun i => div_nonneg (mul_nonneg (hα i) hm) (hp i)

/-! ### Derivatives of the demand function -/

section DemandDerivative

variable [Finite ι]

/-- The derivative of the Cobb–Douglas demand function, coordinate by coordinate: at `(p, m)`
with `p i ≠ 0`, the map `(q, m') ↦ α i m' / q i` has derivative
`(p i)⁻¹ • (α i • snd - (α i m / p i) • (proj i ∘ fst))`. -/
private theorem hasFDerivAt_cobbDouglasDemand_apply {i : ι} (hpi : p i ≠ 0) (m : ℝ) :
    HasFDerivAt (fun r : (ι → ℝ) × ℝ => α i * r.2 / r.1 i)
      ((p i)⁻¹ • (α i • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ - (α i * m / p i) •
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ))) (p, m) := by
  have := Fintype.ofFinite ι
  exact HasFDerivAt.fun_div (x := (p, m)) (f := fun r : (ι → ℝ) × ℝ => α i * r.2)
      (g := fun r => r.1 i)
      (hasFDerivAt_snd.const_mul (α i))
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)).hasFDerivAt) hpi

/-- **The derivative of the Cobb–Douglas demand function.** Where no price vanishes, the demand
function is differentiable in prices and income jointly at `(p, m)`; coordinate `i` has derivative
`(p i)⁻¹ • (α i • snd - (α i m / p i) • (proj i ∘ fst))`. -/
theorem hasFDerivAt_cobbDouglasDemand (hp : ∀ i, p i ≠ 0) (m : ℝ) :
    HasFDerivAt (Function.uncurry (cobbDouglasDemand α))
      (ContinuousLinearMap.pi fun i => (p i)⁻¹ • (α i • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ -
        (α i * m / p i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ))) (p, m) := by
  have := Fintype.ofFinite ι
  exact hasFDerivAt_pi.2 fun i => hasFDerivAt_cobbDouglasDemand_apply (hp i) m

/-- Where no price vanishes, the derivative of the Cobb–Douglas demand function at `(p, m)` sends
`(w, s)` to the bundle with coordinates `α i s / p i - α i m w i / p i ²`. -/
theorem fderiv_cobbDouglasDemand_apply (hp : ∀ i, p i ≠ 0) (m : ℝ) (w : ι → ℝ) (s : ℝ) (i : ι) :
    fderiv ℝ (Function.uncurry (cobbDouglasDemand α)) (p, m) (w, s) i =
      α i * s / p i - α i * m * w i / p i ^ 2 := by
  have := Fintype.ofFinite ι
  rw [(hasFDerivAt_cobbDouglasDemand hp m).fderiv]
  simp only [ContinuousLinearMap.pi_apply, smul_apply,
    sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp [hp i]

/-- **The Slutsky matrix of Cobb–Douglas demand.** Where no price vanishes, entry `(i, j)` of the
Slutsky matrix of `cobbDouglasDemand α` at `(p, m)` is
`α i α j m / (p i p j) - [i = j] α i m / p i ²`. -/
theorem slutskyMatrix_cobbDouglasDemand_apply [DecidableEq ι] (hp : ∀ i, p i ≠ 0) (m : ℝ)
    (i j : ι) :
    slutskyMatrix (cobbDouglasDemand α) p m i j =
      α i * α j * m / (p i * p j) - if i = j then α i * m / p i ^ 2 else 0 := by
  have := Fintype.ofFinite ι
  rw [slutskyMatrix_apply, fderiv_cobbDouglasDemand_apply hp, fderiv_cobbDouglasDemand_apply hp,
    cobbDouglasDemand_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp only [Pi.single_eq_same, Pi.zero_apply, ite_true]
    field_simp [hp i]
    ring
  · simp only [Pi.single_eq_of_ne hij, Pi.zero_apply, hij, ite_false]
    field_simp [hp i, hp j]
    ring

end DemandDerivative

variable [Fintype ι]

/-! ### The utility function -/

/-- The Cobb–Douglas utility with exponents `α`: the product `∏ i, x i ^ α i`. -/
noncomputable def cobbDouglas (α : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, x i ^ α i

/-- The Cobb–Douglas utility of a bundle `x` is `∏ i, x i ^ α i`. -/
theorem cobbDouglas_def (α x : ι → ℝ) : cobbDouglas α x = ∏ i, x i ^ α i :=
  (rfl)

/-- The Cobb–Douglas utility of a nonnegative bundle is nonnegative. -/
theorem cobbDouglas_nonneg {x : ι → ℝ} (hx : 0 ≤ x) : 0 ≤ cobbDouglas α x :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i) _

/-- The Cobb–Douglas utility of a bundle with positive coordinates is positive. -/
theorem cobbDouglas_pos {x : ι → ℝ} (hx : ∀ i, 0 < x i) : 0 < cobbDouglas α x :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hx i) _

/-- The Cobb–Douglas utility is multiplicative on nonnegative bundles. -/
theorem cobbDouglas_mul {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    cobbDouglas α (x * y) = cobbDouglas α x * cobbDouglas α y := by
  simp only [cobbDouglas_def, Pi.mul_apply, Real.mul_rpow (hx _) (hy _), Finset.prod_mul_distrib]

/-- The Cobb–Douglas utility of the bundle with every coordinate `t ≥ 0` is `t ^ ∑ i, α i`. -/
theorem cobbDouglas_const (hα : ∀ i, 0 ≤ α i) {t : ℝ} (ht : 0 ≤ t) :
    cobbDouglas α (fun _ => t) = t ^ ∑ i, α i := by
  rw [cobbDouglas_def, Real.rpow_sum_of_nonneg ht fun i _ => hα i]

/-- If some exponent is nonzero, the Cobb–Douglas utility of the bundle `0` is `0`. -/
theorem cobbDouglas_zero {i : ι} (hi : α i ≠ 0) : cobbDouglas α 0 = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (Real.zero_rpow hi)

/-- With nonnegative exponents, the Cobb–Douglas utility is continuous. -/
theorem continuous_cobbDouglas (hα : ∀ i, 0 ≤ α i) : Continuous (cobbDouglas α) := by
  rw [funext (cobbDouglas_def α)]
  exact continuous_finsetProd _ fun i _ =>
    (Real.continuous_rpow_const (hα i)).comp (continuous_apply i)

/-- Where no price vanishes, the Cobb–Douglas demand spends the share `∑ i, α i` of the income:
`p ⬝ᵥ cobbDouglasDemand α p m = (∑ i, α i) m`. -/
theorem dotProduct_cobbDouglasDemand (hp : ∀ i, p i ≠ 0) (m : ℝ) :
    p ⬝ᵥ cobbDouglasDemand α p m = (∑ i, α i) * m := by
  simp only [dotProduct, cobbDouglasDemand_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp [hp i]

/-- With nonnegative exponents summing to `1`, at nonnegative prices and income `m ≥ 0`, the
Cobb–Douglas utility of the demanded bundle is `m ∏ i, (α i / p i) ^ α i`. -/
theorem cobbDouglas_cobbDouglasDemand (hα : ∀ i, 0 ≤ α i) (hα₁ : ∑ i, α i = 1) (hp : 0 ≤ p)
    {m : ℝ} (hm : 0 ≤ m) :
    cobbDouglas α (cobbDouglasDemand α p m) = m * ∏ i, (α i / p i) ^ α i := by
  have hd : cobbDouglasDemand α p m = (fun _ => m) * fun i => α i / p i := by
    ext i
    simp only [cobbDouglasDemand_apply, Pi.mul_apply]
    ring
  rw [hd, cobbDouglas_mul (fun _ => hm) fun i => div_nonneg (hα i) (hp i),
    cobbDouglas_const hα hm, hα₁, Real.rpow_one, cobbDouglas_def]

/-! ### Demand and value functions of Cobb–Douglas utility -/

/-- The weighted AM–GM bound for Cobb–Douglas utility: at income `m > 0`, a nonnegative bundle
`y` has utility at most `u(d) · (p ⬝ᵥ y / m)`, where `d = cobbDouglasDemand α p m`; with equality
in AM–GM only when `p i y i = α i (p ⬝ᵥ y)` for every `i`. -/
private theorem cobbDouglas_le_and_eq (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) {y : ι → ℝ} (hy : 0 ≤ y) :
    cobbDouglas α y = cobbDouglas α (cobbDouglasDemand α p m) *
        ∏ i, (p i * y i / (α i * m)) ^ α i ∧
      ∏ i, (p i * y i / (α i * m)) ^ α i ≤ p ⬝ᵥ y / m ∧
      (∏ i, (p i * y i / (α i * m)) ^ α i = p ⬝ᵥ y / m →
        ∀ j, p j * y j / (α j * m) = p ⬝ᵥ y / m) := by
  set z : ι → ℝ := fun i => p i * y i / (α i * m) with hz
  have hz0 : 0 ≤ z := fun i =>
    div_nonneg (mul_nonneg (hp i).le (hy i)) (mul_pos (hα i) hm).le
  -- The arithmetic mean of `z` with weights `α` is the share of the income spent on `y`.
  have hsum : ∑ i, α i * z i = p ⬝ᵥ y / m := by
    simp only [hz, dotProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp [(hα i).ne']
  have hyz : y = cobbDouglasDemand α p m * z := by
    ext i
    simp only [hz, Pi.mul_apply, cobbDouglasDemand_apply]
    field_simp [(hα i).ne', (hp i).ne']
  refine ⟨?_, ?_, fun h j => ?_⟩
  · conv_lhs => rw [hyz]
    exact cobbDouglas_mul (cobbDouglasDemand_nonneg (fun i => (hα i).le) (fun i => (hp i).le)
      hm.le) hz0
  · rw [← hsum]
    exact Real.geom_mean_le_arith_mean_weighted _ _ _ (fun i _ => (hα i).le)
      hα₁ fun i _ => hz0 i
  · rw [← hsum] at h ⊢
    exact (Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' _ _ _ (fun i _ => hα i) hα₁
      fun i _ => hz0 i).1 h j (Finset.mem_univ j)

/-- **Cobb–Douglas demand.** With positive exponents summing to `1`, at prices with positive
coordinates and income `m ≥ 0`, the Marshallian demand is the single bundle
`cobbDouglasDemand α p m`, with coordinates `α i m / p i`. -/
theorem marshallianDemand_cobbDouglas (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    marshallianDemand (cobbDouglas α) p m = {cobbDouglasDemand α p m} := by
  rcases hm.eq_or_lt with rfl | hm
  · -- At income `0` the budget set is `{0}`, which is also the demanded bundle.
    have h0 : cobbDouglasDemand α p 0 = 0 := by ext i; simp
    ext x
    simp only [mem_marshallianDemand_iff, budgetSet_zero_income hp, h0, mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro rfl
    exact isMaxOn_iff.2 fun y hy => by rw [mem_singleton_iff.1 hy]
  have hd0 := cobbDouglasDemand_nonneg (fun i => (hα i).le) (fun i => (hp i).le) hm.le
  have hdm : cobbDouglasDemand α p m ∈ budgetSet p m :=
    mem_budgetSet_iff.2 ⟨hd0, by rw [dotProduct_cobbDouglasDemand (fun i => (hp i).ne'), hα₁,
      one_mul]⟩
  have hud : 0 < cobbDouglas α (cobbDouglasDemand α p m) := by
    rw [cobbDouglas_cobbDouglasDemand (fun i => (hα i).le) hα₁ (fun i => (hp i).le) hm.le,
      ← cobbDouglas_def]
    exact mul_pos hm (cobbDouglas_pos fun i => div_pos (hα i) (hp i))
  refine Set.eq_singleton_iff_unique_mem.2
    ⟨mem_marshallianDemand_iff.2 ⟨hdm, isMaxOn_iff.2 fun y hy => ?_⟩, fun x hx => ?_⟩
  · -- An affordable bundle spends at most the income, so AM–GM bounds its utility by `u(d)`.
    obtain ⟨hy0, hym⟩ := mem_budgetSet_iff.1 hy
    obtain ⟨heq, hle, -⟩ := cobbDouglas_le_and_eq hα hα₁ hp hm hy0
    rw [heq]
    exact mul_le_of_le_one_right hud.le (hle.trans ((div_le_one hm).2 hym))
  · -- A demanded bundle attains equality in AM–GM with mean `1`, so it is `d` coordinatewise.
    obtain ⟨hxb, hmax⟩ := mem_marshallianDemand_iff.1 hx
    obtain ⟨hx0, hxm⟩ := mem_budgetSet_iff.1 hxb
    obtain ⟨heq, hle, hcase⟩ := cobbDouglas_le_and_eq hα hα₁ hp hm hx0
    have hge : cobbDouglas α (cobbDouglasDemand α p m) ≤ cobbDouglas α x := isMaxOn_iff.1 hmax _ hdm
    rw [heq] at hge
    have hG : 1 ≤ ∏ i, (p i * x i / (α i * m)) ^ α i := (le_mul_iff_one_le_right hud).1 hge
    have hA : p ⬝ᵥ x / m ≤ 1 := (div_le_one hm).2 hxm
    have hj := hcase (le_antisymm hle (hA.trans hG))
    have hA1 : p ⬝ᵥ x / m = 1 := le_antisymm hA (hG.trans hle)
    ext j
    have := hj j
    rw [hA1, div_eq_one_iff_eq (mul_pos (hα j) hm).ne'] at this
    rw [cobbDouglasDemand_apply, eq_div_iff (hp j).ne', ← this]
    ring

/-- **Cobb–Douglas indirect utility.** With positive exponents summing to `1`, at prices with
positive coordinates and income `m ≥ 0`, `v(p, m) = m ∏ i, (α i / p i) ^ α i`. -/
theorem indirectUtility_cobbDouglas (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 ≤ m) :
    indirectUtility (cobbDouglas α) p m = m * ∏ i, (α i / p i) ^ α i := by
  rw [indirectUtility_eq_of_mem_marshallianDemand
    ((marshallianDemand_cobbDouglas hα hα₁ hp hm).symm ▸ mem_singleton _),
    cobbDouglas_cobbDouglasDemand (fun i => (hα i).le) hα₁ (fun i => (hp i).le) hm]

/-- Every level `ū ≥ 0` is reached by the bundle with every coordinate `ū`. -/
private theorem exists_le_cobbDouglas (hα : ∀ i, 0 ≤ α i) (hα₁ : ∑ i, α i = 1) {ū : ℝ}
    (hū : 0 ≤ ū) : ∃ y, 0 ≤ y ∧ ū ≤ cobbDouglas α y :=
  ⟨fun _ => ū, fun _ => hū, by rw [cobbDouglas_const hα hū, hα₁, Real.rpow_one]⟩

/-- **Cobb–Douglas expenditure function.** With positive exponents summing to `1`, at prices with
positive coordinates and a level `ū ≥ 0`, `e(p, ū) = ū / ∏ i, (α i / p i) ^ α i`. -/
theorem expenditure_cobbDouglas (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {ū : ℝ} (hū : 0 ≤ ū) :
    expenditure (cobbDouglas α) p ū = ū / ∏ i, (α i / p i) ^ α i := by
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hα₁ ▸ one_ne_zero)
  -- By duality `v(p, e(p, ū)) = ū`, and `v(p, e) = e K`.
  have h := indirectUtility_expenditure (continuous_cobbDouglas fun i => (hα i).le).continuousOn hp
    (by rw [cobbDouglas_zero hi]; exact hū) (exists_le_cobbDouglas (fun i => (hα i).le) hα₁ hū)
  rw [indirectUtility_cobbDouglas hα hα₁ hp (expenditure_nonneg fun i => (hp i).le)] at h
  have hK : 0 < cobbDouglas α fun i => α i / p i := cobbDouglas_pos fun i => div_pos (hα i) (hp i)
  rw [cobbDouglas_def] at hK
  rw [eq_div_iff hK.ne', h]

/-- **Cobb–Douglas Hicksian demand.** With positive exponents summing to `1`, at prices with
positive coordinates and a level `ū ≥ 0`, the Hicksian demand is the single bundle demanded at the
income `ū / ∏ i, (α i / p i) ^ α i`. -/
theorem hicksianDemand_cobbDouglas (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {ū : ℝ} (hū : 0 ≤ ū) :
    hicksianDemand (cobbDouglas α) p ū =
      {cobbDouglasDemand α p (ū / ∏ i, (α i / p i) ^ α i)} := by
  rw [hicksianDemand_eq_singleton (continuous_cobbDouglas fun i => (hα i).le).continuousOn
      (fun q m' hq hm' => marshallianDemand_cobbDouglas hα hα₁ hq hm')
      (exists_le_cobbDouglas (fun i => (hα i).le) hα₁ hū) hp,
    expenditure_cobbDouglas hα hα₁ hp hū]

/-- **Shephard's lemma for Cobb–Douglas utility.** With positive exponents summing to `1`, at
prices with positive coordinates and a level `ū ≥ 0`, the expenditure function has gradient the
Hicksian bundle `cobbDouglasDemand α p (ū / ∏ i, (α i / p i) ^ α i)`. -/
theorem hasFDerivAt_expenditure_cobbDouglas (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {ū : ℝ} (hū : 0 ≤ ū) :
    HasFDerivAt (fun q => expenditure (cobbDouglas α) q ū)
      (∑ i, cobbDouglasDemand α p (ū / ∏ i, (α i / p i) ^ α i) i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) p :=
  hasFDerivAt_expenditure
    ((continuous_cobbDouglas fun i => (hα i).le).upperSemicontinuous.upperSemicontinuousOn _) hp
    (hicksianDemand_cobbDouglas hα hα₁ hp hū)

/-- **The Slutsky equation for Cobb–Douglas utility.** With positive exponents summing to `1`, at
prices with positive coordinates and every level `ū`, the Hicksian demand function
`q ↦ cobbDouglasDemand α q (e(q, ū))` has at `p` the derivative given by the Slutsky matrix of
`cobbDouglasDemand α` at `(p, e(p, ū))`, whose entries are
`slutskyMatrix_cobbDouglasDemand_apply`. -/
theorem hasFDerivAt_cobbDouglasDemand_expenditure [DecidableEq ι] (hα : ∀ i, 0 < α i)
    (hα₁ : ∑ i, α i = 1) (hp : ∀ i, 0 < p i) (ū : ℝ) :
    HasFDerivAt (fun q => cobbDouglasDemand α q (expenditure (cobbDouglas α) q ū))
      (LinearMap.toContinuousLinearMap
        (slutskyMatrix (cobbDouglasDemand α) p (expenditure (cobbDouglas α) p ū)).mulVecLin) p := by
  -- Every level is reached, by a bundle reaching the level `max ū 0`.
  obtain ⟨y, hy, hyu⟩ := exists_le_cobbDouglas (fun i => (hα i).le) hα₁ (le_max_right ū 0)
  exact hasFDerivAt_hicksian_slutskyMatrix (continuous_cobbDouglas fun i => (hα i).le).continuousOn
    (fun _ _ hq hm => marshallianDemand_cobbDouglas hα hα₁ hq hm) hp
    ⟨y, hy, (le_max_left ū 0).trans hyu⟩
    (hasFDerivAt_cobbDouglasDemand (fun i => (hp i).ne') _).differentiableAt

/-! ### The kernel of the Slutsky matrix and the derivative of the indirect utility -/

/-- **The prices are in the kernel of the Cobb–Douglas Slutsky matrix.** For exponents summing to
`1` and prices none of which vanishes, the Slutsky matrix of `cobbDouglasDemand α` at `(p, m)`
sends `p` to `0`. -/
theorem slutskyMatrix_cobbDouglasDemand_mulVec_self [DecidableEq ι] (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, p i ≠ 0) (m : ℝ) : slutskyMatrix (cobbDouglasDemand α) p m *ᵥ p = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, slutskyMatrix_cobbDouglasDemand_apply hp, sub_mul,
    Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Pi.zero_apply]
  have h : ∑ j, α i * α j * m / (p i * p j) * p j = α i * m / p i * ∑ j, α j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by field_simp [hp i, hp j]
  rw [h, hα₁]
  field_simp [hp i]
  ring

/-- For two goods with exponents `1/3, 2/3`, at prices `(2, 3)` and income `5`, the Slutsky
matrix of Cobb–Douglas demand is `[[-5/18, 5/27], [5/27, -10/81]]`. -/
theorem slutskyMatrix_cobbDouglasDemand_two_goods :
    slutskyMatrix (cobbDouglasDemand ![1 / 3, 2 / 3]) ![2, 3] 5 =
      !![-5 / 18, 5 / 27; 5 / 27, -10 / 81] := by
  have hp : ∀ i, (![2, 3] : Fin 2 → ℝ) i ≠ 0 := by
    intro i
    fin_cases i <;> norm_num
  ext i j
  rw [slutskyMatrix_cobbDouglasDemand_apply hp]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Near prices with positive coordinates and a positive income, the indirect utility is
`exp (∑ i, log (α i m' / q i) * α i)`, the exponential of the log of the utility of the demanded
bundle. -/
private theorem indirectUtility_cobbDouglas_eventuallyEq (hα : ∀ i, 0 < α i)
    (hα₁ : ∑ i, α i = 1) (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    Function.uncurry (indirectUtility (cobbDouglas α)) =ᶠ[𝓝 (p, m)]
      fun r => Real.exp (∑ i, Real.log (α i * r.2 / r.1 i) * α i) := by
  have hq : ∀ᶠ r : (ι → ℝ) × ℝ in 𝓝 (p, m), ∀ i, 0 < r.1 i :=
    eventually_all.2 fun i =>
      ((continuous_apply i).comp continuous_fst).continuousAt.eventually
        (eventually_gt_nhds (hp i))
  have hm' : ∀ᶠ r : (ι → ℝ) × ℝ in 𝓝 (p, m), 0 < r.2 :=
    continuous_snd.continuousAt.eventually (eventually_gt_nhds hm)
  filter_upwards [hq, hm'] with r hr hr'
  rw [Function.uncurry_apply_pair, indirectUtility_eq_of_mem_marshallianDemand
    ((marshallianDemand_cobbDouglas hα hα₁ hr hr'.le).symm ▸ mem_singleton _), cobbDouglas_def,
    Real.exp_sum]
  exact Finset.prod_congr rfl fun i _ =>
    Real.rpow_def_of_pos (div_pos (mul_pos (hα i) hr') (hr i)) _

/-- **The derivative of the Cobb–Douglas indirect utility.** With positive exponents summing to
`1`, at prices with positive coordinates and income `m > 0`, the indirect utility is
differentiable in prices and income jointly, with derivative
`K • (snd - m • ∑ i, (α i / p i) • (proj i ∘ fst))` at `(p, m)`, where
`K = ∏ i, (α i / p i) ^ α i`. -/
theorem hasFDerivAt_indirectUtility_cobbDouglas (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) :
    HasFDerivAt (Function.uncurry (indirectUtility (cobbDouglas α)))
      ((∏ i, (α i / p i) ^ α i) • (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ - m •
        ∑ i, (α i / p i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ))) (p, m) := by
  have hx : ∀ i, α i * m / p i ≠ 0 := fun i => (div_pos (mul_pos (hα i) hm) (hp i)).ne'
  have hlog := HasFDerivAt.exp (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    ((hasFDerivAt_cobbDouglasDemand_apply (α := α) (hp i).ne' m).log (hx i)).mul_const (α i))
  -- At `(p, m)` the exponential is `v(p, m) = m K`.
  have hv : Real.exp (∑ i, Real.log (α i * m / p i) * α i) = m * ∏ i, (α i / p i) ^ α i := by
    have := (indirectUtility_cobbDouglas_eventuallyEq hα hα₁ hp hm).eq_of_nhds
    rw [Function.uncurry_apply_pair, indirectUtility_cobbDouglas hα hα₁ hp hm.le] at this
    exact this.symm
  refine (hlog.congr_fderiv ?_).congr_of_eventuallyEq
    (indirectUtility_cobbDouglas_eventuallyEq hα hα₁ hp hm)
  refine ContinuousLinearMap.ext fun r => ?_
  simp only [hv, smul_apply, sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul]
  -- The derivative of `log (α i m' / q i)` sends `r` to `r.2 / m - r.1 i / p i`.
  have hterm : ∀ i, α i * ((α i * m / p i)⁻¹ * ((p i)⁻¹ * (α i * r.2 - α i * m / p i * r.1 i))) =
      α i * r.2 / m - α i / p i * r.1 i := fun i => by
    field_simp [(hα i).ne', (hp i).ne', hm.ne']
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hα₁]
  field_simp

/-- **The partial derivatives of the Cobb–Douglas indirect utility.** With positive exponents
summing to `1`, at prices with positive coordinates and income `m > 0`, the derivative of the
indirect utility at `(p, m)` sends `(w, s)` to `K (s - m ∑ i, α i w i / p i)`, where
`K = ∏ i, (α i / p i) ^ α i`. In particular `∂v/∂pⱼ = -α j m K / p j` and `∂v/∂m = K`, so
`-(∂v/∂pⱼ)/(∂v/∂m) = α j m / p j` is the demanded amount of good `j`, as Roy's identity says. -/
theorem fderiv_indirectUtility_cobbDouglas_apply (hα : ∀ i, 0 < α i) (hα₁ : ∑ i, α i = 1)
    (hp : ∀ i, 0 < p i) {m : ℝ} (hm : 0 < m) (w : ι → ℝ) (s : ℝ) :
    fderiv ℝ (Function.uncurry (indirectUtility (cobbDouglas α))) (p, m) (w, s) =
      (∏ i, (α i / p i) ^ α i) * (s - m * ∑ i, α i * w i / p i) := by
  rw [(hasFDerivAt_indirectUtility_cobbDouglas hα hα₁ hp hm).fderiv]
  simp only [smul_apply, sub_apply,
    sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  congr 3
  exact Finset.sum_congr rfl fun i _ => by ring

end TauCeti.ConsumerTheoryDuality.Examples
