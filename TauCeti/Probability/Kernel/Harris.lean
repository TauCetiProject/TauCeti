/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Doeblin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.MeasureTheory.Integral.Bind
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Harris's theorem

Let `P` be a Markov kernel on a measurable space `E` and let `V : E → ℝ` be measurable and
nonnegative, with `∫ V ∂(P x) ≤ ρ V x + C` for constants `0 ≤ ρ < 1` and `0 ≤ C`. Suppose that
`α ν ≤ P x` whenever `V x ≤ R`, where `0 < α ≤ 1`, `ν` is a probability measure and
`R > 2C / (1 - ρ)`. Then `P` has exactly one invariant probability measure `π`, `V` is integrable
for `π` with `∫ V ∂π ≤ C / (1 - ρ)`, and there are constants `c` and `r < 1`, depending only on
`ρ`, `C`, `α` and `R`, such that for every measurable `f` with `|f| ≤ 1 + V`,
`|∫ f ∂(Pⁿ x) - ∫ f ∂π| ≤ c rⁿ (1 + V x)`.

The proof uses the weighted distance `d(x, y) = 2 + β V x + β V y` of Hairer and Mattingly.
For a suitable `β > 0`, applying `P` contracts the Lipschitz constant of a function with respect
to `d` by a factor `r < 1`. The laws `Pⁿ x` are then Cauchy uniformly over measurable sets, and
the limit is the invariant probability.

## References

* M. Hairer, J. C. Mattingly, *Yet another look at Harris' ergodic theorem for Markov chains*,
  Seminar on Stochastic Analysis, Random Fields and Applications VI, Progr. Probab. 63 (2011),
  109–117, Theorems 1.2 and 1.3.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- The drift condition makes `V` integrable for every `P x`. -/
theorem Kernel.integrable_of_drift (P : Kernel E E) {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ}
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)) (x : E) :
    Integrable V (P x) := by
  refine ⟨hV.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hV0)]
  exact (hdrift x).trans_lt ENNReal.ofReal_lt_top

/-- The real form of the drift condition. -/
theorem Kernel.integral_le_of_drift (P : Kernel E E) {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ : 0 ≤ ρ) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)) (x : E) :
    ∫ y, V y ∂(P x) ≤ ρ * V x + C := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV0) hV.aestronglyMeasurable]
  have hρC : 0 ≤ ρ * V x + C := by nlinarith [hV0 x]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdrift x)).trans_eq (ENNReal.toReal_ofReal hρC)

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- Some point lies in the sublevel set `{V ≤ R}`: otherwise the drift would force
`inf V ≤ C / (1 - ρ) < R`. -/
theorem Kernel.exists_le_of_drift (P : Kernel E E) [IsMarkovKernel P] {V : E → ℝ}
    (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    [Nonempty E] : ∃ x, V x ≤ R := by
  by_contra hcon
  push Not at hcon
  have hR0 : 0 < R := lt_of_le_of_lt (by positivity) hR
  have hbdd : BddBelow (range V) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hV0 x⟩
  set m := sInf (range V)
  have hm : R ≤ m := le_csInf (range_nonempty V) (by rintro _ ⟨x, rfl⟩; exact (hcon x).le)
  have hne : (range V).Nonempty := range_nonempty V
  have hδ : 0 < ((1 - ρ) * m - C) / 2 := by
    have : 2 * C < R * (1 - ρ) := by
      rw [div_lt_iff₀ (by linarith)] at hR; linarith
    nlinarith
  obtain ⟨x, hx⟩ : ∃ x, V x < m + ((1 - ρ) * m - C) / 2 := by
    obtain ⟨v, hv, hvm⟩ := exists_lt_of_csInf_lt hne (show m < m + ((1 - ρ) * m - C) / 2 by
        linarith)
    obtain ⟨x, rfl⟩ := hv
    exact ⟨x, hvm⟩
  have hint : m ≤ ∫ y, V y ∂(P x) := by
    have hVi := Kernel.integrable_of_drift P hV hV0 hdrift x
    have : ∫ _y, m ∂(P x) ≤ ∫ y, V y ∂(P x) :=
      integral_mono (integrable_const _) hVi fun y ↦ csInf_le hbdd (mem_range_self y)
    simpa [integral_const, probReal_univ] using this
  have hdr := Kernel.integral_le_of_drift P hV hV0 hρ0 hC hdrift x
  have hmC : C < (1 - ρ) * m := by
    have : 2 * C < R * (1 - ρ) := by
      rw [div_lt_iff₀ (by linarith)] at hR; linarith
    nlinarith
  rcases hρ0.eq_or_lt with hρz | hρpos
  · rw [← hρz] at hdr
    nlinarith
  · have hmx : ρ * V x < ρ * (m + ((1 - ρ) * m - C) / 2) :=
      mul_lt_mul_of_pos_left hx hρpos
    nlinarith

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- A function bounded in absolute value by a linear function of an integrable function
is integrable. -/
private theorem integrable_of_abs_le_linear {μ : Measure E} [IsFiniteMeasure μ] {V f : E → ℝ}
    (hVi : Integrable V μ) (hf : Measurable f) {a b : ℝ}
    (hle : ∀ y, |f y| ≤ a + b * V y) : Integrable f μ := by
  refine ((integrable_const a).add (hVi.const_mul b)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  simpa [Real.norm_eq_abs] using hle y

omit [MeasurableSpace E] in
private theorem abs_le_of_weighted_lipschitz {V φ : E → ℝ} {β L : ℝ} (x₀ : E)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * (2 + β * V x + β * V y)) (y : E) :
    |φ y| ≤ (|φ x₀| + L * (2 + β * V x₀)) + (L * β) * V y := by
  have h1 := hlip y x₀
  have h2 : |φ y| ≤ |φ y - φ x₀| + |φ x₀| := by
    simpa using abs_add_le (φ y - φ x₀) (φ x₀)
  nlinarith

/-- A function Lipschitz for the weighted distance is dominated by an affine function,
hence integrable wherever the Lyapunov function is. -/
theorem integrable_of_weighted_lipschitz {μ : Measure E} [IsFiniteMeasure μ] {V φ : E → ℝ}
    (hφ : Measurable φ) (hVi : Integrable V μ) {β L : ℝ}
    (x₀ : E) (hlip : ∀ x y, |φ x - φ y| ≤ L * (2 + β * V x + β * V y)) :
    Integrable φ μ :=
  integrable_of_abs_le_linear hVi hφ (abs_le_of_weighted_lipschitz x₀ hlip)

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

omit [MeasurableSpace E] in
/-- Centering: a function Lipschitz for `d(x,y) = 2 + β V x + β V y` differs from some constant
by at most `L (1 + β V)`. -/
theorem exists_center_of_weighted_lipschitz {V φ : E → ℝ} {β L : ℝ} (x₀ : E)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * (2 + β * V x + β * V y)) :
    ∃ a, ∀ x, |φ x - a| ≤ L * (1 + β * V x) := by
  let g : E → ℝ := fun z ↦ φ z + L * (1 + β * V z)
  have hbdd : BddBelow (range g) := by
    refine ⟨φ x₀ - L * (1 + β * V x₀), ?_⟩
    rintro _ ⟨z, rfl⟩
    have h := (abs_le.1 (hlip x₀ z)).2
    simp only [g]
    linarith
  have hne : (range g).Nonempty := ⟨g x₀, mem_range_self x₀⟩
  refine ⟨sInf (range g), fun x ↦ ?_⟩
  have hup : sInf (range g) ≤ g x := csInf_le hbdd (mem_range_self x)
  have hlow : φ x - L * (1 + β * V x) ≤ sInf (range g) := by
    refine le_csInf hne ?_
    rintro _ ⟨z, rfl⟩
    have h := (abs_le.1 (hlip x z)).2
    simp only [g]
    linarith
  rw [abs_le]
  simp only [g] at hup
  constructor <;> linarith

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- The auxiliary constant `K`: `C` itself when `C > 0`, and a small positive number otherwise. -/
private noncomputable def harrisK (ρ C R : ℝ) : ℝ := if C = 0 then R * (1 - ρ) / 4 else C

private theorem harrisK_pos {ρ C R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C) (hR : 2 * C / (1 - ρ) < R) :
    0 < harrisK ρ C R := by
  unfold harrisK
  split_ifs with h
  · have hR0 : 0 < R := lt_of_le_of_lt (by rw [h]; simp) hR
    positivity
  · exact lt_of_le_of_ne hC (Ne.symm h)

private theorem le_harrisK {ρ C R : ℝ} (hρ1 : ρ < 1) (hR : 2 * C / (1 - ρ) < R) :
    C ≤ harrisK ρ C R := by
  unfold harrisK
  split_ifs with h
  · rw [h]
    have hR0 : 0 < R := lt_of_le_of_lt (by rw [h]; simp) hR
    positivity
  · exact le_rfl

private theorem harrisK_lt {ρ C R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C) (hR : 2 * C / (1 - ρ) < R) :
    2 * harrisK ρ C R / (1 - ρ) < R := by
  unfold harrisK
  split_ifs with h
  · rw [h] at *
    have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hR
    have h1 : 1 - ρ ≠ 0 := by linarith
    field_simp
    nlinarith
  · exact hR

/-- The contraction factor. -/
private noncomputable def harrisRate (ρ C α R : ℝ) : ℝ :=
  max (max (1 - α / 2) ρ)
    ((2 + R * (α / 2 / harrisK ρ C R) * ((ρ + 2 * harrisK ρ C R / R + 1) / 2)) /
      (2 + R * (α / 2 / harrisK ρ C R)))

/-- The weight coefficient `β = α / (2K)`. -/
private noncomputable def harrisBeta (ρ C α R : ℝ) : ℝ := α / 2 / harrisK ρ C R

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

private theorem harrisBeta_pos {ρ C α R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hR : 2 * C / (1 - ρ) < R) : 0 < harrisBeta ρ C α R :=
  div_pos (by linarith) (harrisK_pos hρ1 hC hR)

private theorem harrisBeta_mul_harrisK {ρ C α R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hR : 2 * C / (1 - ρ) < R) : harrisBeta ρ C α R * harrisK ρ C R = α / 2 := by
  unfold harrisBeta
  exact div_mul_cancel₀ _ (harrisK_pos hρ1 hC hR).ne'

private theorem harrisRate_lt_one {ρ C α R : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) : harrisRate ρ C α R < 1 := by
  have hK := harrisK_pos hρ1 hC hR
  have hβ := harrisBeta_pos hρ1 hC hα hR
  have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hR
  unfold harrisRate
  refine max_lt (max_lt ?_ hρ1) ?_
  · linarith
  · rw [div_lt_one (by positivity)]
    have hγ : (ρ + 2 * harrisK ρ C R / R + 1) / 2 < 1 := by
      have := harrisK_lt hρ1 hC hR
      rw [div_lt_iff₀ (by linarith)] at this
      rw [div_lt_one (by norm_num)]
      have : 2 * harrisK ρ C R / R < 1 - ρ := by
        rw [div_lt_iff₀ hR0]
        linarith
      linarith
    -- Use the definition of the weight coefficient.
    have hβ' : harrisBeta ρ C α R = α / 2 / harrisK ρ C R := by
      unfold harrisBeta
      exact Eq.refl _
    rw [← hβ']
    have hpos : 0 < R * harrisBeta ρ C α R := mul_pos hR0 hβ
    nlinarith [mul_lt_mul_of_pos_left hγ hpos]

private theorem harrisRate_nonneg {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) : 0 ≤ harrisRate ρ C α R :=
  le_max_of_le_left (le_max_of_le_right hρ0)

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- The weighted distance `2 + β V x + β V y`. -/
private def harrisDist (β : ℝ) (V : E → ℝ) (x y : E) : ℝ := 2 + β * V x + β * V y

private theorem centered_integral_sub {μ : Measure E} [IsProbabilityMeasure μ] {φ : E → ℝ}
    (hφ : Integrable φ μ) (a : ℝ) : ∫ u, (φ u - a) ∂μ = ∫ u, φ u ∂μ - a := by
  rw [integral_sub hφ (integrable_const a), integral_const, probReal_univ, one_smul]

private theorem integral_harris_weight {μ : Measure E} [IsProbabilityMeasure μ] {V : E → ℝ}
    (hVi : Integrable V μ) (β L : ℝ) :
    ∫ u, L * (1 + β * V u) ∂μ = L + L * β * ∫ u, V u ∂μ := by
  rw [integral_const_mul, integral_add (integrable_const 1) (hVi.const_mul β),
    integral_const, probReal_univ, one_smul, integral_const_mul]
  ring

private theorem abs_integral_sub_integral_le_add_of_center {μ τ : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure τ] {φ w : E → ℝ} {a : ℝ}
    (hφμ : Integrable φ μ) (hφτ : Integrable φ τ) (hwμ : Integrable w μ)
    (hwτ : Integrable w τ) (ha : ∀ z, |φ z - a| ≤ w z) :
    |∫ z, φ z ∂μ - ∫ z, φ z ∂τ| ≤ ∫ z, w z ∂μ + ∫ z, w z ∂τ := by
  have hb (ρ : Measure E) [IsProbabilityMeasure ρ] (hp : Integrable φ ρ)
      (hw : Integrable w ρ) : |∫ z, (φ z - a) ∂ρ| ≤ ∫ z, w z ∂ρ :=
    abs_integral_le_integral_abs.trans
      (integral_mono (hp.sub (integrable_const a)).abs hw ha)
  have hx : ∫ z, φ z ∂μ - ∫ z, φ z ∂τ =
      ∫ z, (φ z - a) ∂μ - ∫ z, (φ z - a) ∂τ := by
    rw [centered_integral_sub hφμ, centered_integral_sub hφτ]
    ring
  rw [hx]
  exact (abs_sub _ _).trans (add_le_add (hb μ hφμ hwμ) (hb τ hφτ hwτ))

-- The arithmetic estimate when the two starting points have a large total weight.
private theorem harris_far_linear_le {ρ C α R s : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) (hs : R ≤ s) :
    harrisBeta ρ C α R * ρ * s + 2 * harrisBeta ρ C α R * harrisK ρ C R ≤
      harrisBeta ρ C α R * ((ρ + 2 * harrisK ρ C R / R + 1) / 2) * s := by
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  have hβ0 : 0 ≤ β := (harrisBeta_pos hρ1 hC hα hR).le
  have hK0 : 0 < K := harrisK_pos hρ1 hC hR
  set γ := (ρ + 2 * K / R + 1) / 2
  have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hR
  have hgap : 2 * K ≤ (γ - ρ) * R := by
    have : γ - ρ = (2 * K / R + 1 - ρ) / 2 := by ring
    rw [this]
    have : 2 * K / R ≤ 1 - ρ := by
      have := harrisK_lt hρ1 hC hR
      rw [div_lt_iff₀ (by linarith)] at this
      rw [div_le_iff₀ hR0]
      linarith
    have hKR : 2 * K ≤ (1 - ρ) * R := (div_le_iff₀ hR0).1 this
    have heq : (2 * K / R + 1 - ρ) / 2 * R = K + (1 - ρ) * R / 2 := by
      field_simp
      ring
    rw [heq]
    linarith
  have : (γ - ρ) * R ≤ (γ - ρ) * s := by
    apply mul_le_mul_of_nonneg_left hs
    have : ρ ≤ γ := by
      simp only [γ]
      have : 0 ≤ 2 * K / R := by positivity
      linarith
    linarith
  nlinarith [hβ0]

private theorem harris_far_le {ρ C α R L s : ℝ} (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) (hL : 0 ≤ L) (hs : R ≤ s) (hs0 : 0 ≤ s) :
    L * (2 + harrisBeta ρ C α R * ρ * s + 2 * harrisBeta ρ C α R * harrisK ρ C R) ≤
      harrisRate ρ C α R * L * (2 + harrisBeta ρ C α R * s) := by
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  set r := harrisRate ρ C α R
  have hβ0 : 0 ≤ β := (harrisBeta_pos hρ1 hC hα hR).le
  set γ := (ρ + 2 * K / R + 1) / 2
  have hR0 : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) (by linarith)) hR
  have hγs : β * ρ * s + 2 * β * K ≤ β * γ * s := harris_far_linear_le hρ1 hC hα hR hs
  have hγ1 : γ ≤ 1 := by
    have := harrisK_lt hρ1 hC hR
    simp only [γ]
    rw [div_lt_iff₀ (by linarith)] at this
    have : 2 * K / R < 1 - ρ := by rw [div_lt_iff₀ hR0]; linarith
    linarith
  have hfrac : 2 + β * γ * s ≤ r * (2 + β * s) := by
    have hr : (2 + R * β * γ) / (2 + R * β) ≤ r := by
      simp only [r, harrisRate, γ, β, K]
      exact le_max_right _ _
    have hden : 0 < 2 + β * s := by nlinarith
    have hdenR : 0 < 2 + R * β := by positivity
    -- decreasing ratio
    have hratio : (2 + β * γ * s) / (2 + β * s) ≤
        (2 + R * β * γ) / (2 + R * β) := by
      rw [div_le_div_iff₀ hden hdenR]
      nlinarith [mul_nonneg (mul_nonneg hβ0 (sub_nonneg.2 hs)) (sub_nonneg.2 hγ1)]
    have := hratio.trans hr
    rwa [div_le_iff₀ hden] at this
  have hLsum : L * (2 + β * ρ * s + 2 * β * K) ≤
      L * (2 + β * γ * s) := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  calc L * (2 + β * ρ * s + 2 * β * K)
      ≤ L * (2 + β * γ * s) := hLsum
    _ ≤ L * (r * (2 + β * s)) := mul_le_mul_of_nonneg_left hfrac hL
    _ = r * L * (2 + β * s) := by ring

-- The near case: both starting points lie in the set where the minorization holds.
private theorem abs_integral_sub_integral_le_of_center_minorization (P : Kernel E E)
    [IsMarkovKernel P] {ν : Measure E} {α : ℝ} (hα : 0 < α) {x y : E}
    (hx : ENNReal.ofReal α • ν ≤ P x) (hy : ENNReal.ofReal α • ν ≤ P y)
    {φ w : E → ℝ} {a : ℝ} (hφ : Measurable φ)
    (ha : ∀ z, |φ z - a| ≤ w z) (hφi : ∀ z, Integrable φ (P z))
    (hwi : ∀ z, Integrable w (P z)) :
    |∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y)| ≤
      (∫ z, w z ∂(P x) - α * ∫ z, w z ∂ν) + (∫ z, w z ∂(P y) - α * ∫ z, w z ∂ν) := by
  have hψ : Measurable fun z ↦ φ z - a := hφ.sub measurable_const
  have hcx := abs_integral_sub_mul_integral_le_of_minorization P hα hx hψ ha (hwi x)
  have hcy := abs_integral_sub_mul_integral_le_of_minorization P hα hy hψ ha (hwi y)
  have hx' : ∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y) =
      ∫ z, (φ z - a) ∂(P x) - ∫ z, (φ z - a) ∂(P y) := by
    rw [centered_integral_sub (hφi x), centered_integral_sub (hφi y)]
    ring
  rw [hx']
  have := abs_sub_le (∫ z, (φ z - a) ∂(P x)) (α * ∫ z, (φ z - a) ∂ν) (∫ z, (φ z - a) ∂(P y))
  have hcy' : |α * ∫ z, (φ z - a) ∂ν - ∫ z, (φ z - a) ∂(P y)| ≤
      ∫ z, w z ∂(P y) - α * ∫ z, w z ∂ν := by rwa [abs_sub_comm]
  linarith [hcx, hcy']

omit [MeasurableSpace E] in
private theorem harris_near_le {ρ C α R L : ℝ} (hL : 0 ≤ L)
    (hβ0 : 0 ≤ harrisBeta ρ C α R) {V : E → ℝ} (x y : E) (hx : 0 ≤ V x) (hy : 0 ≤ V y)
    (a b A : ℝ)
    (h1 : a ≤ L * (1 + harrisBeta ρ C α R * (ρ * V x + C)))
    (h2 : b ≤ L * (1 + harrisBeta ρ C α R * (ρ * V y + C)))
    (hνwge : L ≤ A) (hα : 0 < α) (hCK : C ≤ harrisK ρ C R)
    (hβK : harrisBeta ρ C α R * harrisK ρ C R = α / 2) :
    (a - α * A) + (b - α * A) ≤
      harrisRate ρ C α R * L * harrisDist (harrisBeta ρ C α R) V x y := by
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  set r := harrisRate ρ C α R
  have hαw : α * L ≤ α * A := mul_le_mul_of_nonneg_left hνwge hα.le
  have hbound : (a - α * A) + (b - α * A) ≤ L * (2 * (1 - α / 2) + β * ρ * (V x + V y)) := by
    nlinarith [mul_le_mul_of_nonneg_left hCK (mul_nonneg hL hβ0), hβK]
  have hr1 : 1 - α / 2 ≤ r := le_trans (le_max_left _ _) (le_max_left _ _)
  have hrρ : ρ ≤ r := le_trans (le_max_right _ _) (le_max_left _ _)
  refine hbound.trans ?_
  simp only [harrisDist]
  have hs0 : 0 ≤ V x + V y := by linarith
  nlinarith [mul_nonneg hL (sub_nonneg.2 hr1),
    mul_nonneg (mul_nonneg hL hβ0) (mul_nonneg (sub_nonneg.2 hrρ) hs0)]

/-- One step of the kernel contracts the Lipschitz constant with respect to the weighted
distance. -/
private theorem abs_integral_sub_integral_le_harrisRate (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x)
    {φ : E → ℝ} (hφ : Measurable φ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * harrisDist (harrisBeta ρ C α R) V x y) (x y : E) :
    |∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y)| ≤
      harrisRate ρ C α R * L * harrisDist (harrisBeta ρ C α R) V x y := by
  -- Center the function and bound the centered function by a linear weight.
  set β := harrisBeta ρ C α R
  set K := harrisK ρ C R
  have hβ0 : 0 ≤ β := (harrisBeta_pos hρ1 hC hα hR).le
  have hCK : C ≤ K := le_harrisK hρ1 hR
  obtain ⟨a, ha⟩ := exists_center_of_weighted_lipschitz (V := V) (φ := φ) (β := β) (L := L) x
    (fun u v ↦ by simpa [harrisDist, β] using hlip u v)
  have hVi : ∀ z, Integrable V (P z) := fun z ↦ Kernel.integrable_of_drift P hV hV0 hdrift z
  have hφi : ∀ z, Integrable φ (P z) := fun z ↦
    integrable_of_weighted_lipschitz hφ (hVi z) x hlip
  let w : E → ℝ := fun z ↦ L * (1 + β * V z)
  have hwi : ∀ z, Integrable w (P z) := fun z ↦
    (integrable_const L).add ((hVi z).const_mul (L * β)) |>.congr (ae_of_all _ fun u ↦ by
      simp only [w, Pi.add_apply]; ring)
  have hwint : ∀ z, ∫ u, w u ∂(P z) ≤ L * (1 + β * (ρ * V z + C)) := by
    intro z
    rw [show (∫ u, w u ∂(P z)) = _ from integral_harris_weight (hVi z) β L]
    have hmul : L * β * ∫ u, V u ∂(P z) ≤ L * β * (ρ * V z + C) :=
      mul_le_mul_of_nonneg_left (Kernel.integral_le_of_drift P hV hV0 hρ0 hC hdrift z)
        (mul_nonneg hL hβ0)
    linarith
  by_cases hs : R ≤ V x + V y
  · -- far case
    have hdiff : |∫ z, φ z ∂(P x) - ∫ z, φ z ∂(P y)| ≤
        ∫ z, w z ∂(P x) + ∫ z, w z ∂(P y) :=
      abs_integral_sub_integral_le_add_of_center (hφi x) (hφi y) (hwi x) (hwi y) ha
    have hsum : ∫ z, w z ∂(P x) + ∫ z, w z ∂(P y) ≤
        L * (2 + β * ρ * (V x + V y) + 2 * β * K) := by
      nlinarith [hwint x, hwint y, mul_le_mul_of_nonneg_left hCK (mul_nonneg hL hβ0)]
    have := harris_far_le hρ1 hC hα hR hL hs (add_nonneg (hV0 x) (hV0 y))
    refine (hdiff.trans hsum).trans (this.trans_eq ?_)
    simp only [β, harrisDist]; ring
  · -- near case
    obtain ⟨hxR, hyR⟩ : V x ≤ R ∧ V y ≤ R :=
      ⟨by linarith [hV0 x, hV0 y], by linarith [hV0 x, hV0 y]⟩
    have hνV : Integrable V ν :=
      (integrable_smul_measure (ENNReal.ofReal_pos.2 hα).ne' ENNReal.ofReal_ne_top).1
        ((hVi x).mono_measure (hmin x hxR))
    have hdiff := abs_integral_sub_integral_le_of_center_minorization P hα (hmin x hxR)
      (hmin y hyR) hφ ha hφi hwi
    have hνwge : L ≤ ∫ z, w z ∂ν := by
      rw [show (∫ z, w z ∂ν) = _ from integral_harris_weight hνV β L]
      have : 0 ≤ L * β * ∫ z, V z ∂ν :=
        mul_nonneg (mul_nonneg hL hβ0) (integral_nonneg hV0)
      linarith
    exact hdiff.trans (harris_near_le hL hβ0 x y (hV0 x) (hV0 y) _ _ _
      (hwint x) (hwint y) hνwge hα hCK (harrisBeta_mul_harrisK hρ1 hC hR))

end ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- Under a geometric drift condition, the Lyapunov function is integrable for every iterate,
with a bound that decays geometrically towards the stationary level. -/
theorem integrable_and_integral_pow_le_of_drift (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (n : ℕ) (x : E) :
    Integrable V ((P ^ n) x) ∧ ∫ y, V y ∂((P ^ n) x) ≤ ρ ^ n * V x + C / (1 - ρ) := by
  have hB : 0 ≤ C / (1 - ρ) := div_nonneg hC (by linarith)
  have hBρ : ρ * (C / (1 - ρ)) + C = C / (1 - ρ) := by
    have : 1 - ρ ≠ 0 := by linarith
    field_simp
    ring
  induction n with
  | zero =>
    rw [pow_zero, Kernel.one_apply]
    constructor
    · refine ⟨hV.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hV0)]
      rw [lintegral_dirac' x hV.ennreal_ofReal]
      exact ENNReal.ofReal_lt_top
    · rw [integral_dirac' V x hV.stronglyMeasurable, pow_zero, one_mul]
      linarith
  | succ n ih =>
    have heq : (P ^ (n + 1)) x = ((P ^ n) x).bind P := by
      rw [pow_succ', Kernel.mul_def, Kernel.comp_apply]
    have hsucc : Integrable V ((P ^ (n + 1)) x) := by
      rw [heq]
      refine ⟨hV.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hV0),
        Measure.lintegral_bind P.aemeasurable hV.ennreal_ofReal.aemeasurable]
      have hlin : Integrable (fun z ↦ ρ * V z + C) ((P ^ n) x) :=
        (ih.1.const_mul ρ).add (integrable_const C)
      calc ∫⁻ z, ∫⁻ y, ENNReal.ofReal (V y) ∂(P z) ∂((P ^ n) x)
          ≤ ∫⁻ z, ENNReal.ofReal (ρ * V z + C) ∂((P ^ n) x) := lintegral_mono hdrift
        _ < ∞ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hlin
            (ae_of_all _ fun z ↦ add_nonneg (mul_nonneg hρ0 (hV0 z)) hC)]
          exact ENNReal.ofReal_lt_top
    refine ⟨hsucc, ?_⟩
    have hb : Integrable V (((P ^ n) x).bind P) := by rwa [← heq]
    have hout := Measure.integrable_integral_bind P.aemeasurable hb
    rw [heq, Measure.integral_bind P.aemeasurable hb]
    calc ∫ z, ∫ y, V y ∂(P z) ∂((P ^ n) x)
        ≤ ∫ z, (ρ * V z + C) ∂((P ^ n) x) :=
          integral_mono hout ((ih.1.const_mul ρ).add (integrable_const C))
            (fun z ↦ Kernel.integral_le_of_drift P hV hV0 hρ0 hC hdrift z)
      _ = ρ * (∫ z, V z ∂((P ^ n) x)) + C := by
          rw [integral_add (ih.1.const_mul ρ) (integrable_const C), integral_const_mul]
          simp
      _ ≤ ρ * (ρ ^ n * V x + C / (1 - ρ)) + C := by
          gcongr
          exact ih.2
      _ = ρ ^ (n + 1) * V x + C / (1 - ρ) := by
          rw [pow_succ]
          linarith [hBρ]

private theorem abs_integral_pow_sub_integral_pow_le (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x)
    {φ : E → ℝ} (hφ : Measurable φ) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |φ x - φ y| ≤ L * harrisDist (harrisBeta ρ C α R) V x y)
    (n : ℕ) (x y : E) :
    |∫ z, φ z ∂((P ^ n) x) - ∫ z, φ z ∂((P ^ n) y)| ≤
      harrisRate ρ C α R ^ n * L * harrisDist (harrisBeta ρ C α R) V x y := by
  have hr := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  induction n generalizing x y with
  | zero =>
    rw [pow_zero, Kernel.one_apply, Kernel.one_apply,
      integral_dirac' φ x hφ.stronglyMeasurable, integral_dirac' φ y hφ.stronglyMeasurable]
    simpa using hlip x y
  | succ n ih =>
    let ψ : E → ℝ := fun z ↦ ∫ w, φ w ∂((P ^ n) z)
    have hψ : Measurable ψ := (hφ.stronglyMeasurable.integral_kernel (κ := P ^ n)).measurable
    have hLn : 0 ≤ harrisRate ρ C α R ^ n * L := mul_nonneg (pow_nonneg hr n) hL
    have hstep := abs_integral_sub_integral_le_harrisRate P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR
        hdrift hmin hψ hLn
      (fun a b ↦ ih a b) x y
    have hleft (v : E) :
        ∫ z, φ z ∂((P ^ (n + 1)) v) = ∫ z, ∫ w, φ w ∂((P ^ n) z) ∂(P v) := by
      have hi :=
        (integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift (n + 1) v).1
      rw [pow_succ, Kernel.mul_def] at hi ⊢
      exact Kernel.integral_comp
        (integrable_of_abs_le_linear hi hφ (abs_le_of_weighted_lipschitz v hlip))
    rw [hleft x, hleft y]
    refine hstep.trans_eq ?_
    rw [pow_succ]
    ring

private theorem abs_pow_apply_real_sub_le_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) {A : Set E} (hA : MeasurableSet A)
    (n : ℕ) (x y : E) :
    |((P ^ n) x).real A - ((P ^ n) y).real A| ≤
      harrisRate ρ C α R ^ n * (1 / 2) * harrisDist (harrisBeta ρ C α R) V x y := by
  have hβ := harrisBeta_pos hρ1 hC hα hR
  have hind : ∀ μ : Measure E,
      ∫ z, A.indicator (fun _ ↦ (1 : ℝ)) z ∂μ = μ.real A := by
    intro μ
    rw [integral_indicator_const (1 : ℝ) hA, smul_eq_mul, mul_one]
  have hval : ∀ z, 0 ≤ A.indicator (fun _ ↦ (1 : ℝ)) z ∧
      A.indicator (fun _ ↦ (1 : ℝ)) z ≤ 1 := by
    intro z
    by_cases hz : z ∈ A <;> simp [hz]
  have hlip : ∀ a b, |A.indicator (fun _ ↦ (1 : ℝ)) a - A.indicator (fun _ ↦ (1 : ℝ)) b| ≤
      (1 / 2) * harrisDist (harrisBeta ρ C α R) V a b := by
    intro a b
    have ha := hval a
    have hb := hval b
    have h1 := mul_nonneg hβ.le (hV0 a)
    have h2 := mul_nonneg hβ.le (hV0 b)
    unfold harrisDist
    rw [abs_le]
    constructor <;> linarith
  have := abs_integral_pow_sub_integral_pow_le P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift hmin
    (measurable_const.indicator hA : Measurable (A.indicator fun _ ↦ (1 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hlip n x y
  simpa only [hind] using this

private theorem integral_harrisDist {μ : Measure E} [IsProbabilityMeasure μ] {V : E → ℝ}
    (hVi : Integrable V μ) (β L : ℝ) (x : E) :
    ∫ y, L * harrisDist β V x y ∂μ = L * (2 + β * V x + β * ∫ y, V y ∂μ) := by
  unfold harrisDist
  rw [integral_const_mul, integral_add (integrable_const _) (hVi.const_mul β),
    integral_const_mul]
  simp

private theorem integrable_harrisDist {μ : Measure E} [IsFiniteMeasure μ] {V : E → ℝ}
    (hVi : Integrable V μ) (β L : ℝ) (x : E) :
    Integrable (fun y ↦ L * harrisDist β V x y) μ := by
  unfold harrisDist
  exact ((integrable_const _).add (hVi.const_mul β)).const_mul L

private theorem integral_pow_le_add (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (n : ℕ) (x : E) :
    ∫ y, V y ∂((P ^ n) x) ≤ V x + C / (1 - ρ) := by
  have hi := (integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift n x).2
  have hp : ρ ^ n ≤ 1 := pow_le_one₀ hρ0 hρ1.le
  have := mul_le_mul_of_nonneg_right hp (hV0 x)
  linarith

/-- The constant controlling the Cauchy estimate for the laws started at a point. -/
private noncomputable def harrisCauchy (ρ C α R : ℝ) {E : Type*} (V : E → ℝ) (x : E) : ℝ :=
  (1 / 2) * (2 + harrisBeta ρ C α R * V x + harrisBeta ρ C α R * (V x + C / (1 - ρ)))

private theorem abs_pow_apply_real_sub_pow_add_le_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) {A : Set E}
    (hA : MeasurableSet A) (n k : ℕ) (x₀ : E) :
    |((P ^ n) x₀).real A - ((P ^ (n + k)) x₀).real A| ≤
      harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ := by
  have hr := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  have hVint := (integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift k x₀).1
  rw [Kernel.pow_add, Kernel.comp_apply,
    Measure.bind_apply_real (P ^ n).aemeasurable hA (ae_of_all _ fun _ ↦ measure_ne_top _ _)]
  let L := harrisRate ρ C α R ^ n * (1 / 2)
  have hL : 0 ≤ L := mul_nonneg (pow_nonneg hr n) (by norm_num)
  calc |((P ^ n) x₀).real A - ∫ y, ((P ^ n) y).real A ∂((P ^ k) x₀)|
      ≤ ∫ y, L * harrisDist (harrisBeta ρ C α R) V x₀ y ∂((P ^ k) x₀) :=
        abs_sub_integral_le_integral_of_forall (Kernel.integrable_measureReal (P ^ n) _ hA)
          (integrable_harrisDist hVint _ _ _)
          (fun y ↦ abs_pow_apply_real_sub_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift
              hmin hA n x₀ y)
    _ = L * (2 + harrisBeta ρ C α R * V x₀ +
          harrisBeta ρ C α R * ∫ y, V y ∂((P ^ k) x₀)) := integral_harrisDist hVint _ _ _
    _ ≤ L * (2 + harrisBeta ρ C α R * V x₀ +
          harrisBeta ρ C α R * (V x₀ + C / (1 - ρ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        have hβ := harrisBeta_pos hρ1 hC hα hR
        have := mul_le_mul_of_nonneg_left (integral_pow_le_add P hV hV0 hρ0 hρ1 hC hdrift k x₀)
          hβ.le
        linarith
    _ = harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ := by
        simp only [L, harrisCauchy]
        ring

private theorem tendsto_harris_pow_zero {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hC : 0 ≤ C) (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) (K : ℝ) :
    Tendsto (fun n : ℕ ↦ harrisRate ρ C α R ^ n * K) atTop (𝓝 0) := by
  have h0 := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  have h1 := harrisRate_lt_one hρ1 hC hα hR
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const K

private theorem exists_invariant_probability_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) (x₀ : E) :
    ∃ π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π ∧
      ∀ n, ∀ A, MeasurableSet A → |((P ^ n) x₀).real A - π.real A| ≤
        harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ := by
  let ε : ℕ → ℝ := fun n ↦ harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀
  have hgeom : Tendsto ε atTop (𝓝 0) := tendsto_harris_pow_zero hρ0 hρ1 hC hα hR _
  obtain ⟨π, hπprob, hπ⟩ := exists_isProbabilityMeasure_forall_abs_measureReal_sub_le
    (μ := fun n ↦ (P ^ n) x₀) (fun n ↦ IsMarkovKernel.pow P n |>.isProbabilityMeasure x₀) hgeom
    (fun n m hnm A hA ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      exact abs_pow_apply_real_sub_pow_add_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift
          hmin hA n k x₀)
  have := hπprob
  exact ⟨π, hπprob, P.invariant_of_forall_abs_pow_apply_real_sub_le hgeom hπ, hπ⟩

private theorem integrable_of_forall_integral_min_le {π : Measure E} [IsProbabilityMeasure π]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {B : ℝ} (hB : 0 ≤ B)
    (hminV : ∀ N : ℕ, ∫ y, min (V y) (N : ℝ) ∂π ≤ B) :
    Integrable V π ∧ ∫ y, V y ∂π ≤ B := by
  have hmono : Monotone fun N : ℕ ↦ fun y ↦ ENNReal.ofReal (min (V y) (N : ℝ)) := by
    intro i j hij y
    exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (by exact_mod_cast hij))
  have hsup : ∀ y, (⨆ N : ℕ, ENNReal.ofReal (min (V y) (N : ℝ))) =
      ENNReal.ofReal (V y) := by
    intro y
    apply le_antisymm
    · exact iSup_le fun N ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨N, hN⟩ := exists_nat_ge (V y)
      exact le_iSup_of_le N (by rw [min_eq_left hN])
  have hlin : ∫⁻ y, ENNReal.ofReal (V y) ∂π ≤ ENNReal.ofReal B := by
    simp_rw [← hsup]
    rw [lintegral_iSup (fun N ↦ (hV.min measurable_const).ennreal_ofReal) hmono]
    refine iSup_le fun N ↦ ?_
    have h0 : ∀ y, 0 ≤ min (V y) (N : ℝ) := fun y ↦ le_min (hV0 y) (Nat.cast_nonneg N)
    have hi : Integrable (fun y ↦ min (V y) (N : ℝ)) π := by
      refine Integrable.of_bound (hV.min measurable_const).aestronglyMeasurable N
        (ae_of_all _ fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 y)]
      exact min_le_right _ _
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)]
    exact ENNReal.ofReal_le_ofReal (hminV N)
  have hint : Integrable V π :=
    ⟨hV.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hV0)).2 (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hV0) hV.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin).trans_eq (ENNReal.toReal_ofReal hB)

/-- A nonnegative Lyapunov function with a geometric drift condition is integrable for every
invariant probability, and its integral is bounded by the stationary level. -/
theorem integrable_and_integral_le_of_drift_of_invariant (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    {π : Measure E} [IsProbabilityMeasure π] (hπ : P.Invariant π) :
    Integrable V π ∧ ∫ y, V y ∂π ≤ C / (1 - ρ) := by
  set B := C / (1 - ρ)
  have hB : 0 ≤ B := div_nonneg hC (by linarith)
  refine integrable_of_forall_integral_min_le hV hV0 hB fun N ↦ ?_
  let W : E → ℝ := fun y ↦ min (V y) (N : ℝ)
  have hW : Measurable W := hV.min measurable_const
  have hW0 : ∀ y, 0 ≤ W y := fun y ↦ le_min (hV0 y) (Nat.cast_nonneg N)
  have hWi (μ : Measure E) [IsFiniteMeasure μ] : Integrable W μ :=
    Integrable.of_mem_Icc 0 N hW.aemeasurable
      (ae_of_all _ fun y ↦ ⟨hW0 y, min_le_right _ _⟩)
  let F : ℕ → E → ℝ := fun n x ↦ min (ρ ^ n * V x + B) (N : ℝ)
  have hF : ∀ n, Measurable (F n) := fun n ↦
    ((hV.const_mul _).add measurable_const).min measurable_const
  have hF0 : ∀ n x, 0 ≤ F n x := fun n x ↦
    le_min (add_nonneg (mul_nonneg (pow_nonneg hρ0 n) (hV0 x)) hB) (Nat.cast_nonneg N)
  have hFi : ∀ n, Integrable (F n) π := fun n ↦
    Integrable.of_mem_Icc 0 N (hF n).aemeasurable
      (ae_of_all _ fun x ↦ ⟨hF0 n x, min_le_right _ _⟩)
  -- Dominated convergence applies because every truncated upper bound is at most N.
  have hlim : Tendsto (fun n ↦ ∫ x, F n x ∂π) atTop (𝓝 (∫ _x, min B (N : ℝ) ∂π)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (N : ℝ))
      (fun n ↦ (hF n).aestronglyMeasurable) (integrable_const _) (fun n ↦ ae_of_all _ fun x ↦ ?_)
      (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (hF0 n x)]
      exact min_le_right _ _
    · have := (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const (V x)).add_const B).min
        (tendsto_const_nhds (x := (N : ℝ)))
      simpa [F] using this
  have hle : ∫ y, W y ∂π ≤ ∫ _x, min B (N : ℝ) ∂π := by
    refine ge_of_tendsto' hlim fun n ↦ ?_
    have hbind : π.bind ((P ^ n : Kernel E E)) = π := hπ.pow_comp n
    have hstat : ∫ y, W y ∂π = ∫ x, ∫ y, W y ∂((P ^ n) x) ∂π := by
      rw [← Measure.integral_bind (P ^ n).aemeasurable (hWi _), hbind]
    rw [hstat]
    refine integral_mono (μ := π) ?_ (hFi n) fun x ↦ ?_
    · exact Measure.integrable_integral_bind (P ^ n).aemeasurable (hWi _)
    · have hd := integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift n x
      apply le_min
      · exact (integral_mono (hWi _) hd.1 fun y ↦ min_le_left _ _).trans hd.2
      · calc ∫ y, W y ∂((P ^ n) x) ≤ ∫ _y, (N : ℝ) ∂((P ^ n) x) :=
              integral_mono (hWi _) (integrable_const _) fun y ↦ min_le_right _ _
          _ = N := by simp
  refine hle.trans ?_
  simp only [integral_const, probReal_univ, one_smul]
  exact min_le_left _ _

private theorem eq_of_invariant_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) (x₀ : E) {π π' : Measure E}
    (hπprob : IsProbabilityMeasure π) (hπ'prob : IsProbabilityMeasure π')
    (hπ'inv : P.Invariant π')
    (hπ : ∀ n, ∀ A, MeasurableSet A → |((P ^ n) x₀).real A - π.real A| ≤
      harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀) : π' = π := by
  have := hπ'prob
  suffices hsuf : π' = π' univ • π by
    simpa using hsuf
  refine Kernel.Invariant.eq_smul_of_tendsto_pow_apply hπ'inv (bound := fun _ ↦ 1)
    (fun n ↦ ae_of_all _ fun x ↦ ?_) (by simp) (fun A hA ↦ ae_of_all _ fun x ↦ ?_)
  · simp
  · have hreal : Tendsto (fun n : ℕ ↦ ((P ^ n) x).real A) atTop (𝓝 (π.real A)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
        (tendsto_harris_pow_zero hρ0 hρ1 hC hα hR
          ((1 / 2) * harrisDist (harrisBeta ρ C α R) V x x₀ + harrisCauchy ρ C α R V x₀))
      rw [Real.dist_eq]
      calc |((P ^ n) x).real A - π.real A|
          ≤ |((P ^ n) x).real A - ((P ^ n) x₀).real A| +
              |((P ^ n) x₀).real A - π.real A| := abs_sub_le _ _ _
        _ ≤ harrisRate ρ C α R ^ n * (1 / 2) * harrisDist (harrisBeta ρ C α R) V x x₀ +
              harrisRate ρ C α R ^ n * harrisCauchy ρ C α R V x₀ :=
            add_le_add (abs_pow_apply_real_sub_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR
                hdrift hmin hA n x x₀) (hπ n A hA)
        _ = _ := by ring
    have h1 := (ENNReal.continuous_ofReal.tendsto _).comp hreal
    have h2 : ∀ n, ENNReal.ofReal (((P ^ n) x).real A) = (P ^ n) x A := by
      intro n
      exact ofReal_measureReal
    have h3 : ENNReal.ofReal (π.real A) = π A := by
      have := hπprob
      exact ofReal_measureReal
    simpa only [Function.comp_def, h2, h3] using h1

private theorem harris_exists (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) :
    (∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π) ∧
      ∀ π : Measure E, IsProbabilityMeasure π → P.Invariant π →
        Integrable V π ∧ ∫ y, V y ∂π ≤ C / (1 - ρ) := by
  have : Nonempty E := nonempty_of_isProbabilityMeasure ν
  obtain ⟨x₀⟩ := ‹Nonempty E›
  obtain ⟨π, hπprob, hπinv, hπ⟩ := exists_invariant_probability_harris P (ν := ν) hV hV0 hρ0 hρ1 hC
      hα hR hdrift hmin x₀
  have := hπprob
  have huniq : ∀ π' : Measure E, IsProbabilityMeasure π' ∧ P.Invariant π' → π' = π :=
    fun π' hπ' ↦ eq_of_invariant_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift hmin x₀
        hπprob hπ'.1 hπ'.2 hπ
  refine ⟨⟨π, ⟨hπprob, hπinv⟩, huniq⟩, fun π' hp hi ↦ ?_⟩
  have := hp
  exact integrable_and_integral_le_of_drift_of_invariant P hV hV0 hρ0 hρ1 hC hdrift hi

private theorem integrable_integral_pow_of_abs_le_one_add (P : Kernel E E) [IsMarkovKernel P]
    {V : E → ℝ} (hV : Measurable V) (hV0 : ∀ x, 0 ≤ V x) {ρ C : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    {π : Measure E} [IsProbabilityMeasure π] (hπV : Integrable V π) {f : E → ℝ}
    (hf : Measurable f) (hfb : ∀ x, |f x| ≤ 1 + V x) (n : ℕ) :
    Integrable (fun z ↦ ∫ y, f y ∂((P ^ n) z)) π := by
  refine integrable_of_abs_le_linear hπV
    (hf.stronglyMeasurable.integral_kernel (κ := P ^ n)).measurable
    (a := 1 + C / (1 - ρ)) (b := 1) ?_
  intro z
  have hdz := integrable_and_integral_pow_le_of_drift P hV hV0 hρ0 hρ1 hC hdrift n z
  have hfz : Integrable f ((P ^ n) z) :=
    integrable_of_abs_le_linear hdz.1 hf (a := 1) (b := 1) fun y ↦ by simpa using hfb y
  have hsum : Integrable (fun y ↦ 1 + V y) ((P ^ n) z) :=
    (integrable_const 1).add hdz.1
  calc |∫ y, f y ∂((P ^ n) z)| ≤ ∫ y, |f y| ∂((P ^ n) z) := abs_integral_le_integral_abs
    _ ≤ ∫ y, (1 + V y) ∂((P ^ n) z) := integral_mono hfz.abs hsum hfb
    _ = 1 + ∫ y, V y ∂((P ^ n) z) := by
        rw [integral_add (integrable_const 1) hdz.1]
        simp
    _ ≤ 1 + C / (1 - ρ) + 1 * V z := by
        have := integral_pow_le_add P hV hV0 hρ0 hρ1 hC hdrift n z
        linarith

private theorem harris_average_le {β L r C v I : ℝ} (hβ : 0 < β) (hL : 0 ≤ L)
    (hr : 0 ≤ r) (hB : 0 ≤ C / (1 - ρ)) (hv : 0 ≤ v) (hI : I ≤ C / (1 - ρ)) (n : ℕ) :
    r ^ n * L * (2 + β * v + β * I) ≤
      (L * (2 + β + β * (C / (1 - ρ)))) * r ^ n * (1 + v) := by
  have hM : 0 ≤ r ^ n * L := mul_nonneg (pow_nonneg hr n) hL
  have h1 : β * I ≤ β * (C / (1 - ρ)) := mul_le_mul_of_nonneg_left hI hβ.le
  have h3 : 0 ≤ β * (C / (1 - ρ)) := mul_nonneg hβ.le hB
  have : 2 + β * v + β * I ≤ (2 + β + β * (C / (1 - ρ))) * (1 + v) := by
    nlinarith [mul_nonneg h3 hv, mul_nonneg hβ.le hv]
  calc r ^ n * L * (2 + β * v + β * I)
      ≤ r ^ n * L * ((2 + β + β * (C / (1 - ρ))) * (1 + v)) :=
        mul_le_mul_of_nonneg_left this hM
    _ = _ := by ring

private theorem abs_integral_pow_sub_invariant_le_harris (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    (hV0 : ∀ x, 0 ≤ V x) {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) {π : Measure E}
    [IsProbabilityMeasure π] (hπ : P.Invariant π) {f : E → ℝ} (hf : Measurable f)
    (hfb : ∀ x, |f x| ≤ 1 + V x) (n : ℕ) (x : E) :
    |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤
      (max 1 (1 / harrisBeta ρ C α R) *
        (2 + harrisBeta ρ C α R + harrisBeta ρ C α R * (C / (1 - ρ)))) *
        harrisRate ρ C α R ^ n * (1 + V x) := by
  set β := harrisBeta ρ C α R
  set L := max 1 (1 / β)
  have hβ : 0 < β := harrisBeta_pos hρ1 hC hα hR
  have hL1 : 1 ≤ L := le_max_left _ _
  have hL : 0 ≤ L := by linarith
  have hLβ : 1 ≤ L * β := by
    have h1 : 1 / β ≤ L := le_max_right _ _
    calc (1 : ℝ) = (1 / β) * β := by field_simp
      _ ≤ L * β := mul_le_mul_of_nonneg_right h1 hβ.le
  have hr := harrisRate_nonneg (ρ := ρ) (C := C) (α := α) (R := R) hρ0
  have hB : 0 ≤ C / (1 - ρ) := div_nonneg hC (by linarith)
  have hπV := integrable_and_integral_le_of_drift_of_invariant P hV hV0 hρ0 hρ1 hC hdrift hπ
  have hlip : ∀ a b, |f a - f b| ≤ L * harrisDist β V a b := by
    intro a b
    have h1 := abs_sub (f a) (f b)
    have h2 := hfb a
    have h3 := hfb b
    have h4 := mul_le_mul_of_nonneg_right hLβ (hV0 a)
    have h5 := mul_le_mul_of_nonneg_right hLβ (hV0 b)
    unfold harrisDist
    nlinarith
  -- Stationarity expresses the integral over the invariant measure as an average.
  have hbind : π.bind ((P ^ n : Kernel E E)) = π := hπ.pow_comp n
  have hstat : ∫ y, f y ∂π = ∫ z, ∫ y, f y ∂((P ^ n) z) ∂π := by
    have hfπ : Integrable f π :=
      integrable_of_abs_le_linear hπV.1 hf (a := 1) (b := 1) fun y ↦ by simpa using hfb y
    have := Measure.integral_bind (μ := π) (P ^ n).aemeasurable (f := f) (by rw [hbind]; exact hfπ)
    rwa [hbind] at this
  let M := harrisRate ρ C α R ^ n * L
  have houter := integrable_integral_pow_of_abs_le_one_add P hV hV0 hρ0 hρ1 hC hdrift hπV.1
    hf hfb n
  -- Average the iterated contraction against the invariant probability.
  rw [hstat]
  calc |∫ y, f y ∂((P ^ n) x) - ∫ z, ∫ y, f y ∂((P ^ n) z) ∂π|
      ≤ ∫ z, M * harrisDist β V x z ∂π :=
        abs_sub_integral_le_integral_of_forall houter (integrable_harrisDist hπV.1 _ _ _)
          (fun z ↦ abs_integral_pow_sub_integral_pow_le P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR
              hdrift hmin hf hL hlip n x z)
    _ = M * (2 + β * V x + β * ∫ z, V z ∂π) := integral_harrisDist hπV.1 _ _ _
    _ ≤ (L * (2 + β + β * (C / (1 - ρ)))) * harrisRate ρ C α R ^ n * (1 + V x) :=
        harris_average_le hβ hL hr hB (hV0 x) hπV.2 n

/-- **Harris's ergodic theorem**, existence and uniqueness: a Markov kernel with a geometric
drift condition towards a set on which it is minorized has exactly one invariant probability. -/
theorem existsUnique_invariant_probability_of_drift (P : Kernel E E) [IsMarkovKernel P]
    {ν : Measure E} [IsProbabilityMeasure ν] {V : E → ℝ} (hV : Measurable V)
    {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hC : 0 ≤ C)
    (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R)
    (hdrift : ∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C))
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) :
    ∃! π : Measure E, IsProbabilityMeasure π ∧ P.Invariant π := by
  have hof (t : ℝ) : ENNReal.ofReal (max t 0) = ENNReal.ofReal t := by
    rcases le_total t 0 with ht | ht
    · rw [max_eq_right ht, ENNReal.ofReal_of_nonpos ht, ENNReal.ofReal_zero]
    · rw [max_eq_left ht]
  refine (harris_exists P (ν := ν) (V := fun x ↦ max (V x) 0) (hV.max measurable_const)
    (fun x ↦ le_max_right _ _) hρ0 hρ1 hC hα hR (fun x ↦ ?_)
    (fun x hx ↦ hmin x ((le_max_left _ _).trans hx))).1
  simp only [hof]
  exact (hdrift x).trans (ENNReal.ofReal_le_ofReal
    (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hρ0) le_rfl))

universe u in
/-- **Harris's ergodic theorem**, convergence rate: under the assumptions of Harris's theorem,
the iterates of the kernel converge geometrically to any invariant probability, for every
function bounded in absolute value by one plus the Lyapunov function. The constants depend
only on the drift and minorization parameters. -/
theorem exists_abs_integral_pow_sub_integral_le_of_drift {ρ C α R : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (hC : 0 ≤ C) (hα : 0 < α) (hR : 2 * C / (1 - ρ) < R) :
    ∃ c r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ (E : Type u) [MeasurableSpace E] (P : Kernel E E) [IsMarkovKernel P]
        (ν : Measure E) [IsProbabilityMeasure ν] (V : E → ℝ),
        Measurable V → (∀ x, 0 ≤ V x) →
        (∀ x, ∫⁻ y, ENNReal.ofReal (V y) ∂(P x) ≤ ENNReal.ofReal (ρ * V x + C)) →
        (∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ P x) →
        ∀ (π : Measure E) [IsProbabilityMeasure π], P.Invariant π →
        ∀ (f : E → ℝ), Measurable f → (∀ x, |f x| ≤ 1 + V x) →
        ∀ (n : ℕ) (x : E),
          |∫ y, f y ∂((P ^ n) x) - ∫ y, f y ∂π| ≤ c * r ^ n * (1 + V x) := by
  refine ⟨max 1 (1 / harrisBeta ρ C α R) *
      (2 + harrisBeta ρ C α R + harrisBeta ρ C α R * (C / (1 - ρ))),
    harrisRate ρ C α R, harrisRate_nonneg hρ0, harrisRate_lt_one hρ1 hC hα hR, ?_⟩
  intro E _ P _ ν _ V hV hV0 hdrift hmin π _ hπ f hf hfb n x
  exact abs_integral_pow_sub_invariant_le_harris P (ν := ν) hV hV0 hρ0 hρ1 hC hα hR hdrift hmin
      hπ hf hfb n x

end ProbabilityTheory

