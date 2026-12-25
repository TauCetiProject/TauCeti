/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Stein.DependencyGraph
public import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Checks for the `W₁` bound with dependency neighbourhoods

Let `γ = gaussianReal 0 1`. The bound
`W₁(law of σ⁻¹ ∑ Xᵢ, γ) ≤ σ⁻³ ∑ᵢ E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²] + √(2/π) σ⁻² √(Var T)`, with
`σ² = Var ∑ Xᵢ` and `T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ`, of
`TauCeti.Probability.wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods` is evaluated in
three cases, each `Xᵢ` being independent of the `Xⱼ` with `j ∉ N i`.

* `n ≥ 1` independent Rademacher signs with `N i = {i}`: `T = n` is constant and the bound is
  `1 / √n`, below the `3 / √n` of the bound for independent sums.
* The moving sums `Xᵢ = εᵢ + εᵢ₊₁`, `i < n`, of independent signs, with
  `N i = {j | |j - i| ≤ 1}` and `n ≥ 2` (`wassersteinEDist_map_movingSum_le`): `σ² = 4 n - 2`,
  `∑ᵢ E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²] = 18 n - 16` and `Var T = 40 n - 44`. Every quantity is a mean of
  products of at most four signs, computed with
  `TauCeti.Probability.HasKWiseIndepSigns.integral_mul_mul_mul_of_ne`. The bound is `1.52264`
  for `n = 5` and `1.04669` for `n = 11`.
* Two equal signs `X₁ = X₂ = ε`. With `N i = {i}` the independence fails, `E T = 2 ≠ σ² = 4`, and
  the right side `1/4` is smaller than the distance, which exceeds `1/4`: the independence
  hypothesis cannot be dropped. With `N i = {1, 2}` it holds vacuously and the bound is `1`.

The moving sums are also functions of the sliding windows `εᵢ, εᵢ₊₁` of the signs, so the bound
for `m`-dependent sequences `TauCeti.Probability.wassersteinEDist_le_of_measurable_Icc`, in terms
of moments only, applies with `m = 1` and `n ≥ 1`
(`wassersteinEDist_map_movingSum_le_of_measurable_Icc`). There `E|Xᵢ|³ = 4` and `E Xᵢ⁴ = 8`, and
the bound `36 n / (4 n - 2)^{3/2} + 4 · 3^{3/2} √(8 n) / (√π (4 n - 2))` is again of order
`1 / √n`.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, the bounds
  (3.11) and (3.12) in the proof of Theorem 3.5.
-/

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

public section

namespace TauCeti.Examples.SteinLocalDependence

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Independent Rademacher signs.** For `n ≥ 1` independent signs `εᵢ` with the trivial
neighbourhoods `N i = {i}`, the variable `T = ∑ εᵢ²` is the constant `n`, so the second term
vanishes and the law of `∑ εᵢ / √n` is within `1 / √n` of the standard normal law in `W₁`. -/
example [Fintype ι] [Nonempty ι] {ε : ι → Ω → ℝ} (hindep : iIndepFun ε P)
    (hε : ∀ i, HasLaw (ε i) rademacherMeasure P) :
    wassersteinEDist 1 (P.map fun ω => (∑ i, ε i ω) / √(Fintype.card ι)) (gaussianReal 0 1) ≤
      ENNReal.ofReal (1 / √(Fintype.card ι)) := by
  have := (hε (Classical.arbitrary ι)).isProbabilityMeasure
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn : 0 < n := by simpa [hn_def] using Fintype.card_pos
  have hs : 0 < √n := Real.sqrt_pos.2 hn
  have hm (i : ι) : AEMeasurable (ε i) P := (hε i).aemeasurable
  -- each sign is independent of the others
  have hind (i : ι) :
      IndepFun (ε i) (fun ω (j : {j // j ∉ ({i} : Finset ι)}) => ε j ω) P := by
    set S : Finset ι := {i}
    set T : Finset ι := Finset.univ.erase i
    exact (hindep.indepFun_finset₀ S T (by simp [S, T]) hm).comp
      (φ := fun y : S → ℝ => y ⟨i, Finset.mem_singleton_self i⟩)
      (ψ := fun (y : T → ℝ) (j : {j // j ∉ S}) => y ⟨j, by simpa [S, T, eq_comm] using j.property⟩)
      (by fun_prop) (by fun_prop)
  have hvar : variance (fun ω => ∑ i, ε i ω) P = √n ^ 2 := by
    have hsum : (fun ω => ∑ i, ε i ω) = ∑ i, ε i := by ext; simp
    rw [Real.sq_sqrt hn.le, hsum,
      IndepFun.variance_sum (fun i _ => (hε i).memLp_rademacherMeasure 2)
        fun i _ j _ hij => hindep.indepFun hij]
    simp [fun i => (hε i).variance_rademacherMeasure, hn_def]
  have hbound := wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods (N := fun i => {i})
    (fun i => (hε i).memLp_rademacherMeasure 4) (fun i => (hε i).integral_rademacherMeasure) hind hs
    hvar
  refine hbound.trans_eq (congrArg ENNReal.ofReal ?_)
  have h1 (i : ι) : ∫ ω, |ε i ω| * (∑ j ∈ ({i} : Finset ι), ε j ω) ^ 2 ∂P = 1 := by
    refine integral_eq_const ((hε i).ae_norm_eq_one_of_rademacherMeasure.mono fun ω hω => ?_)
    rw [Finset.sum_singleton, ← sq_abs, ← Real.norm_eq_abs, hω]
    norm_num
  have hT : variance (fun ω => ∑ i, ε i ω * ∑ j ∈ ({i} : Finset ι), ε j ω) P = 0 := by
    rw [variance_congr (μ := P) (Y := fun _ => n)]
    · simp [variance_eq_integral measurable_const.aemeasurable]
    · filter_upwards [ae_all_iff.2 fun i => (hε i).ae_sq_eq_one_of_rademacherMeasure] with ω hω
      simp [← sq, hω, hn_def]
  simp only [h1, hT, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← hn_def,
    Real.sqrt_zero, mul_zero, zero_div, add_zero]
  have hs3 : √n ^ 3 = n * √n := by rw [pow_succ, Real.sq_sqrt hn.le]
  rw [hs3]
  field_simp

section MovingSums

variable {ε : ℕ → Ω → ℝ}

/-- Almost surely every sign of the sequence is `±1`. -/
private theorem ae_forall_sign (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) :
    ∀ᵐ ω ∂P, ∀ k, ε k ω = 1 ∨ ε k ω = -1 :=
  ae_all_iff.2 fun k => ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hε k).map_eq

/-- A product of two signs is bounded, so it has every finite moment. -/
private theorem memLp_mul (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (a b : ℕ)
    (p : ℝ≥0∞) : MemLp (fun ω => ε a ω * ε b ω) p P :=
  ((hε a).memLp_rademacherMeasure ⊤).mul ((hε b).memLp_rademacherMeasure p)

/-- A combination of products of two distinct signs has mean zero. -/
private theorem integral_sum_mul_eq_zero {κ : Type*} (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (s : Finset κ) (a : κ → ℝ) (f g : κ → ℕ)
    (hfg : ∀ j ∈ s, f j ≠ g j) :
    ∫ ω, ∑ j ∈ s, a j * (ε (f j) ω * ε (g j) ω) ∂P = 0 := by
  have := (hε 0).isProbabilityMeasure
  classical
  rw [integral_finsetSum _ fun j _ => ((memLp_mul hε _ _ 1).integrable le_rfl).const_mul _]
  refine Finset.sum_eq_zero fun j hj => ?_
  have := (HasKWiseIndepSigns.of_iIndepFun hindep hε 2).integral_mul le_rfl (f j) (g j)
  simp only [hfg j hj, ↓reduceIte] at this
  rw [integral_const_mul, this, mul_zero]

/-- A constant plus a combination of products of two distinct signs has the constant as its
mean. -/
private theorem integral_const_add_sum_mul {κ : Type*} (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (c : ℝ) (s : Finset κ) (a : κ → ℝ)
    (f g : κ → ℕ) (hfg : ∀ j ∈ s, f j ≠ g j) :
    ∫ ω, (c + ∑ j ∈ s, a j * (ε (f j) ω * ε (g j) ω)) ∂P = c := by
  have := (hε 0).isProbabilityMeasure
  rw [integral_add (integrable_const c) (integrable_finsetSum _ fun j _ =>
      ((memLp_mul hε _ _ 1).integrable le_rfl).const_mul _),
    integral_sum_mul_eq_zero hindep hε s a f g hfg]
  simp

/-- The mean of the product of two combinations of products of two distinct signs: only the
equal pairs contribute. -/
private theorem integral_sum_mul_sum_pairs (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (s t : Finset ℕ) (a b : ℕ → ℝ)
    (f f' g g' : ℕ → ℕ) (hf : ∀ k ∈ s, f k ≠ f' k) (hg : ∀ l ∈ t, g l ≠ g' l) :
    ∫ ω, (∑ k ∈ s, a k * (ε (f k) ω * ε (f' k) ω)) *
        (∑ l ∈ t, b l * (ε (g l) ω * ε (g' l) ω)) ∂P =
      ∑ k ∈ s, ∑ l ∈ t,
        if (g l = f k ∧ g' l = f' k) ∨ (g l = f' k ∧ g' l = f k) then a k * b l else 0 := by
  have hσ := HasKWiseIndepSigns.of_iIndepFun hindep hε 4
  have hint (k l : ℕ) : Integrable
      (fun ω => a k * (ε (f k) ω * ε (f' k) ω) * (b l * (ε (g l) ω * ε (g' l) ω))) P :=
    ((memLp_mul hε _ _ 2).const_mul (a k)).integrable_mul ((memLp_mul hε _ _ 2).const_mul (b l))
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ fun l _ => hint k l]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := hσ.integral_mul_mul_mul_of_ne (by norm_num) (hf k hk) (hg l hl)
  have hfun : (fun ω => a k * (ε (f k) ω * ε (f' k) ω) * (b l * (ε (g l) ω * ε (g' l) ω))) =
      fun ω => (a k * b l) * (ε (f k) ω * ε (f' k) ω * (ε (g l) ω * ε (g' l) ω)) := by
    ext; ring
  rw [hfun, integral_const_mul]
  rw [h]
  split_ifs <;> simp

/-- The neighbourhood sum of a moving window: with `N i = {j | |j - i| ≤ 1}` among the indices
`0, …, m + 1`, the sum of `f` over `N i` has the two end terms only away from the ends. -/
private theorem sum_range_ite_neighbour (m : ℕ) (f : ℕ → ℝ) {i : ℕ} (hi : i < m + 2) :
    ∑ j ∈ Finset.range (m + 2), (if j ≤ i + 1 ∧ i ≤ j + 1 then f j else 0) =
      (if i = 0 then 0 else f (i - 1)) + f i + (if i = m + 1 then 0 else f (i + 1)) := by
  rw [← Finset.sum_filter]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · have : (Finset.range (m + 2)).filter (fun j => j ≤ 0 + 1 ∧ 0 ≤ j + 1) = {0, 1} := by
      ext j; simp; omega
    rw [this, Finset.sum_pair (by norm_num)]
    simp
  · by_cases him : i = m + 1
    · subst him
      have : (Finset.range (m + 2)).filter (fun j => j ≤ m + 1 + 1 ∧ m + 1 ≤ j + 1) =
          {m, m + 1} := by
        ext j; simp; omega
      rw [this, Finset.sum_pair (by omega)]
      simp
    · have : (Finset.range (m + 2)).filter (fun j => j ≤ i + 1 ∧ i ≤ j + 1) =
          {i - 1, i, i + 1} := by
        ext j; simp; omega
      rw [this, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega)]
      simp [hi0.ne', him, add_assoc]

/-- At an end of a moving window, `E[|εₐ + ε_b| (εₐ + 2 ε_b + ε_c)²] = 10` for distinct
indices `a`, `b`, `c`: the end sign is `εₐ`, the middle one `ε_b`. -/
private theorem integral_abs_mul_sq_end (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    ∫ ω, |ε a ω + ε b ω| * (ε a ω + 2 * ε b ω + ε c ω) ^ 2 ∂P = 10 := by
  have hae : ∀ᵐ ω ∂P, |ε a ω + ε b ω| * (ε a ω + 2 * ε b ω + ε c ω) ^ 2 =
      10 + ∑ j : Fin 3, ![10, 6, 6] j * (ε (![a, a, b] j) ω * ε (![b, c, c] j) ω) := by
    filter_upwards [ae_forall_sign hε] with ω h
    rcases h a with ha | ha <;> rcases h b with hb | hb <;>
      rcases h c with hc | hc <;> norm_num [Fin.sum_univ_three, ha, hb, hc]
  rw [integral_congr_ae hae]
  exact integral_const_add_sum_mul hindep hε _ _ _ _ _ (by intro j _; fin_cases j <;> simpa)

/-- At the left end of a moving window, `E[|ε₀ + ε₁| (ε₀ + 2 ε₁ + ε₂)²] = 10`. -/
private theorem integral_abs_mul_sq_left (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (k : ℕ) :
    ∫ ω, |ε k ω + ε (k + 1) ω| * (ε k ω + ε (k + 1) ω + (ε (k + 1) ω + ε (k + 2) ω)) ^ 2 ∂P =
      10 := by
  rw [← integral_abs_mul_sq_end hindep hε (a := k) (b := k + 1) (c := k + 2) (by omega)
    (by omega) (by omega)]
  congr 1 with ω
  ring

/-- At the right end of a moving window, `E[|ε₁ + ε₂| (ε₀ + 2 ε₁ + ε₂)²] = 10`: the left end
read backwards. -/
private theorem integral_abs_mul_sq_right (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (k : ℕ) :
    ∫ ω, |ε (k + 1) ω + ε (k + 2) ω| *
        (ε k ω + ε (k + 1) ω + (ε (k + 1) ω + ε (k + 2) ω)) ^ 2 ∂P = 10 := by
  rw [← integral_abs_mul_sq_end hindep hε (a := k + 2) (b := k + 1) (c := k) (by omega)
    (by omega) (by omega)]
  congr 1 with ω
  rw [add_comm (ε (k + 2) ω)]
  ring

/-- Inside a moving window, `E[|ε₁ + ε₂| (ε₀ + 2 ε₁ + 2 ε₂ + ε₃)²] = 18`. -/
private theorem integral_abs_mul_sq_interior (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (k : ℕ) :
    ∫ ω, |ε (k + 1) ω + ε (k + 2) ω| * (ε k ω + ε (k + 1) ω + (ε (k + 1) ω + ε (k + 2) ω) +
        (ε (k + 2) ω + ε (k + 3) ω)) ^ 2 ∂P = 18 := by
  have := (hε 0).isProbabilityMeasure
  have hae : ∀ᵐ ω ∂P, |ε (k + 1) ω + ε (k + 2) ω| * (ε k ω + ε (k + 1) ω +
        (ε (k + 1) ω + ε (k + 2) ω) + (ε (k + 2) ω + ε (k + 3) ω)) ^ 2 =
        (18 + ∑ j : Fin 6, ![8, 2, 8, 18, 8, 8] j *
          (ε (![k, k, k + 1, k + 1, k, k + 2] j) ω *
            ε (![k + 1, k + 3, k + 3, k + 2, k + 2, k + 3] j) ω)) +
        2 * (ε k ω * ε (k + 1) ω * (ε (k + 2) ω * ε (k + 3) ω)) := by
    filter_upwards [ae_forall_sign hε] with ω h
    rcases h k with ha | ha <;> rcases h (k + 1) with hb | hb <;>
      rcases h (k + 2) with hc | hc <;> rcases h (k + 3) with hd | hd <;>
      norm_num [Fin.sum_univ_succ, ha, hb, hc, hd]
  have hpairs : Integrable (fun ω => 18 + ∑ j : Fin 6, ![(8 : ℝ), 2, 8, 18, 8, 8] j *
      (ε (![k, k, k + 1, k + 1, k, k + 2] j) ω *
        ε (![k + 1, k + 3, k + 3, k + 2, k + 2, k + 3] j) ω)) P :=
    (integrable_const _).add
      (integrable_finsetSum _ fun j _ => ((memLp_mul hε _ _ 1).integrable le_rfl).const_mul _)
  have hquad : Integrable
      (fun ω => 2 * (ε k ω * ε (k + 1) ω * (ε (k + 2) ω * ε (k + 3) ω))) P :=
    ((memLp_mul hε _ _ 2).integrable_mul (memLp_mul hε _ _ 2)).const_mul _
  rw [integral_congr_ae hae, integral_add hpairs hquad,
    integral_const_add_sum_mul hindep hε _ _ _ _ _ (by intro j _; fin_cases j <;> simp),
    integral_const_mul,
    (HasKWiseIndepSigns.of_iIndepFun hindep hε 4).integral_mul_mul_mul_of_ne le_rfl (by simp)
      (by simp)]
  simp

/-- A sum over the indices `0, …, m + 1` whose interior terms all equal `c`. -/
private theorem sum_range_add_two_eq (m : ℕ) {f : ℕ → ℝ} {a b c : ℝ} (h0 : f 0 = a)
    (hm : f (m + 1) = b) (hf : ∀ k < m, f (k + 1) = c) :
    ∑ k ∈ Finset.range (m + 2), f k = a + m * c + b := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_congr rfl fun k hk => hf k (Finset.mem_range.1 hk), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, h0, hm]
  ring

/-- Dropping the last index of a sum over `0, …, n` whose last term is zeroed out. -/
private theorem sum_range_succ_ite_last (n : ℕ) (y : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1), (if k = n then 0 else y k) = ∑ k ∈ Finset.range n, y k := by
  rw [Finset.sum_range_succ, ite_eq_left rfl, add_zero]
  exact Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_range.1 hk).ne]

/-- Shifting the index of a sum over `0, …, n` whose first term is zeroed out. -/
private theorem sum_range_succ_ite_zero (n : ℕ) (y : ℕ → ℝ) :
    ∑ k ∈ Finset.range (n + 1), (if k = 0 then 0 else y k) =
      ∑ k ∈ Finset.range n, y (k + 1) := by
  simp [Finset.sum_range_succ']

/-- The variance of the moving sum `∑_{i < n} (εᵢ + εᵢ₊₁) = ε₀ + 2 ε₁ + ⋯ + 2 εₙ₋₁ + εₙ` is
`1 + 4 (n - 1) + 1 = 4 n - 2`. -/
private theorem variance_sum_movingSum (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (m : ℕ) :
    variance (fun ω => ∑ i : Fin (m + 1), (ε i ω + ε ((i : ℕ) + 1) ω)) P =
      4 * ((m + 1 : ℕ) : ℝ) - 2 := by
  set c : ℕ → ℝ := fun k => (if k = m + 1 then 0 else 1) + (if k = 0 then 0 else 1) with hc
  have hfun : (fun ω => ∑ i : Fin (m + 1), (ε i ω + ε ((i : ℕ) + 1) ω)) =
      ∑ k ∈ Finset.range (m + 2), fun ω => c k * ε k ω := by
    ext ω
    rw [Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun i => ε i ω + ε (i + 1) ω),
      Finset.sum_add_distrib]
    simp only [hc, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
      sum_range_succ_ite_last, sum_range_succ_ite_zero]
  rw [hfun, IndepFun.variance_sum (fun k _ => ((hε k).memLp_rademacherMeasure 2).const_mul (c k))
    fun k _ l _ hkl => (hindep.indepFun hkl).comp (measurable_const_mul _)
      (measurable_const_mul _)]
  simp only [variance_const_mul, (hε _).variance_rademacherMeasure, mul_one]
  rw [sum_range_add_two_eq m (f := fun k => c k ^ 2) (a := 1) (b := 1) (c := 4) (by simp [hc])
    (by simp [hc]) fun k hk => by norm_num [hc, hk.ne]]
  push_cast
  ring

/-- In the moving sums `Xᵢ = εᵢ + εᵢ₊₁`, each `Xᵢ` is independent of the family of the `Xⱼ`
with `|j - i| ≥ 2`, which use only the signs other than `εᵢ` and `εᵢ₊₁`. -/
private theorem indepFun_movingSum (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) {n : ℕ} (i : Fin n) :
    IndepFun (fun ω => ε i ω + ε ((i : ℕ) + 1) ω)
      (fun ω (j : {j // j ∉ Finset.univ.filter
        fun j : Fin n => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1}) =>
          ε (j : Fin n) ω + ε (((j : Fin n) : ℕ) + 1) ω) P := by
  classical
  set S : Finset ℕ := {(i : ℕ), (i : ℕ) + 1}
  set T : Finset ℕ := (Finset.range (n + 1)).filter fun k => k < i ∨ (i : ℕ) + 1 < k
  have hmem (j : {j // j ∉ Finset.univ.filter
      fun j : Fin n => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1}) :
      ((j : Fin n) : ℕ) ∈ T ∧ ((j : Fin n) : ℕ) + 1 ∈ T := by
    have h1 := j.property
    have h2 := (j : Fin n).isLt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at h1
    simp only [T, Finset.mem_filter, Finset.mem_range]
    omega
  have hST : Disjoint S T := by
    simp only [S, T, Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_range]
    omega
  exact (hindep.indepFun_finset₀ S T hST fun k => (hε k).aemeasurable).comp
    (φ := fun y : S → ℝ => y ⟨i, by simp [S]⟩ + y ⟨(i : ℕ) + 1, by simp [S]⟩)
    (ψ := fun (y : T → ℝ) j => y ⟨_, (hmem j).1⟩ + y ⟨_, (hmem j).2⟩) (by fun_prop)
    (by fun_prop)

/-- The neighbourhood sum of a moving window over `Fin (m + 2)`, with `N i = {j | |j - i| ≤ 1}`. -/
private theorem sum_neighbour_eq (m : ℕ) (x : ℕ → ℝ) (i : Fin (m + 2)) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1), x j =
      (if (i : ℕ) = 0 then 0 else x (i - 1)) + x i +
        (if (i : ℕ) = m + 1 then 0 else x (i + 1)) := by
  rw [Finset.sum_filter,
    Fin.sum_univ_eq_sum_range (fun j => if j ≤ i + 1 ∧ (i : ℕ) ≤ j + 1 then x j else 0)]
  exact sum_range_ite_neighbour m x i.isLt

/-- `∑ᵢ xᵢ ∑_{|j - i| ≤ 1} xⱼ = ∑ᵢ xᵢ² + 2 ∑ᵢ xᵢ xᵢ₊₁` for indices `0, …, m + 1`. -/
private theorem sum_mul_neighbour_eq (m : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ Finset.range (m + 2), x i * ((if i = 0 then 0 else x (i - 1)) + x i +
        (if i = m + 1 then 0 else x (i + 1))) =
      ∑ i ∈ Finset.range (m + 2), x i ^ 2 + 2 * ∑ i ∈ Finset.range (m + 1), x i * x (i + 1) := by
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, sum_range_succ_ite_last,
    sum_range_succ_ite_zero, add_tsub_cancel_right, sq, mul_comm (x (_ + 1))]
  ring

/-- The coefficients of the products `εₖ εₖ₊₁` in `T` for the moving sums: `4` at the two ends
and `6` inside. -/
private theorem sum_coeff_mul_eq (m : ℕ) (y : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m + 2),
        (2 + (if k = m + 1 then 0 else 2) + (if k = 0 then 0 else 2)) * y k =
      2 * ∑ k ∈ Finset.range (m + 2), y k + 2 * ∑ k ∈ Finset.range (m + 1), y k +
        2 * ∑ k ∈ Finset.range (m + 1), y (k + 1) := by
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, sum_range_succ_ite_last,
    sum_range_succ_ite_zero, Finset.mul_sum]

/-- For the moving sums, `T = ∑ᵢ Xᵢ ∑_{|j - i| ≤ 1} Xⱼ` is almost surely the constant `4 n - 2`
plus a combination of the products `εₖ εₖ₊₁` and `εₖ εₖ₊₂`. -/
private theorem ae_sum_mul_neighbour_eq (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (m : ℕ) :
    ∀ᵐ ω ∂P, ∑ i : Fin (m + 2), (ε i ω + ε ((i : ℕ) + 1) ω) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1),
          (ε j ω + ε ((j : ℕ) + 1) ω) =
      (4 * ((m + 2 : ℕ) : ℝ) - 2) + (∑ k ∈ Finset.range (m + 2),
        (2 + (if k = m + 1 then 0 else 2) + (if k = 0 then 0 else 2)) * (ε k ω * ε (k + 1) ω) +
        ∑ k ∈ Finset.range (m + 1), 2 * (ε k ω * ε (k + 2) ω)) := by
  filter_upwards [ae_forall_sign hε] with ω h
  have hsq (k : ℕ) : ε k ω ^ 2 = 1 := by rcases h k with h | h <;> simp [h]
  simp only [sum_neighbour_eq m (fun k => ε k ω + ε (k + 1) ω)]
  rw [Fin.sum_univ_eq_sum_range (fun i => (ε i ω + ε (i + 1) ω) *
      ((if i = 0 then 0 else ε (i - 1) ω + ε (i - 1 + 1) ω) + (ε i ω + ε (i + 1) ω) +
        (if i = m + 1 then 0 else ε (i + 1) ω + ε (i + 1 + 1) ω))),
    sum_mul_neighbour_eq m (fun k => ε k ω + ε (k + 1) ω),
    sum_coeff_mul_eq m (fun k => ε k ω * ε (k + 1) ω)]
  have h1 : ∑ i ∈ Finset.range (m + 2), (ε i ω + ε (i + 1) ω) ^ 2 =
      ∑ i ∈ Finset.range (m + 2), (2 + 2 * (ε i ω * ε (i + 1) ω)) :=
    Finset.sum_congr rfl fun i _ => by linear_combination hsq i + hsq (i + 1)
  have h2 : ∑ i ∈ Finset.range (m + 1), (ε i ω + ε (i + 1) ω) * (ε (i + 1) ω + ε (i + 1 + 1) ω) =
      ∑ i ∈ Finset.range (m + 1), (1 + ε i ω * ε (i + 1) ω + ε (i + 1) ω * ε (i + 1 + 1) ω +
        ε i ω * ε (i + 2) ω) :=
    Finset.sum_congr rfl fun i _ => by linear_combination hsq (i + 1)
  rw [h1, h2]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  push_cast
  ring

/-- For the moving sums, `∑ᵢ E[|Xᵢ| (∑_{|j - i| ≤ 1} Xⱼ)²] = 10 + 18 (n - 2) + 10 = 18 n - 16`. -/
private theorem sum_integral_abs_mul_sq_movingSum (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (m : ℕ) :
    ∑ i : Fin (m + 2), ∫ ω, |ε i ω + ε ((i : ℕ) + 1) ω| *
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1),
        (ε j ω + ε ((j : ℕ) + 1) ω)) ^ 2 ∂P = 18 * ((m + 2 : ℕ) : ℝ) - 16 := by
  set g : ℕ → ℝ := fun i => if i = 0 then 10 else if i = m + 1 then 10 else 18 with hg
  have hterm (i : Fin (m + 2)) : ∫ ω, |ε i ω + ε ((i : ℕ) + 1) ω| *
      (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1),
        (ε j ω + ε ((j : ℕ) + 1) ω)) ^ 2 ∂P = g i := by
    have hs (ω : Ω) := sum_neighbour_eq m (fun k => ε k ω + ε (k + 1) ω) i
    simp only [hs]
    obtain ⟨i, hi⟩ := i
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa [hg] using integral_abs_mul_sq_left hindep hε (P := P) 0
    · by_cases him : i = m + 1
      · subst him
        simpa [hg] using integral_abs_mul_sq_right hindep hε (P := P) m
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hi0
        have hkm : k ≠ m := by omega
        simpa [hg, hkm, add_assoc] using integral_abs_mul_sq_interior hindep hε (P := P) k
  rw [Finset.sum_congr rfl fun i _ => hterm i, Fin.sum_univ_eq_sum_range g,
    sum_range_add_two_eq m (a := 10) (b := 10) (c := 18) (by simp [hg]) (by simp [hg])
      fun k hk => by simp [hg, hk.ne]]
  push_cast
  ring

/-- With `a = (4, 6, …, 6, 4)`, the combination `∑ₖ aₖ εₖ εₖ₊₁ + ∑ₖ 2 εₖ εₖ₊₂` of the moving
sums has second moment `∑ₖ aₖ² + 4 (n - 1)`: its products of two signs are orthonormal. -/
private theorem integral_sq_movingPairs (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (m : ℕ) (a : ℕ → ℝ) :
    ∫ ω, (∑ k ∈ Finset.range (m + 2), a k * (ε k ω * ε (k + 1) ω) +
        ∑ k ∈ Finset.range (m + 1), 2 * (ε k ω * ε (k + 2) ω)) ^ 2 ∂P =
      ∑ k ∈ Finset.range (m + 2), a k ^ 2 + 4 * (m + 1) := by
  have key (F G : Ω → ℝ) (hF : MemLp F 2 P) (hG : MemLp G 2 P) :
      ∫ ω, (F ω + G ω) ^ 2 ∂P =
        ∫ ω, F ω * F ω ∂P + 2 * ∫ ω, F ω * G ω ∂P + ∫ ω, G ω * G ω ∂P := by
    simpa only [pow_two, add_right_comm] using hF.integral_add_sq hG
  rw [key _ _ (memLp_finsetSum _ fun k _ => (memLp_mul hε _ _ 2).const_mul _)
      (memLp_finsetSum _ fun k _ => (memLp_mul hε _ _ 2).const_mul _),
    integral_sum_mul_sum_pairs hindep hε _ _ a a (fun k => k) (fun k => k + 1) (fun k => k)
      (fun k => k + 1) (by simp) (by simp),
    integral_sum_mul_sum_pairs hindep hε _ _ a (fun _ => 2) (fun k => k) (fun k => k + 1)
      (fun k => k) (fun k => k + 2) (by simp) (by simp),
    integral_sum_mul_sum_pairs hindep hε _ _ (fun _ => 2) (fun _ => 2) (fun k => k)
      (fun k => k + 2) (fun k => k) (fun k => k + 2) (by simp) (by simp)]
  have hAA : ∑ k ∈ Finset.range (m + 2), ∑ l ∈ Finset.range (m + 2),
      (if l = k ∧ l + 1 = k + 1 ∨ l = k + 1 ∧ l + 1 = k then a k * a l else 0) =
      ∑ k ∈ Finset.range (m + 2), a k ^ 2 :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.sum_eq_single k (fun l _ hlk => ite_eq_right_iff.2 fun h => (hlk (by omega)).elim)
        (fun h => (h hk).elim)]
      simp [sq]
  have hAB : ∑ k ∈ Finset.range (m + 2), ∑ l ∈ Finset.range (m + 1),
      (if l = k ∧ l + 2 = k + 1 ∨ l = k + 1 ∧ l + 2 = k then a k * 2 else 0) = 0 :=
    Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ =>
      ite_eq_right_iff.2 fun h => (by omega : False).elim
  have hBB : ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
      (if l = k ∧ l + 2 = k + 2 ∨ l = k + 2 ∧ l + 2 = k then (2 : ℝ) * 2 else 0) =
      ∑ _k ∈ Finset.range (m + 1), (4 : ℝ) :=
    Finset.sum_congr rfl fun k hk => by
      rw [Finset.sum_eq_single k (fun l _ hlk => ite_eq_right_iff.2 fun h => (hlk (by omega)).elim)
        (fun h => (h hk).elim)]
      norm_num
  rw [hAA, hAB, hBB]
  simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, add_right_inj]
  ring

/-- For the moving sums, `Var(∑ᵢ Xᵢ ∑_{|j - i| ≤ 1} Xⱼ) = 4² + 6² (n - 2) + 4² + 2² (n - 1)`,
that is `40 n - 44`. -/
private theorem variance_sum_mul_neighbour_movingSum (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (m : ℕ) :
    variance (fun ω => ∑ i : Fin (m + 2), (ε i ω + ε ((i : ℕ) + 1) ω) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1),
          (ε j ω + ε ((j : ℕ) + 1) ω)) P = 40 * ((m + 2 : ℕ) : ℝ) - 44 := by
  have := (hε 0).isProbabilityMeasure
  have hA : MemLp (fun ω => ∑ k ∈ Finset.range (m + 2),
      (2 + (if k = m + 1 then 0 else 2) + (if k = 0 then 0 else 2)) * (ε k ω * ε (k + 1) ω))
      2 P :=
    memLp_finsetSum _ fun k _ => (memLp_mul hε _ _ 2).const_mul _
  have hB : MemLp (fun ω => ∑ k ∈ Finset.range (m + 1), 2 * (ε k ω * ε (k + 2) ω)) 2 P :=
    memLp_finsetSum _ fun k _ => (memLp_mul hε _ _ 2).const_mul _
  have hmean : ∫ ω, (∑ k ∈ Finset.range (m + 2),
      (2 + (if k = m + 1 then 0 else 2) + (if k = 0 then 0 else 2)) * (ε k ω * ε (k + 1) ω) +
      ∑ k ∈ Finset.range (m + 1), 2 * (ε k ω * ε (k + 2) ω)) ∂P = 0 := by
    rw [integral_add (hA.integrable one_le_two) (hB.integrable one_le_two),
      integral_sum_mul_eq_zero hindep hε _ _ (fun k => k) (fun k => k + 1) (by simp),
      integral_sum_mul_eq_zero hindep hε _ _ (fun k => k) (fun k => k + 2) (by simp), add_zero]
  have hAB := hA.aestronglyMeasurable.fun_add hB.aestronglyMeasurable
  rw [variance_congr (ae_sum_mul_neighbour_eq hε m),
    variance_const_add hAB, variance_of_integral_eq_zero hAB.aemeasurable hmean,
    integral_sq_movingPairs hindep hε m,
    sum_range_add_two_eq m
      (f := fun k => (2 + (if k = m + 1 then 0 else 2) + (if k = 0 then 0 else 2) : ℝ) ^ 2)
      (a := 16) (b := 16) (c := 36) (by norm_num) (by norm_num) fun k hk => by norm_num [hk.ne]]
  push_cast
  ring

/-- **Moving sums of independent signs.** Let `ε₀, ε₁, …` be independent Rademacher signs, and
`Xᵢ = εᵢ + εᵢ₊₁` for `i < n` with `n ≥ 2`, with the neighbourhoods `N i = {j | |j - i| ≤ 1}`. Then
`σ² = Var ∑ Xᵢ = 4 n - 2`, `∑ᵢ E[|Xᵢ| (∑_{j ∈ N i} Xⱼ)²] = 18 n - 16` and `Var T = 40 n - 44`, so
the law of `∑ Xᵢ / √(4 n - 2)` is within
`(18 n - 16) / (4 n - 2)^{3/2} + √(2/π) √(40 n - 44) / (4 n - 2)` of the standard normal law in
`W₁`. -/
theorem wassersteinEDist_map_movingSum_le (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) {n : ℕ} (hn : 2 ≤ n) :
    wassersteinEDist 1 (P.map fun ω => (∑ i : Fin n, (ε i ω + ε ((i : ℕ) + 1) ω)) / √(4 * n - 2))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal ((18 * n - 16) / √(4 * n - 2) ^ 3 +
        √(2 / π) * √(40 * n - 44) / (4 * n - 2)) := by
  have := (hε 0).isProbabilityMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h4 : (0 : ℝ) < 4 * ((m + 2 : ℕ) : ℝ) - 2 := by push_cast; linarith
  have hint (k : ℕ) : Integrable (ε k) P := ((hε k).memLp_rademacherMeasure 1).integrable le_rfl
  have hb := wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods
    (X := fun (i : Fin (m + 2)) ω => ε i ω + ε ((i : ℕ) + 1) ω)
    (N := fun i => Finset.univ.filter fun j : Fin (m + 2) => (j : ℕ) ≤ i + 1 ∧ (i : ℕ) ≤ j + 1)
    (fun i => ((hε _).memLp_rademacherMeasure 4).add ((hε _).memLp_rademacherMeasure 4))
    (fun i => by
      rw [integral_add (hint _) (hint _), (hε _).integral_rademacherMeasure,
        (hε _).integral_rademacherMeasure, add_zero])
    (fun i => indepFun_movingSum hindep hε i) (Real.sqrt_pos.2 h4)
    (by rw [Real.sq_sqrt h4.le]; exact variance_sum_movingSum hindep hε (m + 1))
  rwa [sum_integral_abs_mul_sq_movingSum hindep hε m,
    variance_sum_mul_neighbour_movingSum hindep hε m, Real.sq_sqrt h4.le] at hb

/-- The moving sum `Xᵢ = εᵢ + εᵢ₊₁` is measurable for the window of signs `εᵢ, εᵢ₊₁`. -/
private theorem measurable_movingSum_window (i : ℕ) :
    Measurable[⨆ v ∈ Finset.Icc i (i + 1), MeasurableSpace.comap (ε v) inferInstance]
      fun ω => ε i ω + ε (i + 1) ω := by
  have hle (v : ℕ) (hv : v ∈ Finset.Icc i (i + 1)) :
      Measurable[⨆ v ∈ Finset.Icc i (i + 1), MeasurableSpace.comap (ε v) inferInstance] (ε v) :=
    Measurable.of_comap_le (le_iSup₂
      (f := fun v (_ : v ∈ Finset.Icc i (i + 1)) => MeasurableSpace.comap (ε v) inferInstance)
      v hv)
  exact (hle i (by simp)).add (hle (i + 1) (by simp))

/-- `E|εᵢ + εᵢ₊₁|³ = 4`: almost surely `|εᵢ + εᵢ₊₁|³ = 4 + 4 εᵢ εᵢ₊₁`. -/
private theorem integral_abs_movingSum_pow_three (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (i : ℕ) :
    ∫ ω, |ε i ω + ε (i + 1) ω| ^ 3 ∂P = 4 := by
  have hae : ∀ᵐ ω ∂P, |ε i ω + ε (i + 1) ω| ^ 3 =
      4 + ∑ j : Fin 1, ![4] j * (ε (![i] j) ω * ε (![i + 1] j) ω) := by
    filter_upwards [ae_forall_sign hε] with ω h
    rcases h i with ha | ha <;> rcases h (i + 1) with hb | hb <;>
      norm_num [Fin.sum_univ_one, ha, hb]
  rw [integral_congr_ae hae]
  exact integral_const_add_sum_mul hindep hε _ _ _ _ _ (by simp)

/-- `E (εᵢ + εᵢ₊₁)⁴ = 8`: almost surely `(εᵢ + εᵢ₊₁)⁴ = 8 + 8 εᵢ εᵢ₊₁`. -/
private theorem integral_movingSum_pow_four (hindep : iIndepFun ε P)
    (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) (i : ℕ) :
    ∫ ω, (ε i ω + ε (i + 1) ω) ^ 4 ∂P = 8 := by
  have hae : ∀ᵐ ω ∂P, (ε i ω + ε (i + 1) ω) ^ 4 =
      8 + ∑ j : Fin 1, ![8] j * (ε (![i] j) ω * ε (![i + 1] j) ω) := by
    filter_upwards [ae_forall_sign hε] with ω h
    rcases h i with ha | ha <;> rcases h (i + 1) with hb | hb <;>
      norm_num [Fin.sum_univ_one, ha, hb]
  rw [integral_congr_ae hae]
  exact integral_const_add_sum_mul hindep hε _ _ _ _ _ (by simp)

/-- **Moving sums through the bound for `m`-dependent sequences.** The moving sums
`Xᵢ = εᵢ + εᵢ₊₁`, `i < n`, of independent signs are functions of the windows `εᵢ, εᵢ₊₁`, so
`TauCeti.Probability.wassersteinEDist_le_of_measurable_Icc` applies with `m = 1`, that is with
`D = 3`, for every `n ≥ 1`. With `σ² = 4 n - 2`, `E|Xᵢ|³ = 4` and `E Xᵢ⁴ = 8`, the law of
`∑ Xᵢ / √(4 n - 2)` is within `36 n / (4 n - 2)^{3/2} + 4 · 3^{3/2} √(8 n) / (√π (4 n - 2))` of
the standard normal law in `W₁`. This is of order `1 / √n`, like the bound of
`wassersteinEDist_map_movingSum_le`, with larger constants. -/
theorem wassersteinEDist_map_movingSum_le_of_measurable_Icc (hindep : iIndepFun ε P)
    (hmeas : ∀ k, Measurable (ε k)) (hε : ∀ k, HasLaw (ε k) rademacherMeasure P) {n : ℕ}
    (hn : 1 ≤ n) :
    wassersteinEDist 1 (P.map fun ω => (∑ i : Fin n, (ε i ω + ε ((i : ℕ) + 1) ω)) / √(4 * n - 2))
        (gaussianReal 0 1) ≤
      ENNReal.ofReal (36 * n / √(4 * n - 2) ^ 3 +
        4 * (3 : ℝ) ^ (3 / 2 : ℝ) * √(8 * n) / (√π * (4 * n - 2))) := by
  have := (hε 0).isProbabilityMeasure
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h4 : (0 : ℝ) < 4 * ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
  have hint (l : ℕ) : Integrable (ε l) P := ((hε l).memLp_rademacherMeasure 1).integrable le_rfl
  have hb := wassersteinEDist_le_of_measurable_Icc (m := 1) hmeas hindep
    (X := fun (i : Fin (k + 1)) ω => ε i ω + ε ((i : ℕ) + 1) ω)
    (fun i => measurable_movingSum_window i)
    (fun i => ((hε _).memLp_rademacherMeasure 4).add ((hε _).memLp_rademacherMeasure 4))
    (fun i => by
      rw [integral_add (hint _) (hint _), (hε _).integral_rademacherMeasure,
        (hε _).integral_rademacherMeasure, add_zero])
    (Real.sqrt_pos.2 h4) (by rw [Real.sq_sqrt h4.le]; exact variance_sum_movingSum hindep hε k)
  refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
  simp only [integral_abs_movingSum_pow_three hindep hε, integral_movingSum_pow_four hindep hε,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sq_sqrt h4.le]
  norm_num
  ring

/-- The value of the moving-sum bound `(18 n - 16) / σ³ + √(2/π) √(40 n - 44) / σ²`, with
`σ² = 4 n - 2`, lies between the values computed from bounds `s₁ < σ < s₂` and
`t₁ < √(40 n - 44) < t₂`. -/
private theorem movingSum_bound_mem_Ioo {n s₁ s₂ t₁ t₂ : ℝ} (hn : 1 ≤ n) (hs₁ : 0 < s₁)
    (hs : s₁ < √(4 * n - 2)) (hs' : √(4 * n - 2) < s₂)
    (ht : t₁ < √(40 * n - 44)) (ht' : √(40 * n - 44) < t₂) :
    (18 * n - 16) / ((4 * n - 2) * s₂) + 0.797884 * t₁ / (4 * n - 2) <
        (18 * n - 16) / √(4 * n - 2) ^ 3 + √(2 / π) * √(40 * n - 44) / (4 * n - 2) ∧
      (18 * n - 16) / √(4 * n - 2) ^ 3 + √(2 / π) * √(40 * n - 44) / (4 * n - 2) <
        (18 * n - 16) / ((4 * n - 2) * s₁) + 0.797885 * t₂ / (4 * n - 2) := by
  have hc := sqrt_two_div_pi_gt_d6
  have hc' := sqrt_two_div_pi_lt_d6
  have hd : 0 < 4 * n - 2 := by linarith
  have h3 : √(4 * n - 2) ^ 3 = (4 * n - 2) * √(4 * n - 2) := by
    rw [pow_succ, Real.sq_sqrt hd.le]
  rw [h3]
  constructor
  · refine add_lt_add ?_ (div_lt_div_of_pos_right ?_ hd)
    · gcongr
      nlinarith
    · nlinarith [Real.sqrt_nonneg (40 * n - 44)]
  · gcongr
    nlinarith [Real.sqrt_nonneg (40 * n - 44)]

/-- **Moving sums, decimal values.** The bound of `wassersteinEDist_map_movingSum_le` is
`1.52264` for `n = 5` and `1.04669` for `n = 11`, to within `10⁻⁵`. -/
example :
    |(18 * ((5 : ℕ) : ℝ) - 16) / √(4 * ((5 : ℕ) : ℝ) - 2) ^ 3 +
        √(2 / π) * √(40 * ((5 : ℕ) : ℝ) - 44) / (4 * ((5 : ℕ) : ℝ) - 2) - 1.52264| < 1e-5 ∧
    |(18 * ((11 : ℕ) : ℝ) - 16) / √(4 * ((11 : ℕ) : ℝ) - 2) ^ 3 +
        √(2 / π) * √(40 * ((11 : ℕ) : ℝ) - 44) / (4 * ((11 : ℕ) : ℝ) - 2) - 1.04669| < 1e-5 := by
  have h5 := movingSum_bound_mem_Ioo (n := ((5 : ℕ) : ℝ)) (s₁ := 4.24264) (s₂ := 4.24265)
    (t₁ := 12.48999) (t₂ := 12.49) (by norm_num) (by norm_num)
    (Real.lt_sqrt_of_sq_lt (by norm_num)) ((Real.sqrt_lt' (by norm_num)).2 (by norm_num))
    (Real.lt_sqrt_of_sq_lt (by norm_num))
    ((Real.sqrt_lt' (by norm_num)).2 (by norm_num))
  have h11 := movingSum_bound_mem_Ioo (n := ((11 : ℕ) : ℝ)) (s₁ := 6.48074) (s₂ := 6.48075)
    (t₁ := 19.89974) (t₂ := 19.89975) (by norm_num) (by norm_num)
    (Real.lt_sqrt_of_sq_lt (by norm_num)) ((Real.sqrt_lt' (by norm_num)).2 (by norm_num))
    (Real.lt_sqrt_of_sq_lt (by norm_num))
    ((Real.sqrt_lt' (by norm_num)).2 (by norm_num))
  rw [abs_sub_lt_iff, abs_sub_lt_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h5.1, h5.2, h11.1, h11.2]

end MovingSums

section EqualSigns

/-- `W₁(Rademacher, γ) > 1/4`, by Kantorovich–Rubinstein weak duality with the `1`-Lipschitz
function `| |x| - 1 |`, which vanishes at `±1` and is at least
`3/2 (|x| - 1)² - 1/2 (|x| - 1)⁴`, of Gaussian mean `3 √(2/π) - 2 > 1/4`. -/
private theorem ofReal_one_div_four_lt_wassersteinEDist_rademacherMeasure :
    ENNReal.ofReal (1 / 4) < wassersteinEDist 1 rademacherMeasure (gaussianReal 0 1) := by
  have i1 : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) := integrable_abs_gaussianReal 0 1
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    integrable_pow_gaussianReal 0 1 2
  have i3 : Integrable (fun x : ℝ => |x| ^ 3) (gaussianReal 0 1) := by
    simpa [abs_pow] using (integrable_pow_gaussianReal 0 1 3).abs
  have i4 : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 1) :=
    integrable_pow_gaussianReal 0 1 4
  -- a quartic minorant of `|(|x| - 1)|` whose Gaussian mean is explicit
  have m1 : ∫ x, |x| ∂gaussianReal 0 1 = √(2 / π) := by
    simpa using integral_abs_gaussianReal 1
  have m2 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by simpa using integral_sq_gaussianReal 0 1
  have m3 : ∫ x, |x| ^ 3 ∂gaussianReal 0 1 = 2 * √(2 / π) := by
    simpa using integral_abs_pow_three_gaussianReal 1
  have m4 : ∫ x, x ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using integral_sub_pow_four_gaussianReal 0 1
  have hq : ∫ x, (1 - |x| - 3 / 2 * x ^ 2 + 2 * |x| ^ 3 - 1 / 2 * x ^ 4) ∂gaussianReal 0 1 =
      3 * √(2 / π) - 2 := by
    simp (disch := fun_prop) only [integral_sub, integral_add, integral_const_mul, m1, m2, m3, m4,
      integral_const, probReal_univ, smul_eq_mul, mul_one]
    ring
  have hle (x : ℝ) : 1 - |x| - 3 / 2 * x ^ 2 + 2 * |x| ^ 3 - 1 / 2 * x ^ 4 ≤ |(|x| - 1)| := by
    -- with `u = | |x| - 1 |`, the difference is `u (u - 1)² (u + 2) / 2 ≥ 0`
    have hs : 1 - |x| - 3 / 2 * x ^ 2 + 2 * |x| ^ 3 - 1 / 2 * x ^ 4 =
        3 / 2 * |(|x| - 1)| ^ 2 - 1 / 2 * (|(|x| - 1)| ^ 2) ^ 2 := by
      rw [sq_abs, ← sq_abs x, show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]
      ring
    have hu := abs_nonneg (|x| - 1)
    rw [hs]
    nlinarith [mul_nonneg (mul_nonneg hu (sq_nonneg (|(|x| - 1)| - 1)))
      (by linarith : (0 : ℝ) ≤ |(|x| - 1)| + 2)]
  have hint : Integrable (fun x : ℝ => |(|x| - 1)|) (gaussianReal 0 1) := by fun_prop
  have hlip : LipschitzWith 1 (fun x : ℝ => -|(|x| - 1)|) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, neg_sub_neg]
      refine (abs_abs_sub_abs_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right]
      exact (abs_abs_sub_abs_le _ _).trans_eq (abs_sub_comm _ _)
  have hd := ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
    (integrable_rademacherMeasure _) hint.neg
  rw [integral_rademacherMeasure, integral_neg] at hd
  norm_num at hd
  have hc := sqrt_two_div_pi_gt_d6
  have hgt : 1 / 4 < ∫ x, |(|x| - 1)| ∂gaussianReal 0 1 := by
    linarith [integral_mono (by fun_prop) hint hle]
  exact lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hgt, by linarith⟩) hd

variable {ε : Ω → ℝ}

/-- Two copies of a Rademacher sign sum to `2 ε`, of variance `2²`. -/
private theorem variance_sum_fin_two (hε : HasLaw ε rademacherMeasure P) :
    variance (fun ω => ∑ _i : Fin 2, ε ω) P = 2 ^ 2 := by
  have : (fun ω => ∑ _i : Fin 2, ε ω) = fun ω => 2 * ε ω := by ext; simp
  rw [this, variance_const_mul, hε.variance_rademacherMeasure, mul_one]

/-- **Two equal signs, with neighbourhoods too small for the independence hypothesis.** Take
`X₁ = X₂ = ε` for a Rademacher sign `ε`, and `N i = {i}`, so that `Xᵢ` is not independent of the
other variable. Then `E T = 2` differs from `σ² = Var(X₁ + X₂) = 4`, the right side of the bound
evaluates to `1/4`, and the law of `(X₁ + X₂) / 2`, which is the Rademacher law, is at distance
more than `1/4` from `γ`: the conclusion fails, so the independence hypothesis cannot be
dropped. -/
example (hε : HasLaw ε rademacherMeasure P) :
    ∫ ω, ∑ i : Fin 2, ε ω * ∑ _j ∈ ({i} : Finset (Fin 2)), ε ω ∂P = 2 ∧
      variance (fun ω => ∑ _i : Fin 2, ε ω) P = 2 ^ 2 ∧
      (∑ i : Fin 2, ∫ ω, |ε ω| * (∑ _j ∈ ({i} : Finset (Fin 2)), ε ω) ^ 2 ∂P) / 2 ^ 3 +
          √(2 / π) * √(variance (fun ω => ∑ i : Fin 2, ε ω * ∑ _j ∈ ({i} : Finset (Fin 2)), ε ω)
            P) / 2 ^ 2 = 1 / 4 ∧
      ¬ wassersteinEDist 1 (P.map fun ω => (∑ _i : Fin 2, ε ω) / 2) (gaussianReal 0 1) ≤
        ENNReal.ofReal (1 / 4) := by
  have := hε.isProbabilityMeasure
  have hsq := hε.ae_sq_eq_one_of_rademacherMeasure
  have habs := hε.ae_norm_eq_one_of_rademacherMeasure
  have hT : (fun ω => ∑ i : Fin 2, ε ω * ∑ _j ∈ ({i} : Finset (Fin 2)), ε ω) =ᵐ[P] fun _ => 2 :=
    hsq.mono fun ω h => by simp [← sq, h]
  have hlaw : P.map (fun ω => (∑ _i : Fin 2, ε ω) / 2) = rademacherMeasure := by
    rw [← hε.map_eq]
    congr 1
    ext ω
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [integral_congr_ae hT, integral_const]
    simp
  · exact variance_sum_fin_two hε
  · have h1 : ∫ ω, |ε ω| * ε ω ^ 2 ∂P = 1 := integral_eq_const <| (habs.and hsq).mono
      fun ω h => by rw [← Real.norm_eq_abs, h.1, h.2, one_mul]
    rw [variance_congr hT]
    norm_num [h1, variance_eq_integral measurable_const.aemeasurable]
  · rw [hlaw, not_le]
    exact ofReal_one_div_four_lt_wassersteinEDist_rademacherMeasure

/-- **Two equal signs, with the full neighbourhoods.** For `X₁ = X₂ = ε` and `N i = {1, 2}` the
independence hypothesis holds vacuously, `T = (X₁ + X₂)² = 4` is constant, and the bound gives
`W₁ ≤ 8 / 2³ = 1` for the Rademacher law `(X₁ + X₂) / 2`. -/
example (hε : HasLaw ε rademacherMeasure P) :
    wassersteinEDist 1 (P.map fun ω => (∑ _i : Fin 2, ε ω) / 2) (gaussianReal 0 1) ≤
      ENNReal.ofReal 1 := by
  have := hε.isProbabilityMeasure
  have hsq := hε.ae_sq_eq_one_of_rademacherMeasure
  have habs := hε.ae_norm_eq_one_of_rademacherMeasure
  -- there is no index outside the full neighbourhood, so the outside family is constant
  have hind : IndepFun ε (fun ω (_ : {j // j ∉ (Finset.univ : Finset (Fin 2))}) => ε ω) P := by
    have : (fun ω (_ : {j // j ∉ (Finset.univ : Finset (Fin 2))}) => ε ω) =
        fun _ j => (j.property (Finset.mem_univ _)).elim := by
      ext ω j
      exact (j.property (Finset.mem_univ _)).elim
    rw [this]
    exact indepFun_const_right _ _
  have hb := wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods (X := fun _ => ε)
    (N := fun _ => Finset.univ) (fun _ => hε.memLp_rademacherMeasure 4)
    (fun _ => hε.integral_rademacherMeasure) (fun _ => hind) two_pos (variance_sum_fin_two hε)
  refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
  have hT : (fun ω => ∑ _i : Fin 2, ε ω * ∑ _j : Fin 2, ε ω) =ᵐ[P] fun _ => 4 :=
    hsq.mono fun ω h => by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linear_combination 4 * h
  have h8 : ∫ ω, |ε ω| * (2 * ε ω) ^ 2 ∂P = 4 := integral_eq_const <|
    (habs.and hsq).mono fun ω h => by rw [mul_pow, ← Real.norm_eq_abs, h.1, h.2]; norm_num
  rw [variance_congr hT]
  norm_num [h8, variance_eq_integral measurable_const.aemeasurable]

end EqualSigns

end TauCeti.Examples.SteinLocalDependence
