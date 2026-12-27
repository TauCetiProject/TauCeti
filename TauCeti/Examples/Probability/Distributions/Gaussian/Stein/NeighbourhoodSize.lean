/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Gaussian.Stein.DependencyGraph
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Normed.Module.RademacherSum.FourthMoment
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Variance

/-!
# Checks for the bound in terms of the largest neighbourhood

For a family `X` with a dependency graph `N` whose neighbourhoods have at most `D` elements, the
bound `TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph` rests on the estimate
`Var T ≤ 4 D³ ∑ᵢ E Xᵢ⁴` for `T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ`
(`TauCeti.Probability.IsDependencyGraph.variance_sum_mul_sum_le`). Here `Var T` is computed
exactly for two kinds of families, and the whole bound is examined for independent summands.

* **Multiples of independent variables.** For independent `Y a` and coefficients `c b`, the family
  `X (a, b) = c b · Y a` has the blocks `{a} × β` as a dependency graph
  (`isDependencyGraph_scaledCopy`), and `Var T = (∑ c b)⁴ ∑ₐ Var(Y a²)`
  (`variance_sum_scaledCopy_mul_sum`).
  * Four copies of a centred Bernoulli variable with mean `1/3`: `Var T = 512/81`, against the
    estimate `2048/27`.
  * Three pairs `(Y a, 2 Y a)` of centred Bernoulli variables with mean `1/10`:
    `Var T = 8748/625`, against the estimate `67014/625`.
  * Blocks of `D` copies of centred Bernoulli variables with mean `1/3`:
    `Var T = (1/3) D³ ∑ᵢ E Xᵢ⁴` for every `D`. So the power `D³` in the estimate is the right one,
    and its constant `4` cannot be replaced by a number below `1/3`
    (`variance_sum_copies_mul_sum`).
* **A star.** For `n` independent signs `ε a`, the family of the `ε a` and their sum has the star
  as a dependency graph (`isDependencyGraph_star`), with `D = n + 1`, and
  `Var T = 18 n (n - 1)` (`variance_sum_star_mul_sum`). For `n = 3` this is `108`, against the
  estimate `6144`.
* **Independent summands**, with the neighbourhoods `{i}` and `D = 1`: the bound is
  `s⁻³ ∑ E|Xᵢ|³ + 4 (√π s²)⁻¹ (∑ E Xᵢ⁴)^(1/2)`. The bound in terms of `Var T`, with
  `T = ∑ Xᵢ²`, gives the same with the smaller constant `√2` in place of `4`.
* **One summand.** The bound is then at least `1 + 4/√π > 3`, while the distance of every
  standardised law from the normal law is at most `1 + √(2/π) < 2`
  (`one_add_four_div_sqrt_pi_le`, `wassersteinEDist_map_div_le`). So the bound carries no
  information for a single summand.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.SteinNeighbourhoodSize

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The square of a variable with a finite fourth moment is square integrable. -/
private theorem memLp_two_sq {X : Ω → ℝ} (hX : MemLp X 4 P) : MemLp (fun ω ↦ X ω ^ 2) 2 P := by
  simpa only [sq, Pi.mul_def] using hX.mul hX (r := 2)

section ScaledCopies

variable {κ β : Type*} {Y : κ → Ω → ℝ} {c : β → ℝ}

/-- The multiples `c b · Y a` of the variables `Y a`, indexed by the pairs `(a, b)`. -/
def scaledCopy (c : β → ℝ) (Y : κ → Ω → ℝ) (i : κ × β) (ω : Ω) : ℝ :=
  c i.2 * Y i.1 ω

/-- Unfolding `scaledCopy`. -/
@[simp] theorem scaledCopy_apply (i : κ × β) (ω : Ω) : scaledCopy c Y i ω = c i.2 * Y i.1 ω :=
  (rfl)

variable [Fintype β]

/-- **The blocks are a dependency graph.** If the `Y a` are independent, then the block `{a} × β`
is a neighbourhood of each `(a, b)`: this is the variable model in which `c b · Y a` reads
`Y a`. -/
theorem isDependencyGraph_scaledCopy [Finite κ] (hm : ∀ a, Measurable (Y a))
    (hY : iIndepFun Y P) :
    IsDependencyGraph P (scaledCopy c Y) fun i ↦ ({i.1} : Finset κ) ×ˢ Finset.univ := by
  classical
  have := Fintype.ofFinite κ
  have h := isDependencyGraph_of_measurable Y hm hY (fun i : κ × β ↦ {i.1}) (scaledCopy c Y)
    fun i ↦ ?_
  · convert h using 2 with i
    ext j
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
      Finset.disjoint_singleton, Finset.mem_insert, Finset.mem_filter, true_and, not_not]
    exact ⟨fun hj ↦ .inr hj.symm, by rintro (rfl | hj) <;> simp_all⟩
  · have h : Measurable[blockSigma Y ↑({i.1} : Finset κ)] fun ω ↦ c i.2 * Y i.1 ω :=
      (measurable_blockSigma_of_mem (Z := Y) (Finset.mem_coe.2
        (Finset.mem_singleton_self i.1))).const_mul (c i.2)
    rwa [blockSigma_def] at h

/-- For multiples of the variables `Y a`, the variable `T` is `(∑ c b)² ∑ₐ Y a²`. -/
theorem sum_scaledCopy_mul_sum [Fintype κ] (ω : Ω) :
    ∑ i, scaledCopy c Y i ω * ∑ j ∈ ({i.1} : Finset κ) ×ˢ Finset.univ, scaledCopy c Y j ω =
      (∑ b, c b) ^ 2 * ∑ a, Y a ω ^ 2 := by
  simp only [scaledCopy_apply, Finset.sum_product, Finset.sum_singleton, Fintype.sum_prod_type,
    ← Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **The variance of `T` for multiples of independent variables** is
`(∑ c b)⁴ ∑ₐ Var(Y a²)`. -/
theorem variance_sum_scaledCopy_mul_sum [Fintype κ] (hY : iIndepFun Y P)
    (h4 : ∀ a, MemLp (Y a) 4 P) :
    variance (fun ω ↦ ∑ i, scaledCopy c Y i ω *
        ∑ j ∈ ({i.1} : Finset κ) ×ˢ Finset.univ, scaledCopy c Y j ω) P =
      (∑ b, c b) ^ 4 * ∑ a, variance (fun ω ↦ Y a ω ^ 2) P := by
  have hsum := IndepFun.variance_sum (s := Finset.univ) (fun a _ ↦ memLp_two_sq (h4 a))
    fun a _ b _ hab ↦
      (hY.indepFun hab).comp (φ := (· ^ 2)) (ψ := (· ^ 2)) (by fun_prop) (by fun_prop)
  simp only [sum_scaledCopy_mul_sum, variance_const_mul, ← hsum]
  rw [← pow_mul]
  congr 2
  ext ω
  simp

end ScaledCopies

section Bernoulli

variable {p : unitInterval} {B : Ω → ℝ}

/-- The mean of a function of a Bernoulli variable. -/
private theorem integral_comp_bernoulli (hB : HasLaw B Ber(1, 0, p) P) (g : ℝ → ℝ) :
    ∫ ω, g (B ω) ∂P = p * g 1 + (1 - p) * g 0 := by
  have h := hB.integral_comp (f := g) (integrable_bernoulliMeasure _ _ _ _).aestronglyMeasurable
  rwa [integral_bernoulliMeasure] at h

/-- The fourth moment of a centred Bernoulli variable. -/
private theorem integral_sub_pow_four_bernoulli (hB : HasLaw B Ber(1, 0, p) P) :
    ∫ ω, (B ω - p) ^ 4 ∂P = p * (1 - p : ℝ) ^ 4 + (1 - p) * (p : ℝ) ^ 4 := by
  rw [integral_comp_bernoulli hB fun x ↦ (x - p) ^ 4]
  ring

/-- The variance of the square of a centred Bernoulli variable. -/
private theorem variance_sub_sq_bernoulli (hB : HasLaw B Ber(1, 0, p) P) :
    variance (fun ω ↦ (B ω - p) ^ 2) P = p * (1 - p) * (1 - 2 * p : ℝ) ^ 2 := by
  have h := hB.variance_comp (f := fun x ↦ (x - p) ^ 2)
    (integrable_bernoulliMeasure _ _ _ _).aemeasurable
  rw [variance_bernoulliMeasure] at h
  refine Eq.trans h ?_
  ring

/-- A centred Bernoulli variable has a finite fourth moment. -/
private theorem memLp_sub_bernoulli (hB : HasLaw B Ber(1, 0, p) P) :
    MemLp (fun ω ↦ B ω - p) 4 P :=
  hB.memLp_comp (f := fun x ↦ x - p) ((integrable_norm_rpow_iff (by fun_prop) (by norm_num)
    (by norm_num)).1 (integrable_bernoulliMeasure _ _ _ _))

/-- **Four copies of one variable.** For four copies of a centred Bernoulli variable with mean
`1/3` and the complete graph, `D = 4`, `Var T = 512/81` and the estimate `4 D³ ∑ E Xᵢ⁴` is
`2048/27`. -/
example (hB : HasLaw B Ber(1, 0, p) P) (hp : (p : ℝ) = 1 / 3) :
    variance (fun ω ↦ ∑ _i : Fin 4, (B ω - p) * ∑ _j : Fin 4, (B ω - p)) P = 512 / 81 ∧
      4 * (4 : ℝ) ^ 3 * ∑ _i : Fin 4, ∫ ω, (B ω - p) ^ 4 ∂P = 2048 / 27 := by
  have hT : (fun ω ↦ ∑ _i : Fin 4, (B ω - p) * ∑ _j : Fin 4, (B ω - p)) =
      fun ω ↦ 16 * (B ω - p) ^ 2 := by
    ext ω
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hT, variance_const_mul, variance_sub_sq_bernoulli hB, integral_sub_pow_four_bernoulli hB, hp]
  norm_num

/-- **Three pairs `(Y a, 2 Y a)`.** For three independent centred Bernoulli variables `Y a` with
mean `1/10` and the family of the `Y a` and `2 Y a`, `D = 2`, `Var T = 8748/625` and the estimate
`4 D³ ∑ E Xᵢ⁴` is `67014/625`. -/
example {A : Fin 3 → Ω → ℝ} (hA : iIndepFun A P) (hlaw : ∀ a, HasLaw (A a) Ber(1, 0, p) P)
    (hp : (p : ℝ) = 1 / 10) :
    letI X := scaledCopy ![1, 2] fun a ω ↦ A a ω - p
    variance (fun ω ↦ ∑ i, X i ω * ∑ j ∈ ({i.1} : Finset (Fin 3)) ×ˢ Finset.univ, X j ω) P =
        8748 / 625 ∧
      4 * (2 : ℝ) ^ 3 * ∑ i, ∫ ω, X i ω ^ 4 ∂P = 67014 / 625 := by
  constructor
  · rw [variance_sum_scaledCopy_mul_sum (Y := fun a ω ↦ A a ω - p)
      (hA.comp (fun _ x ↦ x - p) fun _ ↦ by fun_prop) fun a ↦ memLp_sub_bernoulli (hlaw a)]
    simp only [fun a ↦ variance_sub_sq_bernoulli (hlaw a)]
    norm_num [Fin.sum_univ_succ, hp]
  · simp only [scaledCopy_apply, mul_pow, integral_const_mul,
      fun a ↦ integral_sub_pow_four_bernoulli (hlaw a), Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ, hp]

/-- **The power `D³` is the right one.** For blocks of `D` copies of independent centred Bernoulli
variables with mean `1/3`, every neighbourhood has `D` elements and `Var T = (1/3) D³ ∑ E Xᵢ⁴`.
So `D³` cannot be replaced by a smaller power of `D` in
`TauCeti.Probability.IsDependencyGraph.variance_sum_mul_sum_le`. -/
theorem variance_sum_copies_mul_sum {κ : Type*} [Fintype κ] {A : κ → Ω → ℝ} (hA : iIndepFun A P)
    (hlaw : ∀ a, HasLaw (A a) Ber(1, 0, p) P) (hp : (p : ℝ) = 1 / 3) (D : ℕ) :
    letI X := scaledCopy (fun _ : Fin D ↦ 1) fun a ω ↦ A a ω - p
    variance (fun ω ↦ ∑ i, X i ω * ∑ j ∈ ({i.1} : Finset κ) ×ˢ Finset.univ, X j ω) P =
      1 / 3 * (D : ℝ) ^ 3 * ∑ i, ∫ ω, X i ω ^ 4 ∂P := by
  rw [variance_sum_scaledCopy_mul_sum (Y := fun a ω ↦ A a ω - p)
    (hA.comp (fun _ x ↦ x - p) fun _ ↦ by fun_prop) fun a ↦ memLp_sub_bernoulli (hlaw a)]
  simp only [scaledCopy_apply, one_mul, fun a ↦ variance_sub_sq_bernoulli (hlaw a),
    fun a ↦ integral_sub_pow_four_bernoulli (hlaw a), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hp]
  push_cast
  ring

end Bernoulli

section Star

variable {κ : Type*} [Fintype κ] {ε : κ → Ω → ℝ}

/-- The star over the variables `ε a`: the centre `none` carries their sum and the leaf `some a`
carries `ε a`. -/
def starFamily (ε : κ → Ω → ℝ) (i : Option κ) (ω : Ω) : ℝ :=
  i.elim (∑ a, ε a ω) (ε · ω)

@[simp] theorem starFamily_none (ω : Ω) : starFamily ε none ω = ∑ a, ε a ω := (rfl)

@[simp] theorem starFamily_some (a : κ) (ω : Ω) : starFamily ε (some a) ω = ε a ω := (rfl)

/-- The neighbourhoods of the star: every index is a neighbour of the centre, and a leaf has
itself and the centre as neighbours. -/
def starNeighbourhood [DecidableEq κ] (i : Option κ) : Finset (Option κ) :=
  i.elim Finset.univ fun a ↦ {none, some a}

@[simp] theorem starNeighbourhood_none [DecidableEq κ] :
    starNeighbourhood (none : Option κ) = Finset.univ := (rfl)

@[simp] theorem starNeighbourhood_some [DecidableEq κ] (a : κ) :
    starNeighbourhood (some a) = {none, some a} := (rfl)

/-- The neighbourhoods of the star have at most `n + 1` elements, for `n` leaves. -/
theorem card_starNeighbourhood_le [DecidableEq κ] (i : Option κ) :
    (starNeighbourhood i).card ≤ Fintype.card κ + 1 := by
  simpa using Finset.card_le_univ (starNeighbourhood i)

/-- **The star is a dependency graph** of independent variables and their sum. In the variable
model the sum reads every variable, and a leaf reads its own. -/
theorem isDependencyGraph_star [DecidableEq κ] (hm : ∀ a, Measurable (ε a)) (hε : iIndepFun ε P) :
    IsDependencyGraph P (starFamily ε) starNeighbourhood := by
  let vbl : Option κ → Finset κ := fun i ↦ i.elim Finset.univ ({·})
  have h := isDependencyGraph_of_measurable ε hm hε vbl (starFamily ε) fun i ↦ ?_
  · convert h using 1
    ext i j
    rcases i with _ | a <;> rcases j with _ | b <;>
      simp [vbl, eq_comm, Finset.disjoint_left]
  · have hS : Measurable[blockSigma ε ↑(vbl i)] fun ω ↦ starFamily ε i ω := by
      rcases i with _ | a
      · simp only [starFamily_none]
        exact Finset.measurable_fun_sum _ fun a _ ↦ measurable_blockSigma_of_mem (Z := ε)
          (Finset.mem_coe.2 (Finset.mem_univ a))
      · exact measurable_blockSigma_of_mem (Z := ε)
          (Finset.mem_coe.2 (Finset.mem_singleton_self a))
    rwa [blockSigma_def] at hS

/-- The second and fourth moments of a sum of `n` independent signs: `E S² = n` and
`E S⁴ = 3 n² - 2 n`. -/
private theorem integral_sum_sq_and_pow_four (hε : iIndepFun ε P)
    (hlaw : ∀ a, HasLaw (ε a) rademacherMeasure P) :
    ∫ ω, (∑ a, ε a ω) ^ 2 ∂P = Fintype.card κ ∧
      ∫ ω, (∑ a, ε a ω) ^ 4 ∂P = 3 * (Fintype.card κ : ℝ) ^ 2 - 2 * Fintype.card κ := by
  classical
  have := hε.isProbabilityMeasure
  have hS (q : ℝ≥0∞) : MemLp (fun ω ↦ ∑ a, ε a ω) q P :=
    memLp_finsetSum _ fun a _ ↦ (hlaw a).memLp_rademacherMeasure q
  constructor
  · rw [integral_sq_sum_of_pairwise_integral_mul_eq_zero
      (fun a _ ↦ (hlaw a).memLp_rademacherMeasure 2) fun a _ b _ hab ↦ by
        simpa [hab] using (HasKWiseIndepSigns.of_iIndepFun hε hlaw 2).integral_mul le_rfl a b]
    simp [(hlaw _).integral_pow_rademacherMeasure]
  · have h := hε.eLpNorm_sum_smul_eq_ofReal_rademacherMoment hlaw four_pos fun _ ↦ (1 : ℝ)
    simp only [smul_eq_mul, mul_one, ENNReal.ofReal_ofNat] at h
    rw [(hS 4).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (rademacherMoment_nonneg _ _)] at h
    have h' := rademacherMoment_four_const_pow (ι := κ) (1 : ℝ)
    rw [← h, ← rpow_natCast, ← rpow_mul (by positivity)] at h'
    simpa [(by decide : Even 4).pow_abs] using h'

/-- **The variance of `T` for the star** of `n` independent signs is `18 n (n - 1)`: almost surely
`T = 3 S² + n` for the sum `S` of the signs, and `Var(S²) = 2 n (n - 1)`. -/
theorem variance_sum_star_mul_sum [DecidableEq κ] (hε : iIndepFun ε P)
    (hlaw : ∀ a, HasLaw (ε a) rademacherMeasure P) :
    variance (fun ω ↦ ∑ i, starFamily ε i ω * ∑ j ∈ starNeighbourhood i, starFamily ε j ω) P =
      18 * Fintype.card κ * (Fintype.card κ - 1) := by
  have := hε.isProbabilityMeasure
  have hT : (fun ω ↦ ∑ i, starFamily ε i ω * ∑ j ∈ starNeighbourhood i, starFamily ε j ω) =ᵐ[P]
      fun ω ↦ Fintype.card κ + 3 * (∑ a, ε a ω) ^ 2 := by
    filter_upwards [ae_all_iff.2 fun a ↦ (hlaw a).ae_sq_eq_one_of_rademacherMeasure] with ω h
    simp only [Fintype.sum_option, starFamily_none, starFamily_some, starNeighbourhood_none,
      starNeighbourhood_some, Finset.sum_pair (Option.some_ne_none _).symm, mul_add, ← sq, h,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  have hS : MemLp (fun ω ↦ ∑ a, ε a ω) 4 P :=
    memLp_finsetSum _ fun a _ ↦ (hlaw a).memLp_rademacherMeasure 4
  have hS2 := memLp_two_sq hS
  obtain ⟨h2, h4⟩ := integral_sum_sq_and_pow_four hε hlaw
  rw [variance_congr hT, variance_const_add (hS2.aestronglyMeasurable.const_mul 3),
    variance_const_mul, variance_eq_sub hS2]
  simp only [Pi.pow_apply, ← pow_mul, Nat.reduceMul, h2, h4]
  ring

/-- The fourth moments of the star of `n` independent signs add up to `3 n² - n`. -/
theorem sum_integral_star_pow_four (hε : iIndepFun ε P)
    (hlaw : ∀ a, HasLaw (ε a) rademacherMeasure P) :
    ∑ i, ∫ ω, starFamily ε i ω ^ 4 ∂P = 3 * (Fintype.card κ : ℝ) ^ 2 - Fintype.card κ := by
  simp only [Fintype.sum_option, starFamily_none, starFamily_some,
    (integral_sum_sq_and_pow_four hε hlaw).2, (hlaw _).integral_pow_rademacherMeasure,
    (by decide : Even 4), ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- **The star with three leaves.** Here `D = 4`, `Var T = 108` and the estimate `4 D³ ∑ E Xᵢ⁴` is
`6144`. -/
example {ε : Fin 3 → Ω → ℝ} (hε : iIndepFun ε P) (hlaw : ∀ a, HasLaw (ε a) rademacherMeasure P) :
    variance (fun ω ↦ ∑ i, starFamily ε i ω * ∑ j ∈ starNeighbourhood i, starFamily ε j ω) P = 108 ∧
      4 * (4 : ℝ) ^ 3 * ∑ i, ∫ ω, starFamily ε i ω ^ 4 ∂P = 6144 := by
  rw [variance_sum_star_mul_sum hε hlaw, sum_integral_star_pow_four hε hlaw]
  norm_num

end Star

section Independent

variable {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} {s : ℝ}

/-- **Independent summands.** With the neighbourhoods `{i}` and `D = 1`, the dependency-graph bound
is `s⁻³ ∑ E|Xᵢ|³ + 4 (√π s²)⁻¹ (∑ E Xᵢ⁴)^(1/2)`. -/
example (hind : iIndepFun X P) (hX : ∀ i, MemLp (X i) 4 P) (hc : ∀ i, P[X i] = 0) (hs : 0 < s)
    (hvar : variance (fun ω ↦ ∑ i, X i ω) P = s ^ 2) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ i, X i ω) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / s ^ 3 +
        4 / (√π * s ^ 2) * √(∑ i, ∫ ω, X i ω ^ 4 ∂P)) := by
  have := hind.isProbabilityMeasure
  have h := wassersteinEDist_le_of_isDependencyGraph
    (hind.isDependencyGraph_singleton fun i ↦ (hX i).aestronglyMeasurable.aemeasurable) hX hc hs
    hvar (D := 1) fun i ↦ (Finset.card_singleton i).le
  simpa [div_mul_eq_mul_div, div_eq_inv_mul] using h

/-- **Independent summands, through `Var T`.** With the neighbourhoods `{i}`, `T = ∑ Xᵢ²` has
`Var T = ∑ Var(Xᵢ²) ≤ ∑ E Xᵢ⁴`, so the bound in terms of `Var T` gives the bound of the
dependency graph with the constant `√(2/π)` in place of `4/√π`. -/
theorem wassersteinEDist_map_sum_le_of_iIndepFun (hind : iIndepFun X P)
    (hX : ∀ i, MemLp (X i) 4 P) (hc : ∀ i, P[X i] = 0) (hs : 0 < s)
    (hvar : variance (fun ω ↦ ∑ i, X i ω) P = s ^ 2) :
    wassersteinEDist 1 (P.map fun ω ↦ (∑ i, X i ω) / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal ((∑ i, ∫ ω, |X i ω| ^ 3 ∂P) / s ^ 3 +
        √(2 / π) * √(∑ i, ∫ ω, X i ω ^ 4 ∂P) / s ^ 2) := by
  have := hind.isProbabilityMeasure
  have h2 (i : ι) := memLp_two_sq (hX i)
  have hT : variance (fun ω ↦ ∑ i, X i ω * ∑ j ∈ ({i} : Finset ι), X j ω) P ≤
      ∑ i, ∫ ω, X i ω ^ 4 ∂P := by
    have hsum := IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ h2 i) fun i _ j _ hij ↦
      (hind.indepFun hij).comp (φ := (· ^ 2)) (ψ := (· ^ 2)) (by fun_prop) (by fun_prop)
    have hfun : (fun ω ↦ ∑ i, X i ω * ∑ j ∈ ({i} : Finset ι), X j ω) =
        ∑ i, fun ω ↦ X i ω ^ 2 := by
      ext ω
      simp [sq]
    rw [hfun]
    refine hsum.trans_le (Finset.sum_le_sum fun i _ ↦ ?_)
    simpa [← pow_mul] using variance_le_expectation_sq (h2 i).aestronglyMeasurable
  refine (wassersteinEDist_map_sum_le_of_dependencyNeighbourhoods (N := fun i ↦ {i}) hX hc
    (hind.isDependencyGraph_singleton fun i ↦
      (hX i).aestronglyMeasurable.aemeasurable).indepFun_compl hs hvar).trans
        (ENNReal.ofReal_le_ofReal ?_)
  have h3 (i : ι) (ω : Ω) : |X i ω| * (∑ j ∈ ({i} : Finset ι), X j ω) ^ 2 = |X i ω| ^ 3 := by
    rw [Finset.sum_singleton, ← sq_abs]
    ring
  simp only [h3]
  gcongr

end Independent

section OneSummand

/-- **One summand: the distance.** If `X` is centred with variance `s² > 0`, then the law of `X / s`
is within `E|X| / s + E|Z| ≤ 1 + √(2/π)` of the standard normal law in `W₁`, for a standard normal
variable `Z`. -/
theorem wassersteinEDist_map_div_le [IsProbabilityMeasure P] {X : Ω → ℝ} {s : ℝ}
    (hX : MemLp X 2 P) (hc : P[X] = 0) (hs : 0 < s) (hvar : variance X P = s ^ 2) :
    wassersteinEDist 1 (P.map fun ω ↦ X ω / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal (1 + √(2 / π)) := by
  have hXs : AEMeasurable (fun ω ↦ X ω / s) P := hX.aestronglyMeasurable.aemeasurable.div_const s
  have : IsProbabilityMeasure (P.map fun ω ↦ X ω / s) :=
    (Measure.isProbabilityMeasure_map_iff hXs).2 inferInstance
  have hint : Integrable (fun ω ↦ |X ω / s|) P :=
    ((hX.integrable one_le_two).div_const s).abs
  have habs : ∫ ω, |X ω / s| ∂P ≤ 1 := by
    have h := integral_abs_sub_integral_le_sqrt_variance hX
    rw [hc, hvar, sqrt_sq hs.le] at h
    simp only [sub_zero] at h
    simpa only [abs_div, abs_of_pos hs, integral_div] using (div_le_one hs).2 h
  have h0 : wassersteinEDist 1 (P.map fun ω ↦ X ω / s) (Measure.dirac 0) ≤ ENNReal.ofReal 1 := by
    rw [wassersteinEDist_dirac_right measurable_edist, eLpNorm_one_eq_lintegral_eNorm
      (measurable_edist_left (x := (0 : ℝ))).aestronglyMeasurable,
      lintegral_map' (by fun_prop) hXs]
    refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal habs)
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun ω ↦ abs_nonneg _)]
    exact lintegral_congr fun ω ↦ by simp [edist_dist, abs_div]
  refine (wassersteinEDist_triangle measurable_edist le_rfl _ (Measure.dirac 0) _).trans ?_
  rw [ENNReal.ofReal_add zero_le_one (sqrt_nonneg _), wassersteinEDist_dirac_gaussianReal]
  simpa using add_le_add_left h0 (ENNReal.ofReal √(2 / π))

/-- **One summand: the bound.** For a centred variable `X` with a finite fourth moment and variance
`s² > 0`, the dependency-graph bound for the single summand `X` is at least `1 + 4/√π`, since
`E|X|³ ≥ s³` and `E X⁴ ≥ s⁴`. -/
theorem one_add_four_div_sqrt_pi_le [IsProbabilityMeasure P] {X : Ω → ℝ} {s : ℝ}
    (hX : MemLp X 4 P) (hc : P[X] = 0) (hs : 0 < s) (hvar : variance X P = s ^ 2) :
    1 + 4 / √π ≤ (∫ ω, |X ω| ^ 3 ∂P) / s ^ 3 + 4 / (√π * s ^ 2) * √(∫ ω, X ω ^ 4 ∂P) := by
  have h2 : ∫ ω, X ω ^ 2 ∂P = s ^ 2 := by
    rw [← hvar, variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable hc]
  have hi2 : Integrable (fun ω ↦ X ω ^ 2) P := (hX.mono_exponent (by norm_num)).integrable_sq
  have hi3 : Integrable (fun ω ↦ |X ω| ^ 3) P := by
    simpa using (hX.mono_exponent (p := 3) (by norm_num)).integrable_norm_pow' (p := 3)
  have hi4 : Integrable (fun ω ↦ X ω ^ 4) P := by
    simpa [(by decide : Even 4).pow_abs] using hX.integrable_norm_pow' (p := 4)
  -- `|x|³ ≥ (3 s x² - s³) / 2`, by `(|x| - s)² (2 |x| + s) ≥ 0`
  have h3 : s ^ 3 ≤ ∫ ω, |X ω| ^ 3 ∂P := by
    calc s ^ 3 = ∫ ω, (3 * s / 2 * X ω ^ 2 - s ^ 3 / 2) ∂P := by
          rw [integral_sub (hi2.const_mul _) (integrable_const _), integral_const_mul, h2]
          simp only [integral_const, probReal_univ, one_smul]
          ring
      _ ≤ _ := integral_mono ((hi2.const_mul _).sub (integrable_const _)) hi3 fun ω ↦ by
          have h := mul_nonneg (sq_nonneg (|X ω| - s))
            (by positivity : 0 ≤ 2 * |X ω| + s)
          simp only [← sq_abs (X ω)]
          linarith
  -- `x⁴ ≥ 2 s² x² - s⁴`
  have h4 : (s ^ 2) ^ 2 ≤ ∫ ω, X ω ^ 4 ∂P := by
    calc (s ^ 2) ^ 2 = ∫ ω, (2 * s ^ 2 * X ω ^ 2 - (s ^ 2) ^ 2) ∂P := by
          rw [integral_sub (hi2.const_mul _) (integrable_const _), integral_const_mul, h2]
          simp only [integral_const, probReal_univ, one_smul]
          ring
      _ ≤ _ := integral_mono ((hi2.const_mul _).sub (integrable_const _)) hi4 fun ω ↦ by
          linarith [sq_nonneg (X ω ^ 2 - s ^ 2)]
  refine add_le_add ((one_le_div (by positivity)).2 h3) ?_
  calc 4 / √π = 4 / (√π * s ^ 2) * s ^ 2 := by field_simp
    _ ≤ _ := by gcongr; exact le_sqrt_of_sq_le h4

/-- The distance of a standardised law from the normal law is below `2`, while the
dependency-graph bound for one summand is above `3`. -/
example : 1 + √(2 / π) < 2 ∧ 3 < 1 + 4 / √π := by
  have hπ : √π < 2 := (sqrt_lt' two_pos).2 (by linarith [pi_lt_d2])
  constructor
  · have h : √(2 / π) < 1 := (sqrt_lt' one_pos).2 (by
      rw [one_pow, div_lt_one pi_pos]
      linarith [pi_gt_d2])
    linarith
  · have h : 2 < 4 / √π := by
      rw [lt_div_iff₀ (sqrt_pos.2 pi_pos)]
      linarith
    linarith

end OneSummand

end TauCeti.Examples.SteinNeighbourhoodSize
