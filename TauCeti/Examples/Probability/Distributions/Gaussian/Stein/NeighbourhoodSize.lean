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
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Real
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Stein.IndependentSum
import TauCeti.Probability.Distributions.Rademacher.FourthMoment
import TauCeti.Probability.Distributions.Rademacher.SecondMoment
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Moments.Covariance.Sum

/-!
# Checks for the bound in terms of the largest neighbourhood

For a family `X` with a dependency graph `N` whose neighbourhoods have at most `D` elements, the
bound `TauCeti.Probability.wassersteinEDist_le_of_isDependencyGraph` rests on the estimate
`Var T ≤ 4 D³ ∑ᵢ E Xᵢ⁴` for `T = ∑ᵢ Xᵢ ∑_{j ∈ N i} Xⱼ`
(`TauCeti.Probability.IsDependencyGraph.variance_sum_mul_sum_le`). Here `Var T` is computed
exactly for two kinds of families, and the whole bound is examined for independent summands.

* **Multiples of independent variables.** For independent variables `Y a` and coefficients `c b`,
  the family `X (a, b) = c b · Y a` has the blocks `{a} × β` as a dependency graph
  (`isDependencyGraph_scaledCopy`), and `Var T = (∑ c b)⁴ ∑ₐ Var(Y a²)`
  (`variance_sum_scaledCopy_mul_sum`).
  * Four copies of a centred Bernoulli variable with success probability `1/3`:
    `Var T = 512/81`, against the estimate `2048/27`.
  * Three pairs `(Y a, 2 Y a)` of centred Bernoulli variables with success probability
    `1/10`: `Var T = 8748/625`, against the estimate `67014/625`.
  * Blocks of `D` copies of centred Bernoulli variables with success probability `1/3`:
    `Var T = (1/3) D³ ∑ᵢ E Xᵢ⁴` for every `D`. So the power `D³` in the estimate is the right one,
    and its constant `4` cannot be replaced by a number below `1/3`
    (`variance_sum_copies_mul_sum`).
* **A star.** For `n` independent signs `ε a`, the family of the `ε a` and their sum has the star
  as a dependency graph (`isDependencyGraph_star`), with `D = n + 1`, and
  `Var T = 18 n (n - 1)` (`variance_sum_star_mul_sum`). For `n = 3` this is `108`, against the
  estimate `6144`.
* **Independent summands**, with the neighbourhoods `{i}` and `D = 1`: the bound is
  `s⁻³ ∑ E|Xᵢ|³ + 4 (√π s²)⁻¹ (∑ E Xᵢ⁴)^(1/2)`. The bound in terms of `Var T`, with
  `T = ∑ Xᵢ²`, gives the same with the smaller constant `√2` in place of `4`
  (`TauCeti.Probability.wassersteinEDist_map_sum_div_le_of_iIndepFun`).
* **One summand.** The bound is then at least `1 + 4/√π > 3` (`one_add_four_div_sqrt_pi_le`), while
  the distance of every standardised law from the normal law is at most `1 + √(2/π) < 2`, by
  `TauCeti.wassersteinEDist_map_gaussianReal_integral_le`. So the bound carries no information for a
  single summand.

## References

* N. Ross, *Fundamentals of Stein's method*, Probability Surveys 8 (2011), 210–293, Theorem 3.5:
  the bound in terms of the largest neighbourhood, p. 12. Ross states it with the constant `√26` in
  place of `4`, for neighbourhoods such that each `Xᵢ` is independent of the variables outside its
  own (Definition 3.1). The bound examined here assumes a dependency graph instead: any two
  subfamilies with no index of one in the neighbourhood of an index of the other are independent,
  which is what Ross's proof uses.
-/

public section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal

namespace TauCeti.Examples.SteinNeighbourhoodSize

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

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
theorem isDependencyGraph_scaledCopy [Finite κ] (hm : ∀ a, AEMeasurable (Y a) P)
    (hY : iIndepFun Y P) :
    IsDependencyGraph P (scaledCopy c Y) fun i ↦ ({i.1} : Finset κ) ×ˢ Finset.univ := by
  classical
  have := Fintype.ofFinite κ
  -- the variable model for measurable representatives `Z a` of the variables
  let Z : κ → Ω → ℝ := fun a ↦ (hm a).mk (Y a)
  have hZ : iIndepFun Z P := (iIndepFun_congr fun a ↦ (hm a).ae_eq_mk).1 hY
  refine IsDependencyGraph.congr (X := scaledCopy c Z) ?_ fun i ↦
    (hm i.1).ae_eq_mk.symm.mono fun ω hω ↦ congrArg (c i.2 * ·) hω
  have h := isDependencyGraph_of_measurable Z (fun a ↦ (hm a).measurable_mk) hZ
    (fun i : κ × β ↦ {i.1}) (scaledCopy c Z) fun i ↦ ?_
  · convert h using 2 with i
    ext j
    simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true,
      Finset.disjoint_singleton, Finset.mem_insert, Finset.mem_filter, true_and, not_not]
    exact ⟨fun hj ↦ .inr hj.symm, by rintro (rfl | hj) <;> simp_all⟩
  · have h : Measurable[blockSigma Z ↑({i.1} : Finset κ)] fun ω ↦ c i.2 * Z i.1 ω :=
      (measurable_blockSigma_of_mem (Z := Z) (Finset.mem_coe.2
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
`(∑ c b)⁴ ∑ₐ Var(Y a²)`. Pairwise independence of the `Y a` suffices. -/
theorem variance_sum_scaledCopy_mul_sum [Fintype κ]
    (hY : Pairwise fun a b ↦ IndepFun (Y a) (Y b) P)
    (h4 : ∀ a, MemLp (Y a) 4 P) :
    variance (fun ω ↦ ∑ i, scaledCopy c Y i ω *
        ∑ j ∈ ({i.1} : Finset κ) ×ˢ Finset.univ, scaledCopy c Y j ω) P =
      (∑ b, c b) ^ 4 * ∑ a, variance (fun ω ↦ Y a ω ^ 2) P := by
  simp only [sum_scaledCopy_mul_sum, variance_const_mul]
  rw [variance_sum_sq_of_pairwise_indepFun (fun a _ ↦ h4 a) (hY.set_pairwise _), ← pow_mul]

end ScaledCopies

section Bernoulli

variable {p : unitInterval} {B : Ω → ℝ}

/-- **Four copies of one variable.** For four copies of a centred Bernoulli variable with
success probability `1/3` and the complete graph, `D = 4`, `Var T = 512/81` and the estimate
`4 D³ ∑ E Xᵢ⁴` is `2048/27`. -/
example (hB : HasLaw B Ber(1, 0, p) P) (hp : (p : ℝ) = 1 / 3) :
    variance (fun ω ↦ ∑ _i : Fin 4, (B ω - p) * ∑ _j : Fin 4, (B ω - p)) P = 512 / 81 ∧
      4 * (4 : ℝ) ^ 3 * ∑ _i : Fin 4, ∫ ω, (B ω - p) ^ 4 ∂P = 2048 / 27 := by
  have hT : (fun ω ↦ ∑ _i : Fin 4, (B ω - p) * ∑ _j : Fin 4, (B ω - p)) =
      fun ω ↦ 16 * (B ω - p) ^ 2 := by
    ext ω
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hT, variance_const_mul, hB.variance_comp_bernoulliMeasure fun x ↦ (x - p) ^ 2,
    hB.integral_comp_bernoulliMeasure fun x ↦ (x - p) ^ 4, hp]
  norm_num

/-- **Three pairs `(Y a, 2 Y a)`.** For three independent centred Bernoulli variables `Y a` with
success probability `1/10` and the family of the `Y a` and `2 Y a`, `D = 2`, `Var T = 8748/625` and
the estimate `4 D³ ∑ E Xᵢ⁴` is `67014/625`. -/
example {A : Fin 3 → Ω → ℝ} (hA : Pairwise fun a b ↦ IndepFun (A a) (A b) P)
    (hlaw : ∀ a, HasLaw (A a) Ber(1, 0, p) P)
    (hp : (p : ℝ) = 1 / 10) :
    letI X := scaledCopy ![1, 2] fun a ω ↦ A a ω - p
    variance (fun ω ↦ ∑ i, X i ω * ∑ j ∈ ({i.1} : Finset (Fin 3)) ×ˢ Finset.univ, X j ω) P =
        8748 / 625 ∧
      4 * (2 : ℝ) ^ 3 * ∑ i, ∫ ω, X i ω ^ 4 ∂P = 67014 / 625 := by
  constructor
  · rw [variance_sum_scaledCopy_mul_sum (Y := fun a ω ↦ A a ω - p)
      (fun _ _ hab ↦ (hA hab).comp (φ := (· - (p : ℝ))) (ψ := (· - (p : ℝ))) (by fun_prop)
        (by fun_prop)) fun a ↦ (hlaw a).memLp_comp_bernoulliMeasure (· - (p : ℝ)) 4]
    simp only [fun a ↦ (hlaw a).variance_comp_bernoulliMeasure fun x ↦ (x - p) ^ 2]
    norm_num [Fin.sum_univ_succ, hp]
  · simp only [scaledCopy_apply, mul_pow, integral_const_mul,
      fun a ↦ (hlaw a).integral_comp_bernoulliMeasure fun x ↦ (x - p) ^ 4, Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_succ, hp]

/-- **The power `D³` is the right one.** For blocks of `D` copies of pairwise independent centred
Bernoulli variables with success probability `1/3`, every neighbourhood has `D` elements and
`Var T = (1/3) D³ ∑ E Xᵢ⁴`. So `D³` cannot be replaced by a smaller power of `D` in
`TauCeti.Probability.IsDependencyGraph.variance_sum_mul_sum_le`. -/
theorem variance_sum_copies_mul_sum {κ : Type*} [Fintype κ] {A : κ → Ω → ℝ}
    (hA : Pairwise fun a b ↦ IndepFun (A a) (A b) P)
    (hlaw : ∀ a, HasLaw (A a) Ber(1, 0, p) P) (hp : (p : ℝ) = 1 / 3) (D : ℕ) :
    letI X := scaledCopy (fun _ : Fin D ↦ 1) fun a ω ↦ A a ω - p
    variance (fun ω ↦ ∑ i, X i ω * ∑ j ∈ ({i.1} : Finset κ) ×ˢ Finset.univ, X j ω) P =
      1 / 3 * (D : ℝ) ^ 3 * ∑ i, ∫ ω, X i ω ^ 4 ∂P := by
  rw [variance_sum_scaledCopy_mul_sum (Y := fun a ω ↦ A a ω - p)
    (fun _ _ hab ↦ (hA hab).comp (φ := (· - (p : ℝ))) (ψ := (· - (p : ℝ))) (by fun_prop)
      (by fun_prop)) fun a ↦ (hlaw a).memLp_comp_bernoulliMeasure (· - (p : ℝ)) 4]
  simp only [scaledCopy_apply, one_mul,
    fun a ↦ (hlaw a).variance_comp_bernoulliMeasure fun x ↦ (x - p) ^ 2,
    fun a ↦ (hlaw a).integral_comp_bernoulliMeasure fun x ↦ (x - p) ^ 4, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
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

/-- Two indices of the star are neighbours when one of them is the centre or they are equal. -/
@[simp] theorem mem_starNeighbourhood [DecidableEq κ] {i j : Option κ} :
    j ∈ starNeighbourhood i ↔ i = none ∨ j = none ∨ j = i := by
  cases i <;> simp

/-- The neighbourhoods of the star have at most `n + 1` elements, for `n` leaves. -/
theorem card_starNeighbourhood_le [DecidableEq κ] (i : Option κ) :
    (starNeighbourhood i).card ≤ Fintype.card κ + 1 := by
  simpa using Finset.card_le_univ (starNeighbourhood i)

/-- **The star is a dependency graph** of independent variables and their sum. In the variable
model the sum reads every variable, and a leaf reads its own. -/
theorem isDependencyGraph_star [DecidableEq κ] (hm : ∀ a, AEMeasurable (ε a) P)
    (hε : iIndepFun ε P) : IsDependencyGraph P (starFamily ε) starNeighbourhood := by
  -- the variable model for measurable representatives `Z a` of the variables
  let Z : κ → Ω → ℝ := fun a ↦ (hm a).mk (ε a)
  have hZ : iIndepFun Z P := (iIndepFun_congr fun a ↦ (hm a).ae_eq_mk).1 hε
  have hZε (i : Option κ) : starFamily Z i =ᵐ[P] starFamily ε i := by
    filter_upwards [ae_all_iff.2 fun a ↦ (hm a).ae_eq_mk] with ω h
    cases i <;> simp [Z, h]
  refine IsDependencyGraph.congr ?_ hZε
  let vbl : Option κ → Finset κ := fun i ↦ i.elim Finset.univ ({·})
  have h := isDependencyGraph_of_measurable Z (fun a ↦ (hm a).measurable_mk) hZ vbl
    (starFamily Z) fun i ↦ ?_
  · convert h using 1
    ext i j
    rcases i with _ | a <;> rcases j with _ | b <;>
      simp [vbl, eq_comm, Finset.disjoint_left]
  · have hS : Measurable[blockSigma Z ↑(vbl i)] fun ω ↦ starFamily Z i ω := by
      rcases i with _ | a
      · simp only [starFamily_none]
        exact Finset.measurable_fun_sum _ fun a _ ↦ measurable_blockSigma_of_mem (Z := Z)
          (Finset.mem_coe.2 (Finset.mem_univ a))
      · exact measurable_blockSigma_of_mem (Z := Z)
          (Finset.mem_coe.2 (Finset.mem_singleton_self a))
    rwa [blockSigma_def] at hS

/-- The fourth moment of a sum of `n` independent signs: `E S⁴ = 3 n² - 2 n`. -/
private theorem integral_sum_pow_four (hε : iIndepFun ε P)
    (hlaw : ∀ a, HasLaw (ε a) rademacherMeasure P) :
    ∫ ω, (∑ a, ε a ω) ^ 4 ∂P = 3 * (Fintype.card κ : ℝ) ^ 2 - 2 * Fintype.card κ := by
  simpa using hε.integral_sum_mul_pow_four_rademacherMeasure hlaw fun _ ↦ 1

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
  have hS2 : MemLp (fun ω ↦ (∑ a, ε a ω) ^ 2) 2 P := by
    have h := hS.norm_sq (q := 4)
    norm_num at h
    simpa using h
  have h2 : ∫ ω, (∑ a, ε a ω) ^ 2 ∂P = Fintype.card κ := by
    simpa using integral_norm_sum_smul_sq_eq_sum_norm_sq (s := Finset.univ)
      (fun _ _ _ _ hab ↦ hε.indepFun hab) (fun a _ ↦ hlaw a) fun _ ↦ (1 : ℝ)
  rw [variance_congr hT, variance_const_add (hS2.aestronglyMeasurable.const_mul 3),
    variance_const_mul, variance_eq_sub hS2]
  simp only [Pi.pow_apply, ← pow_mul, Nat.reduceMul, h2, integral_sum_pow_four hε hlaw]
  ring

/-- The fourth moments of the star of `n` independent signs add up to `3 n² - n`. -/
theorem sum_integral_star_pow_four (hε : iIndepFun ε P)
    (hlaw : ∀ a, HasLaw (ε a) rademacherMeasure P) :
    ∑ i, ∫ ω, starFamily ε i ω ^ 4 ∂P = 3 * (Fintype.card κ : ℝ) ^ 2 - Fintype.card κ := by
  simp only [Fintype.sum_option, starFamily_none, starFamily_some,
    integral_sum_pow_four hε hlaw, (hlaw _).integral_pow_rademacherMeasure,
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

/-- **Independent summands, through `Var T`.** The bound in terms of `Var T` has the constant
`√(2/π)` in place of `4/√π`, so it is at most the bound of the dependency graph. -/
example (A : ℝ) : √(2 / π) * √A / s ^ 2 ≤ 4 / (√π * s ^ 2) * √A := by
  have h : √(2 / π) ≤ 4 / √π := by
    rw [sqrt_div zero_le_two]
    gcongr
    exact (sqrt_le_left (by norm_num)).2 (by norm_num)
  calc √(2 / π) * √A / s ^ 2 ≤ 4 / √π * √A / s ^ 2 := by gcongr
    _ = _ := by ring

end Independent

section OneSummand

/-- **One summand: the distance.** If `X` is centred with variance `s² > 0`, then the law of `X / s`
is within `1 + √(2/π)` of the standard normal law in `W₁`. -/
example [IsProbabilityMeasure P] {X : Ω → ℝ} {s : ℝ} (hX : MemLp X 2 P) (hc : P[X] = 0)
    (hs : 0 < s) (hvar : variance X P = s ^ 2) :
    wassersteinEDist 1 (P.map fun ω ↦ X ω / s) (gaussianReal 0 1) ≤
      ENNReal.ofReal (1 + √(2 / π)) := by
  have hXs : MemLp (fun ω ↦ X ω / s) 2 P := by simpa only [div_eq_mul_inv] using hX.mul_const s⁻¹
  have h := wassersteinEDist_map_gaussianReal_integral_le hXs 1
  have hv : variance (fun ω ↦ X ω / s) P = 1 := by
    simp only [div_eq_inv_mul, variance_const_mul, hvar]
    field_simp
  simpa [hv, integral_div, hc] using h

/-- **One summand: the bound.** For a centred variable `X` with a finite fourth moment and variance
`s² > 0`, the dependency-graph bound for the single summand `X` is at least `1 + 4/√π`, since
`E|X|³ ≥ s³` and `E X⁴ ≥ s⁴`. -/
theorem one_add_four_div_sqrt_pi_le [IsProbabilityMeasure P] {X : Ω → ℝ} {s : ℝ}
    (hX : MemLp X 4 P) (hc : P[X] = 0) (hs : 0 < s) (hvar : variance X P = s ^ 2) :
    1 + 4 / √π ≤ (∫ ω, |X ω| ^ 3 ∂P) / s ^ 3 + 4 / (√π * s ^ 2) * √(∫ ω, X ω ^ 4 ∂P) := by
  have h2 : ∫ ω, X ω ^ 2 ∂P = s ^ 2 := by
    rw [← hvar, variance_of_integral_eq_zero hX.aestronglyMeasurable.aemeasurable hc]
  -- the `L²` norm of `X` is `s`, and it is at most the `L³` and the `L⁴` norm
  have hs2 : lpNorm X 2 P = s := by
    rw [lpNorm_two_eq_sqrt_integral_norm_sq hX.aestronglyMeasurable]
    simp only [norm_eq_abs, sq_abs, h2, sqrt_sq hs.le]
  have h3 : s ^ 3 ≤ ∫ ω, |X ω| ^ 3 ∂P := by
    have h := lpNorm_natCast_pow_eq_integral_norm_pow hX.aestronglyMeasurable three_ne_zero
    simp only [norm_eq_abs, Nat.cast_ofNat] at h
    rw [← h, ← hs2]
    exact pow_le_pow_left₀ lpNorm_nonneg (lpNorm_le_lpNorm_of_exponent_le (by norm_num)
      (hX.mono_exponent (by norm_num))) 3
  have h4 : (s ^ 2) ^ 2 ≤ ∫ ω, X ω ^ 4 ∂P := by
    have h := lpNorm_natCast_pow_eq_integral_norm_pow hX.aestronglyMeasurable four_ne_zero
    simp only [norm_eq_abs, (by decide : Even 4).pow_abs, Nat.cast_ofNat] at h
    rw [← h, ← hs2, ← pow_mul]
    exact pow_le_pow_left₀ lpNorm_nonneg (lpNorm_le_lpNorm_of_exponent_le (by norm_num) hX) 4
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
