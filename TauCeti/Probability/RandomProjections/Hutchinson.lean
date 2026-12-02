/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Independence.Integration
import Mathlib.Data.Fin.VecNotation

/-!
# Hutchinson's identities for random signs

For coordinates with law `rademacherMeasure`, `integral_rademacher_quadraticForm` proves
unbiasedness of the trace estimator under pairwise independence. With jointly independent
coordinates, `integral_rademacher_pair_mul_pair` gives the mixed fourth moments used by
`variance_rademacher_quadraticForm` to compute the variance for symmetric matrices.

The trace and variance formulas are Hutchinson’s identities; see Avron and Toledo,
*Randomized algorithms for estimating the trace of an implicit symmetric positive
semi-definite matrix*, J. ACM 58 (2011), Article 8, Lemma 1.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {z : Ω → ι → ℝ}

/-- A real-valued random variable with Rademacher law has mean zero. -/
theorem integral_rademacher_mean {X : Ω → ℝ} (hX : HasLaw X rademacherMeasure μ) :
    ∫ ω, X ω ∂μ = 0 := by
  simpa only [Function.comp_def, id_eq, integral_id_rademacherMeasure] using
    hX.integral_comp (f := id) aestronglyMeasurable_id

open Classical in
/-- For independent Rademacher coordinates `z`, the product of two distinct signs has
mixed moment one with a matching unordered pair and zero otherwise. -/
theorem integral_rademacher_pair_mul_pair (hind : iIndepFun (fun i ω ↦ z ω i) μ)
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ)
    {i j k l : ι} (hij : i ≠ j) :
    ∫ ω, (z ω i * z ω j) * (z ω k * z ω l) ∂μ =
      if (i = k ∧ j = l) ∨ (i = l ∧ j = k) then 1 else 0 := by
  let := hind.isProbabilityMeasure
  have hsquare (a : ι) : ∀ᵐ ω ∂μ, z ω a ^ 2 = 1 := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz a).map_eq]
      with ω hω
    rcases hω with hω | hω <;> simp [hω]
  have hmatch : ∫ ω, (z ω i * z ω j) * (z ω i * z ω j) ∂μ = 1 := by
    calc
      _ = ∫ _, (1 : ℝ) ∂μ := ?_
      _ = 1 := by simp
    apply integral_congr_ae
    filter_upwards [hsquare i, hsquare j] with ω hi hj
    linear_combination z ω j ^ 2 * hi + hj
  have hzero (a b c d : ι) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
      ∫ ω, (z ω a * z ω b) * (z ω c * z ω d) ∂μ = 0 := by
    let e : Fin 4 → ι := ![a, b, c, d]
    have hsingle (s : Fin 4) (hs : e s = e 0) : s = 0 := by
      fin_cases s <;> simp_all [e, Ne.symm]
    have hmean := integral_rademacher_mean (hz a)
    have hprod := hind.integral_fun_prod_comp_eq_zero (fun t ↦ (hz t).aemeasurable)
      (g := fun _ ↦ id) (fun _ ↦ measurable_id) hsingle hmean
    simpa [e, Fin.prod_univ_succ, mul_assoc] using hprod
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmatch
    · simpa only [mul_comm (z _ j) (z _ i)] using hmatch
  · by_cases hi : i ≠ k ∧ i ≠ l
    · exact hzero i j k l hij hi.1 hi.2
    · have hj : j ≠ k ∧ j ≠ l := by grind
      simpa only [mul_comm (z _ j) (z _ i)] using hzero j i k l hij.symm hj.1 hj.2

/-- Hutchinson's trace estimator for `A` is unbiased when the coordinates of `z` are
pairwise independent with Rademacher law (Avron–Toledo, Lemma 1). -/
theorem integral_rademacher_quadraticForm [Fintype ι]
    (hind : Pairwise fun i j ↦ IndepFun (fun ω ↦ z ω i) (fun ω ↦ z ω j) μ)
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ) (A : Matrix ι ι ℝ) :
    ∫ ω, z ω ⬝ᵥ (A *ᵥ z ω) ∂μ = A.trace := by
  have hmean (i : ι) := integral_rademacher_mean (hz i)
  have hsquare (i : ι) : ∫ ω, ‖z ω i‖ ^ 2 ∂μ = 1 := by
    have hcomp := (hz i).integral_comp (f := fun x ↦ ‖x‖ ^ 2) (by fun_prop)
    simp only [Function.comp_def] at hcomp
    rw [hcomp, integral_congr_ae
        (.of_forall fun x ↦ by rw [Real.norm_eq_abs, sq_abs]), integral_pow_rademacherMeasure]
    norm_num
  have h := (integral_star_dotProduct_mulVec_eq_sum_diag_of_pairwise_indepFun hind
    (fun i ↦ (hz i).integrable (integrable_rademacherMeasure _))
    (fun i ↦ (hz i).integrable_comp (f := fun x ↦ ‖x‖ ^ 2) (integrable_rademacherMeasure _))
    hmean A).2
  simpa only [star_trivial, RCLike.ofReal_real_eq_id, id_eq, Matrix.trace, Matrix.diag_apply,
    hsquare, mul_one] using h

open Classical in
/-- In the variance expansion, only the terms indexed by `p` and `p.swap` contribute
to the mixed moment with the off-diagonal term indexed by `p`. -/
private theorem sum_integral_rademacher_mul_mul [Fintype ι]
    (hind : iIndepFun (fun i ω ↦ z ω i) μ)
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ) (A : Matrix ι ι ℝ)
    {p : ι × ι} (hp : p ∈ (Finset.univ : Finset ι).offDiag) :
    (∑ q ∈ (Finset.univ : Finset ι).offDiag,
      ∫ ω, (A p.1 p.2 * (z ω p.1 * z ω p.2)) * (A q.1 q.2 * (z ω q.1 * z ω q.2)) ∂μ) =
      A p.1 p.2 * (A p.1 p.2 + A p.2 p.1) := by
  have hne := (Finset.mem_offDiag.mp hp).2.2
  have hswap : p.swap ∈ (Finset.univ : Finset ι).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne.symm⟩
  have hmoment (q : ι × ι) :
      (∫ ω, (A p.1 p.2 * (z ω p.1 * z ω p.2)) * (A q.1 q.2 * (z ω q.1 * z ω q.2)) ∂μ) =
        (if q = p then A p.1 p.2 * A q.1 q.2 else 0) +
          (if q = p.swap then A p.1 p.2 * A q.1 q.2 else 0) := by
    have hfactor (ω : Ω) :
        (A p.1 p.2 * (z ω p.1 * z ω p.2)) * (A q.1 q.2 * (z ω q.1 * z ω q.2)) =
          (A p.1 p.2 * A q.1 q.2) * ((z ω p.1 * z ω p.2) * (z ω q.1 * z ω q.2)) := by
      ring
    have hmatch : (p.1 = q.1 ∧ p.2 = q.2) ∨ (p.1 = q.2 ∧ p.2 = q.1) ↔
        q = p ∨ q = p.swap := by
      simp only [Prod.ext_iff, Prod.fst_swap, Prod.snd_swap]
      grind
    rw [integral_congr_ae (.of_forall hfactor), integral_const_mul,
      integral_rademacher_pair_mul_pair hind hz hne]
    simp only [hmatch]
    have hps : p ≠ p.swap := fun he ↦ hne (congrArg Prod.fst he)
    by_cases hqp : q = p <;> by_cases hqs : q = p.swap <;> simp_all
  simp only [hmoment, Finset.sum_add_distrib, Finset.sum_ite_eq', hp, hswap, ite_true,
    Prod.fst_swap, Prod.snd_swap, mul_add]

/-- For symmetric `A`, Hutchinson's trace estimator with independent Rademacher coordinates
has variance twice the sum of the squares of the off-diagonal entries (Avron–Toledo, Lemma 1). -/
theorem variance_rademacher_quadraticForm [Fintype ι]
    (hind : iIndepFun (fun i ω ↦ z ω i) μ)
    (hz : ∀ i, HasLaw (fun ω ↦ z ω i) rademacherMeasure μ)
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    variance (fun ω ↦ z ω ⬝ᵥ (A *ᵥ z ω)) μ =
      2 * ((∑ i, ∑ j, A i j ^ 2) - ∑ i, A i i ^ 2) := by
  classical
  let := hind.isProbabilityMeasure
  let s := (Finset.univ : Finset ι).offDiag
  let g (p : ι × ι) (ω : Ω) := A p.1 p.2 * (z ω p.1 * z ω p.2)
  have hm (i : ι) := (hz i).aemeasurable
  have hnorm (i : ι) : ∀ᵐ ω ∂μ, ‖z ω i‖ = 1 := by
    filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hz i).map_eq]
      with ω hω
    rcases hω with hω | hω <;> simp [hω]
  have hsplit (f : ι × ι → ℝ) : (∑ i, ∑ j, f (i, j)) =
      (∑ i, f (i, i)) + ∑ p ∈ s, f p := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag, Finset.sum_union
      (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
  have hc : ∀ᵐ ω ∂μ, z ω ⬝ᵥ (A *ᵥ z ω) - A.trace = ∑ p ∈ s, g p ω := by
    filter_upwards [ae_all_iff.2 hnorm] with ω hw
    have hs (i : ι) : z ω i * z ω i = 1 := by
      simpa only [Real.norm_eq_abs, abs_mul_abs_self, one_mul] using
        congrArg (fun x : ℝ ↦ x * x) (hw i)
    have hexpand : z ω ⬝ᵥ (A *ᵥ z ω) = ∑ i, ∑ j, g (i, j) ω := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, g]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexpand, hsplit (fun p ↦ g p ω)]
    simp only [g, hs, mul_one, Matrix.trace, Matrix.diag_apply, add_sub_cancel_left]
  have hg (p q : ι × ι) : Integrable (fun ω ↦ g p ω * g q ω) μ := by
    refine Integrable.of_bound (by dsimp only [g]; fun_prop)
      (‖A p.1 p.2‖ * ‖A q.1 q.2‖) ?_
    filter_upwards [ae_all_iff.2 hnorm] with ω hw
    simp only [g, norm_mul, hw, mul_one]
    exact le_rfl
  have hpair (p : ι × ι) (hp : p ∈ s) :
      ∑ q ∈ s, (∫ ω, g p ω * g q ω ∂μ) = 2 * A p.1 p.2 ^ 2 := by
    rw [sum_integral_rademacher_mul_mul hind hz A hp, hA.apply p.1 p.2]
    ring
  have hc_sq : ∀ᵐ ω ∂μ, (z ω ⬝ᵥ (A *ᵥ z ω) - A.trace) ^ 2 =
      ∑ p ∈ s, ∑ q ∈ s, g p ω * g q ω :=
    hc.mono fun ω hω ↦ by
      rw [hω, pow_two, Finset.sum_mul]
      simp only [Finset.mul_sum]
  rw [variance_eq_integral (by fun_prop),
    integral_rademacher_quadraticForm (fun _ _ hij ↦ hind.indepFun hij) hz,
    integral_congr_ae hc_sq,
    integral_finsetSum _ (fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hg p q)]
  simp_rw [integral_finsetSum _ (fun q _ ↦ hg _ q)]
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, hsplit (fun p ↦ A p.1 p.2 ^ 2)]
  congr 1
  abel

end TauCeti.Probability
