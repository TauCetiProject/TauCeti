/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal

/-!
# CountSketch matrices

`countSketchMatrix` places each column's sign in its assigned bucket, as expressed by
`countSketchMatrix_col`.
`countSketchMatrix_mulVec_apply` sums the signed coordinates in each bucket, and
`norm_countSketchMatrix_single` gives the Euclidean norm of a column.

`HasKWiseIndepSigns` uses `rademacherMeasure` for the sign marginals.
`HasPairwiseUniformBuckets` uses Mathlib's `uniformOn` for the bucket marginals.
The two predicates impose no independence between the signs and the buckets; the moment
theorems below assume it separately, as independence of the random bucket vector and the random
sign vector.

The squared Euclidean norm of a CountSketch image is the squared norm of the input plus a sum
over the pairs of distinct columns sharing a bucket (`countSketchMatrix_mulVec_dotProduct_self`).
Under these hypotheses it is an unbiased estimator of the squared norm with an explicit variance:

* `integral_countSketch`: with pairwise independent signs, and no hypothesis on the law of the
  buckets, `‖Sx‖²` has mean `‖x‖²`;
* `HasPairwiseUniformBuckets.measureReal_setOf_eq`: two distinct columns collide with
  probability `1 / k`, so the collision indicator has mean `1 / k`
  (`HasPairwiseUniformBuckets.integral_ite_eq`);
* `variance_countSketch`: with `4`-wise independent signs and pairwise independent uniform
  buckets, `‖Sx‖²` has variance `(2 / k) (‖x‖⁴ - ∑ⱼ xⱼ⁴)`, so at most `2 ‖x‖⁴ / k`
  (`variance_countSketch_le`).

## References

* M. Charikar, K. Chen and M. Farach-Colton, *Finding Frequent Items in Data Streams* (2002).
* D. P. Woodruff, *Sketching as a Tool for Numerical Linear Algebra*, Foundations and Trends in
  Theoretical Computer Science 10 (2014), Theorem 14; the variance identity is the computation
  of `E‖Sx‖⁴` in its proof, which Woodruff attributes to M. Thorup and Y. Zhang.
-/

public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped BigOperators ENNReal

namespace TauCeti.Probability

/-- The CountSketch matrix with value `σ j` in row `h j` of column `j` and zero elsewhere. -/
def countSketchMatrix {ι κ R : Type*} [DecidableEq κ] [Zero R]
    (h : ι → κ) (σ : ι → R) : Matrix κ ι R :=
  Matrix.of fun i j ↦ (Pi.single (h j) (σ j) : κ → R) i

/-- The bucket assignments `h` have uniform marginals on `Fin k`, and the assignments
of distinct columns are independent under `μ`. -/
structure HasPairwiseUniformBuckets {Ω ι : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Measure Ω) (h : Ω → ι → Fin k) : Prop where
  /-- Each bucket assignment has the uniform law `uniformOn Set.univ`. -/
  hasLaw (j : ι) : HasLaw (fun ω ↦ h ω j) (uniformOn Set.univ) μ
  /-- Assignments at distinct columns are independent as measured by `IndepFun`. -/
  pairwise_indepFun : Pairwise fun j l ↦ (fun ω ↦ h ω j) ⟂ᵢ[μ] (fun ω ↦ h ω l)

/-- Entry `(i,j)` of the CountSketch matrix is the sign of `j` if `j` hashes to `i`. -/
@[simp] theorem countSketchMatrix_apply {ι κ R : Type*} [DecidableEq κ] [Zero R]
    (h : ι → κ) (σ : ι → R) (i : κ) (j : ι) :
    countSketchMatrix h σ i j = if h j = i then σ j else 0 := by
  rw [countSketchMatrix, Matrix.of_apply]
  simp only [Pi.single_apply, eq_comm]

/-- Column `j` of `countSketchMatrix h σ` is supported at its assigned bucket `h j`
with value `σ j`. -/
@[simp] theorem countSketchMatrix_col {ι κ R : Type*} [DecidableEq κ] [Zero R]
    (h : ι → κ) (σ : ι → R) (j : ι) :
    (countSketchMatrix h σ).col j = Pi.single (h j) (σ j) := by
  funext i
  rw [Matrix.col_apply, countSketchMatrix, Matrix.of_apply]

/-- The `i`th output coordinate of CountSketch sums the signed inputs assigned to bucket `i`. -/
@[simp] theorem countSketchMatrix_mulVec_apply {ι κ R : Type*} [Fintype ι] [DecidableEq κ]
    [NonUnitalNonAssocSemiring R] (h : ι → κ) (σ x : ι → R) (i : κ) :
    (countSketchMatrix h σ *ᵥ x) i = ∑ j ∈ Finset.univ.filter (fun j ↦ h j = i), σ j * x j := by
  simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_filter, countSketchMatrix_apply,
    ite_mul, zero_mul]

/-- The Euclidean norm of CountSketch applied to the coordinate vector at `j` is `|σ j|`;
in particular, a sign of absolute value one gives a unit column. -/
theorem norm_countSketchMatrix_single {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (h : ι → κ) (σ : ι → ℝ) (j : ι) :
    ‖(toLp 2 (countSketchMatrix h σ *ᵥ Pi.single j 1) : EuclideanSpace ℝ κ)‖ = |σ j| := by
  rw [Matrix.mulVec_single_one, countSketchMatrix_col, PiLp.toLp_single, PiLp.norm_single,
    Real.norm_eq_abs]

/-- Under `HasPairwiseUniformBuckets`, distinct columns hit any prescribed pair of buckets
with mass equal to the product of the uniform singleton masses. -/
theorem HasPairwiseUniformBuckets.measure_setOf_eq_and_eq {Ω ι : Type*} [MeasurableSpace Ω] {k : ℕ}
    {μ : Measure Ω} {h : Ω → ι → Fin k} (hh : HasPairwiseUniformBuckets μ h)
    {j l : ι} (hjl : j ≠ l) (a b : Fin k) :
    μ {ω | h ω j = a ∧ h ω l = b} = (k : ℝ≥0∞)⁻¹ * (k : ℝ≥0∞)⁻¹ := by
  have hmass (i : ι) (c : Fin k) : μ {ω | h ω i = c} = (k : ℝ≥0∞)⁻¹ := by
    have hlaw : μ {ω | h ω i = c} = uniformOn Set.univ ({c} : Set (Fin k)) :=
      (hh.hasLaw i).measure_eq (measurableSet_singleton c)
    rw [hlaw]
    simpa using (Finset.uniformOn_coe_finset_apply_singleton (Finset.univ : Finset (Fin k)) c)
  have hjoint : μ {ω | h ω j = a ∧ h ω l = b} =
      μ {ω | h ω j = a} * μ {ω | h ω l = b} :=
    (hh.pairwise_indepFun hjl).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton a)
      (measurableSet_singleton b)
  rw [hjoint, hmass j a, hmass l b]

/-- Under `HasPairwiseUniformBuckets`, the random bucket vector is almost everywhere
measurable. -/
theorem HasPairwiseUniformBuckets.aemeasurable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {k : ℕ} {μ : Measure Ω} {h : Ω → ι → Fin k} (hh : HasPairwiseUniformBuckets μ h) :
    AEMeasurable h μ :=
  AEMeasurable.of_eval fun j ↦ (hh.hasLaw j).aemeasurable

/-- The squared Euclidean norm of a CountSketch image is the sum, over the ordered pairs of
inputs assigned to the same bucket, of the products of their signed coordinates. -/
theorem countSketchMatrix_mulVec_dotProduct_self {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [CommSemiring R] (h : ι → κ) (σ x : ι → R) :
    (countSketchMatrix h σ *ᵥ x) ⬝ᵥ (countSketchMatrix h σ *ᵥ x) =
      ∑ j, ∑ l, if h j = h l then σ j * σ l * (x j * x l) else 0 := by
  simp only [dotProduct, countSketchMatrix_mulVec_apply, Finset.sum_filter, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs <;> ring

/-- Under `HasPairwiseUniformBuckets`, two distinct columns are assigned to the same bucket with
probability `1 / k`. -/
theorem HasPairwiseUniformBuckets.measureReal_setOf_eq {Ω ι : Type*} [MeasurableSpace Ω] {k : ℕ}
    {μ : Measure Ω} {h : Ω → ι → Fin k} (hh : HasPairwiseUniformBuckets μ h)
    {j l : ι} (hjl : j ≠ l) :
    μ.real {ω | h ω j = h ω l} = (k : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : {ω | h ω j = h ω l} = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ (h ω j).elim0
    simp [this]
  have hnull (i : ι) (a : Fin k) : NullMeasurableSet {ω | h ω i = a} μ :=
    (hh.hasLaw i).aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton a)
  have hunion : {ω | h ω j = h ω l} = ⋃ a ∈ (Finset.univ : Finset (Fin k)),
      {ω | h ω j = a ∧ h ω l = a} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun he ↦ ⟨h ω l, he, rfl⟩, fun ⟨_, ha, hb⟩ ↦ ha.trans hb.symm⟩
  have hmeas : μ {ω | h ω j = h ω l} = (k : ℝ≥0∞)⁻¹ := by
    rw [hunion, measure_biUnion_finset₀]
    · simp only [hh.measure_setOf_eq_and_eq hjl, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
      rw [ENNReal.mul_inv_cancel (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k), one_mul]
    · intro a _ b _ hab
      refine Disjoint.aedisjoint (Set.disjoint_left.2 fun ω ha hb ↦ hab ?_)
      exact ha.1.symm.trans hb.1
    · exact fun a _ ↦ (hnull j a).inter (hnull l a)
  rw [measureReal_def, hmeas, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Under `HasPairwiseUniformBuckets`, the indicator that two distinct columns collide has
mean `1 / k`. -/
theorem HasPairwiseUniformBuckets.integral_ite_eq {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {k : ℕ} {μ : Measure Ω} {h : Ω → ι → Fin k} (hh : HasPairwiseUniformBuckets μ h)
    {j l : ι} (hjl : j ≠ l) :
    ∫ ω, (if h ω j = h ω l then (1 : ℝ) else 0) ∂μ = (k : ℝ)⁻¹ := by
  have hs : NullMeasurableSet {ω | h ω j = h ω l} μ :=
    hh.aemeasurable.nullMeasurableSet_preimage
      (measurableSet_eq_fun (measurable_pi_apply j) (measurable_pi_apply l))
  have hindicator : (fun ω ↦ if h ω j = h ω l then (1 : ℝ) else 0) =
      {ω | h ω j = h ω l}.indicator 1 := by
    ext ω
    simp [Set.indicator_apply]
  rw [hindicator, integral_indicator₀ hs, Pi.one_def, setIntegral_const, smul_eq_mul, mul_one,
    hh.measureReal_setOf_eq hjl]

section Moments

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {h : Ω → ι → κ} {σ : Ω → ι → ℝ}

/-- The contribution of the ordered pair of columns `p` to the squared CountSketch norm. -/
private noncomputable def collision [DecidableEq κ] (g : ι → κ) (v x : ι → ℝ) (p : ι × ι) : ℝ :=
  (if g p.1 = g p.2 then 1 else 0) * (v p.1 * v p.2) * (x p.1 * x p.2)

/-- For signs of absolute value one, the squared CountSketch norm is the squared input norm plus
the collisions of distinct columns. -/
private lemma countSketch_sq_eq_add [Fintype ι] [Fintype κ] [DecidableEq κ]
    (g : ι → κ) (v x : ι → ℝ) (hv : ∀ j, |v j| = 1) :
    (countSketchMatrix g v *ᵥ x) ⬝ᵥ (countSketchMatrix g v *ᵥ x) =
      x ⬝ᵥ x + ∑ p ∈ Finset.univ.offDiag, collision g v x p := by
  classical
  rw [countSketchMatrix_mulVec_dotProduct_self, ← Finset.sum_product', Finset.univ_product_univ,
    ← Finset.univ_product_univ, ← Finset.diag_union_offDiag,
    Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvj : v j * v j = 1 := by rw [← abs_mul_abs_self, hv j, one_mul]
    simp only [ite_true, hvj, one_mul]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [collision]
    split_ifs <;> ring

private lemma measurable_ite_eq [MeasurableSpace κ] [DecidableEq κ] [MeasurableEq κ] (a b : ι) :
    Measurable fun g : ι → κ ↦ if g a = g b then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_eq_fun (measurable_pi_apply a) (measurable_pi_apply b))
    measurable_const measurable_const

/-- A product of a bounded function of the buckets, a function of the signs bounded on sign
vectors, and a constant is integrable. -/
private lemma integrable_bucket_mul_sign [MeasurableSpace κ] [Countable ι] [IsFiniteMeasure μ]
    {m : ℕ} (hhm : AEMeasurable h μ) (hσ : HasKWiseIndepSigns μ σ m) {F : (ι → κ) → ℝ}
    {G : (ι → ℝ) → ℝ} (hF : Measurable F) (hG : Measurable G) (hFb : ∀ g, |F g| ≤ 1)
    (hGb : ∀ v : ι → ℝ, (∀ j, |v j| = 1) → |G v| ≤ 1) (c : ℝ) :
    Integrable (fun ω ↦ F (h ω) * G (σ ω) * c) μ := by
  refine Integrable.of_bound (C := |c|)
    (((hF.comp_aemeasurable hhm).mul
      (hG.comp_aemeasurable hσ.aemeasurable)).mul_const c).aestronglyMeasurable ?_
  filter_upwards [hσ.ae_forall_abs_eq_one.mono fun ω ↦ hGb (σ ω)] with ω hω
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |F (h ω)| * |G (σ ω)| * |c| ≤ 1 * 1 * |c| := by gcongr; exact hFb _
    _ = |c| := by ring

/-- The mean of a product of a function of the buckets, a function of the signs and a constant
factors when the buckets and the signs are independent. -/
private lemma integral_bucket_mul_sign [MeasurableSpace κ] (hind : h ⟂ᵢ[μ] σ)
    (hhm : AEMeasurable h μ) (hσm : AEMeasurable σ μ) {F : (ι → κ) → ℝ} {G : (ι → ℝ) → ℝ}
    (hF : Measurable F) (hG : Measurable G) (c : ℝ) :
    ∫ ω, F (h ω) * G (σ ω) * c ∂μ = (∫ ω, F (h ω) ∂μ) * (∫ ω, G (σ ω) ∂μ) * c := by
  rw [integral_mul_const, hind.integral_fun_comp_mul_comp hhm hσm hF.aestronglyMeasurable
    hG.aestronglyMeasurable]

private lemma collision_mul_collision [DecidableEq κ] (g : ι → κ) (v x : ι → ℝ) (p q : ι × ι) :
    collision g v x p * collision g v x q =
      ((if g p.1 = g p.2 then 1 else 0) * (if g q.1 = g q.2 then 1 else 0)) *
        (v p.1 * v p.2 * (v q.1 * v q.2)) * (x p.1 * x p.2 * (x q.1 * x q.2)) := by
  simp only [collision]
  ring

variable [MeasurableSpace κ] [DecidableEq κ] [MeasurableEq κ]

private lemma integrable_collision [Countable ι] [IsFiniteMeasure μ] {m : ℕ}
    (hhm : AEMeasurable h μ) (hσ : HasKWiseIndepSigns μ σ m) (x : ι → ℝ) (p : ι × ι) :
    Integrable (fun ω ↦ collision (h ω) (σ ω) x p) μ :=
  integrable_bucket_mul_sign (F := fun g ↦ if g p.1 = g p.2 then 1 else 0)
    (G := fun v ↦ v p.1 * v p.2) hhm hσ (measurable_ite_eq _ _) (by fun_prop)
    (fun g ↦ by split_ifs <;> simp) (fun v hv ↦ by simp only [abs_mul, hv, mul_one, le_refl]) _

/-- A collision of two distinct columns has mean zero. -/
private lemma integral_collision [Countable ι] (hhm : AEMeasurable h μ) (hind : h ⟂ᵢ[μ] σ)
    (hσ : HasKWiseIndepSigns μ σ 2) (x : ι → ℝ) {p : ι × ι} (hp : p.1 ≠ p.2) :
    ∫ ω, collision (h ω) (σ ω) x p ∂μ = 0 := by
  classical
  simp only [collision]
  rw [integral_bucket_mul_sign (F := fun g ↦ if g p.1 = g p.2 then (1 : ℝ) else 0)
    (G := fun v ↦ v p.1 * v p.2) hind hhm hσ.aemeasurable (measurable_ite_eq _ _)
    (by fun_prop), hσ.integral_mul le_rfl, ite_eq_right hp, mul_zero, zero_mul]

/-- **Mean of CountSketch.** If the buckets are almost everywhere measurable and independent
of the signs, and distinct signs are pairwise independent with law `rademacherMeasure`, then
the squared Euclidean norm of the CountSketch image of `x` has mean `x ⬝ᵥ x`. No hypothesis on
the law of the buckets is needed (Woodruff, Theorem 14). -/
theorem integral_countSketch [Fintype ι] [Fintype κ] (hhm : AEMeasurable h μ)
    (hind : h ⟂ᵢ[μ] σ) (hσ : HasKWiseIndepSigns μ σ 2) (x : ι → ℝ) :
    ∫ ω, (countSketchMatrix (h ω) (σ ω) *ᵥ x) ⬝ᵥ (countSketchMatrix (h ω) (σ ω) *ᵥ x) ∂μ =
      x ⬝ᵥ x := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · simp [dotProduct]
  have := (hσ.hasLaw j₀).isProbabilityMeasure
  rw [integral_congr_ae (hσ.ae_forall_abs_eq_one.mono fun ω hω ↦ countSketch_sq_eq_add _ _ x hω),
    integral_add (integrable_const _)
      (integrable_finsetSum _ fun p _ ↦ integrable_collision hhm hσ x p),
    integral_finsetSum _ fun p _ ↦ integrable_collision hhm hσ x p,
    Finset.sum_eq_zero fun p hp ↦ integral_collision hhm hind hσ x (Finset.mem_offDiag.1 hp).2.2]
  simp

private lemma integrable_collision_mul [Countable ι] [IsFiniteMeasure μ] {m : ℕ}
    (hhm : AEMeasurable h μ) (hσ : HasKWiseIndepSigns μ σ m) (x : ι → ℝ) (p q : ι × ι) :
    Integrable (fun ω ↦ collision (h ω) (σ ω) x p * collision (h ω) (σ ω) x q) μ := by
  simp only [collision_mul_collision]
  exact integrable_bucket_mul_sign
    (F := fun g ↦ (if g p.1 = g p.2 then 1 else 0) * (if g q.1 = g q.2 then 1 else 0))
    (G := fun v ↦ v p.1 * v p.2 * (v q.1 * v q.2)) hhm hσ
    ((measurable_ite_eq _ _).mul (measurable_ite_eq _ _)) (by fun_prop)
    (fun g ↦ by split_ifs <;> simp) (fun v hv ↦ by simp only [abs_mul, hv, mul_one, le_refl]) _

/-- Two collisions of distinct columns, at the pairs `p` and `q`, are uncorrelated unless `q` is
`p` or its transpose, in which case the mean of their product is the collision probability
times `x p.1 ^ 2 * x p.2 ^ 2`. -/
private lemma integral_collision_mul [Countable ι] [DecidableEq ι] {k : ℕ} {h : Ω → ι → Fin k}
    (hh : HasPairwiseUniformBuckets μ h) (hind : h ⟂ᵢ[μ] σ) (hσ : HasKWiseIndepSigns μ σ 4)
    (x : ι → ℝ) {p q : ι × ι} (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    ∫ ω, collision (h ω) (σ ω) x p * collision (h ω) (σ ω) x q ∂μ =
      if q = p ∨ q = p.swap then (k : ℝ)⁻¹ * (x p.1 ^ 2 * x p.2 ^ 2) else 0 := by
  classical
  simp only [collision_mul_collision]
  rw [integral_bucket_mul_sign
    (F := fun g ↦ (if g p.1 = g p.2 then (1 : ℝ) else 0) * (if g q.1 = g q.2 then 1 else 0))
    (G := fun v ↦ v p.1 * v p.2 * (v q.1 * v q.2)) hind hh.aemeasurable hσ.aemeasurable
    ((measurable_ite_eq _ _).mul (measurable_ite_eq _ _)) (by fun_prop),
    hσ.integral_mul_mul_mul_of_ne le_rfl hp hq]
  by_cases hpq : q = p ∨ q = p.swap
  · have hcond : (q.1 = p.1 ∧ q.2 = p.2) ∨ (q.1 = p.2 ∧ q.2 = p.1) := by
      rcases hpq with rfl | rfl <;> simp
    have hF (g : ι → Fin k) : (if g p.1 = g p.2 then (1 : ℝ) else 0) *
        (if g q.1 = g q.2 then 1 else 0) = if g p.1 = g p.2 then 1 else 0 := by
      rcases hpq with rfl | rfl <;> (try simp only [Prod.fst_swap, Prod.snd_swap]) <;>
        split_ifs <;> simp_all
    simp only [hF]
    rw [ite_eq_left hcond, ite_eq_left hpq, hh.integral_ite_eq hp]
    rcases hpq with rfl | rfl <;> (try simp only [Prod.fst_swap, Prod.snd_swap]) <;> ring
  · rw [ite_eq_right hpq, ite_eq_right, mul_zero, zero_mul]
    rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact hpq (Or.inl (Prod.ext h₁ h₂))
    · exact hpq (Or.inr (Prod.ext h₁ h₂))

/-- Summed over the off-diagonal pairs `q`, the correlations of the collision at an off-diagonal
pair `p` come from `q = p` and `q = p.swap` alone. -/
private lemma sum_integral_collision_mul [Fintype ι] {k : ℕ} {h : Ω → ι → Fin k}
    (hh : HasPairwiseUniformBuckets μ h) (hind : h ⟂ᵢ[μ] σ) (hσ : HasKWiseIndepSigns μ σ 4)
    (x : ι → ℝ) {p : ι × ι} (hp : p ∈ Finset.univ.offDiag) :
    ∑ q ∈ Finset.univ.offDiag, ∫ ω, collision (h ω) (σ ω) x p * collision (h ω) (σ ω) x q ∂μ =
      2 * ((k : ℝ)⁻¹ * (x p.1 ^ 2 * x p.2 ^ 2)) := by
  classical
  have hp' := (Finset.mem_offDiag.1 hp).2.2
  rw [Finset.sum_congr rfl fun q hq ↦
      integral_collision_mul hh hind hσ x hp' (Finset.mem_offDiag.1 hq).2.2,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  have hfilter : Finset.univ.offDiag.filter (fun q ↦ q = p ∨ q = p.swap) = {p, p.swap} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.right
    · rintro (rfl | rfl)
      · exact ⟨hp', Or.inl rfl⟩
      · exact ⟨Ne.symm hp', Or.inr rfl⟩
  rw [hfilter, Finset.card_pair fun he ↦ hp' (congrArg Prod.fst he), nsmul_eq_mul]
  norm_num

/-- **Variance of CountSketch.** If the buckets are pairwise independent and uniform on `Fin k`,
the signs are `4`-wise independent with law `rademacherMeasure`, and the buckets are
independent of the signs, then the squared Euclidean norm of the CountSketch image of `x` has
variance `(2 / k) ((x ⬝ᵥ x) ^ 2 - ∑ⱼ xⱼ⁴)` (Woodruff, proof of Theorem 14). -/
theorem variance_countSketch [Fintype ι] {k : ℕ} {h : Ω → ι → Fin k}
    (hh : HasPairwiseUniformBuckets μ h) (hind : h ⟂ᵢ[μ] σ) (hσ : HasKWiseIndepSigns μ σ 4)
    (x : ι → ℝ) :
    Var[fun ω ↦ (countSketchMatrix (h ω) (σ ω) *ᵥ x) ⬝ᵥ (countSketchMatrix (h ω) (σ ω) *ᵥ x); μ] =
      2 / k * ((x ⬝ᵥ x) ^ 2 - ∑ j, x j ^ 4) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · have h0 : (fun ω ↦
        (countSketchMatrix (h ω) (σ ω) *ᵥ x) ⬝ᵥ (countSketchMatrix (h ω) (σ ω) *ᵥ x)) = 0 := by
      ext ω
      simp [Matrix.mulVec, dotProduct]
    rw [h0, variance_zero]
    simp
  have := (hσ.hasLaw j₀).isProbabilityMeasure
  have hhm : AEMeasurable h μ := hh.aemeasurable
  set s : Finset (ι × ι) := Finset.univ.offDiag
  have hY : (fun ω ↦ (countSketchMatrix (h ω) (σ ω) *ᵥ x) ⬝ᵥ (countSketchMatrix (h ω) (σ ω) *ᵥ x))
      =ᵐ[μ] fun ω ↦ x ⬝ᵥ x + ∑ p ∈ s, collision (h ω) (σ ω) x p :=
    hσ.ae_forall_abs_eq_one.mono fun ω hω ↦ countSketch_sq_eq_add _ _ x hω
  have hYm := (aemeasurable_const.add
    (integrable_finsetSum s fun p _ ↦ integrable_collision hhm hσ x p).aemeasurable).congr hY.symm
  calc _ = ∫ ω, (∑ p ∈ s, collision (h ω) (σ ω) x p) ^ 2 ∂μ := by
        rw [variance_eq_integral hYm, integral_countSketch hhm hind (hσ.mono (by norm_num)) x]
        exact integral_congr_ae (hY.mono fun ω hω ↦ by
          dsimp only at hω ⊢
          rw [hω, add_sub_cancel_left])
    _ = ∑ p ∈ s, ∑ q ∈ s, ∫ ω, collision (h ω) (σ ω) x p * collision (h ω) (σ ω) x q ∂μ := by
        simp only [sq, Finset.sum_mul_sum]
        rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦
          integrable_collision_mul hhm hσ x p q]
        exact Finset.sum_congr rfl fun p _ ↦ integral_finsetSum _ fun q _ ↦
          integrable_collision_mul hhm hσ x p q
    _ = ∑ p ∈ s, 2 * ((k : ℝ)⁻¹ * (x p.1 ^ 2 * x p.2 ^ 2)) :=
        Finset.sum_congr rfl fun p hp ↦ sum_integral_collision_mul hh hind hσ x hp
    _ = 2 / k * ((x ⬝ᵥ x) ^ 2 - ∑ j, x j ^ 4) := by
        have hsq : x ⬝ᵥ x = ∑ j, x j ^ 2 := by simp [dotProduct, sq]
        rw [← Finset.mul_sum, ← Finset.mul_sum, hsq, Finset.sq_sum_eq_sum_sq_add_sum_offDiag]
        simp only [← pow_mul]
        ring

/-- The variance of the squared CountSketch norm is at most `2 (x ⬝ᵥ x) ^ 2 / k`. -/
theorem variance_countSketch_le [Fintype ι] {k : ℕ} {h : Ω → ι → Fin k}
    (hh : HasPairwiseUniformBuckets μ h) (hind : h ⟂ᵢ[μ] σ) (hσ : HasKWiseIndepSigns μ σ 4)
    (x : ι → ℝ) :
    Var[fun ω ↦ (countSketchMatrix (h ω) (σ ω) *ᵥ x) ⬝ᵥ (countSketchMatrix (h ω) (σ ω) *ᵥ x); μ] ≤
      2 * (x ⬝ᵥ x) ^ 2 / k := by
  rw [variance_countSketch hh hind hσ x]
  calc 2 / k * ((x ⬝ᵥ x) ^ 2 - ∑ j, x j ^ 4) ≤ 2 / k * (x ⬝ᵥ x) ^ 2 := by
        gcongr
        exact sub_le_self _ (Finset.sum_nonneg fun j _ ↦ by positivity)
    _ = 2 * (x ⬝ᵥ x) ^ 2 / k := by ring

end Moments

end TauCeti.Probability
