/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.PolynomialPartitioning.Bisection
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Data.Finsupp.Weight
import TauCeti.Geometry.Euclidean.HamSandwich
import TauCeti.MeasureTheory.Group.Convolution.LIntegral
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Topology.Algebra.MvPolynomial.UniformConvergence

/-!
# The polynomial ham sandwich theorem

The polynomial ham sandwich theorem of Stone and Tukey: fewer than `(n + D choose n)` finite
measures on `ℝⁿ` are simultaneously bisected by one nonzero polynomial `f` of degree at most `D`,
in the sense of `MvPolynomial.Bisects`: each of the two open sides `MvPolynomial.posSet f` and
`MvPolynomial.negSet f` carries at most half of the mass of each measure. Finite sets are the case
of counting measures. When each measure gives measure zero to the zero set of every nonzero
polynomial of degree at most `D`, the two open sides carry equal mass; this applies in particular
to every finite measure absolutely continuous with respect to Lebesgue measure, since the zero set
of a nonzero polynomial is Lebesgue-null. For measures with atoms equal masses cannot be asked
for: on `ℝ`, no nonzero polynomial of degree at most `1` gives the two open sides equal mass for
`2 δ₀ + δ₁`.

The variables form any finite type `σ`, and `n` is its cardinality. Polynomial partitioning
applies the theorem for arbitrary finite measures, and for finite sets, to the pieces cut out by
the polynomials chosen before.

## Main declarations

* `MvPolynomial.exists_polynomial_measure_posSet_eq_measure_negSet`: the polynomial ham sandwich
  theorem for measures that vanish on the zero sets of nonzero polynomials of degree at most `D`.
* `MvPolynomial.exists_polynomial_measure_posSet_eq_measure_negSet_of_absolutelyContinuous`: the
  same for measures absolutely continuous with respect to Lebesgue measure.
* `MvPolynomial.exists_bisecting_polynomial`: the polynomial ham sandwich theorem for arbitrary
  measures, of which only the finite ones carry content.
* `MvPolynomial.exists_bisecting_polynomial_finset`: the polynomial ham sandwich theorem for
  finite sets.

## Implementation notes

The theorem for measures that vanish on hypersurfaces applies the ham sandwich theorem for
hyperplanes, `TauCeti.ham_sandwich`, after the Veronese map, which sends `x` to the vector of
values at `x` of the nonconstant monomials of degree at most `D`. There are
`(n + D choose n) - 1` such monomials, and an affine hyperplane pulls back along the Veronese map
to the zero set of a nonzero polynomial of degree at most `D`.

For an arbitrary finite measure `μ`, the convolution `μ ∗ ν_r` of `μ` with the uniform
probability measure `ν_r` on the ball of radius `r` about `0` (a cube, for the sup norm of
`σ → ℝ`) is absolutely continuous with respect to Lebesgue measure and has the total mass of `μ`.
The first theorem bisects these smoothed measures by polynomials `g_r`. After rescaling, a
sequence of the `g_r` with `r → 0` converges coefficientwise to a nonzero polynomial `f`
(`MvPolynomial.exists_pos_smul_subseq_tendsto_coeff`), uniformly on compact sets. Where `f` is
positive, the `g_r` are eventually positive on the whole ball of radius `r`, and Fatou's lemma
bounds `μ (posSet f)` by the limit inferior of the masses of `posSet g_r`, which are at most half
of the total mass.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), Theorem 4.3, Corollary 4.4 and their proofs.
* Haim Kaplan, Jiří Matoušek and Micha Sharir, *Simple proofs of classical theorems in discrete
  geometry via the Guth–Katz polynomial partitioning technique*, Discrete Comput. Geom. 48 (2012),
  Theorem 2.5 and its proof.
* A. H. Stone and J. W. Tukey, *Generalized sandwich theorems*, Duke Math. J. 9 (1942),
  356–359.
-/

public section

open MeasureTheory Set

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {D : ℕ}

open scoped Classical in
/-- The exponents of the nonconstant monomials of degree at most `D`. -/
private noncomputable def veroneseIndex (σ : Type*) [Fintype σ] (D : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) D).toFinset.erase 0

private theorem mem_veroneseIndex {d : σ →₀ ℕ} :
    d ∈ veroneseIndex σ D ↔ d ≠ 0 ∧ d.degree ≤ D := by
  classical
  simp [veroneseIndex]

/-- There are `(n + D choose n) - 1` nonconstant monomials of degree at most `D`. -/
private theorem card_veroneseIndex :
    (veroneseIndex σ D).card + 1 = (Fintype.card σ + D).choose (Fintype.card σ) := by
  classical
  have h0 : (0 : σ →₀ ℕ) ∈ (Finsupp.finite_of_degree_le (σ := σ) D).toFinset := by simp
  rw [veroneseIndex, Finset.card_erase_add_one h0, ← Nat.card_eq_card_finite_toFinset,
    Set.coe_ofPred, Finsupp.card_degree_le_eq_choose, add_comm]

/-- The Veronese map: the values at `x` of the nonconstant monomials of degree at most `D`. -/
private noncomputable def veronese (D : ℕ) (x : σ → ℝ) :
    EuclideanSpace ℝ (veroneseIndex σ D) :=
  WithLp.toLp 2 fun d => eval x (monomial d.val 1)

private theorem continuous_veronese : Continuous (veronese (σ := σ) D) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ => continuous_eval _

/-- The polynomial whose zero set is the preimage of the hyperplane `⟪a, y⟫ = b` under the
Veronese map. -/
private noncomputable def veronesePoly (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
    MvPolynomial σ ℝ :=
  ∑ d, monomial d.val (a d) - C b

private theorem eval_veronesePoly (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ)
    (x : σ → ℝ) : eval x (veronesePoly a b) = inner ℝ a (veronese D x) - b := by
  simp [veronesePoly, veronese, PiLp.inner_apply, eval_monomial, mul_comm]

private theorem veronesePoly_ne_zero {a : EuclideanSpace ℝ (veroneseIndex σ D)} (ha : a ≠ 0)
    (b : ℝ) : veronesePoly a b ≠ 0 := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, a d ≠ 0 := by
    by_contra! h
    exact ha (PiLp.ext h)
  have hcoeff : (veronesePoly a b).coeff d.val = a d := by
    have hd0 : d.val ≠ 0 := (mem_veroneseIndex.1 d.property).1
    simp [veronesePoly, coeff_monomial, coeff_C, hd0]
  intro h
  exact hd (by simpa [h] using hcoeff.symm)

private theorem totalDegree_veronesePoly_le (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
    (veronesePoly a b).totalDegree ≤ D := by
  refine (totalDegree_sub_C_le _ _).trans <| (totalDegree_finsetSum _ _).trans <|
    Finset.sup_le fun d _ => (totalDegree_monomial_le _ _).trans ?_
  simpa [Finsupp.sum, Finsupp.degree_apply] using (mem_veroneseIndex.1 d.property).2

/-- **The polynomial ham sandwich theorem** of Stone and Tukey, for measures that vanish on
hypersurfaces. Let `σ` be a finite type with `n` elements. Fewer than `(n + D choose n)` finite
measures on `σ → ℝ`, each giving measure zero to the zero set of every nonzero polynomial of total
degree at most `D`, are bisected by one nonzero polynomial `f` of total degree at most `D`: the
two open sides `posSet f` and `negSet f` have equal measure for each of them. -/
theorem exists_polynomial_measure_posSet_eq_measure_negSet {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι < (Fintype.card σ + D).choose (Fintype.card σ))
    (μ : ι → Measure (σ → ℝ)) [∀ i, IsFiniteMeasure (μ i)]
    (hμ : ∀ i (g : MvPolynomial σ ℝ), g ≠ 0 → g.totalDegree ≤ D → μ i (zeroSet g) = 0) :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧
      ∀ i, μ i (posSet f) = μ i (negSet f) := by
  rw [← card_veroneseIndex, Nat.lt_succ_iff] at hι
  rcases (veroneseIndex σ D).eq_empty_or_nonempty with hS | hS
  · -- Without nonconstant monomials there are no measures, and `1` is a bisecting polynomial.
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 (by simpa [hS] using hι)
    exact ⟨1, one_ne_zero, by simp, isEmptyElim⟩
  have : Nonempty (veroneseIndex σ D) := hS.to_subtype
  have hv : Measurable (veronese (σ := σ) D) := continuous_veronese.measurable
  -- The preimages of the hyperplane and of its two open sides under the Veronese map.
  have hzero (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
      veronese D ⁻¹' {y | inner ℝ a y = b} = zeroSet (veronesePoly a b) := by
    ext x
    simp [eval_veronesePoly, sub_eq_zero]
  have hneg (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
      veronese D ⁻¹' {y | inner ℝ a y < b} = negSet (veronesePoly a b) := by
    ext x
    simp [eval_veronesePoly]
  have hpos (a : EuclideanSpace ℝ (veroneseIndex σ D)) (b : ℝ) :
      veronese D ⁻¹' {y | b < inner ℝ a y} = posSet (veronesePoly a b) := by
    ext x
    simp [eval_veronesePoly]
  obtain ⟨a, ha, b, hab⟩ := TauCeti.ham_sandwich (fun i => (μ i).map (veronese D))
    (fun i a ha b => by
      rw [Measure.map_apply hv (measurableSet_eq_fun (by fun_prop) measurable_const), hzero]
      exact hμ i _ (veronesePoly_ne_zero ha b) (totalDegree_veronesePoly_le a b))
    (fun _ => by simpa using hι)
  refine ⟨veronesePoly a b, veronesePoly_ne_zero ha b, totalDegree_veronesePoly_le a b,
    fun i => ?_⟩
  have h := hab i
  rw [Measure.map_apply hv (measurableSet_lt (by fun_prop) measurable_const),
    Measure.map_apply hv (measurableSet_lt measurable_const (by fun_prop)), hneg, hpos] at h
  exact h.symm

/-- **The polynomial ham sandwich theorem** of Stone and Tukey, for measures absolutely
continuous with respect to Lebesgue measure. Let `σ` be a finite type with `n` elements. Fewer
than `(n + D choose n)` finite measures on `σ → ℝ` that are absolutely continuous with respect to
Lebesgue measure are bisected by one nonzero polynomial `f` of total degree at most `D`: the two
open sides `posSet f` and `negSet f` have equal measure for each of them. -/
theorem exists_polynomial_measure_posSet_eq_measure_negSet_of_absolutelyContinuous
    {ι : Type*} [Fintype ι] (hι : Fintype.card ι < (Fintype.card σ + D).choose (Fintype.card σ))
    (μ : ι → Measure (σ → ℝ)) [∀ i, IsFiniteMeasure (μ i)] (hμ : ∀ i, μ i ≪ volume) :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧
      ∀ i, μ i (posSet f) = μ i (negSet f) :=
  exists_polynomial_measure_posSet_eq_measure_negSet hι μ fun i g hg _ =>
    hμ i (by rw [zeroSet_def]; exact volume_setOfPred_eval_eq_zero g hg)

/-! ### Arbitrary finite measures

A finite measure `μ` is smoothed by convolving it with the uniform probability measure on the
ball of radius `r` about `0`. The smoothed measure gives to a set `A` the mass
`∫ vol(A ∩ B(x, r)) / vol(B(x, r)) dμ(x)`, and it is absolutely continuous with respect to
Lebesgue measure, so the theorem above bisects it. Letting `r` tend to `0` and passing to a
limit of the bisecting polynomials gives a polynomial bisecting `μ` (Guth–Katz, Corollary 4.4,
for finite sets). -/

open Filter Topology ProbabilityTheory
open scoped ENNReal

/-- The uniform probability measure on the ball of radius `r` about `0`. -/
private noncomputable abbrev ballKernel (σ : Type*) [Fintype σ] (r : ℝ) : Measure (σ → ℝ) :=
  volume[|Metric.ball 0 r]

private theorem isProbabilityMeasure_ballKernel {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (ballKernel σ r) :=
  cond_isProbabilityMeasure_of_finite (Metric.measure_ball_pos volume 0 hr).ne'
    measure_ball_lt_top.ne

/-- The uniform probability measure on a ball gives mass one to every superset of the ball. -/
private theorem ballKernel_eq_one {r : ℝ} (hr : 0 < r) {A : Set (σ → ℝ)}
    (hA : Metric.ball 0 r ⊆ A) : ballKernel σ r A = 1 := by
  rw [ballKernel, cond_apply Metric.isOpen_ball.measurableSet, inter_eq_left.2 hA]
  exact ENNReal.inv_mul_cancel (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne

/-- **Fatou's lemma for smoothed bisections.** Let `g k` be polynomials of degree at most `D`
whose coefficients converge to those of `f`, and let the radii `r k` tend to `0`. If the
smoothings of `μ` at radius `r k` give mass at most `B` to `posSet (g k)`, then `μ` gives mass at
most `B` to `posSet f`. -/
private theorem measure_posSet_le_of_tendsto {μ : Measure (σ → ℝ)} {g : ℕ → MvPolynomial σ ℝ}
    {f : MvPolynomial σ ℝ} (hdeg : ∀ k, (g k).totalDegree ≤ D)
    (hcoeff : ∀ m, Tendsto (fun k => (g k).coeff m) atTop (𝓝 (f.coeff m)))
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr0 : Tendsto r atTop (𝓝 0)) {B : ℝ≥0∞}
    (hB : ∀ k, (μ.conv (ballKernel σ (r k))) (posSet (g k)) ≤ B) :
    μ (posSet f) ≤ B := by
  have := fun k => isProbabilityMeasure_ballKernel (σ := σ) (hr k)
  -- At a point where `f` is positive, the kernel eventually gives mass one to the translate of
  -- `posSet (g k)`.
  have hpt (x : σ → ℝ) : (posSet f).indicator 1 x ≤
      liminf (fun k => ballKernel σ (r k) ((x + ·) ⁻¹' posSet (g k))) atTop := by
    by_cases hx : x ∈ posSet f
    swap
    · simp [hx]
    rw [indicator_of_mem hx, Pi.one_apply]
    rw [mem_posSet] at hx
    have hunif := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_eval_of_tendsto_coeff
      (Eventually.of_forall hdeg) hcoeff (isCompact_closedBall x 1)) _ (half_pos hx)
    obtain ⟨δ, hδ, hfδ⟩ := Metric.eventually_nhds_iff.1 <|
      (continuous_eval f).continuousAt.eventually (lt_mem_nhds (half_lt_self hx))
    have hsmall : ∀ᶠ k in atTop, r k < min δ 1 := hr0.eventually (gt_mem_nhds (by positivity))
    have hone : ∀ᶠ k in atTop, ballKernel σ (r k) ((x + ·) ⁻¹' posSet (g k)) = 1 := by
      filter_upwards [hunif, hsmall] with k hk hrk
      refine ballKernel_eq_one (hr k) fun y hy => ?_
      have hy' : dist (x + y) x < min δ 1 := by
        rw [dist_self_add_left]
        exact (mem_ball_zero_iff.1 hy).trans hrk
      have h1 := hfδ (hy'.trans_le (min_le_left _ _))
      have h2 := hk (x + y) (Metric.mem_closedBall.2 (hy'.le.trans (min_le_right _ _)))
      rw [mem_preimage, mem_posSet]
      rw [Real.dist_eq] at h2
      linarith [le_abs_self (eval (x + y) f - eval (x + y) (g k))]
    rw [liminf_congr hone, liminf_const]
  calc μ (posSet f) = ∫⁻ x, (posSet f).indicator 1 x ∂μ :=
        (lintegral_indicator_one (measurableSet_posSet f)).symm
    _ ≤ ∫⁻ x, liminf (fun k => ballKernel σ (r k) ((x + ·) ⁻¹' posSet (g k))) atTop ∂μ :=
        lintegral_mono hpt
    _ ≤ liminf (fun k => ∫⁻ x, ballKernel σ (r k) ((x + ·) ⁻¹' posSet (g k)) ∂μ) atTop :=
        lintegral_liminf_le fun k => by
          simpa only [preimage_preimage] using
            measurable_measure_prodMk_left (measurable_add (measurableSet_posSet (g k)))
    _ ≤ B := liminf_le_of_frequently_le' <| Frequently.of_forall fun k => by
        -- The smoothed measure of `A` is the average over `x` of the mass of `A - x`.
        have hA := measurable_add (measurableSet_posSet (g k))
        refine le_of_eq_of_le ?_ (hB k)
        rw [Measure.conv, Measure.map_apply measurable_add (measurableSet_posSet _),
          Measure.prod_apply hA]
        simp only [preimage_preimage]

/-- The polynomial ham sandwich theorem for finite measures, proved by smoothing. -/
private theorem exists_bisecting_polynomial_of_isFiniteMeasure {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι < (Fintype.card σ + D).choose (Fintype.card σ))
    (μ : ι → Measure (σ → ℝ)) [∀ i, IsFiniteMeasure (μ i)] :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∀ i, Bisects f (μ i) := by
  -- Smooth the measures at radius `r k = 1 / (k + 1)` and bisect the smoothed measures.
  let r : ℕ → ℝ := fun k => 1 / (k + 1)
  have hr (k : ℕ) : 0 < r k := Nat.one_div_pos_of_nat
  have := fun k => isProbabilityMeasure_ballKernel (σ := σ) (hr k)
  have hsmooth (k : ℕ) : ∃ g : MvPolynomial σ ℝ, g ≠ 0 ∧ g.totalDegree ≤ D ∧
      ∀ i, Bisects g ((μ i).conv (ballKernel σ (r k))) := by
    have hac (i : ι) : (μ i).conv (ballKernel σ (r k)) ≪ volume :=
      Measure.conv_absolutelyContinuous cond_absolutelyContinuous
    obtain ⟨g, hg0, hgD, hg⟩ :=
      exists_polynomial_measure_posSet_eq_measure_negSet_of_absolutelyContinuous hι _ hac
    refine ⟨g, hg0, hgD, fun i => (bisects_iff_measure_posSet_eq_measure_negSet ?_).2 (hg i)⟩
    exact hac i (by rw [zeroSet_def]; exact volume_setOfPred_eval_eq_zero g hg0)
  choose g hg0 hgD hg using hsmooth
  -- Rescale and pass to a coefficientwise convergent subsequence.
  obtain ⟨f, hf0, hfD, c, hc, φ, hφ, hlim⟩ := exists_pos_smul_subseq_tendsto_coeff hg0 hgD
  have hr0 : Tendsto (fun k => r (φ k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hconv_univ (i : ι) (k : ℕ) : (μ i).conv (ballKernel σ (r k)) univ = μ i univ := by
    rw [Measure.conv_apply_univ, measure_univ (μ := ballKernel σ (r k)), mul_one]
  have hhalf {a b : ℝ≥0∞} : 2 * a ≤ b ↔ a ≤ b / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_comm]
  have hdeg (k : ℕ) : (c (φ k) • g (φ k)).totalDegree ≤ D :=
    (totalDegree_smul_le _ _).trans (hgD _)
  refine ⟨f, hf0, hfD, fun i => ⟨hhalf.2 ?_, hhalf.2 ?_⟩⟩
  · refine measure_posSet_le_of_tendsto hdeg hlim (fun k => hr _) hr0 fun k => ?_
    rw [posSet_smul_of_pos (hc _), ← hhalf, ← hconv_univ i (φ k)]
    exact (hg (φ k) i).two_mul_measure_posSet_le
  · rw [← posSet_neg]
    refine measure_posSet_le_of_tendsto (g := fun k => -(c (φ k) • g (φ k)))
      (fun k => (totalDegree_neg _).trans_le (hdeg k)) (fun m => by simpa using (hlim m).neg)
      (fun k => hr _) hr0 fun k => ?_
    rw [posSet_neg, negSet_smul_of_pos (hc _), ← hhalf, ← hconv_univ i (φ k)]
    exact (hg (φ k) i).two_mul_measure_negSet_le

/-- **The polynomial ham sandwich theorem** of Stone and Tukey. Let `σ` be a finite type with `n`
elements. Fewer than `(n + D choose n)` measures on `σ → ℝ` are bisected by one nonzero
polynomial `f` of total degree at most `D`: each of the two open sides `posSet f` and `negSet f`
carries at most half of the mass of each measure. A measure of infinite total mass is bisected
by every polynomial, so only the finite measures among them matter. -/
theorem exists_bisecting_polynomial {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι < (Fintype.card σ + D).choose (Fintype.card σ))
    (μ : ι → Measure (σ → ℝ)) :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∀ i, Bisects f (μ i) := by
  classical
  -- Bisect the finite measures among the `μ i`; the others are bisected by every polynomial.
  let ι' := {i // μ i univ ≠ ∞}
  have (i : ι') : IsFiniteMeasure (μ i) := ⟨lt_top_iff_ne_top.2 i.property⟩
  obtain ⟨f, hf0, hfD, hf⟩ := exists_bisecting_polynomial_of_isFiniteMeasure
    ((Fintype.card_subtype_le _).trans_lt hι) fun i : ι' => μ i
  refine ⟨f, hf0, hfD, fun i => ?_⟩
  by_cases hi : μ i univ = ∞
  · exact ⟨hi ▸ le_top, hi ▸ le_top⟩
  · exact hf ⟨i, hi⟩

/-- **The polynomial ham sandwich theorem** of Stone and Tukey for finite sets. Let `σ` be a
finite type with `n` elements. Fewer than `(n + D choose n)` finite subsets of `σ → ℝ` are
bisected by one nonzero polynomial `f` of total degree at most `D`: at most half of the points of
each set lie where `f` is positive, and at most half lie where `f` is negative. -/
theorem exists_bisecting_polynomial_finset {ι : Type*} [Fintype ι]
    (hι : Fintype.card ι < (Fintype.card σ + D).choose (Fintype.card σ))
    (S : ι → Finset (σ → ℝ)) :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∀ i, BisectsFinset f (S i) := by
  obtain ⟨f, hf0, hfD, hf⟩ := exists_bisecting_polynomial hι fun i => ∑ x ∈ S i, Measure.dirac x
  exact ⟨f, hf0, hfD, fun i => bisectsFinset_iff_bisects_sum_dirac.2 (hf i)⟩

end MvPolynomial
