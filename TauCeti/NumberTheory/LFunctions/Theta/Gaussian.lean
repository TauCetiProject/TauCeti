/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.UnitAction
public import TauCeti.NumberTheory.LFunctions.Theta.Surface.Coordinates
import TauCeti.Topology.DiscreteSubset

/-!
# Archimedean Gaussians and the unit-invariant theta kernel

Hecke's theta kernel has one positive parameter per infinite place, not just a radial
parameter. The Gaussian `archGaussian y x` is `exp (-π ∑ w, y w * |x w|²)`; a complex place
occurs once in this sum, in accordance with the Euclidean pairing `mixedInner`. At a constant
parameter `t` it is the one-parameter Gaussian `mixedGaussian K t x = exp (-π t ⟨x, x⟩)`.

For positive parameters, the coordinatewise square-root dilation identifies this Gaussian with
the standard Euclidean Schwartz Gaussian. Its sum over any discrete lattice converges absolutely,
and the resulting theta series is continuous on the positive parameters
(`continuousAt_latticeTheta`), being dominated by its value at any smaller positive parameter
(`norm_latticeTheta_le`).
The sum `latticeTheta L y` is invariant under the parameter action of a unit when `L` is an ideal
lattice. This invariance is what allows integration over a fundamental domain on the norm-one
surface, rather than a divergent sum over infinitely many generators of each ideal.

The construction uses `SchwartzMap.gaussian` and `ZLattice.summable_poisson_left`; it does not
introduce another generic Euclidean Gaussian or a theta function on the upper half-plane.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §§3 and 5.
-/

public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units
open scoped Real SchwartzMap nonZeroDivisors

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-- The archimedean Gaussian with one parameter per infinite place. A complex coordinate
counts once, not twice; the quadratic form is positive definite when every parameter is positive. -/
def archGaussian (y : realSpace K) (x : mixedSpace K) : ℂ :=
  ↑(Real.exp (-Real.pi * ∑ w, y w * normAtPlace w x ^ 2))

theorem archGaussian_apply (y : realSpace K) (x : mixedSpace K) :
    archGaussian y x = ↑(Real.exp (-Real.pi * ∑ w, y w * normAtPlace w x ^ 2)) := (rfl)

@[simp]
theorem archGaussian_zero (y : realSpace K) : archGaussian y 0 = 1 := by
  simp [archGaussian_apply]

/-- Archimedean Gaussians are positive real-valued. -/
theorem archGaussian_re_pos (y : realSpace K) (x : mixedSpace K) :
    0 < (archGaussian y x).re := Real.exp_pos _

@[simp]
theorem archGaussian_im (y : realSpace K) (x : mixedSpace K) :
    (archGaussian y x).im = 0 := (rfl)

/-- Multiplying the argument by `a` scales each Gaussian parameter by the squared local
absolute value of `a`. -/
theorem archGaussian_mul (y : realSpace K) (a x : mixedSpace K) :
    archGaussian y (a * x) = archGaussian (fun w ↦ normAtPlace w a ^ 2 * y w) x := by
  simp only [archGaussian_apply, map_mul, mul_pow]
  congr 3
  exact Finset.sum_congr rfl fun w _ ↦ by ring

/-- Moving a unit from the lattice variable to the parameters squares its absolute values. -/
theorem archGaussian_unit_smul (u : (𝓞 K)ˣ) (y : realSpace K) (x : mixedSpace K) :
    archGaussian y (u • x) = archGaussian (unitScale u y) x := by
  rw [unitSMul_smul, archGaussian_mul]
  congr 1
  ext w
  simp [unitScale_apply, normAtPlace_apply]

open scoped Classical in
/-- Coordinatewise dilation by `√(y w)` on the mixed space. Positivity makes it invertible;
its Euclidean Gaussian is the Gaussian at the parameter `y`. -/
def archGaussianDilation (y : realSpace K) (hy : ∀ w, 0 < y w) :
    mixedSpace K ≃L[ℝ] mixedSpace K :=
  let a := mixedSpaceOfRealSpace (fun w ↦ √(y w))
  have ha : IsUnit a := isUnit_iff_norm_ne_zero.mpr <|
    mixedEmbedding.norm_ne_zero_iff.mpr fun w ↦ by
      rw [normAtPlace_mixedSpaceOfRealSpace (Real.sqrt_nonneg _)]
      exact (Real.sqrt_pos.mpr (hy w)).ne'
  LinearEquiv.toContinuousLinearEquiv (ha.unit.mulLeftLinearEquiv ℝ (mixedSpace K))

@[simp]
theorem archGaussianDilation_apply (y : realSpace K) (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) :
    archGaussianDilation y hy x = mixedSpaceOfRealSpace (fun w ↦ √(y w)) * x := by
  simp [archGaussianDilation]

/-- The dilation multiplies the squared absolute value at `w` by `y w`. -/
theorem normAtPlace_archGaussianDilation_sq (y : realSpace K) (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) (w : InfinitePlace K) :
    normAtPlace w (archGaussianDilation y hy x) ^ 2 = y w * normAtPlace w x ^ 2 := by
  rw [archGaussianDilation_apply, map_mul,
    normAtPlace_mixedSpaceOfRealSpace (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hy w).le]

/-- The Gaussian at the parameter `y` is the Gaussian at the constant parameter `1` after the
square-root dilation by `y`. -/
theorem archGaussian_one_archGaussianDilation (y : realSpace K) (hy : ∀ w, 0 < y w)
    (x : mixedSpace K) : archGaussian 1 (archGaussianDilation y hy x) = archGaussian y x := by
  simp only [archGaussian_apply, normAtPlace_archGaussianDilation_sq, Pi.one_apply, one_mul]

variable (K) in
/-- The one-parameter Gaussian `exp (-π t ⟨x, x⟩)` of the Euclidean pairing `mixedInner`. It is
the archimedean Gaussian at the constant parameter `t` (`archGaussian_const`). -/
def mixedGaussian (t : ℝ) (x : mixedSpace K) : ℂ :=
  ↑(Real.exp (-Real.pi * (t * mixedInner K x x)))

theorem mixedGaussian_apply (t : ℝ) (x : mixedSpace K) :
    mixedGaussian K t x = ↑(Real.exp (-Real.pi * (t * mixedInner K x x))) := (rfl)

@[simp]
theorem mixedGaussian_zero (t : ℝ) : mixedGaussian K t 0 = 1 := by
  simp [mixedGaussian_apply, mixedInner_self_eq_sum]

/-- One-parameter Gaussians are positive real-valued. -/
theorem mixedGaussian_re_pos (t : ℝ) (x : mixedSpace K) :
    0 < (mixedGaussian K t x).re := Real.exp_pos _

@[simp]
theorem mixedGaussian_im (t : ℝ) (x : mixedSpace K) :
    (mixedGaussian K t x).im = 0 := (rfl)

/-- At a constant parameter, the archimedean Gaussian is the one-parameter Gaussian of the
Euclidean mixed-space pairing. -/
@[simp]
theorem archGaussian_const (t : ℝ) (x : mixedSpace K) :
    archGaussian (fun _ ↦ t) x = mixedGaussian K t x := by
  rw [archGaussian_apply, mixedGaussian_apply, ← Finset.mul_sum, ← mixedInner_self_eq_sum]

/-- At the constant parameter `1`, the Gaussian uses the Euclidean mixed-space pairing. -/
theorem archGaussian_one (x : mixedSpace K) :
    archGaussian (1 : realSpace K) x = ↑(Real.exp (-Real.pi * mixedInner K x x)) := by
  simpa only [Pi.one_def, mixedGaussian_apply, one_mul] using archGaussian_const (K := K) 1 x

open scoped Classical in
/-- The archimedean Gaussian is the standard Euclidean Gaussian after square-root dilation. -/
theorem archGaussian_eq_gaussian (y : realSpace K) (hy : ∀ w, 0 < y w) (x : mixedSpace K) :
    archGaussian y x = SchwartzMap.gaussian (V := euclidean.mixedSpace K)
      (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)
      ((euclidean.toMixed K).symm (archGaussianDilation y hy x)) := by
  have hnorm : ‖(euclidean.toMixed K).symm (archGaussianDilation y hy x)‖ ^ 2 =
      ∑ w, y w * normAtPlace w x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,
      ← NumberField.mixedEmbedding.mixedInner_toMixed]
    simp only [ContinuousLinearEquiv.apply_symm_apply, mixedInner_self_eq_sum,
      normAtPlace_archGaussianDilation_sq]
  rw [archGaussian_apply, SchwartzMap.gaussian_apply, ← Complex.ofReal_pow, hnorm]
  simp

open scoped Classical in
/-- The archimedean Gaussian as a Schwartz function, obtained from the Euclidean Gaussian
by an invertible linear change of variables. -/
def archGaussianSchwartz (y : realSpace K) (hy : ∀ w, 0 < y w) : 𝓢(mixedSpace K, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((archGaussianDilation y hy).trans (euclidean.toMixed K).symm)
    (SchwartzMap.gaussian (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))

@[simp]
theorem archGaussianSchwartz_apply (y : realSpace K) (hy : ∀ w, 0 < y w) (x : mixedSpace K) :
    archGaussianSchwartz y hy x = archGaussian y x := by
  rw [archGaussianSchwartz, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, ContinuousLinearEquiv.trans_apply]
  exact (archGaussian_eq_gaussian y hy x).symm

/-- Absolute convergence of the archimedean Gaussian over a discrete lattice, without a
full-rank assumption. -/
theorem summable_archGaussian (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (y : realSpace K) (hy : ∀ w, 0 < y w) :
    Summable fun x : L ↦ archGaussian y x := by
  classical
  simpa using ZLattice.summable_poisson_left L (archGaussianSchwartz y hy) 0

/-- Absolute convergence of the archimedean Gaussian over a discrete lattice, in norm. -/
theorem summable_norm_archGaussian (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (y : realSpace K) (hy : ∀ w, 0 < y w) :
    Summable fun x : L ↦ ‖archGaussian y x‖ :=
  summable_norm_iff.mpr (summable_archGaussian L y hy)

/-- Absolute convergence of the one-parameter Gaussian over a discrete lattice. -/
theorem summable_mixedGaussian (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    {t : ℝ} (ht : 0 < t) :
    Summable fun x : L ↦ mixedGaussian K t x := by
  simpa only [archGaussian_const] using summable_archGaussian L (fun _ ↦ t) fun _ ↦ ht

/-- Increasing the parameters decreases the archimedean Gaussian. -/
theorem norm_archGaussian_le {y y' : realSpace K} (h : ∀ w, y' w ≤ y w) (x : mixedSpace K) :
    ‖archGaussian y x‖ ≤ ‖archGaussian y' x‖ := by
  simp only [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp,
    Real.exp_le_exp, neg_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (h w) (sq_nonneg _)) Real.pi_pos.le

/-- The archimedean Gaussian at a fixed point depends continuously on the parameters. -/
theorem continuous_archGaussian (x : mixedSpace K) :
    Continuous fun y : realSpace K ↦ archGaussian y x := by
  simp only [archGaussian_apply]
  fun_prop

/-- The theta kernel of a lattice at a parameter with one coordinate per infinite place.
Its defining series converges when `L` is discrete and all the coordinates of `y` are positive. -/
def latticeTheta (L : Submodule ℤ (mixedSpace K)) (y : realSpace K) : ℂ :=
  ∑' x : L, archGaussian y x

theorem latticeTheta_def (L : Submodule ℤ (mixedSpace K)) (y : realSpace K) :
    latticeTheta L y = ∑' x : L, archGaussian y x := (rfl)

/-- The archimedean Gaussian is not summable over a non-discrete lattice: it is continuous with
value `1` at `0`, so summability would make `0` isolated
(`Filter.Tendsto.isOpen_singleton_of_cofinite`). -/
theorem not_summable_archGaussian_of_not_discreteTopology (L : Submodule ℤ (mixedSpace K))
    (hL : ¬ DiscreteTopology L) (y : realSpace K) : ¬ Summable fun x : L ↦ archGaussian y x := by
  intro hs
  refine hL (discreteTopology_iff_isOpen_singleton_zero.2
    (hs.tendsto_cofinite_zero.isOpen_singleton_of_cofinite ?_ (by simp)))
  simp only [archGaussian_apply]
  fun_prop

/-- The theta series of a non-discrete lattice is `0`, by the convention for non-summable
series. -/
theorem latticeTheta_eq_zero_of_not_discreteTopology (L : Submodule ℤ (mixedSpace K))
    (hL : ¬ DiscreteTopology L) (y : realSpace K) : latticeTheta L y = 0 :=
  tsum_eq_zero_of_not_summable (not_summable_archGaussian_of_not_discreteTopology L hL y)

/-- The zero lattice point supplies the constant term `1`. -/
theorem latticeTheta_eq_one_add (L : Submodule ℤ (mixedSpace K)) [DiscreteTopology L]
    (y : realSpace K) (hy : ∀ w, 0 < y w) :
    latticeTheta L y = 1 + ∑' x : {x : L // x ≠ 0}, archGaussian y x := by
  classical
  rw [latticeTheta_def, ← (summable_archGaussian L y hy).sum_add_tsum_subtype_compl {0}]
  simp only [Finset.sum_singleton, Submodule.coe_zero, archGaussian_zero]
  congr 1
  let e : {x : L // x ∉ ({0} : Finset L)} ≃ {x : L // x ≠ 0} :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  exact e.tsum_eq (fun x ↦ archGaussian y (x : L))

/-- The theta series is dominated by its value at any smaller positive parameter; for a discrete
lattice that value is a positive real number, and for a non-discrete one both sides are `0`. -/
theorem norm_latticeTheta_le (L : Submodule ℤ (mixedSpace K))
    {y y' : realSpace K} (hy' : ∀ w, 0 < y' w) (h : ∀ w, y' w ≤ y w) :
    ‖latticeTheta L y‖ ≤ ‖latticeTheta L y'‖ := by
  by_cases hL : DiscreteTopology L
  swap
  · simp [latticeTheta_eq_zero_of_not_discreteTopology L hL]
  have hy : ∀ w, 0 < y w := fun w ↦ (hy' w).trans_le (h w)
  have hnorm : ‖latticeTheta L y'‖ = ∑' x : L, ‖archGaussian y' x‖ := by
    simp only [latticeTheta_def, archGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
      Real.abs_exp, ← Complex.ofReal_tsum]
    exact abs_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  rw [hnorm, latticeTheta_def]
  exact (norm_tsum_le_tsum_norm (summable_norm_archGaussian L y hy)).trans
    ((summable_norm_archGaussian L y hy).tsum_le_tsum (fun x ↦ norm_archGaussian_le h x)
      (summable_norm_archGaussian L y' hy'))

/-- A weighted sum of archimedean Gaussians is continuous at every positive parameter `y₀`,
provided its terms are summable in norm at every positive constant parameter `δ > 0`. -/
theorem continuousAt_tsum_mul_archGaussian {α : Type*} (c : α → ℂ) (emb : α → mixedSpace K)
    (hc : ∀ δ > 0, Summable fun x : α ↦ ‖c x * archGaussian (fun _ ↦ δ) (emb x)‖)
    {y₀ : realSpace K} (hy₀ : ∀ w, 0 < y₀ w) :
    ContinuousAt (fun y ↦ ∑' x : α, c x * archGaussian y (emb x)) y₀ := by
  obtain ⟨w₀, -, hw₀⟩ := Finset.exists_min_image Finset.univ y₀ Finset.univ_nonempty
  set δ := y₀ w₀ / 2
  have hδ : 0 < δ := half_pos (hy₀ w₀)
  have hU : IsOpen {y : realSpace K | ∀ w, δ < y w} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun w ↦ isOpen_lt continuous_const (continuous_apply w)
  have hy₀U : y₀ ∈ {y : realSpace K | ∀ w, δ < y w} := fun w ↦
    (half_lt_self (hy₀ w₀)).trans_le (hw₀ w (Finset.mem_univ w))
  have hcont : ContinuousOn (fun y ↦ ∑' x : α, c x * archGaussian y (emb x))
      {y : realSpace K | ∀ w, δ < y w} :=
    continuousOn_tsum (fun x ↦ (continuous_const.mul (continuous_archGaussian _)).continuousOn)
      (hc δ hδ) fun x y hy ↦ by
        rw [norm_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_archGaussian_le (fun w ↦ (hy w).le) _)
          (norm_nonneg _)
  exact hcont.continuousAt (hU.mem_nhds hy₀U)

/-- The theta series is continuous at every positive parameter: for a discrete lattice, on the
parameters bounded below by a positive constant, its terms are dominated by the Gaussian at that
constant. -/
theorem continuousAt_latticeTheta (L : Submodule ℤ (mixedSpace K))
    {y₀ : realSpace K} (hy₀ : ∀ w, 0 < y₀ w) : ContinuousAt (latticeTheta L) y₀ := by
  by_cases hL : DiscreteTopology L
  swap
  · have hzero : latticeTheta L = fun _ ↦ (0 : ℂ) :=
      funext (latticeTheta_eq_zero_of_not_discreteTopology L hL)
    rw [hzero]
    exact continuousAt_const
  have hθ : latticeTheta L = fun y ↦ ∑' x : L, (1 : ℂ) * archGaussian y (x : mixedSpace K) := by
    ext y
    simp [latticeTheta_def]
  rw [hθ]
  exact continuousAt_tsum_mul_archGaussian
    (fun _ : L ↦ (1 : ℂ)) (fun x ↦ (x : mixedSpace K))
    (fun δ hδ ↦ by simpa using summable_norm_archGaussian L (fun _ ↦ δ) fun _ ↦ hδ) hy₀

open scoped Classical in
/-- On a bounded surface set, the theta series is uniformly bounded for radial parameters
above any fixed positive lower radius. -/
theorem exists_norm_latticeTheta_surfaceScale_le {D : Set (realSpace K)}
    (hD : Bornology.IsBounded D) (L : Submodule ℤ (mixedSpace K))
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B : ℝ, ∀ t ≥ t₀, ∀ x : normOneSurface K, (x : realSpace K) ∈ D →
      ‖latticeTheta L (surfaceScale (x : realSpace K) t)‖ ≤ B :=
  exists_norm_surfaceScale_le_of_isBounded
    (fun hδ ↦ ⟨‖latticeTheta L fun _ ↦ _‖, fun _ hy ↦ norm_latticeTheta_le L (fun _ ↦ hδ) hy⟩)
    hD ht₀

/-- At a positive norm `t`, the theta series of a lattice is continuous along the norm-one
surface. -/
theorem continuous_latticeTheta_surfaceScale (L : Submodule ℤ (mixedSpace K))
    {t : ℝ} (ht : 0 < t) :
    Continuous fun x : normOneSurface K ↦ latticeTheta L (surfaceScale (x : realSpace K) t) :=
  continuous_comp_surfaceScale (continuousAt_latticeTheta L) ht

/-- The theta series of an ideal lattice descends to the quotient of positive parameters
by the unit action. No restriction on the unit rank is needed. -/
@[simp]
theorem latticeTheta_unitScale (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (u : (𝓞 K)ˣ)
    (y : realSpace K) :
    latticeTheta (idealLattice K I) (unitScale u y) = latticeTheta (idealLattice K I) y := by
  simp only [latticeTheta_def]
  conv_rhs => rw [← (u.unitSMulIdealLatticeEquiv I).tsum_eq]
  exact tsum_congr fun x ↦ by
    rw [Units.unitSMulIdealLatticeEquiv_apply, archGaussian_unit_smul]

/-- A Gaussian at parameters at least `t`, `t ≥ 1`, is bounded by a fixed summable Gaussian
times an exponentially decreasing factor, provided the vector has squared length at least `δ`. -/
private theorem norm_archGaussian_le_exp_mul {x : mixedSpace K} {δ t : ℝ}
    (hδ : δ ≤ mixedInner K x x) (ht : 1 ≤ t) {y : realSpace K} (hy : ∀ w, t ≤ y w) :
    ‖archGaussian y x‖ ≤ Real.exp (-(Real.pi * δ / 2) * t) *
      ‖archGaussian (fun _ ↦ (1 / 2 : ℝ)) x‖ := by
  classical
  have hQ := mixedInner_self_nonneg K x
  have hsum : t * mixedInner K x x ≤ ∑ w, y w * normAtPlace w x ^ 2 := by
    rw [mixedInner_self_eq_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hy w) (sq_nonneg _)
  have hsplit : δ / 2 * t + 1 / 2 * mixedInner K x x ≤ t * mixedInner K x x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) hQ,
      mul_nonneg (by linarith : 0 ≤ t) (sub_nonneg.mpr hδ)]
  simp only [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum, ← mixedInner_self_eq_sum]
  nlinarith [Real.pi_pos]

/-- Exponential decay of a weighted Gaussian sum whose embedding vectors have squared mixed
length bounded below by `δ > 0` and whose terms are summable in norm at parameter `1 / 2`. -/
theorem exists_norm_tsum_mul_archGaussian_le {α : Type*} (c : α → ℂ) (emb : α → mixedSpace K)
    {δ : ℝ} (hδ : 0 < δ) (hL : ∀ x : α, δ ≤ mixedInner K (emb x) (emb x))
    (hc : Summable fun x : α ↦ ‖c x * archGaussian (fun _ ↦ (1 / 2 : ℝ)) (emb x)‖) :
    ∃ c₀ > 0, ∃ C ≥ 0, ∀ t : ℝ, 1 ≤ t → ∀ y : realSpace K, (∀ w, t ≤ y w) →
      ‖∑' x : α, c x * archGaussian y (emb x)‖ ≤ C * Real.exp (-c₀ * t) := by
  let a : α → ℝ := fun x ↦ ‖c x * archGaussian (fun _ ↦ (1 / 2 : ℝ)) (emb x)‖
  refine ⟨Real.pi * δ / 2, by positivity, ∑' x, a x,
    tsum_nonneg (fun _ ↦ norm_nonneg _), fun t ht y hy ↦ ?_⟩
  calc
    ‖∑' x : α, c x * archGaussian y (emb x)‖
        ≤ ∑' x, Real.exp (-(Real.pi * δ / 2) * t) * a x :=
          tsum_of_norm_bounded (hc.mul_left _).hasSum fun x ↦ by
            rw [norm_mul]
            calc
              ‖c x‖ * ‖archGaussian y (emb x)‖
                  ≤ ‖c x‖ * (Real.exp (-(Real.pi * δ / 2) * t) *
                      ‖archGaussian (fun _ ↦ (1 / 2 : ℝ)) (emb x)‖) :=
                    mul_le_mul_of_nonneg_left (norm_archGaussian_le_exp_mul (hL x) ht hy)
                      (norm_nonneg _)
              _ = Real.exp (-(Real.pi * δ / 2) * t) * a x := by
                  simp only [a, norm_mul]; ring
    _ = (∑' x, a x) * Real.exp (-(Real.pi * δ / 2) * t) := by
        rw [tsum_mul_left, mul_comm]

end TauCeti.LFunctions
