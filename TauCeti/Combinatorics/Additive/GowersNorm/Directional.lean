/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Additive.GowersNorm.BoxNorm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Combinatorics.Additive.GowersNorm.CauchySchwarz
import TauCeti.Combinatorics.Additive.GowersNorm.Permutation
import TauCeti.Combinatorics.Additive.GowersNorm.Seminorm
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Group.InvariantProbabilityMeasure

/-!
# Directional box norms

Let `G` be a commutative additive monoid with a right-invariant measure `μ`, and let
`ν 0, …, ν (k - 1)` be probability measures on `G`, the *directions*. The *directional box norm* of
`f : G → ℂ` along `ν` is given by

`dirBoxNorm μ ν f ^ 2 ^ k = ∫ x, ∫ h, ∫ h', ∏ ω, C^{|ω|} f (x + ∑ i, if ω i then h' i else h i)`,

where `h` and `h'` are independent samples of `Measure.pi ν`, `ω` runs over the vertices of the
cube `Fin k → Bool`, `C` is complex conjugation and `|ω|` is the weight of `ω`. In other words it
integrates over the base point `x` the `2 ^ k`-th powers of the box norms of the functions
`y ↦ f (x + y 0 + ⋯ + y (k - 1))` on the product of the probability spaces `(G, ν i)`. On a finite
group, for the uniform measures `ν i` of finite multisets, these are the box norms along multisets
of Kravitz, Kuca and Leng, up to the normalisation of `μ`; on a group with an invariant probability
measure `μ`, taking every `ν i` to be `μ` gives the Gowers `U^k` norm.

The measure `μ` need not be finite: the Haar measure of a locally compact second-countable abelian
group is allowed.

The theory reduces to that of box norms through one identity
(`TauCeti.MeasureTheory.toReal_eLpNorm_boxNorm_add_sum_eq_dirBoxNorm`): in positive dimension
`dirBoxNorm μ ν f` is the `L^(2 ^ k)(μ)` norm of the function sending `x` to the box norm of
`y ↦ f (x + ∑ i, y i)`.
The Gowers–Cauchy–Schwarz inequality for box norms and Hölder's inequality in `x` then give the
Gowers–Cauchy–Schwarz inequality for directional box norms, and the triangle inequality for box
norms and Minkowski's inequality in `x` give the triangle inequality.

## Main definitions

* `TauCeti.MeasureTheory.dirBoxInner`: the directional box inner product of a family of functions
  indexed by the vertices of the cube;
* `TauCeti.MeasureTheory.dirBoxNorm`: the directional box norm.

## Main results

* `TauCeti.MeasureTheory.norm_dirBoxInner_le`: **the Gowers–Cauchy–Schwarz inequality**, and
  `TauCeti.MeasureTheory.re_dirBoxInner_le_dirBoxNorm_of_ae_norm_le_one`, its case where all
  functions but one are bounded by `1`;
* `TauCeti.MeasureTheory.dirBoxNorm_add_le`, `TauCeti.MeasureTheory.dirBoxNorm_smul`,
  `TauCeti.MeasureTheory.dirBoxNorm_conj`: the triangle inequality, homogeneity and invariance under
  complex conjugation;
* `TauCeti.MeasureTheory.dirBoxNorm_le_eLpNorm`: the directional box norm is at most the
  `L^(2 ^ k)(μ)` norm;
* `TauCeti.MeasureTheory.norm_dirBoxNorm_le_of_ae_norm_le`,
  `TauCeti.MeasureTheory.dirBoxNorm_le_of_ae_norm_le`: for a probability measure `μ`, a function
  bounded almost everywhere by `C` has directional box norm at most `C`;
* `TauCeti.MeasureTheory.measurable_dirBoxNorm_of_prod`: the directional box norm of a jointly
  measurable function depending on a parameter is measurable in the parameter;
* `TauCeti.MeasureTheory.dirBoxNorm_comp_add_right`: invariance under translations;
* `TauCeti.MeasureTheory.dirBoxNorm_perm`: permuting the directions does not change the norm;
* `TauCeti.MeasureTheory.dirBoxNorm_pow_eq_integral_dirBoxNorm_pow`: **the inductive formula**,
  which splits off any one of the directions.

## References

* N. Kravitz, B. Kuca and J. Leng, *Quantitative concatenation for polynomial box norms*, §3.3,
  (20) and Lemma 3.5.
* B. Green and T. Tao, *Linear equations in primes*, Ann. of Math. 171 (2010) 1753–1850,
  Appendix B.
-/

public section

open MeasureTheory Finset ComplexConjugate TauCeti.DiscreteCube
open scoped ENNReal

namespace TauCeti.MeasureTheory

variable {G : Type*} [AddCommMonoid G] [MeasurableSpace G] {k : ℕ}

/-! ### Definitions -/

/-- The **directional box inner product**, along the directions `ν`, of a family `f` of functions on
`G` indexed by the vertices of the cube `Fin k → Bool`: the integral over `x` of the box inner
product, on the product of the spaces `(G, ν i)`, of the functions `y ↦ f ω (x + ∑ i, y i)`. -/
noncomputable def dirBoxInner (μ : Measure G) (ν : Fin k → Measure G)
    (f : (Fin k → Bool) → G → ℂ) : ℂ :=
  ∫ x, boxInner ν (fun ω y ↦ f ω (x + ∑ i, y i)) ∂μ

/-- The **directional box norm** of `f : G → ℂ` along the directions `ν`: the `2 ^ k`-th root of the
real part of the directional box inner product of the constant family `fun _ ↦ f`. In positive
dimension that inner product is real and nonnegative
(`TauCeti.MeasureTheory.ofReal_dirBoxNorm_pow_eq_dirBoxInner`). -/
noncomputable def dirBoxNorm (μ : Measure G) (ν : Fin k → Measure G) (f : G → ℂ) : ℝ :=
  (dirBoxInner μ ν fun _ ↦ f).re ^ ((2 ^ k : ℝ)⁻¹)

variable (μ : Measure G) (ν : Fin k → Measure G)

theorem dirBoxInner_def (f : (Fin k → Bool) → G → ℂ) :
    dirBoxInner μ ν f = ∫ x, boxInner ν (fun ω y ↦ f ω (x + ∑ i, y i)) ∂μ :=
  (rfl)

theorem dirBoxNorm_def (f : G → ℂ) :
    dirBoxNorm μ ν f = (dirBoxInner μ ν fun _ ↦ f).re ^ ((2 ^ k : ℝ)⁻¹) :=
  (rfl)

/-! ### Scaling and conjugation of the inner product -/

/-- Conjugating every member of a family conjugates its directional box inner product. -/
theorem dirBoxInner_conj (f : (Fin k → Bool) → G → ℂ) :
    dirBoxInner μ ν (fun ω x ↦ conj (f ω x)) = conj (dirBoxInner μ ν f) := by
  simp only [dirBoxInner_def, ← integral_conj, ← boxInner_conj]

/-- Scaling the function at each vertex `ω` by `c ω` scales the directional box inner product by
`∏ ω, conjPow ω (c ω)`. -/
theorem dirBoxInner_smul (c : (Fin k → Bool) → ℂ) (f : (Fin k → Bool) → G → ℂ) :
    dirBoxInner μ ν (fun ω ↦ c ω • f ω) = (∏ ω, conjPow ω (c ω)) * dirBoxInner μ ν f := by
  simp only [dirBoxInner_def, ← integral_const_mul, ← boxInner_smul, Pi.smul_def]

/-! ### Permuting the directions -/

section Permutation

variable [∀ i, SigmaFinite (ν i)]

/-- Relabelling the directions and the vertices of the cube together preserves the directional box
inner product. -/
theorem dirBoxInner_perm (σ : Equiv.Perm (Fin k)) (f : (Fin k → Bool) → G → ℂ) :
    dirBoxInner μ ν (fun ω ↦ f (ω ∘ σ)) = dirBoxInner μ (fun i ↦ ν (σ i)) f := by
  simp only [dirBoxInner_def, ← boxInner_perm ν σ, Equiv.sum_comp σ]

/-- **Permutation invariance.** The directional box norm does not depend on the order of the
directions. -/
theorem dirBoxNorm_perm (σ : Equiv.Perm (Fin k)) (f : G → ℂ) :
    dirBoxNorm μ (fun i ↦ ν (σ i)) f = dirBoxNorm μ ν f := by
  rw [dirBoxNorm_def, dirBoxNorm_def, ← dirBoxInner_perm μ ν σ fun _ ↦ f]

end Permutation

/-! ### Positivity -/

section Positivity

variable [∀ i, SigmaFinite (ν i)]

/-- In positive dimension, the directional box inner product of a constant family is the integral
of the `2 ^ k`-th powers of the box norms of the functions `y ↦ f (x + ∑ i, y i)`. No integrability
is assumed. -/
theorem dirBoxInner_const_eq_integral_boxNorm_pow (hk : k ≠ 0) (f : G → ℂ) :
    dirBoxInner μ ν (fun _ ↦ f) =
      ((∫ x, boxNorm ν (fun y ↦ f (x + ∑ i, y i)) ^ 2 ^ k ∂μ : ℝ) : ℂ) := by
  simp only [dirBoxInner_def, ← ofReal_boxNorm_pow_eq_boxInner ν hk]
  exact integral_complex_ofReal

/-- In positive dimension, the directional box inner product of a constant family has nonnegative
real part. No integrability is assumed. -/
theorem re_dirBoxInner_const_nonneg (hk : k ≠ 0) (f : G → ℂ) :
    0 ≤ (dirBoxInner μ ν fun _ ↦ f).re := by
  rw [dirBoxInner_const_eq_integral_boxNorm_pow μ ν hk, Complex.ofReal_re]
  exact integral_nonneg fun x ↦ pow_nonneg (boxNorm_nonneg ν hk _) _

/-- In positive dimension, the directional box inner product of a constant family is real. No
integrability is assumed. -/
theorem im_dirBoxInner_const (hk : k ≠ 0) (f : G → ℂ) : (dirBoxInner μ ν fun _ ↦ f).im = 0 := by
  rw [dirBoxInner_const_eq_integral_boxNorm_pow μ ν hk, Complex.ofReal_im]

/-- In positive dimension, the directional box norm is nonnegative. -/
theorem dirBoxNorm_nonneg (hk : k ≠ 0) (f : G → ℂ) : 0 ≤ dirBoxNorm μ ν f :=
  Real.rpow_nonneg (re_dirBoxInner_const_nonneg μ ν hk f) _

/-- The `2 ^ k`-th power of the directional box norm is the real part of the directional box inner
product of the constant family. In dimension `0` the root is the first power, so no positivity is
needed there. -/
theorem dirBoxNorm_pow_eq_re_dirBoxInner (f : G → ℂ) :
    dirBoxNorm μ ν f ^ 2 ^ k = (dirBoxInner μ ν fun _ ↦ f).re := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [dirBoxNorm_def]
  rw [dirBoxNorm_def, ← Real.rpow_mul_natCast (re_dirBoxInner_const_nonneg μ ν hk f)]
  simp

/-- In positive dimension, the `2 ^ k`-th power of the directional box norm is the directional box
inner product of the constant family. -/
theorem ofReal_dirBoxNorm_pow_eq_dirBoxInner (hk : k ≠ 0) (f : G → ℂ) :
    ((dirBoxNorm μ ν f ^ 2 ^ k : ℝ) : ℂ) = dirBoxInner μ ν fun _ ↦ f := by
  rw [dirBoxNorm_pow_eq_re_dirBoxInner, Complex.ext_iff]
  simp [im_dirBoxInner_const μ ν hk f]

/-! ### Homogeneity and conjugation -/

omit [∀ i, SigmaFinite (ν i)] in
/-- The directional box norm is invariant under complex conjugation. -/
@[simp]
theorem dirBoxNorm_conj (f : G → ℂ) :
    dirBoxNorm μ ν (fun x ↦ conj (f x)) = dirBoxNorm μ ν f := by
  rw [dirBoxNorm_def, dirBoxNorm_def, dirBoxInner_conj μ ν fun _ ↦ f, Complex.conj_re]

omit [∀ i, SigmaFinite (ν i)] in
/-- The directional box norm of the zero function is zero. -/
@[simp]
theorem dirBoxNorm_zero : dirBoxNorm μ ν (0 : G → ℂ) = 0 := by
  have h : dirBoxInner μ ν (fun _ ↦ 0) = 0 := by simp [dirBoxInner_def, boxInner_def]
  rw [dirBoxNorm_def, h, Complex.zero_re, Real.zero_rpow (by positivity)]

/-- **Homogeneity of the directional box norm**, in positive dimension. No integrability is
assumed. -/
theorem dirBoxNorm_smul (hk : k ≠ 0) (c : ℂ) (f : G → ℂ) :
    dirBoxNorm μ ν (c • f) = ‖c‖ * dirBoxNorm μ ν f := by
  refine (pow_left_inj₀ (dirBoxNorm_nonneg μ ν hk _)
    (mul_nonneg (norm_nonneg c) (dirBoxNorm_nonneg μ ν hk f)) (pow_ne_zero k two_ne_zero)).1 ?_
  have : NeZero k := ⟨hk⟩
  have hc : ∏ ω : Fin k → Bool, conjPow ω c = ((‖c‖ ^ 2 ^ k : ℝ) : ℂ) := by simp [prod_conjPow]
  rw [mul_pow, dirBoxNorm_pow_eq_re_dirBoxInner, dirBoxNorm_pow_eq_re_dirBoxInner,
    dirBoxInner_smul μ ν (fun _ ↦ c) fun _ ↦ f, hc, Complex.re_ofReal_mul]

/-- The directional box norm is invariant under negation, in positive dimension. -/
@[simp]
theorem dirBoxNorm_neg (hk : k ≠ 0) (f : G → ℂ) : dirBoxNorm μ ν (-f) = dirBoxNorm μ ν f := by
  simpa using dirBoxNorm_smul μ ν hk (-1) f

end Positivity

/-! ### The functions on the directions attached to a base point -/

section Integrability

variable [MeasurableAdd₂ G] [SFinite μ] [μ.IsAddRightInvariant] [∀ i, IsProbabilityMeasure (ν i)]

/-- If `f` lies in `L^p(μ)`, then for almost every base point `x` the function
`y ↦ f (x + ∑ i, y i)` lies in `L^p` of the product of the directions. -/
theorem ae_memLp_add_sum {E : Type*} [NormedAddCommGroup E] {f : G → E} {p : ℝ≥0∞}
    (hf : MemLp f p μ) :
    ∀ᵐ x ∂μ, MemLp (fun y : Fin k → G ↦ f (x + ∑ i, y i)) p (Measure.pi ν) :=
  (hf.comp_measurePreserving (measurePreserving_add_comp μ (Measure.pi ν)
    (g := fun y ↦ ∑ i, y i) (by fun_prop))).ae_memLp_prod_right

/-- For functions in `L^(2 ^ k)(μ)`, the box inner product of the functions
`y ↦ f ω (x + ∑ i, y i)` is integrable in the base point `x`. -/
theorem integrable_boxInner_add_sum {f : (Fin k → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    Integrable (fun x ↦ boxInner ν fun ω y ↦ f ω (x + ∑ i, y i)) μ := by
  simp only [boxInner_def]
  exact (integrable_prod_conjPow_add_sum_select (Fintype.card_fin k) hf).integral_prod_left

/-- For functions in `L^(2 ^ k)(μ)`, the directional box inner product is a single integral over the
base point `x` and the two independent points `y⁰, y¹` of the product of the directions. -/
theorem dirBoxInner_eq_integral_prod {f : (Fin k → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    dirBoxInner μ ν f = ∫ z : G × ((Fin k → G) × (Fin k → G)),
      ∏ ω, conjPow ω (f ω (z.1 + ∑ i, select ω z.2.1 z.2.2 i))
        ∂(μ.prod ((Measure.pi ν).prod (Measure.pi ν))) := by
  rw [integral_prod _ (integrable_prod_conjPow_add_sum_select (Fintype.card_fin k) hf)]
  simp only [dirBoxInner_def, boxInner_def]

/-- For `f` in `L^(2 ^ k)(μ)`, the `2 ^ k`-th power of the directional box norm is the integral of
the `2 ^ k`-th powers of the box norms of the functions `y ↦ f (x + ∑ i, y i)`. -/
theorem dirBoxNorm_pow_eq_integral_boxNorm_pow {f : G → ℂ} (hf : MemLp f (2 ^ k) μ) :
    dirBoxNorm μ ν f ^ 2 ^ k = ∫ x, boxNorm ν (fun y ↦ f (x + ∑ i, y i)) ^ 2 ^ k ∂μ := by
  simp only [dirBoxNorm_pow_eq_re_dirBoxInner, boxNorm_pow_eq_re_boxInner, dirBoxInner_def]
  exact (integral_re (integrable_boxInner_add_sum μ ν fun _ ↦ hf)).symm

/-- In positive dimension and for `f` in `L^(2 ^ k)(μ)`, the box norm of `y ↦ f (x + ∑ i, y i)` lies
in `L^(2 ^ k)(μ)` as a function of the base point `x`. -/
theorem memLp_boxNorm_add_sum (hk : k ≠ 0) {f : G → ℂ} (hf : MemLp f (2 ^ k) μ) :
    MemLp (fun x ↦ boxNorm ν fun y ↦ f (x + ∑ i, y i)) (2 ^ k) μ := by
  -- The box norm is the `2 ^ k`-th root of the real part of an integrable box inner product.
  have hre := memLp_one_iff_integrable.2 (integrable_boxInner_add_sum μ ν fun _ ↦ hf).re
  have h := hre.norm_rpow_div (q := ((2 : ℝ≥0∞) ^ k)⁻¹) (.inl one_ne_zero) (by simp)
  simpa [boxNorm_def, abs_of_nonneg (re_boxInner_const_nonneg ν hk _)] using h

/-- In positive dimension and for `f` in `L^(2 ^ k)(μ)`, the directional box norm of `f` is the
`L^(2 ^ k)(μ)` norm, in the base point `x`, of the box norm of `y ↦ f (x + ∑ i, y i)`. -/
theorem toReal_eLpNorm_boxNorm_add_sum_eq_dirBoxNorm (hk : k ≠ 0) {f : G → ℂ}
    (hf : MemLp f (2 ^ k) μ) :
    (eLpNorm (fun x ↦ boxNorm ν fun y ↦ f (x + ∑ i, y i)) (2 ^ k) μ).toReal =
      dirBoxNorm μ ν f := by
  have hpow : ((2 : ℝ≥0∞) ^ k).toReal = ((2 ^ k : ℕ) : ℝ) := by simp
  rw [(memLp_boxNorm_add_sum μ ν hk hf).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)]
  simp only [hpow, Real.norm_of_nonneg (boxNorm_nonneg ν hk _), Real.rpow_natCast]
  rw [← dirBoxNorm_pow_eq_integral_boxNorm_pow μ ν hf,
    Real.pow_rpow_inv_natCast (dirBoxNorm_nonneg μ ν hk f) (pow_ne_zero k two_ne_zero),
    ENNReal.toReal_ofReal (dirBoxNorm_nonneg μ ν hk f)]

/-- The directional box inner product depends only on the almost everywhere classes of the functions
of the family. -/
theorem dirBoxInner_congr_ae {f g : (Fin k → Bool) → G → ℂ} (h : ∀ ω, f ω =ᵐ[μ] g ω) :
    dirBoxInner μ ν f = dirBoxInner μ ν g := by
  rw [dirBoxInner_def, dirBoxInner_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun ω ↦ Measure.ae_ae_of_ae_prod
    ((measurePreserving_add_comp μ (Measure.pi ν) (g := fun y ↦ ∑ i, y i)
      (by fun_prop)).quasiMeasurePreserving.ae (h ω))] with x hx
  exact boxInner_congr_ae ν hx

/-- The directional box norm depends only on the almost everywhere class of the function. -/
theorem dirBoxNorm_congr_ae {f g : G → ℂ} (h : f =ᵐ[μ] g) :
    dirBoxNorm μ ν f = dirBoxNorm μ ν g := by
  rw [dirBoxNorm_def, dirBoxNorm_def, dirBoxInner_congr_ae μ ν fun _ ↦ h]

/-! ### Constants and upper bounds -/

omit [MeasurableAdd₂ G] [SFinite μ] [μ.IsAddRightInvariant] in
/-- In positive dimension and for a probability measure `μ`, the directional box norm of a constant
function is the norm of the constant. -/
@[simp]
theorem dirBoxNorm_const [IsProbabilityMeasure μ] (hk : k ≠ 0) (c : ℂ) :
    dirBoxNorm μ ν (fun _ ↦ c) = ‖c‖ := by
  refine (pow_left_inj₀ (dirBoxNorm_nonneg μ ν hk _) (norm_nonneg c)
    (pow_ne_zero k two_ne_zero)).1 ?_
  rw [dirBoxNorm_pow_eq_re_dirBoxInner, dirBoxInner_const_eq_integral_boxNorm_pow μ ν hk,
    Complex.ofReal_re]
  simp [hk]

/-- **Hölder's bound for the directional box inner product**: it is at most the product of the
`L^(2 ^ k)(μ)` norms of the functions of the family. -/
theorem norm_dirBoxInner_le_prod_eLpNorm {f : (Fin k → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ‖dirBoxInner μ ν f‖ ≤ ∏ ω, (eLpNorm (f ω) (2 ^ k) μ).toReal := by
  rw [dirBoxInner_eq_integral_prod μ ν hf]
  exact (norm_integral_le_integral_norm _).trans
    (integral_norm_prod_conjPow_add_sum_select_le (Fintype.card_fin k) hf)

/-- The directional box norm is at most the `L^(2 ^ k)(μ)` norm. -/
theorem dirBoxNorm_le_eLpNorm {f : G → ℂ} (hf : MemLp f (2 ^ k) μ) :
    dirBoxNorm μ ν f ≤ (eLpNorm f (2 ^ k) μ).toReal := by
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) ENNReal.toReal_nonneg ?_
  rw [dirBoxNorm_pow_eq_re_dirBoxInner]
  simpa using (Complex.re_le_norm _).trans (norm_dirBoxInner_le_prod_eLpNorm μ ν fun _ ↦ hf)

/-- For a probability measure `μ`, the directional box inner product of functions bounded almost
everywhere by `C` in norm is at most `C ^ 2 ^ k` in norm. No measurability is assumed. -/
theorem norm_dirBoxInner_le_of_ae_norm_le [IsProbabilityMeasure μ] {f : (Fin k → Bool) → G → ℂ}
    {C : ℝ} (hf : ∀ ω, ∀ᵐ x ∂μ, ‖f ω x‖ ≤ C) : ‖dirBoxInner μ ν f‖ ≤ C ^ 2 ^ k := by
  rw [dirBoxInner_def]
  refine (norm_integral_le_of_norm_le_const (C := C ^ 2 ^ k) ?_).trans_eq (by simp)
  filter_upwards [ae_all_iff.2 fun ω ↦ Measure.ae_ae_of_ae_prod
    ((measurePreserving_add_comp μ (Measure.pi ν) (g := fun y ↦ ∑ i, y i)
      (by fun_prop)).quasiMeasurePreserving.ae (hf ω))] with x hx
  exact norm_boxInner_le_of_ae_norm_le ν hx

/-- For a probability measure `μ`, the directional box norm of a function bounded almost everywhere
by `C` in norm is at most `C` in absolute value. In positive dimension the directional box norm is
nonnegative (`dirBoxNorm_nonneg`). No measurability is assumed. -/
theorem norm_dirBoxNorm_le_of_ae_norm_le [IsProbabilityMeasure μ] {f : G → ℂ} {C : ℝ}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖dirBoxNorm μ ν f‖ ≤ C := by
  obtain ⟨x, hx⟩ := hf.exists
  refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero) ((norm_nonneg _).trans hx) ?_
  rw [← norm_pow, dirBoxNorm_pow_eq_re_dirBoxInner]
  exact (Complex.abs_re_le_norm _).trans (norm_dirBoxInner_le_of_ae_norm_le μ ν fun _ ↦ hf)

/-- For a probability measure `μ`, the directional box norm of a function bounded almost everywhere
by `C` in norm is at most `C`. No measurability is assumed. -/
theorem dirBoxNorm_le_of_ae_norm_le [IsProbabilityMeasure μ] {f : G → ℂ} {C : ℝ}
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : dirBoxNorm μ ν f ≤ C :=
  (le_abs_self _).trans (norm_dirBoxNorm_le_of_ae_norm_le μ ν hf)

/-! ### The Gowers–Cauchy–Schwarz inequality -/

/-- **The Gowers–Cauchy–Schwarz inequality for directional box norms.** In positive dimension, for a
family of functions in `L^(2 ^ k)(μ)`, the norm of the directional box inner product is at most the
product of the directional box norms of the members of the family. -/
theorem norm_dirBoxInner_le (hk : k ≠ 0) (f : (Fin k → Bool) → G → ℂ)
    (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ) :
    ‖dirBoxInner μ ν f‖ ≤ ∏ ω, dirBoxNorm μ ν (f ω) := by
  -- `N ω x` is the box norm of the function on the directions attached to the base point `x`.
  set N : (Fin k → Bool) → G → ℝ := fun ω x ↦ boxNorm ν fun y ↦ f ω (x + ∑ i, y i)
  have hN (ω : Fin k → Bool) : MemLp (N ω) (2 ^ k) μ := memLp_boxNorm_add_sum μ ν hk (hf ω)
  have hN_norm (ω : Fin k → Bool) (x : G) : ‖N ω x‖ = N ω x :=
    Real.norm_of_nonneg (boxNorm_nonneg ν hk _)
  have hsum : ∑ _ω : Fin k → Bool, ((2 : ℝ≥0∞) ^ k)⁻¹ = 1 := by simp [ENNReal.mul_inv_cancel]
  have hHolder := integral_prod_norm_le_prod_eLpNorm (s := univ) (fun ω _ ↦ hN ω) hsum
  simp only [hN_norm] at hHolder
  calc ‖dirBoxInner μ ν f‖ ≤ ∫ x, ‖boxInner ν fun ω y ↦ f ω (x + ∑ i, y i)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, ∏ ω, N ω x ∂μ := by
        refine integral_mono_ae (integrable_boxInner_add_sum μ ν hf).norm
          (integrable_fun_prod_of_memLp (fun ω _ ↦ hN ω) hsum) ?_
        filter_upwards [ae_all_iff.2 fun ω ↦ ae_memLp_add_sum μ ν (hf ω)] with x hx
        exact norm_boxInner_le ν hk _ hx
    _ ≤ ∏ ω, (eLpNorm (N ω) (2 ^ k) μ).toReal := hHolder
    _ = ∏ ω, dirBoxNorm μ ν (f ω) :=
        prod_congr rfl fun ω _ ↦ toReal_eLpNorm_boxNorm_add_sum_eq_dirBoxNorm μ ν hk (hf ω)

/-- For a probability measure `μ`, when the functions at all vertices but `ω₀` are almost everywhere
bounded by `1` in norm, the real part of the directional box inner product is at most the
directional box norm of the function at `ω₀`. In dimension zero the two are equal. -/
theorem re_dirBoxInner_le_dirBoxNorm_of_ae_norm_le_one [IsProbabilityMeasure μ]
    {f : (Fin k → Bool) → G → ℂ} (ω₀ : Fin k → Bool) (hf : ∀ ω, MemLp (f ω) (2 ^ k) μ)
    (hf_le : ∀ ω ≠ ω₀, ∀ᵐ x ∂μ, ‖f ω x‖ ≤ 1) :
    (dirBoxInner μ ν f).re ≤ dirBoxNorm μ ν (f ω₀) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [show f = fun _ ↦ f ω₀ from funext fun ω ↦ congrArg f (Subsingleton.elim ω ω₀)]
    simp [dirBoxNorm_def]
  refine (Complex.re_le_norm _).trans ((norm_dirBoxInner_le μ ν hk f hf).trans ?_)
  rw [← mul_prod_erase univ _ (mem_univ ω₀)]
  exact mul_le_of_le_one_right (dirBoxNorm_nonneg μ ν hk _) <|
    prod_le_one₀ (fun ω _ ↦ dirBoxNorm_nonneg μ ν hk _) fun ω hω ↦
      dirBoxNorm_le_of_ae_norm_le μ ν (hf_le ω (ne_of_mem_erase hω))

/-! ### The triangle inequality -/

/-- **The triangle inequality for directional box norms**, for functions in `L^(2 ^ k)(μ)`. -/
theorem dirBoxNorm_add_le {f g : G → ℂ} (hf : MemLp f (2 ^ k) μ) (hg : MemLp g (2 ^ k) μ) :
    dirBoxNorm μ ν (f + g) ≤ dirBoxNorm μ ν f + dirBoxNorm μ ν g := by
  have hle : ∀ᵐ x ∂μ, boxNorm ν (fun y ↦ (f + g) (x + ∑ i, y i)) ≤
      boxNorm ν (fun y ↦ f (x + ∑ i, y i)) + boxNorm ν (fun y ↦ g (x + ∑ i, y i)) := by
    filter_upwards [ae_memLp_add_sum μ ν hf, ae_memLp_add_sum μ ν hg] with x hfx hgx
    exact boxNorm_add_le ν hfx hgx
  rcases eq_or_ne k 0 with rfl | hk
  · -- In dimension zero the directional box norm is the integral of the box norms.
    have hint {h : G → ℂ} (hh : MemLp h (2 ^ 0) μ) :
        Integrable (fun x ↦ boxNorm ν fun y ↦ h (x + ∑ i, y i)) μ :=
      (integrable_boxInner_add_sum μ ν fun _ ↦ hh).re.congr <| ae_of_all _ fun x ↦ by
        simpa using (boxNorm_pow_eq_re_boxInner ν fun y ↦ h (x + ∑ i, y i)).symm
    have heq {h : G → ℂ} (hh : MemLp h (2 ^ 0) μ) :
        dirBoxNorm μ ν h = ∫ x, boxNorm ν (fun y ↦ h (x + ∑ i, y i)) ∂μ := by
      simpa using dirBoxNorm_pow_eq_integral_boxNorm_pow μ ν hh
    rw [heq (hf.add hg), heq hf, heq hg, ← integral_add (hint hf) (hint hg)]
    exact integral_mono_ae (hint (hf.add hg)) ((hint hf).add (hint hg)) hle
  -- In positive dimension this is Minkowski's inequality in the base point.
  have hF := memLp_boxNorm_add_sum μ ν hk hf
  have hG := memLp_boxNorm_add_sum μ ν hk hg
  rw [← toReal_eLpNorm_boxNorm_add_sum_eq_dirBoxNorm μ ν hk (hf.add hg),
    ← toReal_eLpNorm_boxNorm_add_sum_eq_dirBoxNorm μ ν hk hf,
    ← toReal_eLpNorm_boxNorm_add_sum_eq_dirBoxNorm μ ν hk hg,
    ← ENNReal.toReal_add hF.eLpNorm_ne_top hG.eLpNorm_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hF.eLpNorm_ne_top, hG.eLpNorm_ne_top⟩) <|
    (eLpNorm_mono_ae_real (memLp_boxNorm_add_sum μ ν hk (hf.add hg)).aestronglyMeasurable
      (hle.mono fun x hx ↦ ?_)).trans <|
      eLpNorm_add_le (one_le_pow₀ one_le_two)
  rwa [Real.norm_of_nonneg (boxNorm_nonneg ν hk _)]

end Integrability

/-! ### Dependence on a parameter -/

section Parameter

variable [MeasurableAdd₂ G] [SFinite μ] [∀ i, SigmaFinite (ν i)] {A : Type*} [MeasurableSpace A]

/-- The directional box inner product of a jointly measurable family of functions, depending on a
parameter, is measurable in the parameter. -/
theorem measurable_dirBoxInner_of_prod {f : (Fin k → Bool) → A → G → ℂ}
    (hf : ∀ ω, Measurable (Function.uncurry (f ω))) :
    Measurable fun a ↦ dirBoxInner μ ν fun ω ↦ f ω a := by
  simp only [dirBoxInner_def, boxInner_def]
  have h : Measurable fun z : (A × G) × ((Fin k → G) × (Fin k → G)) ↦
      ∏ ω, conjPow ω (f ω z.1.1 (z.1.2 + ∑ i, select ω z.2.1 z.2.2 i)) :=
    Finset.measurable_fun_prod _ fun ω _ ↦ (continuous_conjPow ω).measurable.comp <|
      (hf ω).comp (f := fun z : (A × G) × ((Fin k → G) × (Fin k → G)) ↦
        (z.1.1, z.1.2 + ∑ i, select ω z.2.1 z.2.2 i)) (by fun_prop)
  exact h.stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable

/-- The directional box norm of a jointly measurable function depending on a parameter is measurable
in the parameter. -/
theorem measurable_dirBoxNorm_of_prod {f : A → G → ℂ} (hf : Measurable (Function.uncurry f)) :
    Measurable fun a ↦ dirBoxNorm μ ν (f a) := by
  simp only [dirBoxNorm_def]
  exact (Complex.measurable_re.comp
    (measurable_dirBoxInner_of_prod μ ν fun _ ↦ hf)).pow_const _

end Parameter

/-! ### Splitting off a direction -/

section Inductive

variable [MeasurableAdd₂ G] [SFinite μ] [μ.IsAddRightInvariant] (ν : Fin (k + 1) → Measure G)
  [∀ i, IsProbabilityMeasure (ν i)]

/-- For functions in `L^(2 ^ (k + 1))(μ)`, the box inner products along the directions
`ν 1, …, ν k` of the functions
`y ↦ f (Fin.cons false ω) (x + ∑ i, y i + h) * conj (f (Fin.cons true ω) (x + ∑ i, y i + h'))` are
integrable in the base point `x` and the pair `(h, h')` of points of the direction `ν 0`. -/
private theorem integrable_boxInner_tail_add_sum {f : (Fin (k + 1) → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ (k + 1)) μ) :
    Integrable (fun z : G × (G × G) ↦ boxInner (Fin.tail ν) fun ω y ↦
        f (Fin.cons false ω) (z.1 + ∑ i, y i + z.2.1) *
          conj (f (Fin.cons true ω) (z.1 + ∑ i, y i + z.2.2)))
      (μ.prod ((ν 0).prod (ν 0))) := by
  have (i : Fin k) : IsProbabilityMeasure (Fin.tail ν i) :=
    inferInstanceAs (IsProbabilityMeasure (ν i.succ))
  -- Every vertex is a translate of the base point by a function of the other variables.
  have hg (ω : Fin (k + 1) → Bool) :
      Measurable fun p : (G × G) × ((Fin k → G) × (Fin k → G)) ↦
        ∑ i, select (Fin.tail ω) p.2.1 p.2.2 i + if ω 0 then p.1.2 else p.1.1 := by
    split_ifs <;> fun_prop
  have h := (measurePreserving_prodAssoc μ ((ν 0).prod (ν 0))
    ((Measure.pi (Fin.tail ν)).prod (Measure.pi (Fin.tail ν)))).integrable_comp_of_integrable
      (integrable_prod_conjPow_add_comp (Fintype.card_fin _) hg hf)
  refine h.integral_prod_left.congr (ae_of_all _ fun z ↦ ?_)
  simp [boxInner_def, DiscreteCube.prod_cons, conjPow_cons, prod_mul_distrib, add_assoc,
    MeasurableEquiv.prodAssoc]

/-- For functions in `L^(2 ^ (k + 1))(μ)`, the directional box inner products along `ν 1, …, ν k`
of the families
`x ↦ f (Fin.cons false ω) (x + h) * conj (f (Fin.cons true ω) (x + h'))` are integrable in the pair
`(h, h')` of points of the direction `ν 0`. -/
theorem integrable_dirBoxInner_tail {f : (Fin (k + 1) → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ (k + 1)) μ) :
    Integrable (fun h : G × G ↦ dirBoxInner μ (Fin.tail ν) fun ω x ↦
        f (Fin.cons false ω) (x + h.1) * conj (f (Fin.cons true ω) (x + h.2)))
      ((ν 0).prod (ν 0)) :=
  (integrable_boxInner_tail_add_sum μ ν hf).integral_prod_right

/-- **Splitting off the first direction.** For functions in `L^(2 ^ (k + 1))(μ)`, the directional
box inner product along `ν 0, …, ν k` is the average, over pairs `(h, h')` of points of the
direction `ν 0`, of the directional box inner product along `ν 1, …, ν k` of the family whose
function at `ω` is `x ↦ f (Fin.cons false ω) (x + h) * conj (f (Fin.cons true ω) (x + h'))`. -/
theorem dirBoxInner_eq_integral_dirBoxInner {f : (Fin (k + 1) → Bool) → G → ℂ}
    (hf : ∀ ω, MemLp (f ω) (2 ^ (k + 1)) μ) :
    dirBoxInner μ ν f = ∫ h : G × G, dirBoxInner μ (Fin.tail ν) (fun ω x ↦
        f (Fin.cons false ω) (x + h.1) * conj (f (Fin.cons true ω) (x + h.2)))
      ∂((ν 0).prod (ν 0)) := by
  simp only [dirBoxInner_def]
  rw [← integral_integral_swap (integrable_boxInner_tail_add_sum μ ν hf)]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun ω ↦ ae_memLp_add_sum μ ν (hf ω)] with x hx
  rw [boxInner_eq_integral_boxInner ν _ hx]
  simp only [Fin.sum_cons, add_assoc, add_comm (Finset.sum _ _)]

/-- **The inductive formula for directional box norms.** For `f` in `L^(2 ^ (k + 1))(μ)` and any
direction `ν i`, the `2 ^ (k + 1)`-th power of the directional box norm of `f` is the average, over
pairs `(h, h')` of points of that direction, of the `2 ^ k`-th power of the directional box norm
along the other directions of `x ↦ f (x + h) * conj (f (x + h'))`. The other directions are
`Fin.tail ν` for `i = 0` (`Fin.removeNth_zero`) and `Fin.init ν` for `i = Fin.last k`
(`Fin.removeNth_last`). -/
theorem dirBoxNorm_pow_eq_integral_dirBoxNorm_pow (i : Fin (k + 1)) {f : G → ℂ}
    (hf : MemLp f (2 ^ (k + 1)) μ) :
    dirBoxNorm μ ν f ^ 2 ^ (k + 1) = ∫ h : G × G,
      dirBoxNorm μ (i.removeNth ν) (fun x ↦ f (x + h.1) * conj (f (x + h.2))) ^ 2 ^ k
      ∂((ν i).prod (ν i)) := by
  -- Move the direction `ν i` to the front.
  set ν' : Fin (k + 1) → Measure G := fun j ↦ ν (i.cycleRange.symm j)
  have h0 : ν' 0 = ν i := congrArg ν i.cycleRange_symm_zero
  have htail : Fin.tail ν' = i.removeNth ν :=
    funext fun j ↦ congrArg ν (i.cycleRange_symm_succ j)
  rw [← dirBoxNorm_perm μ ν i.cycleRange.symm f, ← h0, ← htail]
  have (j : Fin k) : IsProbabilityMeasure (Fin.tail ν' j) :=
    inferInstanceAs (IsProbabilityMeasure (ν' j.succ))
  simp only [dirBoxNorm_pow_eq_re_dirBoxInner]
  rw [dirBoxInner_eq_integral_dirBoxInner μ ν' fun _ ↦ hf]
  exact (integral_re (integrable_dirBoxInner_tail μ ν' fun _ ↦ hf)).symm

end Inductive

/-! ### Translation invariance -/

section Translation

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] (μ : Measure G)
  [μ.IsAddRightInvariant] (ν : Fin k → Measure G)

/-- Translating every member of a family by the same element does not change its directional box
inner product. -/
theorem dirBoxInner_comp_add_right (f : (Fin k → Bool) → G → ℂ) (a : G) :
    dirBoxInner μ ν (fun ω x ↦ f ω (x + a)) = dirBoxInner μ ν f := by
  simp only [dirBoxInner_def, add_right_comm _ _ a]
  exact integral_add_right_eq_self (fun x ↦ boxInner ν fun ω y ↦ f ω (x + ∑ i, y i)) a

/-- The directional box norm is invariant under translations. -/
@[simp]
theorem dirBoxNorm_comp_add_right (f : G → ℂ) (a : G) :
    dirBoxNorm μ ν (fun x ↦ f (x + a)) = dirBoxNorm μ ν f := by
  rw [dirBoxNorm_def, dirBoxNorm_def, dirBoxInner_comp_add_right μ ν (fun _ ↦ f) a]

end Translation

end TauCeti.MeasureTheory
