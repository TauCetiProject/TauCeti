/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Cauchy.CayleyAngle
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.Basic.Complex.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Cauchy.PDF

/-!
# The rational orthonormal basis of `L²(ℝ)`

For `n : ℤ` let `φ_n (x) = π ^ (-1/2) (1 + i x) ^ n / (1 - i x) ^ (n + 1)`. These rational functions
form a Hilbert basis of `L²(ℝ)`.

The Cayley angle `θ = π + 2 arctan x` carries the standard Cauchy distribution to the Haar
probability measure of the circle, and
`φ_n (x) = π ^ (-1/2) (-1) ^ n e ^ {i n θ} / (1 - i x)`. So the statement is the completeness of the
trigonometric system, read on the line.

## Main definitions

* `TauCeti.cayleyRational`: the function `φ_n`.
* `TauCeti.cayleyRationalLp`: its class in `L²(ℝ)`.
* `TauCeti.cayleyRationalBasis`: the Hilbert basis `(φ_n)` of `L²(ℝ)`.

## Main results

* `TauCeti.continuous_cayleyRational`, `TauCeti.conj_cayleyRational`: `φ_n` is continuous, and its
  conjugate is `φ_{-n-1}`.
* `TauCeti.cayleyRational_eq_fourier`: the formula for `φ_n` in terms of the Cayley angle.
* `TauCeti.norm_cayleyRational_sq`: `|φ_n (x)| ^ 2 = 1 / (π (1 + x ^ 2))`.
* `TauCeti.memLp_cayleyRational`: `φ_n` is square integrable.
* `TauCeti.orthonormal_cayleyRationalLp`, `TauCeti.span_cayleyRationalLp_closure_eq_top`: the
  classes are orthonormal, and their span is dense.
* `TauCeti.integral_cayleyRational_mul_cayleyRational`: `∫ φ_m φ_n` is `1` if `m + n = -1`, and `0`
  otherwise.
* `TauCeti.exists_orthonormal_cayley`: the two statements together, with representatives.

## References

* F. W. King, *Hilbert Transforms*, Vol. 1, Cambridge University Press, 2009, (4.328)–(4.344),
  pp. 195–197.
-/

public section

noncomputable section

open Complex MeasureTheory ProbabilityTheory
open scoped ComplexConjugate InnerProductSpace Real

namespace TauCeti

/-- The rational function `π ^ (-1/2) (1 + i x) ^ n / (1 - i x) ^ (n + 1)` on the line. -/
def cayleyRational (n : ℤ) (x : ℝ) : ℂ :=
  (√π : ℂ)⁻¹ * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1))

/-- The defining formula of `cayleyRational`. -/
theorem cayleyRational_def (n : ℤ) (x : ℝ) :
    cayleyRational n x = (√π : ℂ)⁻¹ * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1)) :=
  (rfl)

/-- `φ_0` is a multiple of the Cauchy kernel at `-i`. -/
theorem cayleyRational_zero (t : ℝ) :
    cayleyRational 0 t = (√π : ℂ)⁻¹ * I * ((t : ℂ) - -I)⁻¹ := by
  have h : 1 - I * (t : ℂ) = -I * (t + I) := by
    simpa using (neg_I_mul_add_mul_I 1 t).symm
  simp [cayleyRational_def, h, mul_assoc, mul_comm I (_ + _)⁻¹]

/-- The product of `φ_n` with the Cauchy kernel at `-i` is a multiple of `φ_0 φ_n`. -/
theorem inv_sub_mul_cayleyRational (n : ℤ) (t : ℝ) :
    ((t : ℂ) - -I)⁻¹ * cayleyRational n t =
      -(√π : ℂ) * I * (cayleyRational 0 t * cayleyRational n t) := by
  have hπ : (√π : ℂ) * (√π : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos))
  rw [cayleyRational_zero]
  linear_combination (((t : ℂ) - -I)⁻¹ * cayleyRational n t) * (I_sq * (√π : ℂ) * (√π : ℂ)⁻¹ - hπ)

/-- The recurrence `φ_{n+1} = 2 i φ_n / (t + i) - φ_n`. -/
theorem cayleyRational_add_one (n : ℤ) (t : ℝ) :
    cayleyRational (n + 1) t =
      2 * I * (((t : ℂ) - -I)⁻¹ * cayleyRational n t) - cayleyRational n t := by
  have h₂ : 1 - I * (t : ℂ) ≠ 0 := ne_zero_of_re_pos (by simp)
  have h₃ : 1 + I * (t : ℂ) ≠ 0 := ne_zero_of_re_pos (by simp)
  have h₄ : (t : ℂ) - -I = I * (1 - I * t) := by linear_combination (t : ℂ) * I_sq
  rw [cayleyRational_def, cayleyRational_def, zpow_add_one₀ h₂ (n + 1), zpow_add_one₀ h₃, h₄]
  field_simp
  ring

/-- The functions `φ_n` are continuous: their denominators do not vanish on the line. -/
@[fun_prop]
theorem continuous_cayleyRational (n : ℤ) : Continuous (cayleyRational n) := by
  have h : cayleyRational n = fun x : ℝ ↦
      (√π : ℂ)⁻¹ * ((1 + I * x) ^ n / (1 - I * x) ^ (n + 1)) := funext (cayleyRational_def n)
  have hsub (x : ℝ) : 1 - I * x ≠ 0 := ne_zero_of_re_pos (by simp)
  rw [h]
  refine continuous_const.mul (Continuous.div₀ ?_ ?_ fun x ↦
    zpow_ne_zero _ (hsub x))
  · exact Continuous.zpow₀ (by fun_prop) n fun x ↦ .inl (ne_zero_of_re_pos (by simp))
  · exact Continuous.zpow₀ (by fun_prop) (n + 1) fun x ↦ .inl (hsub x)

/-- Conjugation exchanges the functions of index `n` and `-n - 1`. -/
theorem conj_cayleyRational (n : ℤ) (x : ℝ) :
    conj (cayleyRational n x) = cayleyRational (-n - 1) x := by
  simp only [cayleyRational_def, map_mul, map_inv₀, map_div₀, map_zpow₀, map_add, map_sub, map_one,
    conj_ofReal, conj_I, neg_mul, sub_neg_eq_add, ← sub_eq_add_neg, sub_add_cancel]
  rw [← neg_add', zpow_neg, zpow_neg, inv_div_inv]

/-! ### Reading the circle on the line -/

local instance cayleyBasisTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- In terms of the Cayley angle `θ = π + 2 arctan x`, the function `φ_n` is
`π ^ (-1/2) (-1) ^ n e ^ {i n θ} / (1 - i x)`. -/
theorem cayleyRational_eq_fourier (n : ℤ) (x : ℝ) :
    cayleyRational n x =
      (√π : ℂ)⁻¹ *
        ((-1) ^ n * AddCircle.fourier n (cayleyAngle x : AddCircle (2 * π)) * (1 - I * x)⁻¹) := by
  have hexp : AddCircle.fourier n (cayleyAngle x : AddCircle (2 * π)) =
      (((x : ℂ) - I) / ((x : ℂ) + I)) ^ n := by
    rw [AddCircle.fourier_coe_two_pi, mul_assoc, Complex.exp_intCast_mul, exp_cayleyAngle_mul_I]
  have hxI : (x : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  have hsub : 1 - I * x ≠ 0 := ne_zero_of_re_pos (by simp)
  have hbase : -1 * (((x : ℂ) - I) / ((x : ℂ) + I)) = (1 + I * x) / (1 - I * x) := by
    rw [← mul_div_assoc, div_eq_div_iff hxI hsub]
    linear_combination (-2 * (x : ℂ)) * I_sq
  rw [cayleyRational_def, hexp, ← mul_zpow, hbase, div_zpow,
    zpow_add_one₀ hsub, div_mul_eq_div_div, ← div_eq_mul_inv]

/-- The squared modulus of `φ_n` is the density `1 / (π (1 + x ^ 2))` of the standard Cauchy
distribution, for every `n`. -/
theorem norm_cayleyRational_sq (n : ℤ) (x : ℝ) :
    ‖cayleyRational n x‖ ^ 2 = cauchyPDFReal 0 1 x := by
  have h : ‖1 - I * x‖ ^ 2 = 1 + x ^ 2 := by
    rw [← normSq_eq_norm_sq]
    simp [normSq_apply, sq]
  have hπ : ‖(√π : ℂ)‖ ^ 2 = π := by
    rw [norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt Real.pi_pos.le]
  rw [cayleyRational_eq_fourier, cauchyPDFReal_def, AddCircle.fourier_apply]
  simp only [norm_mul, norm_inv, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Circle.norm_coe,
    mul_pow, inv_pow, h, hπ]
  simp [add_comm]

/-- The functions `φ_n` are square integrable. -/
theorem memLp_cayleyRational (n : ℤ) : MemLp (cayleyRational n) 2 := by
  rw [memLp_two_iff_integrable_sq_norm (continuous_cayleyRational n).aestronglyMeasurable]
  simpa only [norm_cayleyRational_sq] using integrable_cauchyPDFReal 0 (γ := 1)

/-- The class of `φ_n` in `L²(ℝ)`. -/
def cayleyRationalLp (n : ℤ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_cayleyRational n).toLp

/-- The class `cayleyRationalLp n` is represented by `cayleyRational n`. -/
theorem coeFn_cayleyRationalLp (n : ℤ) : cayleyRationalLp n =ᵐ[volume] cayleyRational n :=
  (memLp_cayleyRational n).coeFn_toLp

/-- The Fourier kernel against `(1 - i x) z` for the Cauchy distribution, as the pairing of `z` with
`φ_n x` for Lebesgue measure. -/
private theorem cauchyPDFReal_smul_fourier_mul (n : ℤ) (x : ℝ) (z : ℂ) :
    cauchyPDFReal 0 1 x •
      (AddCircle.fourier (-n) (cayleyAngle x : AddCircle (2 * π)) * ((1 - I * x) * z)) =
      (√π : ℂ)⁻¹ * (-1) ^ n * ⟪cayleyRational n x, z⟫_ℂ := by
  have hπ : (√π : ℂ)⁻¹ * (√π : ℂ)⁻¹ = (π : ℂ)⁻¹ := by
    rw [← mul_inv, ← ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hone : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
  have hsq : (1 + I * x) * (1 - I * x) = 1 + (x : ℂ) ^ 2 := by
    simpa [mul_comm I] using Complex.ofReal_add_mul_I_mul_sub_mul_I 1 x
  have hconj : conj (cayleyRational n x) = (√π : ℂ)⁻¹ * ((-1) ^ n *
      AddCircle.fourier (-n) (cayleyAngle x : AddCircle (2 * π)) * (1 + I * x)⁻¹) := by
    simp only [cayleyRational_eq_fourier, AddCircle.fourier_neg, map_mul, map_inv₀, map_zpow₀,
      map_neg, map_sub, map_one, conj_ofReal, conj_I, neg_mul, sub_neg_eq_add]
  have hpdf : (cauchyPDFReal 0 1 x : ℂ) = (π : ℂ)⁻¹ * ((1 + I * x) * (1 - I * x))⁻¹ := by
    rw [hsq, cauchyPDFReal_def]
    push_cast
    simp [add_comm]
  rw [RCLike.inner_apply, hconj, real_smul, hpdf, mul_inv, ← hπ]
  have h : 1 - I * x ≠ 0 := ne_zero_of_re_pos (by simp)
  linear_combination ((√π : ℂ)⁻¹ * (√π : ℂ)⁻¹ * (1 + I * x)⁻¹ *
    AddCircle.fourier (-n) (cayleyAngle x : AddCircle (2 * π)) * z) * (inv_mul_cancel₀ h - hone)

/-- If `G` on the circle is read on the line, through the Cayley angle, as `(1 - i x) f(x)`, then up
to the factor `π ^ (-1/2) (-1) ^ n` its Fourier coefficient of index `n` is the inner product of
`φ_n` with `f` in `L²(ℝ)`. -/
theorem fourierCoeff_eq_inner_cayleyRationalLp (f : Lp ℂ 2 (volume : Measure ℝ))
    {G : AddCircle (2 * π) → ℂ}
    (hG : ∀ᵐ x : ℝ, G (cayleyAngle x) = (1 - I * x) * f x) (n : ℤ) :
    AddCircle.fourierCoeff G n = (√π : ℂ)⁻¹ * (-1) ^ n * ⟪cayleyRationalLp n, f⟫_ℂ := by
  rw [AddCircle.fourierCoeff, ← measurePreserving_coe_cayleyAngle.integral_comp
    measurableEmbedding_coe_cayleyAngle, Probability.integral_cauchyMeasure_eq 0 one_ne_zero,
    L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hG, coeFn_cayleyRationalLp n] with x hx hn
  rw [hx, hn, smul_eq_mul, cauchyPDFReal_smul_fourier_mul]

/-- The classes of the functions `φ_n` are orthonormal in `L²(ℝ)`. -/
theorem orthonormal_cayleyRationalLp : Orthonormal ℂ cayleyRationalLp := by
  rw [orthonormal_iff_ite]
  intro m n
  have hπ : (√π : ℂ)⁻¹ ≠ 0 := inv_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos))
  have hone (k : ℤ) : ((-1 : ℂ) ^ k) ≠ 0 := zpow_ne_zero _ (by norm_num)
  -- The function `(1 - i x) φ_n (x)` is a multiple of the character of index `n`.
  have h := fourierCoeff_eq_inner_cayleyRationalLp (cayleyRationalLp n)
    (G := ((√π : ℂ)⁻¹ * (-1) ^ n) • ⇑(AddCircle.fourier n)) (by
      filter_upwards [coeFn_cayleyRationalLp n] with x hx
      rw [hx, cayleyRational_eq_fourier, Pi.smul_apply, smul_eq_mul]
      have hsub : 1 - I * x ≠ 0 := ne_zero_of_re_pos (by simp)
      linear_combination (-((√π : ℂ)⁻¹ * (-1) ^ n *
        AddCircle.fourier n (cayleyAngle x : AddCircle (2 * π)))) *
          mul_inv_cancel₀ hsub) m
  rw [AddCircle.fourierCoeff_const_smul, AddCircle.fourierCoeff_fourier, Pi.single_apply,
    smul_eq_mul] at h
  split_ifs at h ⊢ with hmn
  · subst hmn
    exact mul_left_cancel₀ (mul_ne_zero hπ (hone m)) h.symm
  · simpa [hπ, hone] using h.symm

/-- The products of the functions `φ_n` integrate to `∫ φ_m φ_n = 1` if `m + n = -1`, and to `0`
otherwise. -/
theorem integral_cayleyRational_mul_cayleyRational (m n : ℤ) :
    ∫ x, cayleyRational m x * cayleyRational n x = if m + n = -1 then 1 else 0 := by
  have h := orthonormal_iff_ite.1 orthonormal_cayleyRationalLp (-m - 1) n
  have hi := (L2.toLp_inner_of_ae_eq (𝕜 := ℂ) (memLp_cayleyRational (-m - 1))
    (coeFn_cayleyRationalLp n)).symm.trans h
  simpa only [RCLike.inner_apply, conj_cayleyRational, show -(-m - 1) - 1 = m by ring,
    mul_comm, show -m - 1 = n ↔ m + n = -1 by omega] using hi

/-- The classes of the functions `φ_n` span a dense subspace of `L²(ℝ)`. -/
theorem span_cayleyRationalLp_closure_eq_top :
    (Submodule.span ℂ (Set.range cayleyRationalLp)).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  have hinner (n : ℤ) : ⟪cayleyRationalLp n, f⟫_ℂ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hf _ (Submodule.subset_span ⟨n, rfl⟩)
  have he := measurableEmbedding_coe_cayleyAngle
  -- Read `(1 - i x) f(x)` on the circle; all its Fourier coefficients vanish.
  let G : AddCircle (2 * π) → ℂ :=
    Function.extend (fun x : ℝ ↦ (cayleyAngle x : AddCircle (2 * π))) (fun x ↦ (1 - I * x) * f x) 0
  have hG (x : ℝ) : G (cayleyAngle x) = (1 - I * x) * f x := he.injective.extend_apply _ _ x
  have hint : Integrable G AddCircle.haarAddCircle := by
    rw [← measurePreserving_coe_cayleyAngle.integrable_comp_emb he,
      Probability.integrable_cauchyMeasure_iff 0 one_ne_zero]
    refine ((L2.integrable_inner (𝕜 := ℂ) (cayleyRationalLp 0) f).const_mul
      ((√π : ℂ)⁻¹ * (-1) ^ (0 : ℤ))).congr ?_
    filter_upwards [coeFn_cayleyRationalLp 0] with x hx
    rw [hx, ← cauchyPDFReal_smul_fourier_mul, Function.comp_apply, hG, neg_zero,
      AddCircle.fourier_zero, one_mul]
  have hzero := hint.ae_eq_zero_of_forall_fourierCoeff_eq_zero fun n ↦ by
    rw [fourierCoeff_eq_inner_cayleyRationalLp f (.of_forall hG), hinner, mul_zero]
  have hac := Probability.volume_absolutelyContinuous_cauchyMeasure 0 one_ne_zero
  refine (Lp.eq_zero_iff_ae_eq_zero).2 ?_
  filter_upwards [hac (measurePreserving_coe_cayleyAngle.quasiMeasurePreserving.ae hzero)] with x hx
  exact (mul_eq_zero.1 ((hG x).symm.trans hx)).resolve_left (ne_zero_of_re_pos (by simp))

/-- **The rational Hilbert basis of `L²(ℝ)`**, whose member of index `n : ℤ` is the class of
`π ^ (-1/2) (1 + i x) ^ n / (1 - i x) ^ (n + 1)`. -/
def cayleyRationalBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mk orthonormal_cayleyRationalLp span_cayleyRationalLp_closure_eq_top.ge

/-- The members of the basis `cayleyRationalBasis`. -/
@[simp]
theorem coe_cayleyRationalBasis : ⇑cayleyRationalBasis = cayleyRationalLp :=
  HilbertBasis.coe_mk _ _

/-- **The functions `π ^ (-1/2) (1 + i t) ^ n / (1 - i t) ^ (n + 1)`, `n : ℤ`, represent an
orthonormal family with dense span in `L²(ℝ)`.** -/
theorem exists_orthonormal_cayley :
    ∃ v : ℤ → Lp ℂ 2 (volume : Measure ℝ),
      (∀ n, ⇑(v n) =ᵐ[volume]
        fun t : ℝ ↦ (√π : ℂ)⁻¹ * ((1 + I * t) ^ n / (1 - I * t) ^ (n + 1))) ∧
      Orthonormal ℂ v ∧ (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ :=
  ⟨cayleyRationalLp, fun n ↦ (coeFn_cayleyRationalLp n).trans (.of_forall (cayleyRational_def n)),
    orthonormal_cayleyRationalLp, span_cayleyRationalLp_closure_eq_top⟩

end TauCeti
