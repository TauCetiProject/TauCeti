/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Jacobi.LimitCircle
public import TauCeti.Analysis.InnerProductSpace.Jacobi.Moment
public import TauCeti.MeasureTheory.Measure.ResolventTransform.Basic
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.PolynomialMemLp
import TauCeti.MeasureTheory.Measure.ResolventTransform.Inversion
import TauCeti.MeasureTheory.Measure.ResolventTransform.Ward

/-!
# The Weyl inequality for the solutions of a Jacobi moment problem

Let `pₙ`, `qₙ` be the polynomials of the first and second kind of a Jacobi matrix with real entries
`aₙ`, `bₙ`, and let `μ` be a solution of its moment problem, with resolvent transform
`I_μ(z) = ∫ (x - z)⁻¹ dμ(x)`. For nonreal `z` the numbers `qₙ(z) + I_μ(z) pₙ(z)` are the
coefficients `∫ pₙ(x) (x - z)⁻¹ dμ(x)` of the resolvent kernel with respect to the orthonormal
polynomials, so Bessel's inequality in `L²(μ)` gives the *Weyl inequality*

`∑ₙ |qₙ(z) + I_μ(z) pₙ(z)|² ≤ Im I_μ(z) / Im z`.

It holds whether or not `μ` is the only solution. In particular the sequence `q_z + I_μ(z) p_z` is
square summable. As a solution `μ` always exists and `I_μ(z) ≠ 0`, for nonreal `z` the sequence
`p_z` is square summable exactly when `q_z` is; with the independence of the spectral parameter
(`Memℓp.jacobiMatrix_kindSeq`) this is the limit-point/limit-circle alternative. If there are two
solutions, their transforms differ at some nonreal `z`, so `p_z` is square summable there. Hence
an indeterminate moment problem is in the limit circle case, and the solution is unique as soon as
`p_z` is not square summable for one complex number `z`, real or not.

The entries `aₙ`, `bₙ` are arbitrary real numbers. If some `aₘ` vanishes, then `pₙ = qₙ = 0` for all
`n > m` by the definition of the two kinds, and the sums are finite.

## Main statements

* `TauCeti.JacobiMatrix.integral_firstKind_mul_resolvent`:
  `∫ pₙ(x) (x - z)⁻¹ dμ(x) = qₙ(z) + I_μ(z) pₙ(z)` for a solution `μ` and nonreal `z`.
* `TauCeti.JacobiMatrix.tsum_norm_sq_le`: the Weyl inequality.
* `TauCeti.JacobiMatrix.memℓp_secondKindSeq_add_smul_firstKindSeq`: `q_z + I_μ(z) p_z ∈ ℓ²` for a
  solution `μ` and nonreal `z`.
* `TauCeti.JacobiMatrix.memℓp_secondKindSeq_iff_memℓp_firstKindSeq`: `q_z ∈ ℓ²` exactly when
  `p_z ∈ ℓ²`, for nonreal `z`.
* `TauCeti.JacobiMatrix.memℓp_firstKindSeq_iff`: the limit-point/limit-circle alternative.
* `TauCeti.JacobiMatrix.memℓp_kindSeq_of_not_subsingleton_jacobiMeasures`: if the moment problem
  has two solutions, then `p_z, q_z ∈ ℓ²` for every complex `z`.
* `TauCeti.JacobiMatrix.subsingleton_jacobiMeasures_of_not_memℓp_firstKindSeq`: if `p_z ∉ ℓ²` for
  one complex `z`, then the moment problem has at most one solution.

## References

* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer, Cham, 2017,
  Propositions 5.18 and 5.21, pp. 106–107, Corollary 5.22, p. 108, and Theorem 6.16, pp. 130–131.
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial
open scoped ENNReal InnerProductSpace

namespace TauCeti.JacobiMatrix

variable {a b : ℕ → ℝ} {μ : Measure ℝ} {z : ℂ}

/-- The coefficients of the resolvent kernel with respect to the polynomials of the first kind: for
a solution `μ` of the moment problem and nonreal `z`,
`∫ pₙ(x) (x - z)⁻¹ dμ(x) = qₙ(z) + I_μ(z) pₙ(z)` (Schmüdgen 2017, Proposition 5.21). -/
theorem integral_firstKind_mul_resolvent (hμ : μ ∈ jacobiMeasures a b) (hz : z.im ≠ 0) (n : ℕ) :
    ∫ x : ℝ, (((firstKind a b n).eval x : ℝ) : ℂ) * resolvent z x ∂μ =
      secondKindSeq a b z n + resolventTransform μ z * firstKindSeq a b z n := by
  obtain ⟨_, hmom⟩ := mem_jacobiMeasures.1 hμ
  have hp (q : ℝ[X]) : Integrable (fun x : ℝ ↦ ((q.eval x : ℝ) : ℂ)) μ :=
    (integrable_eval_of_forall_integrable_pow (fun k ↦ (hmom k).1) q).ofReal
  have hr (q : ℝ[X]) : Integrable (fun x : ℝ ↦ ((q.eval x : ℝ) : ℂ) * resolvent z x) μ :=
    (hp q).mul_bdd (continuous_resolvent_real hz).aestronglyMeasurable
      (.of_forall fun x ↦ norm_resolvent_real_le z x hz)
  -- The left side is the value at `pₙ` of a linear functional `F` on the polynomials.
  obtain ⟨F, hF⟩ : ∃ F : ℝ[X] →ₗ[ℝ] ℂ,
      ∀ q, F q = ∫ x : ℝ, ((q.eval x : ℝ) : ℂ) * resolvent z x ∂μ :=
    ⟨{  toFun q := ∫ x : ℝ, ((q.eval x : ℝ) : ℂ) * resolvent z x ∂μ
        map_add' q r := by simp only [eval_add, ofReal_add, add_mul, integral_add (hr q) (hr r)]
        map_smul' c q := by
          simp only [smul_eq_C_mul, eval_mul, eval_C, ofReal_mul, mul_assoc, integral_const_mul,
            RingHom.id_apply, real_smul] }, fun _ ↦ rfl⟩
  -- Since `x / (x - z) = 1 + z / (x - z)`, it satisfies `F(X q) = ∫ q dμ + z F(q)`.
  have hX (q : ℝ[X]) : F (X * q) = ((∫ x, q.eval x ∂μ : ℝ) : ℂ) + z * F q := by
    rw [hF, hF, ← integral_const_mul, ← integral_complex_ofReal,
      ← integral_add (hp q) ((hr q).const_mul _)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have h := (spectrum.resolvent_eq_iff_mul_left_eq_one (mem_resolventSet_real hz x)).1 rfl
    rw [Complex.coe_algebraMap] at h
    simp only [eval_mul, eval_X, ofReal_mul]
    linear_combination ((q.eval x : ℝ) : ℂ) * h
  have h0 (n : ℕ) : ∫ x, (firstKind a b n).eval x ∂μ = if 0 = n then 1 else 0 := by
    simpa using integral_firstKind_mul_firstKind hμ (m := 0) (n := n) (by simp)
  have hF0 : F (firstKind a b 0) = resolventTransform μ z := by
    simp [hF, resolventTransform_apply]
  rw [← hF]
  induction n using Nat.twoStepInduction with
  | zero => rw [hF0, secondKindSeq_zero, firstKindSeq_zero, zero_add, mul_one]
  | one =>
    have h : firstKind a b 1 = (a 0)⁻¹ • (X * firstKind a b 0 - b 0 • firstKind a b 0) := by
      simp [smul_eq_C_mul]
    rw [h, map_smul, map_sub, map_smul, hX, h0, hF0, secondKindSeq_one, firstKindSeq_one]
    simp only [real_smul, ofReal_inv, ite_true, ofReal_one]
    ring
  | more n ih₀ ih₁ =>
    have h : firstKind a b (n + 2) = (a (n + 1))⁻¹ • (X * firstKind a b (n + 1) -
        b (n + 1) • firstKind a b (n + 1) - a n • firstKind a b n) := by
      simp only [firstKind_add_two, smul_eq_C_mul, sub_mul]
    rw [h, map_smul, map_sub, map_sub, map_smul, map_smul, hX, h0, ih₀, ih₁,
      secondKindSeq_add_two, firstKindSeq_add_two, ite_eq_right (by omega)]
    simp only [real_smul, ofReal_inv, ofReal_zero]
    ring

/-- For a solution `μ`, the polynomials `pₙ` with `aⱼ ≠ 0` for all `j < n` are orthonormal in the
complex space `L²(μ)`. -/
private theorem orthonormal_toLp_firstKind (hμ : μ ∈ jacobiMeasures a b)
    (hp : ∀ n, MemLp (fun x : ℝ ↦ (((firstKind a b n).eval x : ℝ) : ℂ)) 2 μ) :
    Orthonormal ℂ fun n : {n : ℕ // ∀ j < n, a j ≠ 0} ↦ (hp n).toLp _ := by
  refine orthonormal_iff_ite.2 fun m n ↦ ?_
  have h := integral_firstKind_mul_firstKind hμ (m := m) (n := n)
    fun j hj ↦ m.property j (hj.trans_le (min_le_left _ _))
  rw [L2.toLp_inner_of_ae_eq (hp m) (hp n).coeFn_toLp]
  simp only [RCLike.inner_apply', conj_ofReal, ← ofReal_mul, integral_complex_ofReal, h,
    Subtype.ext_iff]
  split_ifs <;> simp

/-- **The Weyl inequality** (Schmüdgen 2017, Proposition 5.21, (5.39)): for a solution `μ` of the
moment problem and nonreal `z`, the series `∑ₙ |qₙ(z) + I_μ(z) pₙ(z)|²` converges and its sum is at
most `Im I_μ(z) / Im z`. -/
theorem tsum_norm_sq_le (hμ : μ ∈ jacobiMeasures a b) (hz : z.im ≠ 0) :
    Summable (fun n ↦
        ‖secondKindSeq a b z n + resolventTransform μ z * firstKindSeq a b z n‖ ^ 2) ∧
      ∑' n, ‖secondKindSeq a b z n + resolventTransform μ z * firstKindSeq a b z n‖ ^ 2 ≤
        (resolventTransform μ z).im / z.im := by
  obtain ⟨_, hmom⟩ := mem_jacobiMeasures.1 hμ
  have hp (n : ℕ) : MemLp (fun x : ℝ ↦ (((firstKind a b n).eval x : ℝ) : ℂ)) 2 μ :=
    memLp_algebraMap_eval_of_forall_integrable_pow (𝕜 := ℂ) (g := fun x ↦ x)
      ENNReal.ofNat_ne_top (fun k ↦ (hmom k).1) _
  have hr := memLp_resolvent_real μ hz 2
  have hv := orthonormal_toLp_firstKind hμ hp
  have hnorm : ‖hr.toLp (resolvent z)‖ ^ 2 = (resolventTransform μ z).im / z.im := by
    rw [hr.norm_toLp_sq, im_resolventTransform_eq_mul_integral_sq_norm_resolvent,
      mul_div_cancel_left₀ _ hz]
  have hinner (n : ℕ) : ⟪(hp n).toLp _, hr.toLp _⟫_ℂ =
      secondKindSeq a b z n + resolventTransform μ z * firstKindSeq a b z n := by
    rw [L2.toLp_inner_of_ae_eq (hp n) hr.coeFn_toLp, ← integral_firstKind_mul_resolvent hμ hz]
    simp only [RCLike.inner_apply', conj_ofReal]
  -- The indices `n` beyond a vanishing `aⱼ` do not contribute; `pₙ` is orthonormal over the rest.
  have hs : Function.support (fun n ↦
      ‖secondKindSeq a b z n + resolventTransform μ z * firstKindSeq a b z n‖ ^ 2) ⊆
        {n | ∀ j < n, a j ≠ 0} := by
    refine fun n hn j hj haj ↦ hn ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt hj)
    simp [kindSeq_succ_eq_zero haj (Nat.lt_succ_iff.1 hj) b z]
  have hsum := hv.inner_products_summable (hr.toLp _)
  have hle := (hv.tsum_inner_products_le (hr.toLp _)).trans_eq hnorm
  simp only [hinner] at hsum hle
  exact ⟨((hasSum_subtype_iff_of_support_subset hs).1 hsum.hasSum).summable,
    by rwa [← tsum_subtype_eq_of_support_subset hs]⟩

/-- For a solution `μ` of the moment problem and nonreal `z`, the sequence `q_z + I_μ(z) p_z` is
square summable. -/
theorem memℓp_secondKindSeq_add_smul_firstKindSeq (hμ : μ ∈ jacobiMeasures a b)
    (hz : z.im ≠ 0) :
    Memℓp (secondKindSeq a b z + resolventTransform μ z • firstKindSeq a b z) 2 :=
  (memℓp_gen_iff (by simp)).2 <| by simpa using (tsum_norm_sq_le hμ hz).1

/-- For nonreal `z`, the sequence `q_z` is square summable exactly when `p_z` is
(Schmüdgen 2017, Corollary 5.22). -/
theorem memℓp_secondKindSeq_iff_memℓp_firstKindSeq (a b : ℕ → ℝ) (hz : z.im ≠ 0) :
    Memℓp (secondKindSeq a b z) 2 ↔ Memℓp (firstKindSeq a b z) 2 := by
  obtain ⟨μ, hμ⟩ := jacobiMeasures_nonempty a b
  have h := memℓp_secondKindSeq_add_smul_firstKindSeq hμ hz
  have : IsProbabilityMeasure μ := (mem_jacobiMeasures.1 hμ).1
  rw [← (isUnit_iff_ne_zero.2 (resolventTransform_ne_zero (NeZero.ne μ) hz)).memℓp_smul_iff
    (f := firstKindSeq a b z)]
  exact ⟨fun hq ↦ by simpa using h.sub hq, fun hp ↦ by simpa using h.sub hp⟩

/-- **The limit-point/limit-circle alternative** (Schmüdgen 2017, Theorem 6.16): if `p_z ∈ ℓ²` for
one nonreal `z`, or `q_z ∈ ℓ²` for one nonreal `z`, or `p_x, q_x ∈ ℓ²` for one real `x`, then
`p_z, q_z ∈ ℓ²` for every complex `z`. -/
theorem memℓp_firstKindSeq_iff (a b : ℕ → ℝ) :
    ((∃ z : ℂ, z.im ≠ 0 ∧ Memℓp (firstKindSeq a b z) 2) ↔
        ∀ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2) ∧
      ((∃ z : ℂ, z.im ≠ 0 ∧ Memℓp (secondKindSeq a b z) 2) ↔
        ∀ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2) ∧
      ((∃ x : ℝ, Memℓp (firstKindSeq a b x) 2 ∧ Memℓp (secondKindSeq a b x) 2) ↔
        ∀ z : ℂ, Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2) := by
  refine ⟨⟨fun ⟨w, hw, hp⟩ ↦ ?_, fun h ↦ ⟨I, by simp, (h I).1⟩⟩,
    ⟨fun ⟨w, hw, hq⟩ ↦ ?_, fun h ↦ ⟨I, by simp, (h I).2⟩⟩,
    fun ⟨_, hp, hq⟩ ↦ hp.jacobiMatrix_kindSeq hq, fun h ↦ ⟨0, h _⟩⟩
  · exact hp.jacobiMatrix_kindSeq ((memℓp_secondKindSeq_iff_memℓp_firstKindSeq a b hw).2 hp)
  · exact ((memℓp_secondKindSeq_iff_memℓp_firstKindSeq a b hw).1 hq).jacobiMatrix_kindSeq hq

/-- If the moment problem has two solutions, then `p_z` and `q_z` are square summable for every
complex `z`. -/
theorem memℓp_kindSeq_of_not_subsingleton_jacobiMeasures
    (h : ¬ (jacobiMeasures a b).Subsingleton) (z : ℂ) :
    Memℓp (firstKindSeq a b z) 2 ∧ Memℓp (secondKindSeq a b z) 2 := by
  obtain ⟨μ, hμ, ν, hν, hne⟩ := Set.not_subsingleton_iff.1 h
  have : IsProbabilityMeasure μ := (mem_jacobiMeasures.1 hμ).1
  have : IsProbabilityMeasure ν := (mem_jacobiMeasures.1 hν).1
  -- The transforms of two solutions differ at some `w`, and then `p_w` is a multiple of the
  -- difference of the square summable sequences `q_w + I_μ(w) p_w` and `q_w + I_ν(w) p_w`.
  obtain ⟨w, hw, hwne⟩ : ∃ w : ℂ, 0 < w.im ∧ resolventTransform μ w ≠ resolventTransform ν w := by
    by_contra! H
    exact hne (Measure.ext_of_resolventTransform H)
  refine (memℓp_firstKindSeq_iff a b).1.1 ⟨w, hw.ne', ?_⟩ z
  rw [← (isUnit_iff_ne_zero.2 (sub_ne_zero.2 hwne)).memℓp_smul_iff, sub_smul]
  simpa using (memℓp_secondKindSeq_add_smul_firstKindSeq hμ hw.ne').sub
    (memℓp_secondKindSeq_add_smul_firstKindSeq hν hw.ne')

/-- If `p_z` is not square summable for one complex number `z`, real or not, then the moment
problem has at most one solution. -/
theorem subsingleton_jacobiMeasures_of_not_memℓp_firstKindSeq
    (h : ¬ Memℓp (firstKindSeq a b z) 2) : (jacobiMeasures a b).Subsingleton := by
  by_contra H
  exact h (memℓp_kindSeq_of_not_subsingleton_jacobiMeasures H z).1

end TauCeti.JacobiMatrix
