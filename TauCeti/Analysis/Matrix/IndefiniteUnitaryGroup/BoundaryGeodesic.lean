/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.FixedPoints

/-!
# Geodesic lines of the unit ball joining two boundary points

Two distinct points `b`, `b'` of the unit sphere of `EuclideanSpace 𝕜 q`, with `𝕜` equal to `ℝ` or
`ℂ`, are joined by a geodesic line of the open ball with its invariant metric
`TauCeti.HyperbolicBall 𝕜 q`: an isometric embedding of `ℝ` that tends to `b` at `-∞` and to `b'` at
`+∞`. An element of `U(1, q)` that fixes `b` and `b'` translates this line.

For the construction let `p = 1 - ⟪b, b'⟫`, which is not `0`. The null vectors `(1, b)` and
`(conj p / ‖p‖) • (1, b')` have product `‖p‖ > 0`, and the vectors
`(1, b) + exp (√2 s) • (conj p / ‖p‖) • (1, b')` span the points of the line, of parameter `s`.

## Main results

* `TauCeti.HyperbolicBall.exists_isometry_tendsto_of_ne`: the geodesic line from `b` to `b'`, and
  the translation of it by the elements of `U(1, q)` fixing `b` and `b'`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Filter LieAlgebra.Orthogonal Matrix Metric Real Topology TauCeti TauCeti.Matrix
open scoped ComplexConjugate

namespace Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {g : GL (Fin 1 ⊕ q) 𝕜} {b b' : EuclideanSpace 𝕜 q}

/-- The value `⟨a x + b y, a' x' + b' y'⟩` of the form of signature `(1, q)`. -/
private theorem star_add_dotProduct_mulVec_add (a b a' b' : 𝕜) (x y x' y' : Fin 1 ⊕ q → 𝕜) :
    star (a • x + b • y) ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ (a' • x' + b' • y') =
      conj a * a' * (star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x') +
      conj a * b' * (star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ y') +
      conj b * a' * (star y ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x') +
      conj b * b' * (star y ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ y') := by
  simp only [star_add, star_smul, add_dotProduct, smul_dotProduct, mulVec_add, mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul, RCLike.star_def]
  ring

/-- A vector spanning the point of parameter `s` of the geodesic line from `b` to `b'`. -/
private noncomputable def lineVector (b b' : EuclideanSpace 𝕜 q) (s : ℝ) : Fin 1 ⊕ q → 𝕜 :=
  (1 : 𝕜) • (Sum.elim 1 b.ofLp : Fin 1 ⊕ q → 𝕜) +
    ((exp (√2 * s) : ℝ) * (conj (1 - inner 𝕜 b b') / ‖1 - inner 𝕜 b b'‖) : 𝕜) •
      (Sum.elim 1 b'.ofLp : Fin 1 ⊕ q → 𝕜)

private theorem star_lineVector_dotProduct (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b')
    (s t : ℝ) :
    star (lineVector b b' s) ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ lineVector b b' t =
      (((exp (√2 * s) + exp (√2 * t)) * ‖1 - inner 𝕜 b b'‖ : ℝ) : 𝕜) := by
  have hself {a : EuclideanSpace 𝕜 q} (ha : ‖a‖ = 1) :
      star (Sum.elim 1 a.ofLp : Fin 1 ⊕ q → 𝕜) ⬝ᵥ
        indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ Sum.elim 1 a.ofLp = 0 := by
    rw [star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
      inner_self_eq_one_of_norm_eq_one ha, sub_self]
  rw [lineVector, lineVector, star_add_dotProduct_mulVec_add, hself hb, hself hb',
    star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
    star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one, ← inner_conj_symm b' b,
    ← map_one conj, ← map_sub, map_one]
  set p : 𝕜 := 1 - inner 𝕜 b b'
  have hp0 : (‖p‖ : 𝕜) ≠ 0 :=
    RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (one_sub_inner_ne_zero_of_ne 𝕜 hb.le hb'.le hne))
  have hcp : conj p / (‖p‖ : 𝕜) * p = ‖p‖ := by
    rw [div_mul_eq_mul_div, RCLike.conj_mul, sq, mul_div_assoc, div_self hp0, mul_one]
  have hcp' : p / (‖p‖ : 𝕜) * conj p = ‖p‖ := by
    rw [div_mul_eq_mul_div, mul_comm p, ← div_mul_eq_mul_div, hcp]
  push_cast
  simp only [map_one, map_mul, map_div₀, RCLike.conj_ofReal, RCLike.conj_conj]
  linear_combination (exp (√2 * t) : 𝕜) * hcp + (exp (√2 * s) : 𝕜) * hcp'

private theorem re_star_lineVector_dotProduct_self (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b')
    (s : ℝ) :
    RCLike.re (star (lineVector b b' s) ⬝ᵥ
      indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ lineVector b b' s) =
        2 * exp (√2 * s) * ‖1 - inner 𝕜 b b'‖ := by
  rw [star_lineVector_dotProduct hb hb' hne, RCLike.ofReal_re]
  ring

omit [DecidableEq q] in
private theorem lineVector_inl_ne_zero (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b') (s : ℝ) :
    lineVector b b' s (Sum.inl 0) ≠ 0 := by
  classical
  intro h0
  have h1 := re_star_lineVector_dotProduct_self hb hb' hne s
  have hp := norm_pos_iff.2 (one_sub_inner_ne_zero_of_ne 𝕜 hb.le hb'.le hne)
  have h2 : 0 < 2 * exp (√2 * s) * ‖1 - inner 𝕜 b b'‖ := by positivity
  have hz : lineVector b b' s = 0 :=
    eq_zero_of_re_indefiniteDiagonal_nonneg_of_forall_inl_eq_zero (h1 ▸ h2.le)
      fun i ↦ by rwa [Fin.fin_one_eq_zero i]
  rw [hz] at h1
  simp only [mulVec_zero, dotProduct_zero, map_zero] at h1
  exact h2.ne h1

/-- The point of parameter `s` of the geodesic line from `b` to `b'`. -/
private noncomputable def linePoint (b b' : EuclideanSpace 𝕜 q) (s : ℝ) : EuclideanSpace 𝕜 q :=
  WithLp.toLp 2 fun i ↦ lineVector b b' s (Sum.inr i) / lineVector b b' s (Sum.inl 0)

omit [DecidableEq q] in
private theorem lineVector_eq_smul (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b') (s : ℝ) :
    lineVector b b' s =
      lineVector b b' s (Sum.inl 0) • (Sum.elim 1 (linePoint b b' s).ofLp : Fin 1 ⊕ q → 𝕜) := by
  have h0 := lineVector_inl_ne_zero hb hb' hne s
  rw [linePoint, EuclideanSpace.sumElim_one_toLp_div h0, smul_inv_smul₀ h0]

omit [DecidableEq q] in
private theorem linePoint_eq (b b' : EuclideanSpace 𝕜 q) (s : ℝ) :
    linePoint b b' s =
      (1 + (exp (√2 * s) : ℝ) * (conj (1 - inner 𝕜 b b') / ‖1 - inner 𝕜 b b'‖) : 𝕜)⁻¹ •
        (b + ((exp (√2 * s) : ℝ) * (conj (1 - inner 𝕜 b b') / ‖1 - inner 𝕜 b b'‖) : 𝕜) • b') := by
  ext i
  simp [linePoint, lineVector, div_eq_inv_mul, mul_add]

omit [DecidableEq q] in
private theorem tendsto_linePoint_atBot (b b' : EuclideanSpace 𝕜 q) :
    Tendsto (linePoint b b') atBot (𝓝 b) := by
  have hE : Tendsto (fun s : ℝ ↦ ((exp (√2 * s) : ℝ) : 𝕜)) atBot (𝓝 0) := by
    rw [← RCLike.ofReal_zero (K := 𝕜)]
    exact (RCLike.continuous_ofReal.tendsto _).comp
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by positivity)))
  have hc := hE.mul_const (conj (1 - inner 𝕜 b b') / (‖1 - inner 𝕜 b b'‖ : 𝕜))
  have h := ((hc.const_add 1).inv₀ (by simp)).smul ((hc.smul_const b').const_add b)
  rw [zero_mul, add_zero, inv_one, one_smul, zero_smul, add_zero] at h
  exact h.congr fun s ↦ (linePoint_eq b b' s).symm

omit [DecidableEq q] in
private theorem tendsto_linePoint_atTop (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b') :
    Tendsto (linePoint b b') atTop (𝓝 b') := by
  have hp := one_sub_inner_ne_zero_of_ne 𝕜 hb.le hb'.le hne
  set c : 𝕜 := conj (1 - inner 𝕜 b b') / (‖1 - inner 𝕜 b b'‖ : 𝕜) with hc
  have hc0 : c ≠ 0 := div_ne_zero ((map_ne_zero _).2 hp) (by simpa using hp)
  have hE : Tendsto (fun s : ℝ ↦ ((exp (√2 * s) : ℝ) : 𝕜)⁻¹) atTop (𝓝 0) := by
    simp only [← RCLike.ofReal_inv]
    rw [← RCLike.ofReal_zero (K := 𝕜)]
    exact (RCLike.continuous_ofReal.tendsto _).comp (tendsto_inv_atTop_zero.comp
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity))))
  have h := ((hE.add_const c).inv₀ (by simpa using hc0)).smul
    ((hE.smul_const b).add_const (c • b'))
  rw [zero_add, zero_smul, zero_add, inv_smul_smul₀ hc0] at h
  refine h.congr fun s ↦ ?_
  have hs : ((exp (√2 * s) : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (exp_ne_zero _)
  -- Divide the numerator and the denominator by `exp (√2 s)`.
  have h1 : 1 + ((exp (√2 * s) : ℝ) : 𝕜) * c =
      ((exp (√2 * s) : ℝ) : 𝕜) * (((exp (√2 * s) : ℝ) : 𝕜)⁻¹ + c) := by
    rw [mul_add, mul_inv_cancel₀ hs]
  have h2 : b + (((exp (√2 * s) : ℝ) : 𝕜) * c) • b' =
      ((exp (√2 * s) : ℝ) : 𝕜) • (((exp (√2 * s) : ℝ) : 𝕜)⁻¹ • b + c • b') := by
    rw [smul_add, smul_inv_smul₀ hs, mul_smul]
  rw [linePoint_eq, ← hc, h1, h2, mul_inv, mul_comm (_ : 𝕜)⁻¹, mul_smul, inv_smul_smul₀ hs]

omit [DecidableEq q] in
private theorem norm_linePoint_lt_one (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b') (s : ℝ) :
    ‖linePoint b b' s‖ < 1 := by
  classical
  have hp := norm_pos_iff.2 (one_sub_inner_ne_zero_of_ne 𝕜 hb.le hb'.le hne)
  have h1 := re_star_lineVector_dotProduct_self hb hb' hne s
  rw [lineVector_eq_smul hb hb' hne s, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul,
    smul_smul, smul_eq_mul, RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow,
    RCLike.re_ofReal_mul, re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self] at h1
  have h3 : 0 < 2 * exp (√2 * s) * ‖1 - inner 𝕜 b b'‖ := by positivity
  have h2 : 0 < 1 - ‖linePoint b b' s‖ ^ 2 := pos_of_mul_pos_right (h1 ▸ h3) (sq_nonneg _)
  nlinarith [norm_nonneg (linePoint b b' s)]

omit [DecidableEq q] in
/-- The points `linePoint b b' s` form a geodesic line of unit speed. -/
private theorem ballDist_linePoint (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b') (s t : ℝ) :
    ballDist (linePoint b b' s) (linePoint b b' t) = |s - t| := by
  classical
  have hp := norm_pos_iff.2 (one_sub_inner_ne_zero_of_ne 𝕜 hb.le hb'.le hne)
  rw [ballDist_eq_of_eq_smul_sumElim_one (lineVector_inl_ne_zero hb hb' hne s)
    (lineVector_inl_ne_zero hb hb' hne t) (lineVector_eq_smul hb hb' hne s)
    (lineVector_eq_smul hb hb' hne t), re_star_lineVector_dotProduct_self hb hb' hne,
    re_star_lineVector_dotProduct_self hb hb' hne, star_lineVector_dotProduct hb hb' hne,
    RCLike.norm_ofReal, abs_of_pos (by positivity)]
  set P := ‖1 - inner 𝕜 b b'‖
  have hsq (u : ℝ) : exp (√2 * u) = exp (√2 / 2 * u) ^ 2 := by
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hE : (exp (√2 * s) + exp (√2 * t)) * P /
      √(2 * exp (√2 * s) * P * (2 * exp (√2 * t) * P)) = cosh |√2 / 2 * (s - t)| := by
    have h3 : 2 * exp (√2 * s) * P * (2 * exp (√2 * t) * P) =
        (2 * (exp (√2 / 2 * s) * exp (√2 / 2 * t) * P)) ^ 2 := by
      rw [hsq s, hsq t]
      ring
    rw [h3, sqrt_sq (by positivity), hsq s, hsq t, cosh_abs, cosh_eq, mul_sub, exp_sub, neg_sub,
      exp_sub]
    field_simp
  rw [hE, arcosh_cosh (abs_nonneg _), abs_mul, abs_of_pos (by positivity : 0 < √2 / 2),
    ← mul_assoc, mul_div_assoc', mul_self_sqrt zero_le_two, div_self two_ne_zero, one_mul]

/-- An element of `U(1, q)` fixing `b` and `b'` translates the geodesic line from `b` to `b'` by
`-√2 * log ‖ballMapDenom g b‖`. -/
private theorem ballMap_linePoint (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hb : ‖b‖ = 1)
    (hb' : ‖b'‖ = 1) (hne : b ≠ b') (h : ballMap g b = b) (h' : ballMap g b' = b') (s : ℝ) :
    ballMap g (linePoint b b' s) = linePoint b b' (s - √2 * log ‖ballMapDenom g b‖) := by
  set d := ballMapDenom g b
  have hd : d ≠ 0 := ballMapDenom_ne_zero hg hb.le
  have hcd : conj d ≠ 0 := (map_ne_zero _).2 hd
  have hd1 : ballMapDenom g b' = (conj d)⁻¹ := eq_inv_of_mul_eq_one_right
    (conj_ballMapDenom_mul_ballMapDenom_eq_one hg hb.le hb'.le hne h h')
  have hexp : exp (√2 * (s - √2 * log ‖d‖)) = exp (√2 * s) * (‖d‖ ^ 2)⁻¹ := by
    rw [mul_sub, ← mul_assoc, mul_self_sqrt zero_le_two, exp_sub, ← div_eq_mul_inv]
    congr 1
    rw [← Nat.cast_ofNat, exp_natCast_mul, exp_log (norm_pos_iff.2 hd)]
  have hgx : (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ lineVector b b' s =
      d • lineVector b b' (s - √2 * log ‖d‖) := by
    rw [lineVector, lineVector, mulVec_add, mulVec_smul, mulVec_smul,
      (ballMap_eq_self_iff_mulVec_eq hd).1 h,
      (ballMap_eq_self_iff_mulVec_eq (hd1 ▸ inv_ne_zero hcd)).1 h', hd1, hexp, smul_add]
    simp only [smul_smul, one_mul, mul_one]
    congr 2
    push_cast
    rw [← RCLike.mul_conj]
    field_simp
  rw [lineVector_eq_smul hb hb' hne s, lineVector_eq_smul hb hb' hne (s - _), mulVec_smul,
    smul_smul] at hgx
  have h0 := lineVector_inl_ne_zero hb hb' hne s
  refine (ballMap_eq_of_mulVec_eq (mul_ne_zero (inv_ne_zero h0)
    (mul_ne_zero hd (lineVector_inl_ne_zero hb hb' hne (s - √2 * log ‖d‖)))) ?_).1
  rw [mul_smul, ← hgx, inv_smul_smul₀ h0]

end Matrix.GeneralLinearGroup

namespace TauCeti.HyperbolicBall

open Matrix.GeneralLinearGroup ProjectiveIndefiniteUnitaryGroup

/-- **The geodesic line joining two boundary points**: for distinct points `b`, `b'` of the unit
sphere there is an isometric embedding `σ` of `ℝ` into the ball with its invariant metric that tends
to `b` at `-∞` and to `b'` at `+∞`. An element `g` of `U(1, q)` that fixes `b` and `b'` translates
it by `-√2 * log ‖ballMapDenom g b‖`. -/
theorem exists_isometry_tendsto_of_ne {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q]
    [DecidableEq q] {b b' : EuclideanSpace 𝕜 q} (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b') :
    ∃ σ : ℝ → HyperbolicBall 𝕜 q, Isometry σ ∧
      Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atBot (𝓝 b) ∧
      Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 b') ∧
      ∀ g : indefiniteUnitaryGroup (Fin 1) q 𝕜, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b →
        ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b' = b' → ∀ s,
          (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • σ s =
            σ (s - √2 * log ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖) := by
  refine ⟨fun s ↦ ⟨linePoint b b' s, mem_ball_zero_iff.2 (norm_linePoint_lt_one hb hb' hne s)⟩,
    Isometry.of_dist_eq fun s t ↦ ?_, tendsto_linePoint_atBot b b',
    tendsto_linePoint_atTop hb hb' hne, fun g h h' s ↦ HyperbolicBall.ext (Subtype.ext ?_)⟩
  · rw [dist_def, ballDist_linePoint hb hb' hne, Real.dist_eq]
  · rw [toBall_smul, coe_mk_smul_ball]
    exact ballMap_linePoint g.property hb hb' hne h h' s

end TauCeti.HyperbolicBall
