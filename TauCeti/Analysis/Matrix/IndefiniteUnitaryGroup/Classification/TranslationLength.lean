/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Euclidean.BallDist
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Basic
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.FixedPoints
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Horoball
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Isometry

/-!
# The translation length of an element of `PU(1, q)`

The **translation length** of `γ ∈ PU(1, q)`, over `𝕜 = ℝ` or `ℂ`, is
`ℓ(γ) = inf_w d(w, γ • w)`, where `w` runs over the open unit ball and `d` is the distance
`TauCeti.ballDist`.

If a lift `g` of `γ` fixes a point `b` of the unit sphere, with eigenvalue `d = ballMapDenom g b` at
the null vector `(1, b)`, then `ℓ(γ) = √2 * |log ‖d‖|`. Indeed `g` multiplies the horospherical
height at `b` by `‖d‖ ^ 2`, and the logarithm of the height is Lipschitz for the distance, which
gives the lower bound; and the displacement of the points `r • b` tends to `√2 * |log ‖d‖|` as `r`
tends to `1`.

This separates the three types of nontrivial elements: the infimum is `0` and attained for an
elliptic element, `0` and not attained for a parabolic element, and positive and attained along a
geodesic line, the axis, for a loxodromic element.

## Main definitions

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.translationLength`: the translation length.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.translationLength_mk_of_ballMap_eq_self`: the
  translation length from the eigenvalue at a fixed point in the closed ball.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsElliptic.translationLength_eq_zero`,
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsParabolic.translationLength_eq_zero` and
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsLoxodromic.translationLength_pos`: the
  translation length of the three types.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsParabolic.translationLength_lt_ballDist`: the
  translation length of a parabolic element is not attained.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsLoxodromic.exists_axis`: a loxodromic element
  translates a geodesic line by its translation length.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999).
-/

public section

open Filter LieAlgebra.Orthogonal Matrix Metric MulAction Real Topology TauCeti TauCeti.Matrix
open scoped ComplexConjugate

/-! ### Displacement and fixed points on the sphere -/

namespace Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {g : GL (Fin 1 ⊕ q) 𝕜} {b b' w : EuclideanSpace 𝕜 q}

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

/-- `(‖d‖ + ‖d‖⁻¹) / 2 = cosh (log ‖d‖)` is the half of the modulus of `d + (conj d)⁻¹`. -/
private theorem norm_add_inv_conj_div_two {d : 𝕜} (hd : d ≠ 0) :
    ‖d + (conj d)⁻¹‖ / 2 = cosh |log ‖d‖| := by
  have hd' := norm_pos_iff.2 hd
  have h : d + (conj d)⁻¹ = d * ((1 + (‖d‖ ^ 2)⁻¹ : ℝ) : 𝕜) := by
    have hc : conj d ≠ 0 := (map_ne_zero _).2 hd
    push_cast
    rw [← RCLike.mul_conj]
    field_simp
  rw [h, norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity), cosh_abs, cosh_log hd']
  field_simp

/-- The displacement at the point `r • b` of the radius ending at a fixed point `b` of the unit
sphere, as an explicit function of `r`, where `e = (1, 0)`. -/
private theorem ballDist_ballMap_smul (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hb : ‖b‖ = 1)
    (h : ballMap g b = b) {e : Fin 1 ⊕ q → 𝕜}
    (he : e = (Sum.elim 1 (0 : EuclideanSpace 𝕜 q).ofLp : Fin 1 ⊕ q → 𝕜)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    ballDist ((r : 𝕜) • b) (ballMap g ((r : 𝕜) • b)) =
      √2 * arcosh (‖((1 - r : ℝ) : 𝕜) * (star e ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ
          ((g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ e)) +
        (r : 𝕜) * (ballMapDenom g b + (conj (ballMapDenom g b))⁻¹)‖ / (1 + r)) := by
  set d := ballMapDenom g b
  have hd : d ≠ 0 := ballMapDenom_ne_zero hg hb.le
  set v : Fin 1 ⊕ q → 𝕜 := Sum.elim 1 b.ofLp with hv
  have hgv : (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ v = d • v :=
    (ballMap_eq_self_iff_mulVec_eq hd).1 h
  -- The values of the form on `e`, `v` and their images.
  have hev : star e ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ v = 1 := by
    rw [he, hv, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
      inner_zero_left, sub_zero]
  have hve : star v ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ e = 1 := by
    rw [he, hv, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
      inner_zero_right, sub_zero]
  have hvv : star v ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ v = 0 := by
    rw [hv, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
      inner_self_eq_one_of_norm_eq_one hb, sub_self]
  have hvge : star v ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ
      ((g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ e) = (conj d)⁻¹ := by
    have h1 := mem_unitaryGroupOf_iff_forall_dotProduct.1 hg v e
    rw [hgv, star_smul, smul_dotProduct, hve, smul_eq_mul, RCLike.star_def] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hrn : ‖(r : 𝕜) • b‖ = r := by
    rw [norm_smul, hb, mul_one, RCLike.norm_ofReal, abs_of_pos hr0]
  have hdr := ballMapDenom_ne_zero hg (hrn.trans_le hr1.le)
  have hx : (Sum.elim 1 ((r : 𝕜) • b).ofLp : Fin 1 ⊕ q → 𝕜) =
      ((1 - r : ℝ) : 𝕜) • e + (r : 𝕜) • v := by
    ext i
    rcases i with i | i <;> simp [he, hv, Algebra.smul_def]
  have hself := re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self ((r : 𝕜) • b)
  rw [hrn, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring] at hself
  have hpos : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
  rw [ballDist_eq_of_eq_smul_sumElim_one one_ne_zero hdr (one_smul 𝕜 _).symm
    (by rw [sumElim_one_ballMap hdr, smul_inv_smul₀ hdr]),
    mem_unitaryGroupOf_iff_forall_dotProduct.1 hg, hself, sqrt_mul_self hpos.le, hx, mulVec_add,
    mulVec_smul, mulVec_smul, star_add_dotProduct_mulVec_add, hgv, hvge, mulVec_smul,
    dotProduct_smul, dotProduct_smul, hev, hvv]
  congr 2
  have hn : ‖((1 - r : ℝ) : 𝕜)‖ = 1 - r := by
    rw [RCLike.norm_ofReal, abs_of_pos (sub_pos.2 hr1)]
  rw [div_eq_div_iff hpos.ne' (by linarith), ← mul_assoc, mul_comm _ (1 - r)]
  congr 1
  refine Eq.trans ?_ (congrArg (· * _) hn)
  rw [← norm_mul]
  congr 1
  simp only [RCLike.conj_ofReal, smul_eq_mul]
  ring

/-- **The displacement along a ray ending at a boundary fixed point**: if `ballMap g` fixes `b` on
the unit sphere, the distance between `r • b` and its image tends to `√2 * |log ‖ballMapDenom g b‖|`
as `r` tends to `1` from below. -/
theorem tendsto_ballDist_ballMap_smul (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hb : ‖b‖ = 1)
    (h : ballMap g b = b) :
    Tendsto (fun r : ℝ ↦ ballDist ((r : 𝕜) • b) (ballMap g ((r : 𝕜) • b))) (𝓝[<] 1)
      (𝓝 (√2 * |log ‖ballMapDenom g b‖|)) := by
  have hd : ballMapDenom g b ≠ 0 := ballMapDenom_ne_zero hg hb.le
  have key := eventually_of_mem (Ioo_mem_nhdsLT (zero_lt_one' ℝ)) fun r hr ↦
    (ballDist_ballMap_smul hg hb h rfl hr.1 hr.2).symm
  refine Tendsto.congr' key (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
  set d := ballMapDenom g b
  set K := star (Sum.elim 1 (0 : EuclideanSpace 𝕜 q).ofLp : Fin 1 ⊕ q → 𝕜) ⬝ᵥ
    indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ ((g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ
      (Sum.elim 1 (0 : EuclideanSpace 𝕜 q).ofLp : Fin 1 ⊕ q → 𝕜))
  have hlim : ‖((1 - 1 : ℝ) : 𝕜) * K + ((1 : ℝ) : 𝕜) * (d + (conj d)⁻¹)‖ / (1 + 1) =
      cosh |log ‖d‖| := by
    rw [← norm_add_inv_conj_div_two hd]
    norm_num
  have harcosh : ContinuousAt arcosh (cosh |log ‖d‖|) := by
    have hpos : 0 < cosh |log ‖d‖| + √(cosh |log ‖d‖| ^ 2 - 1) :=
      add_pos_of_pos_of_nonneg (cosh_pos _) (sqrt_nonneg _)
    exact ContinuousAt.log (f := fun x ↦ x + √(x ^ 2 - 1)) (by fun_prop) hpos.ne'
  have hinner : ContinuousAt (fun r : ℝ ↦
      ‖((1 - r : ℝ) : 𝕜) * K + (r : 𝕜) * (d + (conj d)⁻¹)‖ / (1 + r)) 1 := by
    refine ContinuousAt.div ?_ (by fun_prop) (by norm_num)
    have := RCLike.continuous_ofReal (K := 𝕜)
    fun_prop
  have hcomp := (harcosh.tendsto.comp (hlim ▸ hinner.tendsto)).const_mul √2
  rwa [arcosh_cosh (abs_nonneg _)] at hcomp

/-- **A lower bound for the displacement**: if `ballMap g` fixes `b` in the closed ball, it moves
every point of the open ball by at least `√2 * |log ‖ballMapDenom g b‖|`. -/
theorem sqrt_two_mul_abs_log_le_ballDist (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (hb : ‖b‖ ≤ 1) (h : ballMap g b = b) (hw : ‖w‖ < 1) :
    √2 * |log ‖ballMapDenom g b‖| ≤ ballDist w (ballMap g w) := by
  obtain hb1 | hb := hb.lt_or_eq
  · simpa [norm_ballMapDenom_eq_one hg hb1 h] using ballDist_nonneg hw.le (ballMap g w)
  have hgw := (norm_ballMap_lt_one_iff hg (ballMapDenom_ne_zero hg hw.le)).2 hw
  have hd := norm_ne_zero_iff.2 (ballMapDenom_ne_zero hg hb.le)
  have hL := abs_log_horosphericalHeight_sub_le hb hw hgw
  have hht := indefiniteUnitaryGroup.horosphericalHeight_ballMap hg hb.le hw.le
  rw [h] at hht
  rw [hht, log_mul (pow_ne_zero 2 hd) (horosphericalHeight_pos hb.le hw).ne', add_sub_cancel_right,
    log_pow, Nat.cast_ofNat, abs_mul, abs_two] at hL
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  refine le_of_mul_le_mul_left ?_ (sqrt_pos.2 zero_lt_two)
  rwa [← mul_assoc, h2]

/-! ### The geodesic line joining two boundary points

For distinct points `b`, `b'` of the unit sphere let `p = 1 - ⟪b, b'⟫`, which is not `0`. The null
vectors `(1, b)` and `(conj p / ‖p‖) • (1, b')` have product `‖p‖ > 0`, and the vectors
`(1, b) + exp (√2 s) • (conj p / ‖p‖) • (1, b')` span the points of the geodesic line from `b` to
`b'`, of parameter `s`. -/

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

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open Matrix.GeneralLinearGroup indefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {γ σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}

/-! ### The translation length -/

/-- The **translation length** `inf_w d(w, γ • w)` of an element `γ` of `PU(1, q)`, where `w` runs
over the open unit ball and `d` is the distance `TauCeti.ballDist`. -/
noncomputable def translationLength (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) : ℝ :=
  ⨅ w : ball (0 : EuclideanSpace 𝕜 q) 1, ballDist w.val (γ • w).val

theorem translationLength_def (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :
    translationLength γ = ⨅ w : ball (0 : EuclideanSpace 𝕜 q) 1, ballDist w.val (γ • w).val :=
  (rfl)

private theorem ballDist_smul_nonneg (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) : 0 ≤ ballDist w.val (γ • w).val :=
  ballDist_nonneg (mem_ball_zero_iff.1 w.property).le _

theorem translationLength_nonneg (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :
    0 ≤ translationLength γ :=
  Real.iInf_nonneg (ballDist_smul_nonneg γ)

/-- An element of `PU(1, q)` moves every point by at least its translation length. -/
theorem translationLength_le_ballDist (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) : translationLength γ ≤ ballDist w.val (γ • w).val :=
  ciInf_le ⟨0, Set.forall_mem_range.2 (ballDist_smul_nonneg γ)⟩ w

/-- A lower bound for the displacement at every point is a lower bound for the translation
length. -/
theorem le_translationLength {c : ℝ}
    (h : ∀ w : ball (0 : EuclideanSpace 𝕜 q) 1, c ≤ ballDist w.val (γ • w).val) :
    c ≤ translationLength γ :=
  have : Nonempty (ball (0 : EuclideanSpace 𝕜 q) 1) := ⟨origin⟩
  le_ciInf h

@[simp]
theorem translationLength_one :
    translationLength (1 : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = 0 := by
  simp [translationLength_def]

/-- **The translation length is invariant under conjugation.** -/
@[simp]
theorem translationLength_conj (σ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :
    translationLength (σ * γ * σ⁻¹) = translationLength γ := by
  refine (MulAction.toPerm σ⁻¹ : Equiv.Perm (ball (0 : EuclideanSpace 𝕜 q) 1)).iInf_congr
    fun w ↦ ?_
  rw [MulAction.toPerm_apply, ← ballDist_smul_smul σ, smul_inv_smul, mul_smul, mul_smul]

/-- An element of `PU(1, q)` and its inverse have the same translation length. -/
@[simp]
theorem translationLength_inv (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) :
    translationLength γ⁻¹ = translationLength γ :=
  iInf_congr fun w ↦ by rw [← ballDist_smul_smul γ, smul_inv_smul, ballDist_comm]

/-- **The translation length from the eigenvalue at a fixed point**: if `ballMap g` fixes a point
`b` of the closed unit ball, the class of `g` has translation length
`√2 * |log ‖ballMapDenom g b‖|`. -/
theorem translationLength_mk_of_ballMap_eq_self {b : EuclideanSpace 𝕜 q} (hb : ‖b‖ ≤ 1)
    (h : ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b) :
    translationLength (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      √2 * |log ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖| := by
  refine le_antisymm ?_ (le_translationLength fun w ↦ ?_)
  · obtain hb1 | hb := hb.lt_or_eq
    · -- An interior fixed point has displacement `0`, and eigenvalue of modulus `1`.
      have hle := translationLength_le_ballDist
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ⟨b, mem_ball_zero_iff.2 hb1⟩
      rw [coe_mk_smul_ball] at hle
      simpa [h, norm_ballMapDenom_eq_one g.property hb1 h] using hle
    refine ge_of_tendsto (tendsto_ballDist_ballMap_smul g.property hb h) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    have hr : (r : 𝕜) • b ∈ ball (0 : EuclideanSpace 𝕜 q) 1 := by
      rwa [mem_ball_zero_iff, norm_smul, hb, mul_one, RCLike.norm_ofReal, abs_of_pos hr0]
    simpa using translationLength_le_ballDist
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ⟨_, hr⟩
  · rw [coe_mk_smul_ball]
    exact sqrt_two_mul_abs_log_le_ballDist g.property hb h (mem_ball_zero_iff.1 w.property)

/-! ### The translation length of the three types -/

/-- A point is fixed exactly when its displacement is `0`. -/
private theorem ballDist_smul_eq_zero_iff {w : ball (0 : EuclideanSpace 𝕜 q) 1} :
    ballDist w.val (γ • w).val = 0 ↔ w ∈ fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ := by
  rw [ballDist_eq_zero_iff (mem_ball_zero_iff.1 w.property)
    (mem_ball_zero_iff.1 (γ • w).property), mem_fixedBy, eq_comm, Subtype.ext_iff]

/-- An elliptic element has translation length `0`. The infimum is attained at its fixed points:
see `IsElliptic.exists_ballDist_smul_eq_zero`. -/
theorem IsElliptic.translationLength_eq_zero (h : IsElliptic γ) : translationLength γ = 0 := by
  obtain ⟨w, hw⟩ := h.nonempty_fixedBy_ball
  exact le_antisymm (ballDist_smul_eq_zero_iff.2 hw ▸ translationLength_le_ballDist γ w)
    (translationLength_nonneg γ)

/-- The translation length `0` of an elliptic element is attained. -/
theorem IsElliptic.exists_ballDist_smul_eq_zero (h : IsElliptic γ) :
    ∃ w : ball (0 : EuclideanSpace 𝕜 q) 1, ballDist w.val (γ • w).val = 0 :=
  h.nonempty_fixedBy_ball.imp fun _ ↦ ballDist_smul_eq_zero_iff.2

/-- **The loxodromic elements are the elements of positive translation length.** -/
theorem translationLength_pos_iff : 0 < translationLength γ ↔ IsLoxodromic γ := by
  by_cases h : fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅
  · obtain ⟨b, hb⟩ := nonempty_fixedBy_sphere h
    induction γ using QuotientGroup.induction_on with
    | H g =>
    rw [mem_fixedBy_sphere_mk] at hb
    have hb1 : ‖(b : EuclideanSpace 𝕜 q)‖ = 1 := by simp
    have hd := norm_pos_iff.2 (ballMapDenom_ne_zero g.property hb1.le)
    have hlog : log ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖ = 0 ↔
        ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖ = 1 :=
      ⟨eq_one_of_pos_of_log_eq_zero hd, fun h1 ↦ by rw [h1, log_one]⟩
    rw [translationLength_mk_of_ballMap_eq_self hb1.le hb,
      isLoxodromic_mk_iff_norm_ballMapDenom_ne_one hb1.le hb,
      mul_pos_iff_of_pos_left (sqrt_pos.2 zero_lt_two), abs_pos, ne_eq, ne_eq, hlog]
  · refine iff_of_false (fun hpos ↦ ?_) fun hlox ↦ h hlox.fixedBy_ball_eq_empty
    obtain ⟨w, hw⟩ := Set.ne_empty_iff_nonempty.1 h
    exact hpos.not_ge (ballDist_smul_eq_zero_iff.2 hw ▸ translationLength_le_ballDist γ w)

theorem IsLoxodromic.translationLength_pos (h : IsLoxodromic γ) : 0 < translationLength γ :=
  translationLength_pos_iff.2 h

/-- A parabolic element has translation length `0`. The infimum is not attained: see
`IsParabolic.translationLength_lt_ballDist`. -/
theorem IsParabolic.translationLength_eq_zero (h : IsParabolic γ) : translationLength γ = 0 :=
  le_antisymm (not_lt.1 (translationLength_pos_iff.not.2 h.not_isLoxodromic))
    (translationLength_nonneg γ)

/-- **The translation length of a parabolic element is not attained**: the displacement is positive
at every point of the open ball. -/
theorem IsParabolic.translationLength_lt_ballDist (h : IsParabolic γ)
    (w : ball (0 : EuclideanSpace 𝕜 q) 1) :
    translationLength γ < ballDist w.val (γ • w).val := by
  rw [h.translationLength_eq_zero]
  refine (ballDist_smul_nonneg γ w).lt_of_ne' fun h0 ↦ ?_
  exact Set.notMem_empty w (h.fixedBy_ball_eq_empty ▸ ballDist_smul_eq_zero_iff.1 h0)

/-- **The axis of a loxodromic element**: a loxodromic element translates a geodesic line of the
open ball by its translation length. In particular the translation length is attained at every point
of this line. -/
theorem IsLoxodromic.exists_axis (h : IsLoxodromic γ) :
    ∃ σ : ℝ → ball (0 : EuclideanSpace 𝕜 q) 1,
      (∀ s t, ballDist (σ s).val (σ t).val = |s - t|) ∧
        ∀ s, γ • σ s = σ (s + translationLength γ) := by
  obtain ⟨b₁, b₂, hne, hb⟩ := Set.ncard_eq_two.1 h.ncard_fixedBy_sphere
  have h₁ : b₁ ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ := hb ▸ .inl rfl
  have h₂ : b₂ ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ := hb ▸ .inr rfl
  clear h hb
  induction γ using QuotientGroup.induction_on with
  | H g =>
  rw [mem_fixedBy_sphere_mk] at h₁ h₂
  -- Order the two fixed points so that the eigenvalue at the first has modulus at most `1`.
  wlog hle : ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b₁‖ ≤ 1 generalizing b₁ b₂
  · refine this b₂ b₁ hne.symm h₂ h₁ ?_
    have hmul := norm_ballMapDenom_mul_norm_ballMapDenom_eq_one g.property (by simp) (by simp)
      (Subtype.coe_ne_coe.2 hne) h₁ h₂
    nlinarith [norm_nonneg (ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) (b₂ : EuclideanSpace 𝕜 q))]
  have hb₁ : ‖(b₁ : EuclideanSpace 𝕜 q)‖ = 1 := by simp
  have hb₂ : ‖(b₂ : EuclideanSpace 𝕜 q)‖ = 1 := by simp
  have hne' := Subtype.coe_ne_coe.2 hne
  refine ⟨fun s ↦ ⟨linePoint b₁ b₂ s, mem_ball_zero_iff.2 (norm_linePoint_lt_one hb₁ hb₂ hne' s)⟩,
    ballDist_linePoint hb₁ hb₂ hne', fun s ↦ Subtype.ext ?_⟩
  rw [coe_mk_smul_ball, ballMap_linePoint g.property hb₁ hb₂ hne' h₁ h₂,
    translationLength_mk_of_ballMap_eq_self (by simp) h₁,
    abs_of_nonpos (log_nonpos (norm_nonneg _) hle), mul_neg, ← sub_eq_add_neg]

/-- The translation length of a loxodromic element is attained. -/
theorem IsLoxodromic.exists_ballDist_smul_eq (h : IsLoxodromic γ) :
    ∃ w : ball (0 : EuclideanSpace 𝕜 q) 1, ballDist w.val (γ • w).val = translationLength γ := by
  obtain ⟨σ, hdist, htrans⟩ := h.exists_axis
  refine ⟨σ 0, ?_⟩
  rw [htrans, hdist, zero_add, zero_sub, abs_neg, abs_of_nonneg (translationLength_nonneg γ)]

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
