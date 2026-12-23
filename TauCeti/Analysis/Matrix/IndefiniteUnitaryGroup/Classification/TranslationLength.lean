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
  translation length from the eigenvalue at a boundary fixed point.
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

open Filter LieAlgebra.Orthogonal Matrix Metric MulAction Real Topology TauCeti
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

/-- **The displacement along a ray ending at a boundary fixed point**: if `ballMap g` fixes `b` on
the unit sphere, the distance between `r • b` and its image tends to `√2 * |log ‖ballMapDenom g b‖|`
as `r` tends to `1` from below. -/
theorem tendsto_ballDist_ballMap_smul (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hb : ‖b‖ = 1)
    (h : ballMap g b = b) :
    Tendsto (fun r : ℝ ↦ ballDist ((r : 𝕜) • b) (ballMap g ((r : 𝕜) • b))) (𝓝[<] 1)
      (𝓝 (√2 * |log ‖ballMapDenom g b‖|)) := by
  set M : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜 := (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) with hM
  set J := indefiniteDiagonal (Fin 1) q 𝕜
  set d := ballMapDenom g b
  have hd : d ≠ 0 := ballMapDenom_ne_zero hg hb.le
  have hcd : conj d ≠ 0 := (map_ne_zero _).2 hd
  let e : Fin 1 ⊕ q → 𝕜 := Sum.elim 1 (0 : EuclideanSpace 𝕜 q).ofLp
  let v : Fin 1 ⊕ q → 𝕜 := Sum.elim 1 b.ofLp
  have hv : M *ᵥ v = d • v := (ballMap_eq_self_iff_mulVec_eq hd).1 h
  have hev : star e ⬝ᵥ J *ᵥ v = 1 := by
    simp only [e, v, J, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
      inner_zero_left, sub_zero]
  have hve : star v ⬝ᵥ J *ᵥ e = 1 := by
    simp only [e, v, J, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
      inner_zero_right, sub_zero]
  have hvv : star v ⬝ᵥ J *ᵥ v = 0 := by
    simp only [v, J, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
      inner_self_eq_one_of_norm_eq_one hb, sub_self]
  have hvge : star v ⬝ᵥ J *ᵥ (M *ᵥ e) = (conj d)⁻¹ := by
    have h1 := mem_unitaryGroupOf_iff_forall_dotProduct.1 hg v e
    rw [← hM, hv, star_smul, smul_dotProduct, hve, smul_eq_mul, RCLike.star_def] at h1
    exact eq_inv_of_mul_eq_one_right h1
  -- With `K = ⟨e, g e⟩`, the displacement at `r • b` is an explicit function of `r`.
  set K := star e ⬝ᵥ J *ᵥ (M *ᵥ e)
  have key : ∀ᶠ r : ℝ in 𝓝[<] 1, √2 * arcosh
      (‖((1 - r : ℝ) : 𝕜) * K + (r : 𝕜) * (d + (conj d)⁻¹)‖ / (1 + r)) =
        ballDist ((r : 𝕜) • b) (ballMap g ((r : 𝕜) • b)) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    have hrn : ‖(r : 𝕜) • b‖ = r := by
      rw [norm_smul, hb, mul_one, RCLike.norm_ofReal, abs_of_pos hr0]
    have hdr := ballMapDenom_ne_zero hg (hrn.trans_le hr1.le)
    have hx : (Sum.elim 1 ((r : 𝕜) • b).ofLp : Fin 1 ⊕ q → 𝕜) =
        ((1 - r : ℝ) : 𝕜) • e + (r : 𝕜) • v := by
      ext i
      rcases i with i | i <;> simp [e, v]
    have hself : RCLike.re (star (Sum.elim 1 ((r : 𝕜) • b).ofLp : Fin 1 ⊕ q → 𝕜) ⬝ᵥ
        J *ᵥ Sum.elim 1 ((r : 𝕜) • b).ofLp) = (1 - r) * (1 + r) := by
      rw [re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self, hrn]
      ring
    have hgself := mem_unitaryGroupOf_iff_forall_dotProduct.1 hg
      (Sum.elim 1 ((r : 𝕜) • b).ofLp) (Sum.elim 1 ((r : 𝕜) • b).ofLp)
    have hpos : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
    rw [ballDist_eq_of_eq_smul_sumElim_one one_ne_zero hdr (one_smul 𝕜 _).symm
      (by rw [sumElim_one_ballMap hdr, smul_inv_smul₀ hdr]), hgself, hself,
      sqrt_mul_self hpos.le, hx, mulVec_add, mulVec_smul, mulVec_smul, ← hM,
      star_add_dotProduct_mulVec_add, hv, hvge, mulVec_smul, dotProduct_smul, dotProduct_smul, hev,
      hvv]
    have hfac : conj ((1 - r : ℝ) : 𝕜) * ((1 - r : ℝ) : 𝕜) * K +
        conj ((1 - r : ℝ) : 𝕜) * (r : 𝕜) * (d • (1 : 𝕜)) +
        conj (r : 𝕜) * ((1 - r : ℝ) : 𝕜) * (conj d)⁻¹ + conj (r : 𝕜) * (r : 𝕜) * (d • (0 : 𝕜)) =
        ((1 - r : ℝ) : 𝕜) * (((1 - r : ℝ) : 𝕜) * K + (r : 𝕜) * (d + (conj d)⁻¹)) := by
      simp only [RCLike.conj_ofReal, smul_eq_mul]
      ring
    rw [hfac, norm_mul, RCLike.norm_ofReal, abs_of_pos (by linarith : 0 < 1 - r),
      mul_div_mul_left _ _ (by linarith : 1 - r ≠ 0)]
  refine Tendsto.congr' key (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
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

/-- **A lower bound for the displacement**: if `ballMap g` fixes `b` on the unit sphere, it moves
every point of the open ball by at least `√2 * |log ‖ballMapDenom g b‖|`. -/
theorem sqrt_two_mul_abs_log_le_ballDist (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (hb : ‖b‖ = 1) (h : ballMap g b = b) (hw : ‖w‖ < 1) :
    √2 * |log ‖ballMapDenom g b‖| ≤ ballDist w (ballMap g w) := by
  have hgw := (norm_ballMap_lt_one_iff hg (ballMapDenom_ne_zero hg hw.le)).2 hw
  have hd := norm_ne_zero_iff.2 (ballMapDenom_ne_zero hg hb.le)
  have hL := abs_log_horosphericalHeight_sub_le hb hw hgw
  have hht := horosphericalHeight_ballMap hg hb.le hw.le
  rw [h] at hht
  rw [hht, log_mul (pow_ne_zero 2 hd) (horosphericalHeight_pos hb.le hw).ne', add_sub_cancel_right,
    log_pow, Nat.cast_ofNat, abs_mul, abs_two] at hL
  have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
  exact le_of_mul_le_mul_left (by linarith) (sqrt_pos.2 zero_lt_two)

/-- **The geodesic line joining two boundary points, and its translations.** For distinct points
`b`, `b'` of the unit sphere there is a geodesic line `σ` in the open ball such that every
`g ∈ U(1, q)` fixing `b` and `b'` translates it by `-√2 * log ‖ballMapDenom g b‖`. -/
private theorem exists_geodesic_translated (hb : ‖b‖ = 1) (hb' : ‖b'‖ = 1) (hne : b ≠ b') :
    ∃ σ : ℝ → EuclideanSpace 𝕜 q, (∀ s, ‖σ s‖ < 1) ∧ (∀ s t, ballDist (σ s) (σ t) = |s - t|) ∧
      ∀ g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜, ballMap g b = b → ballMap g b' = b' →
        ∀ s, ballMap g (σ s) = σ (s - √2 * log ‖ballMapDenom g b‖) := by
  let v : Fin 1 ⊕ q → 𝕜 := Sum.elim 1 b.ofLp
  let v' : Fin 1 ⊕ q → 𝕜 := Sum.elim 1 b'.ofLp
  set J := indefiniteDiagonal (Fin 1) q 𝕜
  set p : 𝕜 := 1 - inner 𝕜 b b' with hp
  have hp0 : 0 < ‖p‖ := norm_pos_iff.2 (one_sub_inner_ne_zero_of_ne 𝕜 hb.le hb'.le hne)
  have hp0' : (‖p‖ : 𝕜) ≠ 0 := by exact_mod_cast hp0.ne'
  -- The phase `c` makes `⟨v, c • v'⟩` the positive number `‖p‖`.
  set c : 𝕜 := conj p / ‖p‖
  have hcp : c * p = ‖p‖ := by
    rw [div_mul_eq_mul_div, RCLike.conj_mul, sq, mul_div_assoc, div_self hp0', mul_one]
  have hcp' : conj c * conj p = ‖p‖ := by rw [← map_mul, hcp, RCLike.conj_ofReal]
  let x (s : ℝ) : Fin 1 ⊕ q → 𝕜 := (1 : 𝕜) • v + ((exp (√2 * s) : ℝ) * c : 𝕜) • v'
  have hform (s t : ℝ) : star (x s) ⬝ᵥ J *ᵥ x t =
      (((exp (√2 * s) + exp (√2 * t)) * ‖p‖ : ℝ) : 𝕜) := by
    have hvv : star v ⬝ᵥ J *ᵥ v = 0 := by
      simp only [v, J, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
        inner_self_eq_one_of_norm_eq_one hb, sub_self]
    have hvv' : star v ⬝ᵥ J *ᵥ v' = p :=
      star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one b b'
    have hv'v : star v' ⬝ᵥ J *ᵥ v = conj p := by
      simp only [v, v', J, hp, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
        map_sub, map_one, inner_conj_symm]
    have hv'v' : star v' ⬝ᵥ J *ᵥ v' = 0 := by
      simp only [v', J, star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_sumElim_one,
        inner_self_eq_one_of_norm_eq_one hb', sub_self]
    rw [star_add_dotProduct_mulVec_add, hvv, hvv', hv'v, hv'v']
    push_cast
    simp only [map_one, map_mul, RCLike.conj_ofReal]
    linear_combination (exp (√2 * t) : 𝕜) * hcp + (exp (√2 * s) : 𝕜) * hcp'
  have hre (s : ℝ) : RCLike.re (star (x s) ⬝ᵥ J *ᵥ x s) = 2 * exp (√2 * s) * ‖p‖ := by
    rw [hform, RCLike.ofReal_re]
    ring
  have hx0 (s : ℝ) : x s (Sum.inl 0) ≠ 0 := by
    intro h0
    have h1 := hre s
    rw [star_dotProduct_indefiniteDiagonal_mulVec_self, RCLike.ofReal_re, Fin.sum_univ_one, h0,
      norm_zero] at h1
    have h2 : 0 ≤ ∑ j, ‖x s (Sum.inr j)‖ ^ 2 := by positivity
    have h3 : 0 < 2 * exp (√2 * s) * ‖p‖ := by positivity
    linarith
  let σ (s : ℝ) : EuclideanSpace 𝕜 q :=
    WithLp.toLp 2 fun i ↦ (x s (Sum.inl 0))⁻¹ * x s (Sum.inr i)
  have hσ (s : ℝ) : x s = x s (Sum.inl 0) • (Sum.elim 1 (σ s).ofLp : Fin 1 ⊕ q → 𝕜) := by
    ext i
    rcases i with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp [σ, hx0 s]
  refine ⟨σ, fun s ↦ ?_, fun s t ↦ ?_, fun g hg h h' s ↦ ?_⟩
  · have h1 := hre s
    rw [hσ s, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_smul, smul_eq_mul,
      RCLike.star_def, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.re_ofReal_mul,
      re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self] at h1
    have h2 : 0 < 1 - ‖σ s‖ ^ 2 :=
      pos_of_mul_pos_right (h1 ▸ (by positivity : 0 < 2 * exp (√2 * s) * ‖p‖)) (sq_nonneg _)
    nlinarith [norm_nonneg (σ s)]
  · rw [ballDist_eq_of_eq_smul_sumElim_one (hx0 s) (hx0 t) (hσ s) (hσ t), hre, hre, hform,
      RCLike.norm_ofReal, abs_of_pos (by positivity)]
    have hE : (exp (√2 * s) + exp (√2 * t)) * ‖p‖ /
        √(2 * exp (√2 * s) * ‖p‖ * (2 * exp (√2 * t) * ‖p‖)) = cosh |√2 / 2 * (s - t)| := by
      have h1 : exp (√2 * s) = exp (√2 / 2 * s) ^ 2 := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have h2 : exp (√2 * t) = exp (√2 / 2 * t) ^ 2 := by
        rw [← exp_nat_mul]; congr 1; push_cast; ring
      have h3 : 2 * exp (√2 * s) * ‖p‖ * (2 * exp (√2 * t) * ‖p‖) =
          (2 * (exp (√2 / 2 * s) * exp (√2 / 2 * t) * ‖p‖)) ^ 2 := by rw [h1, h2]; ring
      rw [h3, sqrt_sq (by positivity), h1, h2, cosh_abs, cosh_eq, mul_sub, exp_sub, neg_sub,
        exp_sub]
      field_simp
    rw [hE, arcosh_cosh (abs_nonneg _), abs_mul, abs_of_pos (by positivity : 0 < √2 / 2),
      ← mul_assoc, mul_div_assoc', mul_self_sqrt zero_le_two, div_self two_ne_zero, one_mul]
  · set d := ballMapDenom g b
    have hd : d ≠ 0 := ballMapDenom_ne_zero hg hb.le
    have hd1 : ballMapDenom g b' = (conj d)⁻¹ := eq_inv_of_mul_eq_one_right
      (conj_ballMapDenom_mul_ballMapDenom_eq_one hg hb.le hb'.le hne h h')
    have hexp : exp (√2 * (s - √2 * log ‖d‖)) = exp (√2 * s) * (‖d‖ ^ 2)⁻¹ := by
      rw [mul_sub, ← mul_assoc, mul_self_sqrt zero_le_two, exp_sub, ← div_eq_mul_inv]
      congr 1
      rw [← Nat.cast_ofNat, exp_nat_mul, exp_log (norm_pos_iff.2 hd)]
    have hgx : (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ x s =
        d • x (s - √2 * log ‖d‖) := by
      have hcd : conj d ≠ 0 := (map_ne_zero _).2 hd
      simp only [x]
      rw [mulVec_add, mulVec_smul, mulVec_smul, (ballMap_eq_self_iff_mulVec_eq hd).1 h,
        (ballMap_eq_self_iff_mulVec_eq (hd1 ▸ inv_ne_zero hcd)).1 h', hd1, hexp, smul_add,
        smul_comm d, smul_smul, smul_smul]
      congr 2
      push_cast
      rw [← RCLike.mul_conj]
      field_simp
    rw [hσ s, hσ (s - _), mulVec_smul, smul_smul] at hgx
    refine (ballMap_eq_of_mulVec_eq
      (mul_ne_zero (inv_ne_zero (hx0 s)) (mul_ne_zero hd (hx0 (s - √2 * log ‖d‖)))) ?_).1
    rw [mul_smul, ← hgx, inv_smul_smul₀ (hx0 s)]

end Matrix.GeneralLinearGroup

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {γ σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}

/-- **`PU(1, q)` preserves the distance on the open unit ball.** -/
@[simp]
theorem ballDist_smul_smul (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜)
    (w w' : ball (0 : EuclideanSpace 𝕜 q) 1) :
    ballDist (γ • w : ball (0 : EuclideanSpace 𝕜 q) 1).val (γ • w').val =
      ballDist w.val w'.val := by
  induction γ using QuotientGroup.induction_on with
  | H g =>
  rw [coe_mk_smul_ball, coe_mk_smul_ball]
  exact ballDist_ballMap g.property
    (ballMapDenom_ne_zero g.property (mem_ball_zero_iff.1 w.property).le)
    (ballMapDenom_ne_zero g.property (mem_ball_zero_iff.1 w'.property).le)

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

/-- **The translation length from the eigenvalue at a boundary fixed point**: if `ballMap g` fixes a
point `b` of the unit sphere, the class of `g` has translation length
`√2 * |log ‖ballMapDenom g b‖|`. -/
theorem translationLength_mk_of_ballMap_eq_self {b : EuclideanSpace 𝕜 q} (hb : ‖b‖ = 1)
    (h : ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b) :
    translationLength (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      √2 * |log ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖| := by
  refine le_antisymm ?_ (le_translationLength fun w ↦ ?_)
  · refine ge_of_tendsto (tendsto_ballDist_ballMap_smul g.property hb h) ?_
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
  obtain ⟨w, hw⟩ := h.2
  exact le_antisymm (ballDist_smul_eq_zero_iff.2 hw ▸ translationLength_le_ballDist γ w)
    (translationLength_nonneg γ)

/-- The translation length `0` of an elliptic element is attained. -/
theorem IsElliptic.exists_ballDist_smul_eq_zero (h : IsElliptic γ) :
    ∃ w : ball (0 : EuclideanSpace 𝕜 q) 1, ballDist w.val (γ • w).val = 0 :=
  h.2.imp fun _ ↦ ballDist_smul_eq_zero_iff.2

/-- **The loxodromic elements are the elements of positive translation length.** -/
theorem translationLength_pos_iff : 0 < translationLength γ ↔ IsLoxodromic γ := by
  by_cases h : fixedBy (ball (0 : EuclideanSpace 𝕜 q) 1) γ = ∅
  · obtain ⟨b, hb⟩ := nonempty_fixedBy_sphere h
    induction γ using QuotientGroup.induction_on with
    | H g =>
    rw [mem_fixedBy_sphere_mk] at hb
    have hb1 : ‖(b : EuclideanSpace 𝕜 q)‖ = 1 := by simp
    have hd := norm_pos_iff.2 (ballMapDenom_ne_zero g.property hb1.le)
    rw [translationLength_mk_of_ballMap_eq_self hb1 hb,
      isLoxodromic_mk_iff_norm_ballMapDenom_ne_one hb1 hb,
      mul_pos_iff_of_pos_left (sqrt_pos.2 zero_lt_two), abs_pos, ne_eq, ne_eq,
      log_eq_zero_iff_of_pos hd]
  · refine iff_of_false (fun hpos ↦ ?_) fun hlox ↦ h hlox.1
    obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.2 h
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
  exact Set.notMem_empty w (h.1 ▸ ballDist_smul_eq_zero_iff.1 h0)

/-- **The axis of a loxodromic element**: a loxodromic element translates a geodesic line of the
open ball by its translation length. In particular the translation length is attained at every point
of this line. -/
theorem IsLoxodromic.exists_axis (h : IsLoxodromic γ) :
    ∃ σ : ℝ → ball (0 : EuclideanSpace 𝕜 q) 1,
      (∀ s t, ballDist (σ s).val (σ t).val = |s - t|) ∧
        ∀ s, γ • σ s = σ (s + translationLength γ) := by
  obtain ⟨b₁, b₂, hne, hb⟩ := Set.ncard_eq_two.1 h.2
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
  obtain ⟨σ, hσ, hdist, htrans⟩ := exists_geodesic_translated (𝕜 := 𝕜)
    (b := (b₁ : EuclideanSpace 𝕜 q)) (b' := b₂) (by simp) (by simp) (Subtype.coe_ne_coe.2 hne)
  refine ⟨fun s ↦ ⟨σ s, mem_ball_zero_iff.2 (hσ s)⟩, hdist, fun s ↦ Subtype.ext ?_⟩
  rw [coe_mk_smul_ball, htrans g g.property h₁ h₂,
    translationLength_mk_of_ballMap_eq_self (by simp) h₁,
    abs_of_nonpos (log_nonpos (norm_nonneg _) hle), mul_neg, ← sub_eq_add_neg]

/-- The translation length of a loxodromic element is attained. -/
theorem IsLoxodromic.exists_ballDist_smul_eq (h : IsLoxodromic γ) :
    ∃ w : ball (0 : EuclideanSpace 𝕜 q) 1, ballDist w.val (γ • w).val = translationLength γ := by
  obtain ⟨σ, hdist, htrans⟩ := h.exists_axis
  refine ⟨σ 0, ?_⟩
  rw [htrans, hdist, zero_add, zero_sub, abs_neg, abs_of_nonneg (translationLength_nonneg γ)]

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
