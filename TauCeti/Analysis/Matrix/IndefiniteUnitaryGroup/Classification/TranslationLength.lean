/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.HyperbolicBall
public import TauCeti.Topology.MetricSpace.TranslationLength
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.BoundaryGeodesic
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.FixedPoints
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Horoball
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The translation length of an element of `PU(1, q)`

The **translation length** of `γ ∈ PU(1, q)`, over `𝕜 = ℝ` or `ℂ`, is
`ℓ(γ) = inf_w d(w, γ • w)`, where `w` runs over the open unit ball and `d` is the distance
`TauCeti.ballDist`. This is `TauCeti.translationLength` for the isometric action of `PU(1, q)` on
the ball `TauCeti.HyperbolicBall 𝕜 q` with this metric.

If a lift `g` of `γ` fixes a point `b` of the unit sphere, with eigenvalue `d = ballMapDenom g b` at
the null vector `(1, b)`, then `ℓ(γ) = √2 * |log ‖d‖|`. Indeed `g` multiplies the horospherical
height at `b` by `‖d‖ ^ 2`, and the logarithm of the height is Lipschitz for the distance, which
gives the lower bound; and the displacement of the points `r • b` tends to `√2 * |log ‖d‖|` as `r`
tends to `1`.

This separates the three types of nontrivial elements: the infimum is `0` and attained for an
elliptic element, `0` and not attained for a parabolic element, and positive and attained along a
geodesic line, the axis, for a loxodromic element.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.translationLength_mk_of_ballMap_eq_self`: the
  translation length from the eigenvalue at a fixed point in the closed ball.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsElliptic.translationLength_eq_zero`,
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsParabolic.translationLength_eq_zero` and
  `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsLoxodromic.translationLength_pos`: the
  translation length of the three types.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsParabolic.translationLength_lt_dist_smul`: the
  translation length of a parabolic element is not attained.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.IsLoxodromic.exists_axis`: a loxodromic element
  translates a geodesic line, whose ends are its two fixed points on the sphere, by its translation
  length.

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
  {g : GL (Fin 1 ⊕ q) 𝕜} {b w : EuclideanSpace 𝕜 q}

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
  -- The value of the form on `(1, r • b) = (1 - r) • e + r • v` and its image.
  have hform : star ((Sum.elim 1 ((r : 𝕜) • b).ofLp : Fin 1 ⊕ q → 𝕜)) ⬝ᵥ
      indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ ((g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ
        Sum.elim 1 ((r : 𝕜) • b).ofLp) =
      ((1 - r : ℝ) : 𝕜) * (((1 - r : ℝ) : 𝕜) * (star e ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ
          ((g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ e)) + (r : 𝕜) * (d + (conj d)⁻¹)) := by
    rw [hx, mulVec_add, mulVec_smul, mulVec_smul, hgv, smul_smul,
      star_smul_add_smul_dotProduct_mulVec_smul_add_smul, hvge, hev, hvv]
    simp only [RCLike.star_def, RCLike.conj_ofReal]
    ring
  have hself := re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self ((r : 𝕜) • b)
  rw [hrn, show 1 - r ^ 2 = (1 - r) * (1 + r) by ring] at hself
  have hpos : 0 < (1 - r) * (1 + r) := mul_pos (by linarith) (by linarith)
  rw [ballDist_eq_of_eq_smul_sumElim_one one_ne_zero hdr (one_smul 𝕜 _).symm
    (by rw [sumElim_one_ballMap hdr, smul_inv_smul₀ hdr]),
    mem_unitaryGroupOf_iff_forall_dotProduct.1 hg, hself, sqrt_mul_self hpos.le, hform, norm_mul,
    RCLike.norm_ofReal, abs_of_pos (sub_pos.2 hr1), mul_div_mul_left _ _ (sub_pos.2 hr1).ne']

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

end Matrix.GeneralLinearGroup

namespace TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

open Matrix.GeneralLinearGroup indefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}

/-! ### The translation length -/

/-- **The translation length from the eigenvalue at a fixed point**: if `ballMap g` fixes a point
`b` of the closed unit ball, the class of `g` has translation length
`√2 * |log ‖ballMapDenom g b‖|`. -/
theorem translationLength_mk_of_ballMap_eq_self {b : EuclideanSpace 𝕜 q} (hb : ‖b‖ ≤ 1)
    (h : ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b) :
    translationLength (HyperbolicBall 𝕜 q) (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) =
      √2 * |log ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b‖| := by
  have hdist (x : HyperbolicBall 𝕜 q) :
      dist ((g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) • x) x =
        ballDist x.toBall.val (ballMap (g : GL (Fin 1 ⊕ q) 𝕜) x.toBall) := by
    rw [dist_comm, HyperbolicBall.dist_def, HyperbolicBall.toBall_smul, coe_mk_smul_ball]
  refine le_antisymm ?_ ((le_translationLength_iff _ _ _).2 fun x ↦ ?_)
  · obtain hb1 | hb := hb.lt_or_eq
    · -- An interior fixed point has displacement `0`, and eigenvalue of modulus `1`.
      have hle := translationLength_le_dist_smul (HyperbolicBall 𝕜 q)
        (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ⟨b, mem_ball_zero_iff.2 hb1⟩
      rw [hdist] at hle
      simpa [h, norm_ballMapDenom_eq_one g.property hb1 h] using hle
    refine ge_of_tendsto (tendsto_ballDist_ballMap_smul g.property hb h) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    have hr : (r : 𝕜) • b ∈ ball (0 : EuclideanSpace 𝕜 q) 1 := by
      rwa [mem_ball_zero_iff, norm_smul, hb, mul_one, RCLike.norm_ofReal, abs_of_pos hr0]
    exact (translationLength_le_dist_smul _ _ ⟨_, hr⟩).trans_eq (hdist _)
  · rw [hdist]
    exact sqrt_two_mul_abs_log_le_ballDist g.property hb h x.norm_toBall_lt_one

/-! ### The translation length of the three types -/

/-- An elliptic element has translation length `0`. The infimum is attained at its fixed points:
see `IsElliptic.exists_dist_smul_eq_translationLength`. -/
theorem IsElliptic.translationLength_eq_zero (h : IsElliptic γ) :
    translationLength (HyperbolicBall 𝕜 q) γ = 0 := by
  obtain ⟨w, hw⟩ := h.nonempty_fixedBy_ball
  have hle := translationLength_le_dist_smul (HyperbolicBall 𝕜 q) γ ⟨w⟩
  rw [HyperbolicBall.mem_fixedBy_iff.2 hw, dist_self] at hle
  exact hle.antisymm (translationLength_nonneg _ γ)

/-- The translation length of an elliptic element is attained. -/
theorem IsElliptic.exists_dist_smul_eq_translationLength (h : IsElliptic γ) :
    ∃ x : HyperbolicBall 𝕜 q, dist (γ • x) x = translationLength (HyperbolicBall 𝕜 q) γ := by
  obtain ⟨w, hw⟩ := h.nonempty_fixedBy_ball
  exact ⟨⟨w⟩, by rw [h.translationLength_eq_zero, HyperbolicBall.mem_fixedBy_iff.2 hw, dist_self]⟩

/-- **The loxodromic elements are the elements of positive translation length.** -/
theorem translationLength_pos_iff :
    0 < translationLength (HyperbolicBall 𝕜 q) γ ↔ IsLoxodromic γ := by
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
    have hle := translationLength_le_dist_smul (HyperbolicBall 𝕜 q) γ ⟨w⟩
    rw [HyperbolicBall.mem_fixedBy_iff.2 hw, dist_self] at hle
    exact hpos.not_ge hle

theorem IsLoxodromic.translationLength_pos (h : IsLoxodromic γ) :
    0 < translationLength (HyperbolicBall 𝕜 q) γ :=
  translationLength_pos_iff.2 h

/-- A parabolic element has translation length `0`. The infimum is not attained: see
`IsParabolic.translationLength_lt_dist_smul`. -/
theorem IsParabolic.translationLength_eq_zero (h : IsParabolic γ) :
    translationLength (HyperbolicBall 𝕜 q) γ = 0 :=
  le_antisymm (not_lt.1 (translationLength_pos_iff.not.2 h.not_isLoxodromic))
    (translationLength_nonneg _ γ)

/-- **The translation length of a parabolic element is not attained**: the displacement is positive
at every point of the open ball. -/
theorem IsParabolic.translationLength_lt_dist_smul (h : IsParabolic γ) (x : HyperbolicBall 𝕜 q) :
    translationLength (HyperbolicBall 𝕜 q) γ < dist (γ • x) x := by
  rw [h.translationLength_eq_zero, dist_pos]
  intro hx
  exact Set.notMem_empty x.toBall
    (h.fixedBy_ball_eq_empty ▸ HyperbolicBall.mem_fixedBy_iff.1 (mem_fixedBy.2 hx))

/-- **The axis of a loxodromic element**: a loxodromic element translates a geodesic line `σ` of
the open ball by its translation length. The ends `b₁` of `σ` at `-∞` and `b₂` at `+∞` are the two
fixed points of the element on the unit sphere. In particular the translation length is attained at
every point of this line. -/
theorem IsLoxodromic.exists_axis (h : IsLoxodromic γ) :
    ∃ (b₁ b₂ : sphere (0 : EuclideanSpace 𝕜 q) 1) (σ : ℝ → HyperbolicBall 𝕜 q), b₁ ≠ b₂ ∧
      fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ = {b₁, b₂} ∧ Isometry σ ∧
      Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atBot (𝓝 b₁) ∧
      Tendsto (fun s ↦ ((σ s).toBall : EuclideanSpace 𝕜 q)) atTop (𝓝 b₂) ∧
      ∀ s, γ • σ s = σ (s + translationLength (HyperbolicBall 𝕜 q) γ) := by
  obtain ⟨b₁, b₂, hne, hb⟩ := Set.ncard_eq_two.1 h.ncard_fixedBy_sphere
  have h₁ : b₁ ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ := hb ▸ .inl rfl
  have h₂ : b₂ ∈ fixedBy (sphere (0 : EuclideanSpace 𝕜 q) 1) γ := hb ▸ .inr rfl
  clear h
  induction γ using QuotientGroup.induction_on with
  | H g =>
  rw [mem_fixedBy_sphere_mk] at h₁ h₂
  -- Order the two fixed points so that the eigenvalue at the first has modulus at most `1`.
  wlog hle : ‖ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) b₁‖ ≤ 1 generalizing b₁ b₂
  · refine this b₂ b₁ hne.symm (hb.trans (Set.pair_comm b₁ b₂)) h₂ h₁ ?_
    have hmul := norm_ballMapDenom_mul_norm_ballMapDenom_eq_one g.property (by simp) (by simp)
      (Subtype.coe_ne_coe.2 hne) h₁ h₂
    nlinarith [norm_nonneg (ballMapDenom (g : GL (Fin 1 ⊕ q) 𝕜) (b₂ : EuclideanSpace 𝕜 q))]
  obtain ⟨σ, hσ, hbot, htop, htrans⟩ := HyperbolicBall.exists_isometry_tendsto_of_ne (𝕜 := 𝕜)
    (mem_sphere_zero_iff_norm.1 b₁.property) (mem_sphere_zero_iff_norm.1 b₂.property)
    (Subtype.coe_ne_coe.2 hne)
  refine ⟨b₁, b₂, σ, hne, hb, hσ, hbot, htop, fun s ↦ ?_⟩
  rw [htrans g h₁ h₂, translationLength_mk_of_ballMap_eq_self (by simp) h₁,
    abs_of_nonpos (log_nonpos (norm_nonneg _) hle), mul_neg, ← sub_eq_add_neg]

/-- The translation length of a loxodromic element is attained. -/
theorem IsLoxodromic.exists_dist_smul_eq_translationLength (h : IsLoxodromic γ) :
    ∃ x : HyperbolicBall 𝕜 q, dist (γ • x) x = translationLength (HyperbolicBall 𝕜 q) γ := by
  obtain ⟨-, -, σ, -, -, hσ, -, -, htrans⟩ := h.exists_axis
  refine ⟨σ 0, ?_⟩
  rw [htrans, hσ.dist_eq, Real.dist_eq, zero_add, sub_zero,
    abs_of_nonneg (translationLength_nonneg _ γ)]

end TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup
