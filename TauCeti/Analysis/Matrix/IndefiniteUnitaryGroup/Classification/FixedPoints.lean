/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Ball
import TauCeti.Algebra.Group.Pi.Sum
import TauCeti.Analysis.InnerProductSpace.UnitVector
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Isometry

/-!
# Fixed points of `U(1, q)` on the closed unit ball

Let `g` be an element of `U(1, q)` over `𝕜 = ℝ` or `ℂ`, acting on the closed unit ball of
`EuclideanSpace 𝕜 q` by the fractional linear map `ballMap g`. A point `w` of the closed ball is
fixed exactly when `(1, w)` is an eigenvector of `g`, and the eigenvalue is then the denominator
`ballMapDenom g w`. This file studies the fixed points through these eigenvalues.

Every `g` has a fixed point in the closed ball. For `0 ≤ r < 1` the map `r • ballMap g` strictly
decreases the distance `ballDist` on the ball of radius `r`, so it has a fixed point there, and a
point of the closed ball that `ballMap g` moves least is a limit case `r → 1`.

For fixed points `w ≠ w'` the eigenvalues satisfy `conj (d w) * d w' = 1`, because `g` preserves the
form of signature `(1, q)` and `(1, w)`, `(1, w')` are not orthogonal for it. It follows that an
eigenvalue of modulus different from `1` occurs at exactly two fixed points, both on the unit
sphere, and that `g` fixes a point of the open ball as soon as it fixes two points of the closed
ball with an eigenvalue of modulus `1`, or three points of the sphere.

## Main results

* `Matrix.GeneralLinearGroup.exists_ballMap_eq_self`: every element of `U(1, q)` fixes a point of
  the closed unit ball.
* `Matrix.GeneralLinearGroup.conj_ballMapDenom_mul_ballMapDenom_eq_one`: the relation
  `conj (d w) * d w' = 1` between the eigenvalues at two fixed points.
* `Matrix.GeneralLinearGroup.exists_norm_lt_one_ballMap_eq_self`: two fixed points with an
  eigenvalue of modulus `1` give a fixed point in the open ball.
* `Matrix.GeneralLinearGroup.exists_ne_ballMap_eq_self_of_norm_ballMapDenom_ne_one`: a fixed point
  on the sphere with an eigenvalue of modulus different from `1` is not the only one.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999).
-/

public section

open LieAlgebra.Orthogonal Matrix Metric TauCeti TauCeti.Matrix
open scoped ComplexConjugate

namespace Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]
  {g : GL (Fin 1 ⊕ q) 𝕜} {w w' : EuclideanSpace 𝕜 q}

/-- **Fixed points are eigenvectors**: where the denominator does not vanish, `ballMap g` fixes `w`
exactly when `(1, w)` is an eigenvector of `g`, with eigenvalue `ballMapDenom g w`. -/
theorem ballMap_eq_self_iff_mulVec_eq (hd : ballMapDenom g w ≠ 0) :
    ballMap g w = w ↔ (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ Sum.elim 1 w.ofLp =
      ballMapDenom g w • (Sum.elim 1 w.ofLp : Fin 1 ⊕ q → 𝕜) := by
  constructor <;> intro h
  · have h' := sumElim_one_ballMap hd
    rw [h] at h'
    exact ((eq_inv_smul_iff₀ hd).1 h').symm
  · ext i
    rw [ballMap_apply, h]
    simp [hd]

/-- **The fractional linear map from its lift**: if `g (1, w) = c • (1, w')` with `c ≠ 0`, then
`ballMap g w = w'`, and `c` is the denominator of `g` at `w`. For `w' = w` this turns an eigenvector
`(1, w)` into a fixed point. -/
theorem ballMap_eq_of_mulVec_eq {c : 𝕜} (hc : c ≠ 0)
    (h : (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ Sum.elim 1 w.ofLp =
      c • (Sum.elim 1 w'.ofLp : Fin 1 ⊕ q → 𝕜)) : ballMap g w = w' ∧ ballMapDenom g w = c := by
  have hd : ballMapDenom g w = c := by simp [ballMapDenom_def, h]
  refine ⟨?_, hd⟩
  ext i
  rw [ballMap_apply, h, hd]
  simp [hc]

/-- **The eigenvalue at a fixed point of the open ball has modulus `1`.** -/
theorem norm_ballMapDenom_eq_one (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hw : ‖w‖ < 1)
    (h : ballMap g w = w) : ‖ballMapDenom g w‖ = 1 := by
  have hd := ballMapDenom_ne_zero hg hw.le
  have hw' : 1 - ‖w‖ ^ 2 ≠ 0 := by nlinarith [norm_nonneg w]
  have h1 := one_sub_norm_ballMap_sq hg hd
  rw [h, eq_div_iff (by positivity), mul_eq_left₀ hw'] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- **The eigenvalues at two distinct fixed points** `w`, `w'` of the closed ball satisfy
`conj (d w) * d w' = 1`. -/
theorem conj_ballMapDenom_mul_ballMapDenom_eq_one (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (hne : w ≠ w') (h : ballMap g w = w)
    (h' : ballMap g w' = w') : conj (ballMapDenom g w) * ballMapDenom g w' = 1 := by
  have hd := ballMapDenom_ne_zero hg hw
  have hd' := ballMapDenom_ne_zero hg hw'
  have h1 := one_sub_inner_ballMap hg hd hd'
  rwa [h, h', eq_div_iff (mul_ne_zero ((map_ne_zero _).2 hd) hd'),
    mul_eq_left₀ (one_sub_inner_ne_zero_of_ne 𝕜 hw hw' hne)] at h1

/-- The moduli of the eigenvalues at two distinct fixed points of the closed ball are inverse to
each other. -/
theorem norm_ballMapDenom_mul_norm_ballMapDenom_eq_one
    (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (hne : w ≠ w')
    (h : ballMap g w = w) (h' : ballMap g w' = w') :
    ‖ballMapDenom g w‖ * ‖ballMapDenom g w'‖ = 1 := by
  simpa using congrArg norm (conj_ballMapDenom_mul_ballMapDenom_eq_one hg hw hw' hne h h')

/-- **Two fixed points with an eigenvalue of modulus `1` give an interior fixed point**: if
`ballMap g` fixes distinct points `w`, `w'` of the closed ball and the eigenvalue at `w` has modulus
`1`, it fixes their midpoint, which lies in the open ball. -/
theorem exists_norm_lt_one_ballMap_eq_self (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) (hne : w ≠ w') (h : ballMap g w = w) (h' : ballMap g w' = w')
    (hd : ‖ballMapDenom g w‖ = 1) : ∃ x, ‖x‖ < 1 ∧ ballMap g x = x := by
  have hd0 := ballMapDenom_ne_zero hg hw
  -- The eigenvalues at `w` and `w'` agree, so the span of the two eigenvectors is an eigenspace.
  have hdd : ballMapDenom g w' = ballMapDenom g w := by
    refine mul_left_cancel₀ ((map_ne_zero (starRingEnd 𝕜)).2 hd0) ?_
    rw [conj_ballMapDenom_mul_ballMapDenom_eq_one hg hw hw' hne h h', RCLike.conj_mul, hd]
    simp
  refine ⟨(2⁻¹ : 𝕜) • (w + w'), ?_, (ballMap_eq_of_mulVec_eq hd0 ?_).1⟩
  · have hp := parallelogram_law_with_norm 𝕜 w w'
    have hs : 0 < ‖w - w'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have h2 : ‖w + w'‖ < 2 := by nlinarith [norm_nonneg (w + w'), norm_nonneg w, norm_nonneg w']
    rw [norm_smul, norm_inv, RCLike.norm_ofNat]
    linarith
  · have he : (Sum.elim 1 ((2⁻¹ : 𝕜) • (w + w')).ofLp : Fin 1 ⊕ q → 𝕜) =
        (2⁻¹ : 𝕜) • ((Sum.elim 1 w.ofLp : Fin 1 ⊕ q → 𝕜) +
          (Sum.elim 1 w'.ofLp : Fin 1 ⊕ q → 𝕜)) := by
      ext i
      rcases i with i | i
      · norm_num
      · simp [mul_add]
    rw [he, mulVec_smul, mulVec_add, (ballMap_eq_self_iff_mulVec_eq hd0).1 h,
      (ballMap_eq_self_iff_mulVec_eq (hdd ▸ hd0)).1 h', hdd, ← smul_add, smul_comm]

/-- **Three fixed points on the sphere give an interior fixed point.** -/
theorem exists_norm_lt_one_ballMap_eq_self_of_three
    (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) {b₁ b₂ b₃ : EuclideanSpace 𝕜 q}
    (h₁ : ‖b₁‖ ≤ 1) (h₂ : ‖b₂‖ ≤ 1) (h₃ : ‖b₃‖ ≤ 1) (h₁₂ : b₁ ≠ b₂) (h₁₃ : b₁ ≠ b₃) (h₂₃ : b₂ ≠ b₃)
    (hb₁ : ballMap g b₁ = b₁) (hb₂ : ballMap g b₂ = b₂) (hb₃ : ballMap g b₃ = b₃) :
    ∃ x, ‖x‖ < 1 ∧ ballMap g x = x := by
  refine exists_norm_lt_one_ballMap_eq_self hg h₁ h₂ h₁₂ hb₁ hb₂ ?_
  -- The three moduli are pairwise inverse to each other, so they are `1`.
  have e₁₂ := norm_ballMapDenom_mul_norm_ballMapDenom_eq_one hg h₁ h₂ h₁₂ hb₁ hb₂
  have e₁₃ := norm_ballMapDenom_mul_norm_ballMapDenom_eq_one hg h₁ h₃ h₁₃ hb₁ hb₃
  have e₂₃ := norm_ballMapDenom_mul_norm_ballMapDenom_eq_one hg h₂ h₃ h₂₃ hb₂ hb₃
  have hsq : ‖ballMapDenom g b₁‖ ^ 2 = 1 := by
    linear_combination (‖ballMapDenom g b₁‖ ^ 2) * -e₂₃ +
      (‖ballMapDenom g b₁‖ * ‖ballMapDenom g b₃‖) * e₁₂ + e₁₃
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hsq

/-- If `c` is an eigenvalue of `g ∈ U(1, q)`, so is `(conj c)⁻¹`: a vector `x ≠ 0` satisfies
`x = conj c • g x`. -/
private theorem exists_eq_conj_smul_mulVec (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) {c : 𝕜}
    {v : Fin 1 ⊕ q → 𝕜} (hv : v ≠ 0)
    (h : (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ v = c • v) :
    ∃ x : Fin 1 ⊕ q → 𝕜, x ≠ 0 ∧
      x = conj c • ((g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ x) := by
  set M : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜 := (g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜)
  set J := indefiniteDiagonal (Fin 1) q 𝕜
  have hJ : J * J = 1 := indefiniteDiagonal_mul_indefiniteDiagonal
  -- `conj c` is an eigenvalue of `Mᴴ`, with eigenvector `u` say; take `x = J u`.
  have hdet : (M - c • 1).det = 0 :=
    exists_mulVec_eq_zero_iff.1 ⟨v, hv, by rw [sub_mulVec, h, smul_mulVec, one_mulVec, sub_self]⟩
  have hdet' : (Mᴴ - conj c • 1).det = 0 := by
    have := congrArg star hdet
    rwa [star_zero, ← det_conjTranspose, conjTranspose_sub, conjTranspose_smul,
      conjTranspose_one] at this
  obtain ⟨u, hu, hu'⟩ := exists_mulVec_eq_zero_iff.2 hdet'
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hu'
  refine ⟨J *ᵥ u, fun h0 ↦ hu ?_, ?_⟩
  · rw [← one_mulVec u, ← hJ, ← mulVec_mulVec, h0, mulVec_zero]
  · have hinv : ((g⁻¹ : GL (Fin 1 ⊕ q) 𝕜) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) = J * Mᴴ * J :=
      val_inv_of_mem_indefiniteUnitaryGroup hg
    have hMi : M * ((g⁻¹ : GL (Fin 1 ⊕ q) 𝕜) : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    -- `J u = M (M⁻¹ J u) = M (J Mᴴ u)`.
    have hx : M *ᵥ (J *ᵥ (Mᴴ *ᵥ u)) = J *ᵥ u := by
      rw [mulVec_mulVec, mulVec_mulVec, ← one_mulVec (J *ᵥ u), ← hMi, hinv, mulVec_mulVec]
      simp only [Matrix.mul_assoc, hJ, Matrix.mul_one]
    rw [← mulVec_smul, ← mulVec_smul, ← hu', hx]

/-- A vector `x = c • g x` with `‖c‖ ≠ 1` is null for the form preserved by `g`. -/
private theorem star_dotProduct_mulVec_self_eq_zero (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜)
    {c : 𝕜} (hc : ‖c‖ ≠ 1) {x : Fin 1 ⊕ q → 𝕜}
    (hx : x = c • ((g : Matrix (Fin 1 ⊕ q) (Fin 1 ⊕ q) 𝕜) *ᵥ x)) :
    star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x = 0 := by
  have hform := mem_unitaryGroupOf_iff_forall_dotProduct.1 hg x x
  have h : star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x =
      (‖c‖ ^ 2 : 𝕜) * (star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x) := by
    conv_lhs => rw [hx]
    rw [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, hform, smul_smul, smul_eq_mul,
      RCLike.star_def, RCLike.conj_mul]
  have h0 : (1 - (‖c‖ ^ 2 : 𝕜)) * (star x ⬝ᵥ indefiniteDiagonal (Fin 1) q 𝕜 *ᵥ x) = 0 := by
    linear_combination h
  refine (mul_eq_zero.1 h0).resolve_left fun h1 ↦ hc ?_
  have h2 : ‖c‖ ^ 2 = 1 := by exact_mod_cast (sub_eq_zero.1 h1).symm
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- **A fixed point whose eigenvalue has modulus different from `1` is not the only one**: if
`ballMap g` fixes `b` in the closed unit ball and `‖ballMapDenom g b‖ ≠ 1`, which forces `b` onto
the unit sphere, it fixes a second point of the unit sphere. -/
theorem exists_ne_ballMap_eq_self_of_norm_ballMapDenom_ne_one
    (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) {b : EuclideanSpace 𝕜 q} (hb : ‖b‖ ≤ 1)
    (h : ballMap g b = b) (hd : ‖ballMapDenom g b‖ ≠ 1) :
    ∃ b', ‖b'‖ = 1 ∧ b' ≠ b ∧ ballMap g b' = b' := by
  have hd0 := ballMapDenom_ne_zero hg hb
  set c := conj (ballMapDenom g b) with hc
  have hc0 : c ≠ 0 := (map_ne_zero _).2 hd0
  have hc1 : ‖c‖ ≠ 1 := by rwa [hc, RCLike.norm_conj]
  obtain ⟨x, hx, hgx⟩ := exists_eq_conj_smul_mulVec hg (Sum.elim_one_ne_zero b.ofLp)
    ((ballMap_eq_self_iff_mulVec_eq hd0).1 h)
  rw [← hc] at hgx
  -- The eigenvector `x` is null, so its coordinate `x₀` does not vanish.
  have hnull := star_dotProduct_mulVec_self_eq_zero hg hc1 hgx
  have hx0 : x (Sum.inl 0) ≠ 0 := fun h0 ↦ hx <|
    eq_zero_of_re_indefiniteDiagonal_nonneg_of_forall_inl_eq_zero (by rw [hnull, map_zero])
      fun i ↦ by rwa [Fin.fin_one_eq_zero i]
  have hb' := EuclideanSpace.sumElim_one_toLp_div hx0
  set b' : EuclideanSpace 𝕜 q := WithLp.toLp 2 fun i ↦ x (Sum.inr i) / x (Sum.inl 0)
  obtain ⟨hfix, hdb'⟩ := ballMap_eq_of_mulVec_eq (w := b') (w' := b') (inv_ne_zero hc0) (by
    rw [hb', mulVec_smul, smul_comm]
    congr 1
    rw [eq_inv_smul_iff₀ hc0, ← hgx])
  refine ⟨b', ?_, fun hbb ↦ hc1 ?_, hfix⟩
  · have h1 := re_star_sumElim_one_dotProduct_indefiniteDiagonal_mulVec_self b'
    rw [hb', star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, hnull, smul_zero, smul_zero,
      map_zero] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)
  · -- The eigenvalue at `b'` is `c⁻¹`, which has modulus `‖c‖` only if `‖c‖ = 1`.
    have h1 : ‖c‖⁻¹ = ‖c‖ := by rw [← norm_inv, ← hdb', hbb, hc, RCLike.norm_conj]
    have h2 : ‖c‖ * ‖c‖ = 1 := by
      nth_rw 1 [← h1]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by rw [sq, h2])

/-- For `0 ≤ r < 1` the map `r • ballMap g` has a fixed point in the closed ball of radius `r`: it
strictly decreases the distance `ballDist`, so a point that it moves least is fixed. -/
private theorem exists_smul_ballMap_eq_self (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ x : EuclideanSpace 𝕜 q, ‖x‖ < 1 ∧ (r : 𝕜) • ballMap g x = x := by
  have hproper : ProperSpace (EuclideanSpace 𝕜 q) := FiniteDimensional.proper_rclike 𝕜 _
  have hsub : closedBall (0 : EuclideanSpace 𝕜 q) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hrn : ‖(r : 𝕜)‖ = r := by rw [RCLike.norm_ofReal, abs_of_nonneg hr]
  have hmaps : Set.MapsTo (fun x ↦ (r : 𝕜) • ballMap g x) (closedBall 0 r) (closedBall 0 r) := by
    intro x hx
    have := mem_ball_zero_iff.1 (mapsTo_ballMap_ball hg (hsub hx))
    rw [mem_closedBall_zero_iff, norm_smul, hrn]
    exact mul_le_of_le_one_right hr this.le
  have hcont : ContinuousOn (fun x ↦ (r : 𝕜) • ballMap g x) (closedBall 0 r) := by
    have h := (continuousOn_ballMap_closedBall hg).mono (hsub.trans ball_subset_closedBall)
    fun_prop
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace 𝕜 q) r).exists_isMinOn
    (nonempty_closedBall.2 hr) (continuousOn_ballDist.comp (continuousOn_id.prodMk hcont)
      fun x hx ↦ ⟨hsub hx, hsub (hmaps hx)⟩)
  have hx1 := mem_ball_zero_iff.1 (hsub hx)
  refine ⟨x, hx1, by_contra fun hne ↦ ?_⟩
  set y := (r : 𝕜) • ballMap g x
  have hyr : y ∈ closedBall 0 r := hmaps hx
  have hy1 := mem_ball_zero_iff.1 (hsub hyr)
  have hgne : ballMap g x ≠ ballMap g y := fun h ↦ hne <| by
    rw [← ballMap_inv_ballMap_of_mem hg hx1.le, h, ballMap_inv_ballMap_of_mem hg hy1.le]
  -- Applying the map once more brings the point `x` and its image `y` closer together.
  have hlt : ballDist y ((r : 𝕜) • ballMap g y) < ballDist x y := by
    calc ballDist y ((r : 𝕜) • ballMap g y)
        < ballDist (ballMap g x) (ballMap g y) :=
          ballDist_smul_smul_lt (hrn.trans_lt hr1)
            (mem_ball_zero_iff.1 (mapsTo_ballMap_ball hg (hsub hx)))
            (mem_ball_zero_iff.1 (mapsTo_ballMap_ball hg (hsub hyr))) hgne
      _ = ballDist x y :=
          ballDist_ballMap hg (ballMapDenom_ne_zero hg hx1.le) (ballMapDenom_ne_zero hg hy1.le)
  exact hlt.not_ge (hmin hyr)

/-- **Every element of `U(1, q)` fixes a point of the closed unit ball.** -/
theorem exists_ballMap_eq_self (hg : g ∈ indefiniteUnitaryGroup (Fin 1) q 𝕜) :
    ∃ x : EuclideanSpace 𝕜 q, ‖x‖ ≤ 1 ∧ ballMap g x = x := by
  have hproper : ProperSpace (EuclideanSpace 𝕜 q) := FiniteDimensional.proper_rclike 𝕜 _
  -- Take a point of the closed ball that `ballMap g` moves least.
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall (0 : EuclideanSpace 𝕜 q) 1).exists_isMinOn
    (nonempty_closedBall.2 zero_le_one)
    ((continuousOn_ballMap_closedBall hg).sub continuousOn_id).norm
  refine ⟨x, mem_closedBall_zero_iff.1 hx, sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  -- A fixed point `y` of `(1 - δ) • ballMap g` is moved by at most `δ`.
  set δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨y, hy, hgy⟩ := exists_smul_ballMap_eq_self hg (r := 1 - δ)
    (sub_nonneg.2 (min_le_right _ _)) (by linarith)
  have hgy1 := mem_ball_zero_iff.1 (mapsTo_ballMap_ball hg (mem_ball_zero_iff.2 hy))
  have hsub : ballMap g y - y = (δ : 𝕜) • ballMap g y := by
    nth_rw 2 [← hgy]
    rw [RCLike.ofReal_sub, RCLike.ofReal_one, sub_smul, one_smul, sub_sub_cancel]
  calc ‖ballMap g x - x‖ ≤ ‖ballMap g y - y‖ := hmin (mem_closedBall_zero_iff.2 hy.le)
    _ = δ * ‖ballMap g y‖ := by rw [hsub, norm_smul, RCLike.norm_ofReal, abs_of_pos hδ]
    _ ≤ δ := mul_le_of_le_one_right hδ.le hgy1.le
    _ ≤ 0 + ε := by rw [zero_add]; exact min_le_left _ _

end Matrix.GeneralLinearGroup
