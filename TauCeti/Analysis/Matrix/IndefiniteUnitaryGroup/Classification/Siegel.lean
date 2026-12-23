/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.BoundaryStabilizer
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.TranslationLength
import Mathlib.Analysis.Normed.Module.Ball.Action
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Classification.FixedPoints

/-!
# The type of an element of the stabilizer of a boundary point

Let `e` be a unitary splitting of the coordinates of the complex unit ball, with pole `b`. The
stabilizer of `b` in `PU(1, q)` is the parabolic group `P = N ⋊ (M × A)` of the Siegel domain
(`TauCeti.SiegelParabolic.equivStabilizer`). This file reads the type and the translation length of
an element `p` of `P` from its dilation factor `s` and its action on the Siegel domain.

The translation length of `p` is `√2 * |log s|`. So `p` is loxodromic exactly when `s ≠ 1`. If
`s = 1`, it is elliptic or trivial when it fixes a point of the Siegel domain, and parabolic
otherwise.

As examples, a nontrivial Heisenberg translation is parabolic, and so is a rotation of the
horizontal coordinate followed by a nontrivial vertical translation. If the rotation is not trivial,
this second element is not conjugate to an element of `N`. A dilation `a_s` with `s ≠ 1` is
loxodromic with translation length `√2 * |log s|`, and its fixed points on the sphere are the pole
and its antipode, which the Cayley transform sends to infinity and to the origin.

## Main results

* `TauCeti.SiegelParabolic.translationLength_toProjective`: the translation length.
* `TauCeti.SiegelParabolic.isLoxodromic_toProjective_iff` and
  `TauCeti.SiegelParabolic.isParabolic_toProjective_iff`: the type.
* `TauCeti.SiegelHeisenberg.isParabolic_toProjective_iff`: Heisenberg translations.
* `TauCeti.SiegelParabolic.isParabolic_toProjective_inl_mul_inr`: screw parabolic elements.
* `TauCeti.SiegelParabolic.conj_toProjective_ne_toProjective_inl`: an element with nontrivial
  image in `M × A` is not conjugate to a Heisenberg translation.
* `TauCeti.SiegelParabolic.fixedBy_sphere_toProjective_inr`: the boundary fixed points of a
  dilation composed with a rotation.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.
-/

public section

open LieAlgebra.Orthogonal Matrix Metric MulAction WithLp
open Matrix.GeneralLinearGroup TauCeti.Matrix TauCeti.Matrix.indefiniteUnitaryGroup
open TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] [DecidableEq q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

namespace SiegelParabolic

/-- A lift of an element of the parabolic group fixes the pole. -/
private theorem ballMap_siegelPole {g : indefiniteUnitaryGroup (Fin 1) q ℂ} {p : SiegelParabolic E}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p) :
    ballMap (g : GL (Fin 1 ⊕ q) ℂ) (siegelPole e) = siegelPole e :=
  mk_mem_stabilizer_sphere_iff.1 (hg ▸ (range_toProjective e).le ⟨p, rfl⟩)

/-- **The eigenvalue at the pole has the dilation factor as its modulus.** -/
theorem norm_ballMapDenom_siegelPole {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    {p : SiegelParabolic E}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p) :
    ‖ballMapDenom (g : GL (Fin 1 ⊕ q) ℂ) (siegelPole e)‖ = p.scale := by
  have h0 : (0 : EuclideanSpace ℂ q) ∈ ball 0 1 := mem_ball_self one_pos
  -- Both squares are the height at the pole of the image of the origin.
  have h1 := horosphericalHeight_ballMap g.property (b := siegelPole e) (w := 0) (by simp) (by simp)
  rw [ballMap_siegelPole e hg, ← siegelHeight_siegelCayley_eq_horosphericalHeight_siegelPole,
    ← siegelHeight_siegelCayley_eq_horosphericalHeight_siegelPole,
    (mk_eq_toProjective_iff e g p).1 hg 0 h0, siegelHeight_smul, map_zero, siegelCayley_zero] at h1
  simp only [siegelHeight_mk, Complex.I_im, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, mul_one] at h1
  exact (pow_left_inj₀ (norm_nonneg _) p.scale_pos.le two_ne_zero).1 h1.symm

/-- **The translation length of an element of the stabilizer of a boundary point** with dilation
factor `s` is `√2 * |log s|`. In particular this is the translation length of the dilation `a_s`. -/
@[simp]
theorem translationLength_toProjective (p : SiegelParabolic E) :
    translationLength (toProjective e p) = √2 * |Real.log p.scale| := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e p)
  rw [← norm_ballMapDenom_siegelPole e hg, ← hg]
  exact translationLength_mk_of_ballMap_eq_self (by simp) (ballMap_siegelPole e hg)

/-- **An element of the stabilizer of a boundary point is loxodromic exactly when its dilation
factor is not `1`.** -/
@[simp]
theorem isLoxodromic_toProjective_iff {p : SiegelParabolic E} :
    IsLoxodromic (toProjective e p) ↔ p.scale ≠ 1 := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e p)
  rw [← norm_ballMapDenom_siegelPole e hg, ← hg]
  exact isLoxodromic_mk_iff_norm_ballMapDenom_ne_one (by simp) (ballMap_siegelPole e hg)

/-- An element of the parabolic group fixes a point of the ball exactly when it fixes the
corresponding point of the Siegel domain. -/
theorem mem_fixedBy_ball_toProjective {p : SiegelParabolic E}
    {w : ball (0 : EuclideanSpace ℂ q) 1} :
    w ∈ fixedBy (ball (0 : EuclideanSpace ℂ q) 1) (toProjective e p) ↔
      p • siegelCayley (e w) = siegelCayley (e w) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e p)
  rw [← hg, mem_fixedBy_ball_mk, ← (mk_eq_toProjective_iff e g p).1 hg w w.property]
  exact ((injOn_siegelCayley_comp e).eq_iff (mapsTo_ballMap_ball g.property w.property)
    w.property).symm

/-- An element of the parabolic group has no fixed point in the ball exactly when it has none in the
Siegel domain. -/
theorem fixedBy_ball_toProjective_eq_empty_iff {p : SiegelParabolic E} :
    fixedBy (ball (0 : EuclideanSpace ℂ q) 1) (toProjective e p) = ∅ ↔
      ∀ x ∈ siegelDomain E, p • x ≠ x := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h x hx hpx
    obtain ⟨w, hw, rfl⟩ := siegelCayley_image_ball.ge hx
    refine h ⟨e.symm w, by simpa using hw⟩ ((mem_fixedBy_ball_toProjective e).2 ?_)
    simpa using hpx
  · intro h w hw
    exact h _ (siegelCayley_image_ball.le ⟨e w, mem_ball_zero_iff.2
      ((e.norm_map w).trans_lt (mem_ball_zero_iff.1 w.property)), rfl⟩)
      ((mem_fixedBy_ball_toProjective e).1 hw)

/-- **An element of the stabilizer of a boundary point is parabolic** exactly when its dilation
factor is `1` and it has no fixed point in the Siegel domain. -/
theorem isParabolic_toProjective_iff {p : SiegelParabolic E} :
    IsParabolic (toProjective e p) ↔ p.scale = 1 ∧ ∀ x ∈ siegelDomain E, p • x ≠ x := by
  rw [← fixedBy_ball_toProjective_eq_empty_iff e, ← not_ne_iff, ← isLoxodromic_toProjective_iff e]
  refine ⟨fun h ↦ ⟨h.not_isLoxodromic, h.fixedBy_ball_eq_empty⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  exact ((isElliptic_or_isParabolic_or_isLoxodromic
    (ne_one_of_fixedBy_ball_eq_empty h')).resolve_left
      fun hell ↦ hell.nonempty_fixedBy_ball.ne_empty h').resolve_right h

/-- **Screw parabolic elements**: a rotation of the horizontal coordinate followed by a nontrivial
vertical translation is parabolic. -/
theorem isParabolic_toProjective_inl_mul_inr (U : E ≃ₗᵢ[ℂ] E) {t : ℝ} (ht : t ≠ 0) :
    IsParabolic (toProjective e (.inl (.of 0 t) * .inr (U, 1))) := by
  refine (isParabolic_toProjective_iff e).2 ⟨by simp, fun x _ hx ↦ ht ?_⟩
  -- The translation adds `t` to the last coordinate, which the rotation fixes.
  simpa [mul_smul] using congrArg Prod.snd hx

/-- **The boundary fixed points of a dilation**: for `s ≠ 1`, the dilation `a_s`, composed with any
rotation, fixes exactly the pole and its antipode on the unit sphere. -/
theorem fixedBy_sphere_toProjective_inr (U : E ≃ₗᵢ[ℂ] E) {s : {s : ℝ // 0 < s}} (hs : s ≠ 1) :
    fixedBy (sphere (0 : EuclideanSpace ℂ q) 1) (toProjective e (.inr (U, s))) =
      {siegelPole e, -siegelPole e} := by
  have hlox : IsLoxodromic (toProjective e (.inr (U, s))) :=
    (isLoxodromic_toProjective_iff e).2 (by simpa using fun h ↦ hs (Subtype.ext h))
  have hne : siegelPole e ≠ -siegelPole e := ne_neg_of_mem_unit_sphere ℂ _
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e (.inr (U, s)))
  have hant : e (-siegelPole e : sphere (0 : EuclideanSpace ℂ q) 1) =
      toLp 2 ((0 : E), (-1 : ℂ)) := by
    rw [coe_neg_sphere, map_neg, apply_siegelPole, ← toLp_neg, Prod.neg_mk, neg_zero]
  have hant' : siegelCayleyOnePoint (toLp 2 ((0 : E), (-1 : ℂ))) =
      (((0 : E), (0 : ℂ)) : OnePoint (E × ℂ)) := by
    rw [siegelCayleyOnePoint_of_ne (by simp [(toLp_injective 2).eq_iff, neg_eq_iff_add_eq_zero]),
      siegelCayley_apply]
    simp
  -- The antipode corresponds to the origin of the Siegel model, which the dilation fixes.
  have hfix : ballMap (g : GL (Fin 1 ⊕ q) ℂ) (-siegelPole e : sphere (0 : EuclideanSpace ℂ q) 1) =
      (-siegelPole e : sphere (0 : EuclideanSpace ℂ q) 1) := by
    have hmem := sphere_subset_closedBall
      (-siegelPole e : sphere (0 : EuclideanSpace ℂ q) 1).property
    have hmap : Set.MapsTo e (closedBall 0 1) (closedBall 0 1) := by simp [Set.MapsTo]
    refine e.injective (injOn_siegelCayleyOnePoint
      (hmap (mapsTo_ballMap_closedBall g.property hmem)) (hmap hmem) ?_)
    rw [siegelCayleyOnePoint_ballMap_eq e (Homeomorph.smul (.inr (U, s) : SiegelParabolic E))
      ((mk_eq_toProjective_iff e g _).1 hg) hmem, hant, hant', OnePoint.map_some]
    simp
  refine (Set.eq_of_subset_of_ncard_le (Set.insert_subset ?_ (Set.singleton_subset_iff.2 ?_))
    (by rw [Set.ncard_pair hne, hlox.ncard_fixedBy_sphere])
    (Set.finite_of_ncard_ne_zero (by simp [hlox.ncard_fixedBy_sphere]))).symm
  · rw [← hg]
    exact mem_fixedBy_sphere_mk.2 (ballMap_siegelPole e hg)
  · rw [← hg]
    exact mem_fixedBy_sphere_mk.2 hfix

end SiegelParabolic

namespace SiegelHeisenberg

/-- **The nontrivial Heisenberg translations are parabolic.** -/
@[simp]
theorem isParabolic_toProjective_iff {n : SiegelHeisenberg E} :
    IsParabolic (toProjective e n) ↔ n ≠ 1 := by
  refine ⟨fun h hn ↦ h.ne_one (by rw [hn, map_one]), fun hn ↦ ?_⟩
  rw [← SiegelParabolic.toProjective_inl]
  refine (SiegelParabolic.isParabolic_toProjective_iff e).2 ⟨by simp, fun x _ hx ↦ hn ?_⟩
  rw [SiegelParabolic.inl_smul] at hx
  exact IsCancelSMul.eq_one_of_smul hx

end SiegelHeisenberg

/-- **A parabolic element need not be conjugate to a Heisenberg translation**: if the image in
`M × A` of an element of the stabilizer of a boundary point is nontrivial, as for a screw parabolic
element with nontrivial rotation, no conjugate of it in `PU(1, q)` is a Heisenberg translation. -/
theorem SiegelParabolic.conj_toProjective_ne_toProjective_inl {p : SiegelParabolic E}
    (hr : p.right ≠ 1)
    (σ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (n : SiegelHeisenberg E) :
    σ * toProjective e p * σ⁻¹ ≠ toProjective e (.inl n) := by
  intro h
  have hpole (p : SiegelParabolic E) :
      siegelPole e ∈ fixedBy (sphere (0 : EuclideanSpace ℂ q) 1) (toProjective e p) :=
    (range_toProjective e).le ⟨p, rfl⟩
  -- The conjugate is not trivial, so it is parabolic. It fixes both `σ • b` and `b`, where `b` is
  -- the pole, so `σ` fixes `b`.
  have hσ : σ • siegelPole e = siegelPole e := by
    have hn1 : n ≠ 1 := by
      rintro rfl
      rw [map_one, map_one, conj_eq_one_iff, map_eq_one_iff _ (toProjective_injective e)] at h
      exact hr (by rw [h, SemidirectProduct.one_right])
    have hn := (SiegelHeisenberg.isParabolic_toProjective_iff e).2 hn1
    rw [← toProjective_inl] at hn
    obtain ⟨b, hb⟩ := Set.ncard_eq_one.1 hn.ncard_fixedBy_sphere
    have h1 : σ • siegelPole e ∈ fixedBy (sphere (0 : EuclideanSpace ℂ q) 1)
        (toProjective e (.inl n)) := by
      rw [← h, ← smul_fixedBy]
      exact Set.smul_mem_smul_set (hpole p)
    have h2 := hpole (.inl n)
    rw [hb, Set.mem_singleton_iff] at h1 h2
    rw [h1, h2]
  obtain ⟨s, rfl⟩ := (range_toProjective e).ge hσ
  rw [← map_mul, ← map_inv, ← map_mul] at h
  have h3 := congrArg SemidirectProduct.right (toProjective_injective e h)
  exact hr (by simpa using h3)

end TauCeti
