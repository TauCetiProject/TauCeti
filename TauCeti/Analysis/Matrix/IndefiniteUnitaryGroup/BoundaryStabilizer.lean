/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.Parabolic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Horoball
import TauCeti.Analysis.InnerProductSpace.ProdL2.LinearIsometry

/-!
# Stabilizers of boundary points of the complex ball

The group `PU(1, q)` acts transitively on the unit sphere, the boundary of the unit ball
(`TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.sphereHomeomorph`). This file determines the
stabilizer of a boundary point over `ℂ`. Let `e` be a unitary splitting of the coordinates of the
ball into a horizontal vector in `E` and a last coordinate, and let `b` be the pole of `e`
(`TauCeti.siegelPole`), the point which the Cayley transform sends to infinity. Then the stabilizer
of `b` in `PU(1, q)` is the group `P = N ⋊ (M × A)` of Heisenberg translations, rotations and
dilations of the Siegel domain (`TauCeti.SiegelParabolic E`): every element of the stabilizer is a
product of a translation, a rotation and a dilation, in exactly one way. Since `PU(1, q)` is
transitive on the sphere, the stabilizer of any other boundary point is conjugate to it
(`MulAction.stabilizer_smul_eq_stabilizer_map_conj`).

An element of `P` with dilation factor `s` maps the horoball at `b` of level `c` onto the horoball
at `b` of level `s² c`.

## Main definitions

* `TauCeti.SiegelParabolic.toProjective`: the homomorphism `P →* PU(1, q)`.
* `TauCeti.SiegelParabolic.equivStabilizer`: the isomorphism of `P` with the stabilizer.

## Main results

* `TauCeti.SiegelParabolic.toProjective_smul_siegelPole`: the image of `P` fixes the pole.
* `TauCeti.SiegelParabolic.range_toProjective`: the stabilizer of the pole is the image of `P`.
* `TauCeti.SiegelParabolic.image_ballMap_horoball`: the action of the stabilizer on horoballs.

## References

* N. Mok, *Projective algebraicity of minimal compactifications of complex-hyperbolic space
  forms of finite volume*, Progr. Math. 296 (2012), §1.1.
* G. Baldi and E. Ullmo, *Special subvarieties of non-arithmetic ball quotients and Hodge theory*,
  Ann. of Math. 197 (2023), Section 2.
-/

public section

open LieAlgebra.Orthogonal Matrix Matrix.GeneralLinearGroup Metric Set WithLp

namespace TauCeti

open Matrix Matrix.indefiniteUnitaryGroup Matrix.ProjectiveIndefiniteUnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- The height function of the Siegel domain is the horospherical height at the pole. -/
theorem siegelHeight_siegelCayley_eq_horosphericalHeight_siegelPole (w : EuclideanSpace ℂ q) :
    siegelHeight (siegelCayley (e w)) =
      horosphericalHeight ℂ (siegelPole e : EuclideanSpace ℂ q) w := by
  rw [siegelHeight_siegelCayley_eq_horosphericalHeight, horosphericalHeight_def,
    horosphericalHeight_def, e.norm_map, ← apply_siegelPole e, e.inner_map_map]

namespace SiegelParabolic

variable [DecidableEq q]

/-- **The representation of the parabolic group in `PU(1, q)`** associated to the unitary splitting
`e`. It is injective (`toProjective_injective`) with image the stabilizer of the pole of `e`
(`range_toProjective`). -/
noncomputable def toProjective :
    SiegelParabolic E →* ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ :=
  projectiveOfSiegelAction e
    (fun p x _ ↦ (analyticAt_smul p x).differentiableAt.differentiableWithinAt)
    fun p _ ↦ p.smul_mem_siegelDomain

/-- An element of `U(1, q)` represents the image of `p` exactly when its fractional linear map
corresponds to the action of `p` on the Siegel domain. -/
theorem mk_eq_toProjective_iff (g : indefiniteUnitaryGroup (Fin 1) q ℂ) (p : SiegelParabolic E) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p ↔
      ∀ w ∈ ball 0 1, siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
        p • siegelCayley (e w) :=
  mk_eq_projectiveOfSiegelAction_iff e _ _ g p

/-- The Cayley transform intertwines the action of the parabolic group on the ball, through
`TauCeti.SiegelParabolic.toProjective`, with its action on the Siegel domain. -/
theorem siegelCayley_toProjective_smul (p : SiegelParabolic E)
    (w : ball (0 : EuclideanSpace ℂ q) 1) :
    siegelCayley (e (toProjective e p • w : ball (0 : EuclideanSpace ℂ q) 1)) =
      p • siegelCayley (e w) :=
  siegelCayley_projectiveOfSiegelAction_smul e _ _ p w

/-- On the Heisenberg subgroup, the representation is `TauCeti.SiegelHeisenberg.toProjective`. -/
@[simp]
theorem toProjective_inl (n : SiegelHeisenberg E) :
    toProjective e (.inl n) = SiegelHeisenberg.toProjective e n := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e (.inl n))
  rw [← hg, SiegelHeisenberg.mk_eq_toProjective_iff]
  simpa using (mk_eq_toProjective_iff e g _).1 hg

/-- **The parabolic group embeds in `PU(1, q)`.** -/
theorem toProjective_injective : Function.Injective (toProjective e) :=
  projectiveOfSiegelAction_injective e _ _ fun _ ↦ eq_one_of_forall_smul_eq

/-- The stabilizer of the origin in the parabolic group is the group of rotations. -/
theorem ballMap_zero_eq_zero_iff {g : indefiniteUnitaryGroup (Fin 1) q ℂ} {p : SiegelParabolic E}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p) :
    ballMap (g : GL (Fin 1 ⊕ q) ℂ) 0 = 0 ↔ p = .inr (p.right.1, 1) := by
  have h0 : (0 : EuclideanSpace ℂ q) ∈ ball 0 1 := mem_ball_self one_pos
  have h := (mk_eq_toProjective_iff e g p).1 hg 0 h0
  rw [← smul_zero_I_eq_iff, ← siegelCayley_zero, ← map_zero e, ← h]
  exact ((injOn_siegelCayley_comp e).eq_iff (mapsTo_ballMap_ball g.property h0) h0).symm

/-- The image of the parabolic group fixes the pole. -/
@[simp]
theorem toProjective_smul_siegelPole (p : SiegelParabolic E) :
    toProjective e p • siegelPole e = siegelPole e := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e p)
  have hb := sphere_subset_closedBall (siegelPole e).property
  have h := siegelCayleyOnePoint_ballMap_eq e (Homeomorph.smul p)
    ((mk_eq_toProjective_iff e g p).1 hg) hb
  rw [← hg, ← MulAction.mem_stabilizer_iff, mk_mem_stabilizer_sphere_iff]
  rw [apply_siegelPole, siegelCayleyOnePoint_toLp_zero_one, OnePoint.map_infty] at h
  by_contra hne
  rw [siegelCayleyOnePoint_of_ne fun h' ↦ hne (e.injective (by rw [h', apply_siegelPole]))] at h
  exact OnePoint.coe_ne_infty _ h

/-- An element of `U(1, q)` fixing the origin and the pole is a rotation. -/
private theorem exists_mk_eq_toProjective_inr {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (h0 : ballMap (g : GL (Fin 1 ⊕ q) ℂ) 0 = 0)
    (hb : ballMap (g : GL (Fin 1 ⊕ q) ℂ) (siegelPole e) = siegelPole e) :
    ∃ U : E ≃ₗᵢ[ℂ] E,
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e (.inr (U, 1)) := by
  obtain ⟨L, hL⟩ := ballMap_zero_eq_zero_iff_exists_linearIsometryEquiv.1 h0
  have : FiniteDimensional ℂ (E × ℂ) :=
    (e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv).finiteDimensional
  have : FiniteDimensional ℂ E :=
    Module.Finite.of_surjective (LinearMap.fst ℂ E ℂ) LinearMap.fst_surjective
  -- The map `L` read in the coordinates `e`.
  let L' := e.symm.trans (L.trans e)
  have hL' (w : WithLp 2 (E × ℂ)) : L'.toLinearIsometry w = e (L (e.symm w)) := rfl
  obtain ⟨U, hU⟩ := LinearIsometry.exists_apply_eq_toLp_of_apply_toLp_zero_one L'.toLinearIsometry
    (by rw [hL', ← coe_siegelPole, ← hL, hb, apply_siegelPole])
  refine ⟨U.toLinearIsometryEquiv rfl, (mk_eq_toProjective_iff e g _).2 fun w _ ↦ ?_⟩
  have h := hU (e w)
  rw [hL', e.symm_apply_apply] at h
  rw [hL, h, inr_smul]
  simp

/-- **The stabilizer of the pole is the parabolic group** `N ⋊ (M × A)` of Heisenberg translations,
rotations and dilations. -/
theorem range_toProjective : (toProjective e).range =
    MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (siegelPole e) := by
  refine le_antisymm ?_ fun γ hγ ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact toProjective_smul_siegelPole e p
  induction γ using QuotientGroup.induction_on with
  | H g =>
  -- Move the image of the origin back by a translation and a dilation.
  have h0 : (0 : EuclideanSpace ℂ q) ∈ ball 0 1 := mem_ball_self one_pos
  have hg0 : siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) 0)) ∈ siegelDomain E :=
    siegelCayley_image_ball.le ⟨_, by simpa using mapsTo_ballMap_ball g.property h0, rfl⟩
  obtain ⟨n, s, hns⟩ := exists_inl_mul_inr_smul_eq hg0
  obtain ⟨k, hk⟩ := QuotientGroup.mk_surjective (toProjective e (.inl n * .inr (1, s)))
  have hk0 : ballMap (k : GL (Fin 1 ⊕ q) ℂ) 0 = ballMap (g : GL (Fin 1 ⊕ q) ℂ) 0 :=
    injOn_siegelCayley_comp e (mapsTo_ballMap_ball k.property h0)
      (mapsTo_ballMap_ball g.property h0) (by
        dsimp only
        rw [(mk_eq_toProjective_iff e k _).1 hk 0 h0, map_zero, siegelCayley_zero, hns])
  have hkb : (k : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) ∈
      MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (siegelPole e) :=
    hk ▸ toProjective_smul_siegelPole e _
  obtain ⟨U, hU⟩ := exists_mk_eq_toProjective_inr e (g := k⁻¹ * g)
    (by rw [Subgroup.coe_mul, ballMap_mul_of_mem g.property (by simp), ← hk0, Subgroup.coe_inv,
      ballMap_inv_ballMap_of_mem k.property (by simp)])
    (mk_mem_stabilizer_sphere_iff.1 (mul_mem (inv_mem hkb) hγ))
  refine ⟨.inl n * .inr (1, s) * .inr (U, 1), ?_⟩
  rw [map_mul, ← hk, ← hU, ← QuotientGroup.mk_mul, mul_inv_cancel_left]

/-- **The stabilizer of a boundary point as a semidirect product**: the parabolic group
`N ⋊ (M × A)` is isomorphic to the stabilizer of the pole. In particular every element of the
stabilizer is in a unique way the product of a Heisenberg translation, a rotation and a
dilation. -/
noncomputable def equivStabilizer :
    SiegelParabolic E ≃*
      MulAction.stabilizer (ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) (siegelPole e) :=
  (MonoidHom.ofInjective (toProjective_injective e)).trans
    (MulEquiv.subgroupCongr (range_toProjective e))

@[simp]
theorem coe_equivStabilizer (p : SiegelParabolic E) :
    (equivStabilizer e p : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p :=
  (rfl)

/-- **The action of the stabilizer on horoballs**: an element of the parabolic group with dilation
factor `s` maps the horoball at the pole of level `c` onto the one of level `s² c`. In particular
Heisenberg translations and rotations preserve every horoball at the pole. -/
theorem image_ballMap_horoball {g : indefiniteUnitaryGroup (Fin 1) q ℂ} {p : SiegelParabolic E}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p) (c : ℝ) :
    ballMap (g : GL (Fin 1 ⊕ q) ℂ) '' horoball ℂ (siegelPole e : EuclideanSpace ℂ q) c =
      horoball ℂ (siegelPole e : EuclideanSpace ℂ q) (p.scale ^ 2 * c) := by
  have hb : ‖(siegelPole e : EuclideanSpace ℂ q)‖ ≤ 1 := by simp
  have hgb := mk_mem_stabilizer_sphere_iff.1 (hg ▸ toProjective_smul_siegelPole e p)
  have h0 : (0 : EuclideanSpace ℂ q) ∈ ball 0 1 := mem_ball_self one_pos
  -- The factor is the height of the image of the origin, which has height `1`.
  have h1 := horosphericalHeight_ballMap g.property hb (w := 0) (by simp)
  rw [hgb, ← siegelHeight_siegelCayley_eq_horosphericalHeight_siegelPole,
    (mk_eq_toProjective_iff e g p).1 hg 0 h0, siegelHeight_smul,
    siegelHeight_siegelCayley_eq_horosphericalHeight_siegelPole] at h1
  have h2 : horosphericalHeight ℂ (siegelPole e : EuclideanSpace ℂ q) 0 = 1 := by
    simp [horosphericalHeight_def]
  rw [h2, mul_one, mul_one] at h1
  rw [indefiniteUnitaryGroup.image_ballMap_horoball g.property hb, hgb, h1]

end SiegelParabolic

end TauCeti
