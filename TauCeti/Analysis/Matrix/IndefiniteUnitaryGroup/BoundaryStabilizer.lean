/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.Parabolic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Horoball
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stabilizers of boundary points of the complex ball

The group `PU(1, q)` acts on the unit sphere, the boundary of the unit ball. This file shows that
the action is transitive and determines the stabilizer of a boundary point over `ℂ`. Let `e` be a
unitary splitting of the coordinates of the ball into a horizontal vector in `E` and a last
coordinate, and let `b` be the pole of `e`, the point which the Cayley transform sends to infinity.
Then the stabilizer of `b` in `PU(1, q)` is the group `P = N ⋊ (M × A)` of Heisenberg translations,
rotations and dilations of the Siegel domain (`TauCeti.SiegelParabolic E`): every element of the
stabilizer is a product of a translation, a rotation and a dilation, in exactly one way.

An element of `P` with dilation factor `s` maps the horoball at `b` of level `c` onto the horoball
at `b` of level `s² c`.

## Main definitions

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.sphereHomeomorph`: the action of `PU(1, q)` on
  the unit sphere.
* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.boundaryStabilizer`: the stabilizer of a
  boundary point.
* `TauCeti.siegelPole`: the boundary point which the Cayley transform sends to infinity.
* `TauCeti.SiegelParabolic.toProjective`: the homomorphism `P →* PU(1, q)`.
* `TauCeti.SiegelParabolic.equivBoundaryStabilizer`: the isomorphism of `P` with the stabilizer.

## Main results

* `TauCeti.Matrix.ProjectiveIndefiniteUnitaryGroup.exists_sphereHomeomorph_eq`: transitivity on
  the boundary.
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

namespace Matrix

open indefiniteUnitaryGroup

variable {𝕜 : Type*} [RCLike 𝕜] {q : Type*} [Fintype q] [DecidableEq q]

namespace indefiniteUnitaryGroup

/-- Elements of `U(1, q)` with the same class in `PU(1, q)` act in the same way on the closed
ball. -/
theorem eqOn_ballMap_closedBall_of_mk_eq {g h : indefiniteUnitaryGroup (Fin 1) q 𝕜}
    (hgh : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) = h) :
    EqOn (ballMap (g : GL (Fin 1 ⊕ q) 𝕜)) (ballMap (h : GL (Fin 1 ⊕ q) 𝕜)) (closedBall 0 1) :=
  (eqOn_ballMap_ball_iff.2 hgh).of_subset_closure (continuousOn_ballMap_closedBall g.property)
    (continuousOn_ballMap_closedBall h.property) ball_subset_closedBall
    (by rw [closure_ball _ one_ne_zero])

end indefiniteUnitaryGroup

namespace ProjectiveIndefiniteUnitaryGroup

variable (𝕜 q) in
/-- **The action of `PU(1, q)` on the unit sphere**, the boundary of the ball. -/
noncomputable def sphereHomeomorph :
    ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜 →*
      (sphere (0 : EuclideanSpace 𝕜 q) 1 ≃ₜ sphere (0 : EuclideanSpace 𝕜 q) 1) :=
  QuotientGroup.lift _ (indefiniteUnitaryGroup.sphereHomeomorph 𝕜 q) fun g hg ↦
    Homeomorph.ext fun w ↦ Subtype.ext <| by
      have h := eqOn_ballMap_closedBall_of_mk_eq (g := g) (h := 1)
        ((QuotientGroup.eq_one_iff g).2 hg) (sphere_subset_closedBall w.property)
      rw [coe_sphereHomeomorph_apply, h, OneMemClass.coe_one, ballMap_one]
      rfl

/-- The class of `g ∈ U(1, q)` acts on the sphere as `ballMap g`. -/
@[simp]
theorem coe_sphereHomeomorph_mk (g : indefiniteUnitaryGroup (Fin 1) q 𝕜)
    (b : sphere (0 : EuclideanSpace 𝕜 q) 1) :
    (sphereHomeomorph 𝕜 q g b : EuclideanSpace 𝕜 q) = ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b :=
  coe_sphereHomeomorph_apply g b

/-- **`PU(1, q)` acts transitively on the boundary of the ball.** -/
theorem exists_sphereHomeomorph_eq (b b' : sphere (0 : EuclideanSpace 𝕜 q) 1) :
    ∃ γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜, sphereHomeomorph 𝕜 q γ b = b' := by
  obtain ⟨g, -, hg⟩ := exists_ballMap_eq_of_norm_eq (𝕜 := 𝕜) (b := (b : EuclideanSpace 𝕜 q))
    (b' := b') (by simp)
  exact ⟨g, Subtype.ext ((coe_sphereHomeomorph_mk g b).trans hg)⟩

/-- **The stabilizer in `PU(1, q)` of a boundary point** of the ball. -/
def boundaryStabilizer (b : sphere (0 : EuclideanSpace 𝕜 q) 1) :
    Subgroup (ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) where
  carrier := {γ | sphereHomeomorph 𝕜 q γ b = b}
  one_mem' := by simp
  mul_mem' {γ δ} hγ hδ := by
    rw [mem_ofPred_eq] at hγ hδ ⊢
    rw [map_mul, Homeomorph.mul_apply, hδ, hγ]
  inv_mem' {γ} hγ := by
    rw [mem_ofPred_eq] at hγ ⊢
    rw [map_inv]
    exact (Homeomorph.symm_apply_eq _).2 hγ.symm

@[simp]
theorem mem_boundaryStabilizer {b : sphere (0 : EuclideanSpace 𝕜 q) 1}
    {γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜} :
    γ ∈ boundaryStabilizer b ↔ sphereHomeomorph 𝕜 q γ b = b :=
  Iff.rfl

/-- The class of `g ∈ U(1, q)` stabilizes `b` exactly when `ballMap g` fixes `b`. -/
theorem mk_mem_boundaryStabilizer_iff {b : sphere (0 : EuclideanSpace 𝕜 q) 1}
    {g : indefiniteUnitaryGroup (Fin 1) q 𝕜} :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ boundaryStabilizer b ↔
      ballMap (g : GL (Fin 1 ⊕ q) 𝕜) b = b := by
  rw [mem_boundaryStabilizer, Subtype.ext_iff, coe_sphereHomeomorph_mk]

/-- The stabilizers of two boundary points are conjugate: `γ` conjugates the stabilizer of `b` to
the stabilizer of `γ · b`. -/
theorem boundaryStabilizer_sphereHomeomorph
    (γ : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) (b : sphere (0 : EuclideanSpace 𝕜 q) 1) :
    boundaryStabilizer (sphereHomeomorph 𝕜 q γ b) =
      (boundaryStabilizer b).map (MulAut.conj γ).toMonoidHom := by
  ext δ
  rw [Subgroup.mem_map_equiv, mem_boundaryStabilizer, mem_boundaryStabilizer,
    MulAut.conj_symm_apply, map_mul, map_mul, map_inv, Homeomorph.mul_apply, Homeomorph.mul_apply]
  exact (Homeomorph.symm_apply_eq _).symm

/-- **The stabilizer of a boundary point permutes the horoballs at that point**: an element maps
the horoball of level `c` onto the horoball of level `k * c`, for a factor `k > 0` independent
of `c`. -/
theorem exists_image_ballMap_horoball_eq {b : sphere (0 : EuclideanSpace 𝕜 q) 1}
    {g : indefiniteUnitaryGroup (Fin 1) q 𝕜}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q 𝕜) ∈ boundaryStabilizer b) :
    ∃ k : ℝ, 0 < k ∧ ∀ c, ballMap (g : GL (Fin 1 ⊕ q) 𝕜) '' horoball 𝕜 (b : EuclideanSpace 𝕜 q) c =
      horoball 𝕜 (b : EuclideanSpace 𝕜 q) (k * c) := by
  have hb : ‖(b : EuclideanSpace 𝕜 q)‖ ≤ 1 := by simp
  have := norm_pos_iff.2 (ballMapDenom_ne_zero g.property hb)
  exact ⟨_, by positivity, image_ballMap_horoball_of_ballMap_eq g.property hb
    (mk_mem_boundaryStabilizer_iff.1 hg)⟩

end ProjectiveIndefiniteUnitaryGroup

end Matrix

open Matrix Matrix.indefiniteUnitaryGroup Matrix.ProjectiveIndefiniteUnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- The **pole** of a unitary splitting `e` of the coordinates of the ball: the boundary point
which the Cayley transform in the coordinates `e` sends to infinity. -/
noncomputable def siegelPole : sphere (0 : EuclideanSpace ℂ q) 1 :=
  ⟨e.symm (toLp 2 (0, 1)), by simp⟩

theorem coe_siegelPole : (siegelPole e : EuclideanSpace ℂ q) = e.symm (toLp 2 (0, 1)) := (rfl)

@[simp]
theorem apply_siegelPole : e (siegelPole e : EuclideanSpace ℂ q) = toLp 2 (0, 1) := by
  rw [coe_siegelPole, e.apply_symm_apply]

/-- The height function of the Siegel domain is the horospherical height at the pole. -/
theorem siegelHeight_siegelCayley_apply (w : EuclideanSpace ℂ q) :
    siegelHeight (siegelCayley (e w)) =
      horosphericalHeight ℂ (siegelPole e : EuclideanSpace ℂ q) w := by
  rw [siegelHeight_siegelCayley_eq, horosphericalHeight_def, horosphericalHeight_def, e.norm_map,
    ← apply_siegelPole e, e.inner_map_map]

namespace SiegelParabolic

variable [DecidableEq q]

private theorem exists_lift (p : SiegelParabolic E) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q ℂ, ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) = p • siegelCayley (e w) := by
  have hd (p : SiegelParabolic E) : DifferentiableOn ℂ (fun x ↦ p • x) (siegelDomain E) :=
    fun x _ ↦ (analyticAt_smul p x).differentiableAt.differentiableWithinAt
  exact exists_siegelCayley_ballMap_eq e (hd p) (hd p⁻¹) (fun _ ↦ p.smul_mem_siegelDomain)
    (fun _ ↦ p⁻¹.smul_mem_siegelDomain)
    ⟨fun x _ ↦ inv_smul_smul p x, fun x _ ↦ smul_inv_smul p x⟩

/-- **The representation of the parabolic group in `PU(1, q)`** associated to the unitary splitting
`e`. It is injective (`toProjective_injective`) with image the stabilizer of the pole of `e`
(`range_toProjective`). -/
noncomputable def toProjective :
    SiegelParabolic E →* ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ :=
  MonoidHom.mk' (fun p ↦ ↑(exists_lift e p).choose) fun p r ↦ by
    rw [← QuotientGroup.mk_mul]
    refine mk_eq_mk_of_siegelCayley_ballMap_eq e fun w hw ↦ ?_
    rw [(exists_lift e (p * r)).choose_spec w hw, Subgroup.coe_mul,
      ballMap_mul_of_mem (exists_lift e r).choose.property (mem_ball_zero_iff.mp hw).le,
      (exists_lift e p).choose_spec _ (mapsTo_ballMap_ball (exists_lift e r).choose.property hw),
      (exists_lift e r).choose_spec w hw, mul_smul]

/-- An element of `U(1, q)` represents the image of `p` exactly when its fractional linear map
corresponds to the action of `p` on the Siegel domain. -/
theorem mk_eq_toProjective_iff (g : indefiniteUnitaryGroup (Fin 1) q ℂ) (p : SiegelParabolic E) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p ↔
      ∀ w ∈ ball 0 1, siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
        p • siegelCayley (e w) := by
  rw [toProjective, MonoidHom.mk'_apply]
  constructor
  · intro h w hw
    rw [eqOn_ballMap_ball_iff.2 h hw, (exists_lift e p).choose_spec w hw]
  · intro h
    exact mk_eq_mk_of_siegelCayley_ballMap_eq e fun w hw ↦ by
      rw [h w hw, (exists_lift e p).choose_spec w hw]

/-- On the Heisenberg subgroup, the representation is `TauCeti.SiegelHeisenberg.toProjective`. -/
@[simp]
theorem toProjective_inl (n : SiegelHeisenberg E) :
    toProjective e (.inl n) = SiegelHeisenberg.toProjective e n := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e (.inl n))
  rw [← hg, SiegelHeisenberg.mk_eq_toProjective_iff]
  simpa using (mk_eq_toProjective_iff e g _).1 hg

/-- **The parabolic group embeds in `PU(1, q)`.** -/
theorem toProjective_injective : Function.Injective (toProjective e) := by
  rw [injective_iff_map_eq_one]
  intro p hp
  refine eq_one_of_forall_smul_eq fun x hx ↦ ?_
  have h := (mk_eq_toProjective_iff e 1 p).1 (by rw [hp]; rfl)
  obtain ⟨w, hw, rfl⟩ := siegelCayley_image_ball.ge hx
  simpa [-siegelCayley_apply] using (h (e.symm w) (by simpa using hw)).symm

/-- The stabilizer of the origin in the parabolic group is the group of rotations. -/
theorem ballMap_zero_eq_zero_iff {g : indefiniteUnitaryGroup (Fin 1) q ℂ} {p : SiegelParabolic E}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p) :
    ballMap (g : GL (Fin 1 ⊕ q) ℂ) 0 = 0 ↔ p = .inr (p.right.1, 1) := by
  have h0 : (0 : EuclideanSpace ℂ q) ∈ ball 0 1 := mem_ball_self one_pos
  have h := (mk_eq_toProjective_iff e g p).1 hg 0 h0
  rw [← smul_zero_I_eq_iff, ← siegelCayley_zero, ← map_zero e, ← h]
  exact ((injOn_siegelCayley_comp e).eq_iff (mapsTo_ballMap_ball g.property h0) h0).symm

/-- The image of the parabolic group fixes the pole. -/
private theorem toProjective_mem (p : SiegelParabolic E) :
    toProjective e p ∈ boundaryStabilizer (siegelPole e) := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e p)
  have hb := sphere_subset_closedBall (siegelPole e).property
  have h := siegelCayleyOnePoint_ballMap_eq e (Homeomorph.smul p)
    ((mk_eq_toProjective_iff e g p).1 hg) hb
  rw [← hg, mk_mem_boundaryStabilizer_iff]
  rw [apply_siegelPole, siegelCayleyOnePoint_toLp_zero_one, OnePoint.map_infty] at h
  by_contra hne
  rw [siegelCayleyOnePoint_of_ne fun h' ↦ hne (e.injective (by rw [h', apply_siegelPole]))] at h
  exact OnePoint.coe_ne_infty _ h

/-- A linear isometry of `WithLp 2 (E × ℂ)` fixing `(0, 1)` is a unitary map of `E`. -/
private theorem exists_eq_of_apply_eq [FiniteDimensional ℂ E]
    (L : WithLp 2 (E × ℂ) →ₗᵢ[ℂ] WithLp 2 (E × ℂ)) (hL : L (toLp 2 (0, 1)) = toLp 2 (0, 1)) :
    ∃ U : E ≃ₗᵢ[ℂ] E, ∀ w, L w = toLp 2 (U w.fst, w.snd) := by
  have hsnd (w : WithLp 2 (E × ℂ)) : (L w).snd = w.snd := by
    have h := L.inner_map_map (toLp 2 (0, 1)) w
    rw [hL] at h
    simpa [prod_inner_apply] using h
  let U₀ : E →ₗ[ℂ] E :=
    { toFun u := (L (toLp 2 (u, 0))).fst
      map_add' u v := by
        rw [← add_fst, ← map_add, ← toLp_add, Prod.mk_add_mk, add_zero]
      map_smul' c u := by
        rw [RingHom.id_apply, ← smul_fst, ← map_smul, ← toLp_smul, Prod.smul_mk, smul_zero] }
  let U₁ : E →ₗᵢ[ℂ] E := ⟨U₀, fun u ↦ by
    have h := prod_norm_sq_eq_of_L2 (L (toLp 2 (u, 0)))
    rw [hsnd, L.norm_map, prod_norm_sq_eq_of_L2] at h
    change ‖(L (toLp 2 (u, 0))).fst‖ = ‖u‖
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by simpa using h)).symm⟩
  refine ⟨U₁.toLinearIsometryEquiv rfl, fun w ↦ (WithLp.ext_iff 2).2 (Prod.ext ?_ (hsnd w))⟩
  have hw : w = toLp 2 (w.fst, 0) + w.snd • toLp 2 (0, 1) := by
    refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp
  change (L w).fst = (L (toLp 2 (w.fst, 0))).fst
  conv_lhs => rw [hw, map_add, map_smul, hL]
  simp

/-- An element of `U(1, q)` fixing the origin acts on the ball by a linear isometry. -/
private theorem exists_linearIsometry_eq {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (hg : ballMap (g : GL (Fin 1 ⊕ q) ℂ) 0 = 0) :
    ∃ L : EuclideanSpace ℂ q →ₗᵢ[ℂ] EuclideanSpace ℂ q, ⇑L = ballMap (g : GL (Fin 1 ⊕ q) ℂ) := by
  obtain ⟨⟨a, D⟩, rfl⟩ := indefiniteUnitaryGroup.ballMap_zero_eq_zero_iff.1 hg
  have ha : ‖(a : Matrix (Fin 1) (Fin 1) ℂ) 0 0‖ = 1 := by
    have h := congrFun (congrFun (UnitaryGroup.star_mul_self a) 0) 0
    have h' := congrArg norm (show star ((a : Matrix (Fin 1) (Fin 1) ℂ) 0 0) *
      (a : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 by simpa [Matrix.mul_apply] using h)
    rw [norm_mul, norm_star, norm_one, ← sq] at h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h'
  refine ⟨⟨((a : Matrix (Fin 1) (Fin 1) ℂ) 0 0)⁻¹ •
    (UnitaryGroup.toLinearIsometryEquiv D).toLinearEquiv.toLinearMap, fun w ↦ ?_⟩,
    funext fun w ↦ ?_⟩
  · simp only [LinearMap.smul_apply, norm_smul, norm_inv, ha, inv_one, one_mul]
    exact (UnitaryGroup.toLinearIsometryEquiv D).norm_map w
  · rw [ballMap_fromBlocksHom]
    ext i
    simp

/-- An element of `U(1, q)` fixing the origin and the pole is a rotation. -/
private theorem exists_mk_eq_toProjective_inr {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    (h0 : ballMap (g : GL (Fin 1 ⊕ q) ℂ) 0 = 0)
    (hb : ballMap (g : GL (Fin 1 ⊕ q) ℂ) (siegelPole e) = siegelPole e) :
    ∃ U : E ≃ₗᵢ[ℂ] E,
      (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e (.inr (U, 1)) := by
  obtain ⟨L, hL⟩ := exists_linearIsometry_eq h0
  have : FiniteDimensional ℂ (E × ℂ) :=
    (e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv).finiteDimensional
  have : FiniteDimensional ℂ E :=
    Module.Finite.of_surjective (LinearMap.fst ℂ E ℂ) LinearMap.fst_surjective
  have hL' (w : WithLp 2 (E × ℂ)) : ((e.toLinearIsometry.comp L).comp
      e.symm.toLinearIsometry) w = e (L (e.symm w)) := rfl
  obtain ⟨U, hU⟩ := exists_eq_of_apply_eq
    ((e.toLinearIsometry.comp L).comp e.symm.toLinearIsometry) (by
      rw [hL', ← coe_siegelPole, hL, hb, apply_siegelPole])
  refine ⟨U, (mk_eq_toProjective_iff e g _).2 fun w _ ↦ ?_⟩
  have h := hU (e w)
  rw [hL', e.symm_apply_apply] at h
  rw [← hL, h, inr_smul]
  simp

/-- **The stabilizer of the pole is the parabolic group** `N ⋊ (M × A)` of Heisenberg translations,
rotations and dilations. -/
theorem range_toProjective : (toProjective e).range = boundaryStabilizer (siegelPole e) := by
  refine le_antisymm ?_ fun γ hγ ↦ ?_
  · rintro _ ⟨p, rfl⟩
    exact toProjective_mem e p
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
      boundaryStabilizer (siegelPole e) := hk ▸ toProjective_mem e _
  obtain ⟨U, hU⟩ := exists_mk_eq_toProjective_inr e (g := k⁻¹ * g)
    (by rw [Subgroup.coe_mul, ballMap_mul_of_mem g.property (by simp), ← hk0, Subgroup.coe_inv,
      ballMap_inv_ballMap_of_mem k.property (by simp)])
    (mk_mem_boundaryStabilizer_iff.1 (mul_mem (inv_mem hkb) hγ))
  refine ⟨.inl n * .inr (1, s) * .inr (U, 1), ?_⟩
  rw [map_mul, ← hk, ← hU, ← QuotientGroup.mk_mul, mul_inv_cancel_left]

/-- **The stabilizer of a boundary point as a semidirect product**: the parabolic group
`N ⋊ (M × A)` is isomorphic to the stabilizer of the pole. In particular every element of the
stabilizer is in a unique way the product of a Heisenberg translation, a rotation and a
dilation. -/
noncomputable def equivBoundaryStabilizer :
    SiegelParabolic E ≃* boundaryStabilizer (siegelPole e) :=
  (MonoidHom.ofInjective (toProjective_injective e)).trans
    (MulEquiv.subgroupCongr (range_toProjective e))

@[simp]
theorem coe_equivBoundaryStabilizer (p : SiegelParabolic E) :
    (equivBoundaryStabilizer e p : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) =
      toProjective e p :=
  (rfl)

/-- **The action of the stabilizer on horoballs**: an element of the parabolic group with dilation
factor `s` maps the horoball at the pole of level `c` onto the one of level `s² c`. In particular
Heisenberg translations and rotations preserve every horoball at the pole. -/
theorem image_ballMap_horoball {g : indefiniteUnitaryGroup (Fin 1) q ℂ} {p : SiegelParabolic E}
    (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e p) (c : ℝ) :
    ballMap (g : GL (Fin 1 ⊕ q) ℂ) '' horoball ℂ (siegelPole e : EuclideanSpace ℂ q) c =
      horoball ℂ (siegelPole e : EuclideanSpace ℂ q) (p.scale ^ 2 * c) := by
  have hb : ‖(siegelPole e : EuclideanSpace ℂ q)‖ ≤ 1 := by simp
  have hgb := mk_mem_boundaryStabilizer_iff.1 (hg ▸ toProjective_mem e p)
  have h0 : (0 : EuclideanSpace ℂ q) ∈ ball 0 1 := mem_ball_self one_pos
  -- The factor is the height of the image of the origin, which has height `1`.
  have h1 := horosphericalHeight_ballMap g.property hb (w := 0) (by simp)
  rw [hgb, ← siegelHeight_siegelCayley_apply, (mk_eq_toProjective_iff e g p).1 hg 0 h0,
    siegelHeight_smul, siegelHeight_siegelCayley_apply] at h1
  have h2 : horosphericalHeight ℂ (siegelPole e : EuclideanSpace ℂ q) 0 = 1 := by
    simp [horosphericalHeight_def]
  rw [h2, mul_one, mul_one] at h1
  rw [image_ballMap_horoball_of_ballMap_eq g.property hb hgb, h1]

end SiegelParabolic

end TauCeti
