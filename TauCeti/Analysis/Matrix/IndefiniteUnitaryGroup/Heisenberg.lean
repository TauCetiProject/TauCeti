/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Biholomorphism

/-!
# The Heisenberg subgroup of the projective unitary group

Choose a unitary splitting `e` of the ball coordinates into a horizontal vector and a last
coordinate. For the standard splitting of the ball indexed by `Fin (n + 1)`, compose the inverse
of `EuclideanSpace.snocLinearIsometryEquiv n` with `LinearIsometryEquiv.withLpProdComm`.
Under the Cayley transform, Heisenberg translations become biholomorphisms of the ball.
Cartan's classification (`TauCeti.Matrix.indefiniteUnitaryGroup.exists_eqOn_ballMap_of_invOn`)
and faithfulness on the ball give an injective homomorphism
`TauCeti.SiegelHeisenberg.toProjective` into the projective unitary group.

The intertwining identity extends by continuity to the closed ball with the pole sent to
infinity. In particular every nonidentity translation fixes exactly the pole on the closed
ball. This describes the translation subgroup at a cusp in the coordinates of N. Mok,
*Projective algebraicity of minimal compactifications of complex-hyperbolic space forms of
finite volume*, Progr. Math. 296 (2012), §1.1.
-/

public section

open Matrix Matrix.GeneralLinearGroup Metric Set WithLp

namespace TauCeti.SiegelHeisenberg

open TauCeti.Matrix TauCeti.Matrix.indefiniteUnitaryGroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {q : Type*} [Fintype q] (e : EuclideanSpace ℂ q ≃ₗᵢ[ℂ] WithLp 2 (E × ℂ))

/-- Conjugate a translation back to the ball. Only its values in the open ball are used. -/
private noncomputable def conjugate (n : SiegelHeisenberg E) (w : EuclideanSpace ℂ q) :=
  e.symm (siegelCayley.symm (n • siegelCayley (e w)))

private theorem mem_source {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    e w ∈ siegelCayley.source :=
  ball_subset_siegelCayley_source (by simpa using hw)

private theorem smul_mem_domain (n : SiegelHeisenberg E)
    {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    n • siegelCayley (e w) ∈ siegelDomain E :=
  (bijOn_smul n).mapsTo ((siegelCayley_isImage_ball.apply_mem_iff
    (mem_source e hw)).2 (by simpa using hw))

private theorem mapsTo_conjugate (n : SiegelHeisenberg E) :
    MapsTo (conjugate e n) (ball 0 1) (ball 0 1) := by
  intro w hw
  have hn := smul_mem_domain e n hw
  simpa only [conjugate, mem_ball_zero_iff, LinearIsometryEquiv.norm_map] using
    (siegelCayley_isImage_ball.symm_apply_mem_iff
      (siegelDomain_subset_siegelCayley_target hn)).2 hn

private theorem siegelCayley_conjugate (n : SiegelHeisenberg E)
    {w : EuclideanSpace ℂ q} (hw : w ∈ ball 0 1) :
    siegelCayley (e (conjugate e n w)) = n • siegelCayley (e w) := by
  rw [conjugate, e.apply_symm_apply, siegelCayley.right_inv
    (siegelDomain_subset_siegelCayley_target (smul_mem_domain e n hw))]

private theorem injOn_siegelCayley_comp :
    InjOn (fun w ↦ siegelCayley (e w)) (ball 0 1) :=
  fun _ hx _ hy h ↦ e.injective (siegelCayley.injOn
    (mem_source e hx) (mem_source e hy) h)

private theorem differentiableOn_conjugate (n : SiegelHeisenberg E) :
    DifferentiableOn ℂ (conjugate e n) (ball 0 1) := by
  intro w hw
  have h := analyticOnNhd_siegelCayley _ (mem_source e hw)
  have h' := analyticOnNhd_siegelCayley_symm _
    (siegelDomain_subset_siegelCayley_target (smul_mem_domain e n hw))
  apply DifferentiableAt.differentiableWithinAt
  exact e.symm.toContinuousLinearEquiv.differentiableAt.comp w
    (h'.differentiableAt.comp w ((analyticAt_smul n _).differentiableAt.comp w
      (h.differentiableAt.comp w e.toContinuousLinearEquiv.differentiableAt)))

variable [DecidableEq q]

private theorem exists_lift (n : SiegelHeisenberg E) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q ℂ, ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) = n • siegelCayley (e w) := by
  have hinv (m : SiegelHeisenberg E) :
      LeftInvOn (conjugate e m⁻¹) (conjugate e m) (ball 0 1) := by
    intro w hw
    have hm := mapsTo_conjugate e m hw
    apply injOn_siegelCayley_comp e (mapsTo_conjugate e m⁻¹ hm) hw
    simp only [siegelCayley_conjugate e m⁻¹ hm, siegelCayley_conjugate e m hw, inv_smul_smul]
  obtain ⟨g, hg⟩ := exists_eqOn_ballMap_of_invOn (differentiableOn_conjugate e n)
    (differentiableOn_conjugate e n⁻¹) (mapsTo_conjugate e n) (mapsTo_conjugate e n⁻¹)
    ⟨hinv n, by simpa using hinv n⁻¹⟩
  exact ⟨g, fun w hw ↦ by rw [← hg hw, siegelCayley_conjugate e n hw]⟩

/-- The projective unitary representation of Heisenberg translations associated to the
unitary splitting `e`. It is injective, and each nonidentity translation fixes exactly
the pole `e.symm (toLp 2 (0, 1))` on the closed ball. -/
noncomputable def toProjective :
    SiegelHeisenberg E →* ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ :=
  MonoidHom.mk' (fun n ↦ ↑(exists_lift e n).choose) fun n m ↦ by
    rw [← QuotientGroup.mk_mul]
    apply eqOn_ballMap_ball_iff.mp
    intro w hw
    apply injOn_siegelCayley_comp e (mapsTo_ballMap_ball (exists_lift e (n * m)).choose.property hw)
      (mapsTo_ballMap_ball ((exists_lift e n).choose * (exists_lift e m).choose).property hw)
    dsimp only
    rw [(exists_lift e (n * m)).choose_spec w hw, Subgroup.coe_mul,
      ballMap_mul_of_mem (exists_lift e m).choose.property (mem_ball_zero_iff.mp hw).le,
      (exists_lift e n).choose_spec _ (mapsTo_ballMap_ball (exists_lift e m).choose.property hw),
      (exists_lift e m).choose_spec w hw, mul_smul]

/-- A unitary representative gives the prescribed projective translation exactly when
its ball map intertwines with that translation in the Siegel model. -/
theorem mk_eq_toProjective_iff (g : indefiniteUnitaryGroup (Fin 1) q ℂ) (n : SiegelHeisenberg E) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e n ↔
      ∀ w ∈ ball 0 1, siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
        n • siegelCayley (e w) := by
  rw [toProjective, MonoidHom.mk'_apply, ← eqOn_ballMap_ball_iff]
  constructor
  · intro h w hw
    rw [h hw, (exists_lift e n).choose_spec w hw]
  · intro h w hw
    apply injOn_siegelCayley_comp e (mapsTo_ballMap_ball g.property hw)
      (mapsTo_ballMap_ball (exists_lift e n).choose.property hw)
    simp only [h w hw, (exists_lift e n).choose_spec w hw]

/-- The projective representation is faithful, already by evaluation at the origin. -/
theorem toProjective_injective : Function.Injective (toProjective e) := by
  intro n m h
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e n)
  apply IsCancelSMul.right_cancel n m (siegelCayley (e 0))
  exact ((mk_eq_toProjective_iff e g n).mp hg 0 (mem_ball_self one_pos)).symm.trans
    ((mk_eq_toProjective_iff e g m).mp (hg.trans h) 0 (mem_ball_self one_pos))

/-- The intertwining identity on the closed ball. A translation acts on the one-point
compactification by its affine formula at finite points and fixes infinity. -/
theorem siegelCayleyOnePoint_ballMap {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    {n : SiegelHeisenberg E} (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) =
      toProjective e n) {w : EuclideanSpace ℂ q} (hw : w ∈ closedBall 0 1) :
    siegelCayleyOnePoint (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
      OnePoint.map (fun p ↦ n • p) (siegelCayleyOnePoint (e w)) := by
  let C := fun w ↦ siegelCayleyOnePoint (e w)
  have hC : ContinuousOn C (closedBall 0 1) :=
    continuousOn_siegelCayleyOnePoint.comp e.continuous.continuousOn (by simp [MapsTo])
  have hcoe {x} (hx : x ∈ ball 0 1) : C x = ↑(siegelCayley (e x)) :=
    siegelCayleyOnePoint_of_ne fun h ↦ (mem_siegelCayley_source.mp (mem_source e hx))
      (by simp [h])
  let A := (Homeomorph.smul (α := E × ℂ) n).onePointCongr
  have h : EqOn (C ∘ ballMap (g : GL (Fin 1 ⊕ q) ℂ)) (A ∘ C) (ball 0 1) := by
    intro x hx
    rw [Function.comp_apply, Function.comp_apply, hcoe (mapsTo_ballMap_ball g.property hx),
      hcoe hx, (mk_eq_toProjective_iff e g n).mp hg x hx]
    simp only [A, Homeomorph.onePointCongr_apply, OnePoint.map_some, Homeomorph.smul_apply]
  have : FiniteDimensional ℂ (E × ℂ) :=
    (e.toLinearEquiv.trans (prodContinuousLinearEquiv 2 ℂ E ℂ).toLinearEquiv).finiteDimensional
  have := FiniteDimensional.proper ℂ (E × ℂ)
  exact h.of_subset_closure (hC.comp (continuousOn_ballMap_closedBall g.property)
    (mapsTo_ballMap_closedBall g.property)) (A.continuous.comp_continuousOn hC)
    ball_subset_closedBall (by rw [closure_ball _ one_ne_zero]) hw

/-- The pole of the Cayley transform is the unique fixed point of any nonidentity
Heisenberg translation on the closed ball. -/
theorem ballMap_eq_self_iff {g : indefiniteUnitaryGroup (Fin 1) q ℂ}
    {n : SiegelHeisenberg E} (hg : (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) =
      toProjective e n) (hn : n ≠ 1) {w : EuclideanSpace ℂ q} (hw : w ∈ closedBall 0 1) :
    ballMap (g : GL (Fin 1 ⊕ q) ℂ) w = w ↔ w = e.symm (toLp 2 (0, 1)) := by
  have he : MapsTo e (closedBall 0 1) (closedBall 0 1) := by simp [MapsTo]
  rw [← e.injective.eq_iff, ← injOn_siegelCayleyOnePoint.eq_iff
    (he (mapsTo_ballMap_closedBall g.property hw)) (he hw),
    siegelCayleyOnePoint_ballMap e hg hw, ← e.injective.eq_iff, e.apply_symm_apply]
  by_cases h : e w = toLp 2 (0, 1)
  · simp [h]
  · rw [siegelCayleyOnePoint_of_ne h, OnePoint.map_some, OnePoint.coe_injective.eq_iff]
    exact iff_of_false (fun hf ↦ hn (IsCancelSMul.eq_one_of_smul hf)) h

end TauCeti.SiegelHeisenberg
