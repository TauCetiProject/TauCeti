/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.SiegelDomain.Heisenberg
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Siegel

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

variable [DecidableEq q]

private theorem exists_lift (n : SiegelHeisenberg E) :
    ∃ g : indefiniteUnitaryGroup (Fin 1) q ℂ, ∀ w ∈ ball 0 1,
      siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) = n • siegelCayley (e w) := by
  have hd (m : SiegelHeisenberg E) : DifferentiableOn ℂ (fun p ↦ m • p) (siegelDomain E) :=
    fun p _ ↦ (analyticAt_smul m p).differentiableAt.differentiableWithinAt
  exact exists_siegelCayley_ballMap_eq e (hd n) (hd n⁻¹) (bijOn_smul n).mapsTo
    (bijOn_smul n⁻¹).mapsTo ⟨fun p _ ↦ inv_smul_smul n p, fun p _ ↦ smul_inv_smul n p⟩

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
  exact siegelCayleyOnePoint_ballMap_eq e (Homeomorph.smul n)
    ((mk_eq_toProjective_iff e g n).mp hg) hw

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
