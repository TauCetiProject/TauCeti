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
`TauCeti.SiegelHeisenberg.toProjective` into the projective unitary group, an instance of
`TauCeti.Matrix.indefiniteUnitaryGroup.projectiveOfSiegelAction`.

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

/-- Each Heisenberg translation acts holomorphically on the Siegel domain. -/
private theorem differentiableOn_smul (n : SiegelHeisenberg E) :
    DifferentiableOn ℂ (fun p ↦ n • p) (siegelDomain E) :=
  fun p _ ↦ (analyticAt_smul n p).differentiableAt.differentiableWithinAt

/-- The projective unitary representation of Heisenberg translations associated to the
unitary splitting `e`. It is injective, and each nonidentity translation fixes exactly
the pole `TauCeti.siegelPole e` on the closed ball. -/
noncomputable def toProjective :
    SiegelHeisenberg E →* ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ :=
  projectiveOfSiegelAction e differentiableOn_smul fun n ↦ (bijOn_smul n).mapsTo

/-- A unitary representative gives the prescribed projective translation exactly when
its ball map intertwines with that translation in the Siegel model. -/
theorem mk_eq_toProjective_iff (g : indefiniteUnitaryGroup (Fin 1) q ℂ) (n : SiegelHeisenberg E) :
    (g : ProjectiveIndefiniteUnitaryGroup (Fin 1) q ℂ) = toProjective e n ↔
      ∀ w ∈ ball 0 1, siegelCayley (e (ballMap (g : GL (Fin 1 ⊕ q) ℂ) w)) =
        n • siegelCayley (e w) :=
  mk_eq_projectiveOfSiegelAction_iff e _ _ g n

/-- The Cayley transform intertwines the action of a Heisenberg translation on the ball, through
`TauCeti.SiegelHeisenberg.toProjective`, with its affine action on the Siegel domain. -/
theorem siegelCayley_toProjective_smul (n : SiegelHeisenberg E)
    (w : ball (0 : EuclideanSpace ℂ q) 1) :
    siegelCayley (e (toProjective e n • w : ball (0 : EuclideanSpace ℂ q) 1)) =
      n • siegelCayley (e w) :=
  siegelCayley_projectiveOfSiegelAction_smul e _ _ n w

/-- The projective representation is faithful, already by evaluation at a single point. -/
theorem toProjective_injective : Function.Injective (toProjective e) :=
  projectiveOfSiegelAction_injective e _ _ fun _ h ↦
    IsCancelSMul.eq_one_of_smul (h ((0 : E), Complex.I) (by simp))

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
    ballMap (g : GL (Fin 1 ⊕ q) ℂ) w = w ↔ w = siegelPole e := by
  have he : MapsTo e (closedBall 0 1) (closedBall 0 1) := by simp [MapsTo]
  rw [← e.injective.eq_iff, ← injOn_siegelCayleyOnePoint.eq_iff
    (he (mapsTo_ballMap_closedBall g.property hw)) (he hw),
    siegelCayleyOnePoint_ballMap e hg hw, ← e.injective.eq_iff, apply_siegelPole]
  by_cases h : e w = toLp 2 (0, 1)
  · simp [h]
  · rw [siegelCayleyOnePoint_of_ne h, OnePoint.map_some, OnePoint.coe_injective.eq_iff]
    exact iff_of_false (fun hf ↦ hn (IsCancelSMul.eq_one_of_smul hf)) h

/-- Heisenberg translations fix the pole. -/
@[simp]
theorem toProjective_smul_siegelPole (n : SiegelHeisenberg E) :
    toProjective e n • siegelPole e = siegelPole e := by
  by_cases hn : n = 1
  · rw [hn, map_one, one_smul]
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (toProjective e n)
  refine Subtype.ext ?_
  rw [← hg, ProjectiveIndefiniteUnitaryGroup.coe_mk_smul_sphere]
  exact (ballMap_eq_self_iff e hg hn (sphere_subset_closedBall (siegelPole e).property)).2 rfl

end TauCeti.SiegelHeisenberg
