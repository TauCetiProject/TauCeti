/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.Shifted.Action
public import TauCeti.Geometry.ScatteringDiagram.WallSpace.Action.Basic

/-!
# Wall actions on shifted coefficients

Let a completed wall-group element act on the completed shifted coefficients supported on `p + P`
(`TauCeti.PositiveDegrees.shiftedCoefficientsAction`), for a wall-annihilating action
(`TauCeti.IsWallAnnihilating`). If the wall normal vanishes on the geometric direction of an
ambient degree `p + n`, then:

* the element fixes every coefficient of ambient degree `p + n`;
* it does not change the relative degree `n` coefficient of any completed shifted coefficient,
  so it has no component from any other degree into degree `p + n`.

Specializing to degrees of zero geometric direction, an ordinary wall acts as the identity on
such pieces and has no component into them. These are the zero-direction rules for decorations
of broken lines.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1 and Definition 2.10.
-/

public section

namespace TauCeti.DirectedWallSpaces

open PositiveDegrees

variable {Γ Λ R L M : Type*} [AddCommGroup Γ] [AddCommMonoid Λ] [DecidableEq Γ]
  [CommRing R] [Algebra ℚ R] [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  {ρ : Γ →+ Λ} {ℒ : Γ → Submodule R L} {d : PositiveDegrees Γ}
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  (H : DirectedWallSpaces ρ ℒ) (ℳ : Γ → Submodule R M) [IsWallAnnihilating H ℳ]
  [SetLike.GradedBracket ℒ ℳ] [DirectSum.Decomposition ℳ] (p : Γ)

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))

/-- A completed wall-group element fixes every shifted coefficient whose ambient degree is
annihilated by the wall normal. -/
theorem shiftedCoefficientsAction_toLimQuotients_eq_self_of_normal_apply_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒℚ}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m)
    {q : Γ} {y : shiftedSubmodule ℳ d.monoid p} (hy : (y : M) ∈ ℳ q) (hm : m (ρ q) = 0) :
    d.shiftedCoefficientsAction ℒ ℳ p g
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p) y) =
      ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p) y := by
  rw [shiftedCoefficientsAction_def]
  exact H.completedBCHAction_toLimQuotients_eq_self_of_normal_apply_eq_zero
    (fun r => (ℳ r).comap (d.shiftedLieSubmodule ℒ ℳ p).incl.toLinearMap)
    (d.shiftedLieFiltration ℒ ℳ p) (d.shiftedFiltration_antitone ℳ p)
    (d.shiftedFiltration_zero ℳ p) hg (p := q) (a := y) hy hm

/-- A completed wall-group element fixes every shifted coefficient of zero geometric direction. -/
theorem shiftedCoefficientsAction_toLimQuotients_eq_self_of_direction_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒℚ}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m)
    {q : Γ} {y : shiftedSubmodule ℳ d.monoid p} (hy : (y : M) ∈ ℳ q) (hq : ρ q = 0) :
    d.shiftedCoefficientsAction ℒ ℳ p g
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p) y) =
      ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p) y :=
  H.shiftedCoefficientsAction_toLimQuotients_eq_self_of_normal_apply_eq_zero ℳ p hg hy
    (by simp [hq])

omit [Algebra ℚ R] [LieAlgebra ℚ L] [IsScalarTower ℚ R L] in
/-- At a finite order, a wall Lie element has no relative component in a degree whose ambient
degree is annihilated by the wall normal. -/
private theorem quotientComponent_truncatedLieAction_eq_zero {w : SupportedRay d}
    {m : Λ →+ ℤ} {z : L} (hz : z ∈ H.raySubmodule w m) {n : Γ} (hn : m (ρ (p + n)) = 0)
    {k : ℕ} (hk : d.degree n ≤ k)
    (v : d.shiftedLieSubmodule ℒ ℳ p ⧸ d.shiftedLieFiltration ℒ ℳ p (k + 1)) :
    d.quotientComponent (shiftedGrading ℳ d.monoid p) _ (d.shiftedFiltration_succ_antitone ℳ p)
        (d.shiftedFiltration_succ ℳ p) k n hk
        ((ModuleTower.quotientsObjEquiv _ (d.shiftedFiltration_succ_antitone ℳ p) k).symm
          (d.truncatedLieAction ℒ (d.shiftedLieFiltration ℒ ℳ p) (d.shiftedFiltration_antitone ℳ p)
            (d.shiftedFiltration_zero ℳ p) k (LieIdeal.mkQ _ z) v)) = 0 := by
  induction v using Submodule.Quotient.induction_on with
  | _ y =>
    rw [LieIdeal.mkQ_apply, truncatedLieAction_mk, quotientLieAction_mk,
      ModuleTower.quotientsObjEquiv_symm_mk, quotientComponent_mk]
    apply Subtype.ext
    apply Subtype.ext
    rw [coe_decompose_shiftedGrading, LieSubmodule.coe_bracket,
      H.decompose_lie_eq_zero_of_mem_raySubmodule_of_normal_apply_eq_zero ℳ hz hn (y : M)]
    simp

attribute [local instance] PositiveDegrees.quotientRatModule

/-- A completed wall-group element preserves every relative coefficient whose ambient degree is
annihilated by the wall normal. -/
theorem shiftedCompletionEquivPi_shiftedCoefficientsAction_of_normal_apply_eq_zero
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒℚ}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m) (x : d.ShiftedCoefficients ℳ p)
    {n : Γ} (hn : m (ρ (p + n)) = 0) :
    d.shiftedCompletionEquivPi ℳ p (d.shiftedCoefficientsAction ℒ ℳ p g x) n =
      d.shiftedCompletionEquivPi ℳ p x n := by
  let k := (d.degree n).toNat
  have hk : d.degree n ≤ k := Int.self_le_toNat _
  let e := ModuleTower.quotientsObjEquiv _ (d.shiftedFiltration_succ_antitone ℳ p) k
  rw [shiftedCompletionEquivPi_apply, shiftedCompletionEquivPi_apply,
    completionComponent_eq_quotientComponent _ _ _ _ _ _ k hk,
    completionComponent_eq_quotientComponent _ _ _ _ _ _ k hk,
    ← e.symm_apply_apply ((d.shiftedQuotientTower ℳ p).limπ k _),
    quotientsObjEquiv_limπ_shiftedCoefficientsAction]
  -- The order-`k` logarithm of `g` lifts to the full wall sum.
  have hlog := (H.truncatedRestrictScalarsEquiv_mem_truncated_raySubmodule_iff d w m k _).mpr
    (DirectedWallSpaces.mem_wallGroup_iff.mp hg k)
  rw [H.truncated_raySubmodule] at hlog
  obtain ⟨z, hz, hzlog⟩ := Submodule.mem_map.mp hlog
  rw [d.truncatedBCHAction_apply ℒ _ _ _ k (CompletedGroup.projection k g)]
  beta_reduce
  rw [← hzlog, LieHom.coe_toLinearMap]
  -- The relative component at `n` intertwines the wall Lie element with zero, so it carries
  -- the exponential to the identity; rational scalars on the component come from `R`.
  let : Module ℚ (shiftedGrading ℳ d.monoid p n) := Module.compHom _ (algebraMap ℚ R)
  let f := d.quotientComponent (shiftedGrading ℳ d.monoid p) _
    (d.shiftedFiltration_succ_antitone ℳ p) (d.shiftedFiltration_succ ℳ p) k n hk ∘ₗ
      e.symm.toLinearMap
  have hsem : Function.Semiconj f (d.truncatedLieAction ℒ (d.shiftedLieFiltration ℒ ℳ p)
      (d.shiftedFiltration_antitone ℳ p) (d.shiftedFiltration_zero ℳ p) k
      (LieIdeal.mkQ _ z)) 0 := fun v =>
    H.quotientComponent_truncatedLieAction_eq_zero ℳ p hz hn hk v
  have hnil : IsNilpotent (d.truncatedLieAction ℒ (d.shiftedLieFiltration ℒ ℳ p)
      (d.shiftedFiltration_antitone ℳ p) (d.shiftedFiltration_zero ℳ p) k (LieIdeal.mkQ _ z)) :=
    ⟨k + 1, d.truncatedLieAction_pow_eq_zero ℒ _ _ _ k _⟩
  have h := Module.End.map_exp (S := R) _ hnil IsNilpotent.zero f hsem
    (ModuleTower.quotientsObjEquiv _ (d.shiftedFiltration_succ_antitone ℳ p) k
      ((d.shiftedQuotientTower ℳ p).limπ k x))
  rw [← truncatedExpLieAction_toLinearMap, IsNilpotent.exp_zero, one_apply_eq_self] at h
  -- `e` and the equivalence produced by the action lemma differ only in presenting the
  -- shifted carrier as a submodule or as a Lie submodule.
  exact h.trans (congrArg _ (e.symm_apply_apply _))

/-- A completed wall-group element has no component from a homogeneous shifted coefficient into
a different relative degree whose ambient degree is annihilated by the wall normal. -/
theorem shiftedCompletionEquivPi_shiftedCoefficientsAction_eq_zero_of_mem_of_ne
    {w : SupportedRay d} {m : Λ →+ ℤ} {g : d.completedBCHGroup ℒℚ}
    (hg : g ∈ (H.restrictScalars ℚ).wallGroup d w m) {n n' : Γ}
    {y : shiftedSubmodule ℳ d.monoid p} (hy : (y : M) ∈ ℳ (p + n')) (hnn' : n' ≠ n)
    (hn : m (ρ (p + n)) = 0) :
    d.shiftedCompletionEquivPi ℳ p (d.shiftedCoefficientsAction ℒ ℳ p g
      (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p) y)) n = 0 := by
  rw [H.shiftedCompletionEquivPi_shiftedCoefficientsAction_of_normal_apply_eq_zero ℳ p hg _ hn,
    shiftedCompletionEquivPi_of]
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_decompose_shiftedGrading, DirectSum.decompose_of_mem_ne ℳ hy
    (by simpa only [ne_eq, add_right_inj] using hnn')]
  simp

end TauCeti.DirectedWallSpaces
