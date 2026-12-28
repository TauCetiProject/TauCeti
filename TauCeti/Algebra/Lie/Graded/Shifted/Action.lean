/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Filtered.BCH
public import TauCeti.Algebra.Lie.Graded.Shifted.Basic

/-!
# The completed BCH action on shifted coefficients

For a positively graded Lie algebra `ℒ` acting on a graded module `ℳ`, the relative-degree
filtration of the shifted module supported on `p + P` is raised by the action
(`TauCeti.PositiveDegrees.shiftedLieFiltration_isFiltrationRaising`). Integrating it gives the
action `TauCeti.PositiveDegrees.shiftedCoefficientsAction` of the completed BCH group on the
completed shifted coefficients `TauCeti.PositiveDegrees.ShiftedCoefficients`. These are the
coefficient spaces on which wall labels act on homogeneous decorations.

The action is unipotent for the relative grading:

* it does not change relative-degree-zero coefficients, so the relative-degree-zero component of
  `g • a` is `a` for `a ∈ ℳ p`;
* it commutes with enlarging the support from `p + P` to `q + P`
  (`TauCeti.PositiveDegrees.shiftedCoefficientsSupportMap_shiftedCoefficientsAction`);
* consequently, for `a ∈ ℳ (p + n)` with `n ∈ P`, the coefficients of `g • a` over `p` vanish
  outside the relative degrees `n + P`, and the degree-`n` coefficient is `a` itself.

## References

* T. Mandel, *Scattering diagrams, theta functions, and refined tropical curve counts*,
  arXiv:1503.06183v5, §2.1 and Definition 2.10.
* M. Gross, P. Hacking, S. Keel, and M. Kontsevich, *Canonical bases for cluster algebras*,
  arXiv:1411.1394v2, §3.
-/

public section

noncomputable section

namespace TauCeti.PositiveDegrees

variable {Γ R L M : Type*} [AddCommGroup Γ] [DecidableEq Γ] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  (d : PositiveDegrees Γ) (ℒ : Γ → Submodule R L) (ℳ : Γ → Submodule R M)
  [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ] [SetLike.GradedBracket ℒ ℳ]
  [DirectSum.Decomposition ℳ] (p : Γ)

local notation "ℒℚ" => (fun n => Submodule.restrictScalars ℚ (ℒ n))

/-- The completed BCH group acts on the completed shifted coefficient module supported on
`p + P`, by integrating the Lie action, which raises relative degree. -/
def shiftedCoefficientsAction :
    d.completedBCHGroup ℒℚ →* (d.ShiftedCoefficients ℳ p ≃ₗ[R] d.ShiftedCoefficients ℳ p) :=
  d.completedBCHAction ℒ (d.shiftedLieFiltration ℒ ℳ p) (d.shiftedFiltration_antitone ℳ p)
    (d.shiftedFiltration_zero ℳ p)

/-- The shifted action is the completed BCH action of the shifted Lie module with its relative
filtration. -/
theorem shiftedCoefficientsAction_def :
    d.shiftedCoefficientsAction ℒ ℳ p =
      d.completedBCHAction ℒ (d.shiftedLieFiltration ℒ ℳ p) (d.shiftedFiltration_antitone ℳ p)
        (d.shiftedFiltration_zero ℳ p) :=
  (rfl)

/-- The order-`k` truncation of the shifted action is the finite BCH action. -/
theorem quotientsObjEquiv_limπ_shiftedCoefficientsAction (g : d.completedBCHGroup ℒℚ)
    (x : d.ShiftedCoefficients ℳ p) (k : ℕ) :
    ModuleTower.quotientsObjEquiv _ (d.shiftedFiltration_succ_antitone ℳ p) k
        ((d.shiftedQuotientTower ℳ p).limπ k (d.shiftedCoefficientsAction ℒ ℳ p g x)) =
      d.truncatedBCHAction (M := d.shiftedLieSubmodule ℒ ℳ p) ℒ (d.shiftedLieFiltration ℒ ℳ p)
        (d.shiftedFiltration_antitone ℳ p)
        (d.shiftedFiltration_zero ℳ p) k (CompletedGroup.projection k g)
        (ModuleTower.quotientsObjEquiv _ (d.shiftedFiltration_succ_antitone ℳ p) k
          ((d.shiftedQuotientTower ℳ p).limπ k x)) := by
  rw [ModuleTower.limπ_apply, ModuleTower.limπ_apply]
  exact d.quotientsObjEquiv_coe_completedBCHAction ℒ (d.shiftedLieFiltration ℒ ℳ p) _ _ g x k

/-- The shifted action is trivial in relative degree zero. -/
theorem limπ_zero_shiftedCoefficientsAction (g : d.completedBCHGroup ℒℚ)
    (x : d.ShiftedCoefficients ℳ p) :
    (d.shiftedQuotientTower ℳ p).limπ 0 (d.shiftedCoefficientsAction ℒ ℳ p g x) =
      (d.shiftedQuotientTower ℳ p).limπ 0 x :=
  d.limπ_zero_completedBCHAction ℒ (d.shiftedLieFiltration ℒ ℳ p) _ _ g x

/-- The relative-degree-zero coefficient is unchanged by the shifted action. -/
theorem shiftedCompletionEquivPi_shiftedCoefficientsAction_zero (g : d.completedBCHGroup ℒℚ)
    (x : d.ShiftedCoefficients ℳ p) :
    d.shiftedCompletionEquivPi ℳ p (d.shiftedCoefficientsAction ℒ ℳ p g x) 0 =
      d.shiftedCompletionEquivPi ℳ p x 0 := by
  have h0 : d.degree 0 ≤ ((0 : ℕ) : ℤ) := by simp
  rw [shiftedCompletionEquivPi_apply, shiftedCompletionEquivPi_apply,
    completionComponent_eq_quotientComponent _ _ _ _ _ _ 0 h0,
    completionComponent_eq_quotientComponent _ _ _ _ _ _ 0 h0,
    limπ_zero_shiftedCoefficientsAction]

/-- Enlarging the support intertwines the shifted actions. -/
theorem shiftedCoefficientsSupportMap_shiftedCoefficientsAction (q : Γ) (hpq : p - q ∈ d.monoid)
    (g : d.completedBCHGroup ℒℚ) (x : d.ShiftedCoefficients ℳ p) :
    d.shiftedCoefficientsSupportMap ℳ p q hpq (d.shiftedCoefficientsAction ℒ ℳ p g x) =
      d.shiftedCoefficientsAction ℒ ℳ q g (d.shiftedCoefficientsSupportMap ℳ p q hpq x) := by
  rw [shiftedCoefficientsSupportMap_def]
  refine d.limQuotientsMap_completedBCHAction ℒ (d.shiftedLieFiltration ℒ ℳ p) _ _
    (d.shiftedLieFiltration ℒ ℳ q) _ _ (shiftedSupportInclusion ℳ d.monoid p q hpq)
    (fun y m => ?_)
    (fun k => d.shiftedFiltration_le_comap_shiftedSupportInclusion ℳ p q hpq (k + 1)) g x
  rw [← d.shiftedSupportLieInclusion_toLinearMap ℒ ℳ p q hpq]
  exact (d.shiftedSupportLieInclusion ℒ ℳ p q hpq).map_lie y m

/-- A group element does not change the relative-degree-zero coefficient of a base coefficient
`a ∈ ℳ p`: the relative-degree-zero component of `g • a` is `a`. -/
theorem coe_shiftedCompletionEquivPi_shiftedCoefficientsAction_inclusion_zero
    (g : d.completedBCHGroup ℒℚ) (a : ℳ p) :
    ((d.shiftedCompletionEquivPi ℳ p (d.shiftedCoefficientsAction ℒ ℳ p g
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p)
          (Submodule.inclusion (le_shiftedSubmodule_zero ℳ d.monoid p) a))) 0 :
        shiftedSubmodule ℳ d.monoid p) : M) = a := by
  rw [shiftedCompletionEquivPi_shiftedCoefficientsAction_zero, shiftedCompletionEquivPi_of,
    coe_decompose_shiftedGrading, add_zero, Submodule.coe_inclusion]
  exact DirectSum.decompose_of_mem_same ℳ a.property

/-- The shifted action on a homogeneous coefficient `a ∈ ℳ (p + n)` is read off from the action
on the shifted module based at `p + n`: its relative degree `m` coefficient over `p` is the
relative degree `m - n` coefficient over `p + n`. -/
theorem coe_shiftedCompletionEquivPi_shiftedCoefficientsAction_shiftedInclusion
    (g : d.completedBCHGroup ℒℚ) (n : d.monoid) (a : ℳ (p + n)) (m : Γ) :
    ((d.shiftedCompletionEquivPi ℳ p (d.shiftedCoefficientsAction ℒ ℳ p g
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p)
          (shiftedInclusion ℳ d.monoid p n a))) m : shiftedSubmodule ℳ d.monoid p) : M) =
      d.shiftedCompletionEquivPi ℳ (p + n) (d.shiftedCoefficientsAction ℒ ℳ (p + n) g
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ (p + n))
          (Submodule.inclusion (le_shiftedSubmodule_zero ℳ d.monoid (p + n)) a))) (m - n) := by
  have hn : p + n - p ∈ d.monoid := by simpa only [add_sub_cancel_left] using n.property
  have hx : ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p)
      (shiftedInclusion ℳ d.monoid p n a) =
      d.shiftedCoefficientsSupportMap ℳ (p + n) p hn
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ (p + n))
          (Submodule.inclusion (le_shiftedSubmodule_zero ℳ d.monoid (p + n)) a)) := by
    rw [shiftedCoefficientsSupportMap_toLimQuotients]
    congr 1
    apply Subtype.ext
    rw [coe_shiftedInclusion, coe_shiftedSupportInclusion, Submodule.coe_inclusion]
  rw [hx, ← shiftedCoefficientsSupportMap_shiftedCoefficientsAction,
    coe_shiftedCompletionEquivPi_shiftedCoefficientsSupportMap, add_sub_cancel_left]

/-- The relative degree `n` coefficient of `g • a` is `a`, for `a ∈ ℳ (p + n)`. -/
theorem coe_shiftedCompletionEquivPi_shiftedCoefficientsAction_shiftedInclusion_self
    (g : d.completedBCHGroup ℒℚ) (n : d.monoid) (a : ℳ (p + n)) :
    ((d.shiftedCompletionEquivPi ℳ p (d.shiftedCoefficientsAction ℒ ℳ p g
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p)
          (shiftedInclusion ℳ d.monoid p n a))) n : shiftedSubmodule ℳ d.monoid p) : M) = a := by
  rw [coe_shiftedCompletionEquivPi_shiftedCoefficientsAction_shiftedInclusion,
    sub_self, coe_shiftedCompletionEquivPi_shiftedCoefficientsAction_inclusion_zero]

/-- A group element moves a coefficient `a ∈ ℳ (p + n)` only into relative degrees in
`n + P`: every other coefficient of `g • a` vanishes. -/
theorem shiftedCompletionEquivPi_shiftedCoefficientsAction_shiftedInclusion_eq_zero
    (g : d.completedBCHGroup ℒℚ) (n : d.monoid) (a : ℳ (p + n)) {m : Γ}
    (hm : m - n ∉ d.monoid) :
    d.shiftedCompletionEquivPi ℳ p (d.shiftedCoefficientsAction ℒ ℳ p g
        (ModuleTower.toLimQuotients _ (d.shiftedFiltration_succ_antitone ℳ p)
          (shiftedInclusion ℳ d.monoid p n a))) m = 0 := by
  have h := d.coe_shiftedCompletionEquivPi_shiftedCoefficientsAction_shiftedInclusion
    ℒ ℳ p g n a m
  rw [Submodule.eq_bot_iff _ |>.mp (shiftedGrading_eq_bot ℳ d.monoid (p + n) hm) _
    (Submodule.coe_mem _)] at h
  exact Subtype.ext (Subtype.ext h)

end TauCeti.PositiveDegrees
