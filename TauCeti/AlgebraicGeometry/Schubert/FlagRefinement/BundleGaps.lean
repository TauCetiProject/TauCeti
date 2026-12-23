/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.Bounds
public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.SectionLift

/-!
# The flag bundle of one successive quotient

For a section `F` of a partial flag bundle, let `U ≤ V` be the consecutive
kernels on either side of a gap. At the ends use zero and the ambient bundle.
The successive quotient `E.flagGapBundle hE F hF hp hb t` is `V / U`, of rank
the difference of the two neighboring quotient ranks. It is the last term of the
short exact sequence `0 ⟶ U ⟶ V ⟶ V / U ⟶ 0` (`shortExact_flagGapShortComplex`).

`FiniteLocallyFreeSheaf.flagGapIso` identifies the scheme of refinements
inserting the selected missing steps in gap `t` with the flag bundle of this quotient.
Its inverse inserts the flag into the ambient bundle by taking inverse images
in `V`. The candidate set `s` is arbitrary. Take `Finset.univ` to fill the whole gap.

This is the single-gap step of the refinement formula in SGA 5,
Exposé VII, §5, (5.1). Compare Qingyuan Jiang, *Derived Grassmannians and
derived Schur functors*, Corollary 4.34(3) (arXiv:2212.10488v3), in the
classical setting with quotient ranks in reverse order.

Adapted from `Grassmannians.Refinement.BundleGaps` in Richard Eager's
unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory Limits Module.Grassmannian AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

noncomputable section

universe u

variable {X : Scheme.{u}} {m n N : ℕ} {p : Fin m → ℕ}

/-- Restricting the upper bound of a gap is compatible with the kernel description
on all affine opens, including the right-hand endpoint. -/
theorem AlgebraicGeometry.Scheme.Hom.isCompatibleFlagStep_gapUpper
    {M : X.Modules} [M.IsQuasicoherent] (F : X ⟶ M.flagBundle p)
    (hF : F ≫ M.flagBundleToBase p = 𝟙 X) (t : Fin (m + 1)) :
    M.IsCompatibleFlagStep (fun W ↦ (F.sectionsFlag hF W).gapUpper t) := by
  intro W W' i
  let _ := restrictionAlgebra i
  let _ := restrictionModule M i
  have _ := isScalarTower_restriction M i
  have hf := M.isBaseChange_sectionsRestrictionLinearMap W.property W'.property i (fun _ ↦ rfl)
  refine (F.sectionsFlag hF W).toSubmodule_gapUpper_eq_span t (F.sectionsFlag hF W') _ ?_
    (F.toSubmodule_sectionsFlag_eq_span hF i)
  rw [← funext (sectionsRestrictionLinearMap_apply M i (fun _ ↦ rfl))]
  exact hf.span_range_eq_top

/-- The kernel after gap `t` of a section of a flag bundle, or the whole module in the last
gap. -/
abbrev AlgebraicGeometry.Scheme.Hom.flagGapUpper
    {M : X.Modules} [M.IsQuasicoherent] (F : X ⟶ M.flagBundle p)
    (hF : F ≫ M.flagBundleToBase p = 𝟙 X) (t : Fin (m + 1)) : M.AffineSubmoduleData :=
  M.flagStepData _ (F.isCompatibleFlagStep_gapUpper hF t)

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

variable (E : FiniteLocallyFreeSheaf X) (hE : ∀ x : X, E.rank x = N)

local instance (W : X.affineOpens) : Module.Finite Γ(X, W) Γ(E.obj, W) :=
  (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property W W.property).1

local instance (W : X.affineOpens) : Module.Projective Γ(X, W) Γ(E.obj, W) :=
  (E.obj.isFiniteLocallyFree_iff_forall_isAffineOpen.mp E.property W W.property).2

local notation "rankOn" => Iff.mpr (forall_rankAtStalk_sections_iff E (P := (· = N))) hE

section Bundle

variable (F : X ⟶ E.obj.flagBundle p) (hF : F ≫ E.obj.flagBundleToBase p = 𝟙 X)
  (hp : Antitone p) (hb : ∀ i, p i ≤ N) (t : Fin (m + 1))

/-- The lower bound is compatible with restrictions of affine opens, including
the zero kernel in the first gap. -/
theorem isCompatibleFlagStep_gapLower {k : ℕ}
    (hk : Fin.cons (α := fun _ ↦ ℕ) N p t = k) :
    E.obj.IsCompatibleFlagStep (fun W ↦ (F.sectionsFlag hF W).gapLower t (rankOn W) hk) := by
  intro W W' i
  exact (F.sectionsFlag hF W).toSubmodule_gapLower_eq_span t (F.sectionsFlag hF W')
    (rankOn W) hk (rankOn W') hk _ (map_zero _) (F.toSubmodule_sectionsFlag_eq_span hF i)

/-- The kernel before gap `t`, or zero in the first gap. Its corank is `N` in the first gap and
the preceding entry of `p` in the others. The equality `hk` permits writing it as `k`. -/
abbrev flagGapLower {k : ℕ} (hk : Fin.cons (α := fun _ ↦ ℕ) N p t = k) :
    E.obj.AffineSubmoduleData :=
  E.obj.flagStepData _ (E.isCompatibleFlagStep_gapLower hE F hF t hk)

/-- The kernels on either side of a gap are nested. -/
theorem flagGapLower_le_flagGapUpper {k : ℕ} (hk : Fin.cons (α := fun _ ↦ ℕ) N p t = k)
    (W : X.affineOpens) :
    (E.flagGapLower hE F hF t hk).submodule W ≤ (F.flagGapUpper hF t).submodule W :=
  (F.sectionsFlag hF W).toSubmodule_gapLower_le_gapUpper t (rankOn W) hk

local notation "hk" => Eq.symm (Nat.sub_add_cancel
  (hp.snoc_le_cons hb (fun _ ↦ Nat.zero_le _) (Nat.zero_le N) t))

/-- The bundle between consecutive kernels in a section, including the quotient
by zero in the first gap and the quotient of the whole bundle in the last gap.
Its rank is the difference of the bounding coranks by `rank_flagIntervalBundle`.
This abbreviation lets the chart formula for `flagGapLift` use the interval sheaf directly. -/
abbrev flagGapBundle : FiniteLocallyFreeSheaf X :=
  E.obj.flagIntervalBundle _ _
    (E.isCompatibleFlagStep_gapLower hE F hF t hk) (F.isCompatibleFlagStep_gapUpper hF t)
    (E.flagGapLower_le_flagGapUpper hE F hF t hk)

/-- The sequence `U ⟶ V ⟶ V / U` for the kernels `U ≤ V` on either side of gap `t`. Its last
term is `E.flagGapBundle hE F hF hp hb t`. -/
abbrev flagGapShortComplex : ShortComplex X.Modules :=
  .mk (X₃ := (E.flagGapBundle hE F hF hp hb t).obj) _ _
    ((E.flagGapLower hE F hF t hk).inclusion_π (F.flagGapUpper hF t)
      (E.flagGapLower_le_flagGapUpper hE F hF t hk))

/-- The sequence `0 ⟶ U ⟶ V ⟶ V / U ⟶ 0` of a gap is exact. -/
theorem shortExact_flagGapShortComplex : (E.flagGapShortComplex hE F hF hp hb t).ShortExact :=
  AffineSubmoduleData.shortExact_subquotient _ _ _

end Bundle

variable {q : Fin n → ℕ} {e : Fin m → Fin n} (F : X ⟶ E.obj.flagBundle (q ∘ e))
  (hF : F ≫ E.obj.flagBundleToBase (q ∘ e) = 𝟙 X) (he : StrictMono e)
  (hq : Antitone q) (hb : ∀ i, q (e i) ≤ N) (s : Finset (Fin n)) (t : Fin (m + 1))

local notation "hp" => hq.comp_monotone he.monotone
local notation "d" => he.gapSteps s t
local notation "ranks" => he.gapRanks s t q
local notation "B" => E.flagGapBundle hE F hF hp hb t
local notation "lower" => E.isCompatibleFlagStep_gapLower hE F hF t
  (Eq.symm (Nat.sub_add_cancel
    (Antitone.snoc_le_cons hp hb (fun _ ↦ Nat.zero_le _) (Nat.zero_le N) t)))
local notation "upper" => F.isCompatibleFlagStep_gapUpper hF t
local notation "gap" W => GrassmannianFlag.gap (F.sectionsFlag hF W) he s t
  (rankOn W) hq hb

local notation "insertion" => F.existsUnique_isPullback_intermediateFlagBundle hF lower upper d
  (j := he.gapInsert s t) (r := ranks) (fun W ↦ gap W)

/-- Insert the steps of `s` in gap `t` using the universal flag of its successive quotient. -/
def flagGapLift : (B).obj.flagBundle ranks ⟶ E.obj.flagBundle (q ∘ (d).entries) :=
  (insertion).choose

/-- On every affine chart the gap lift takes inverse images in the upper kernel
using the intrinsic interval correspondence. -/
@[reassoc]
theorem flagBundleι_flagGapLift (W : X.affineOpens) :
    (B).obj.flagBundleι ranks W ≫ E.flagGapLift hE F hF he hq hb s t =
      (IsBaseChange.ofEquiv
        (E.obj.flagIntervalSectionsEquiv _ _ lower upper W (gap W).intrinsic_le).symm
        ).flagSchemeHom ranks ≫
          (gap W).intrinsicFamilyEquiv.lift ≫ E.obj.flagBundleι (q ∘ (d).entries) W :=
  (insertion).choose_spec.1.1 W

/-- Inserting a flag in the gap and then forgetting the new steps exhibits a pullback
over the retained section. -/
theorem isPullback_flagGapLift :
    IsPullback (E.flagGapLift hE F hF he hq hb s t) ((B).obj.flagBundleToBase ranks)
      (E.obj.intermediateFlagBundle q d).hom F :=
  (insertion).choose_spec.1.2

/-- Refinements inserting the steps of `s` in gap `t` are flags of the shifted ranks
in the corresponding successive quotient. -/
def flagGapIso :
    (Over.pullback F).obj (E.obj.intermediateFlagBundle q d) ≅
      Over.mk ((B).obj.flagBundleToBase ranks) :=
  let H := E.isPullback_flagGapLift hE F hF he hq hb s t
  (Over.isoMk H.isoPullback H.isoPullback_hom_snd).symm

/-- Forgetting the inserted steps recovers the retained section over the base. -/
@[reassoc (attr := simp↓)]
theorem flagGapLift_intermediateFlagBundle_hom :
    E.flagGapLift hE F hF he hq hb s t ≫ (E.obj.intermediateFlagBundle q d).hom =
      (B).obj.flagBundleToBase ranks ≫ F :=
  (E.isPullback_flagGapLift hE F hF he hq hb s t).w

/-- Insertion takes place over the original base. -/
@[reassoc (attr := simp)]
theorem flagGapLift_toBase :
    E.flagGapLift hE F hF he hq hb s t ≫ E.obj.flagBundleToBase (q ∘ (d).entries) =
      (B).obj.flagBundleToBase ranks := by
  rw [← E.obj.intermediateFlagBundle_hom_toBase q d,
    flagGapLift_intermediateFlagBundle_hom_assoc, hF, Category.comp_id]

/-- The original steps are retained, with ranks transported to their new positions. -/
@[reassoc (attr := simp)]
theorem flagGapLift_flagBundleπ_retain (i : Fin m) :
    E.flagGapLift hE F hF he hq hb s t ≫ E.obj.flagBundleπ (q ∘ (d).entries) ((d).retain i) =
      (B).obj.flagBundleToBase ranks ≫ F ≫ E.obj.flagBundleπ (q ∘ e) i ≫
        eqToHom (congrArg (E.obj.grassmannian ∘ q) ((d).entries_retain i).symm) := by
  have H := E.flagGapLift_intermediateFlagBundle_hom_assoc hE F hF he hq hb s t
    (E.obj.flagBundleπ (q ∘ e) i)
  rw [intermediateFlagBundle_hom_flagBundleπ] at H
  simpa using congrArg (· ≫ eqToHom
    (congrArg (E.obj.grassmannian ∘ q) ((d).entries_retain i).symm)) H

-- Simplify before Over.mk_hom expands the intermediate forgetful map.
/-- The inverse isomorphism inserts the universal flag of the interval. -/
@[reassoc (attr := simp↓)]
theorem flagGapIso_inv_left_fst :
    (E.flagGapIso hE F hF he hq hb s t).inv.left ≫
        pullback.fst (E.obj.intermediateFlagBundle q d).hom F =
      E.flagGapLift hE F hF he hq hb s t := by
  simp only [flagGapIso, Iso.symm_inv, Over.isoMk_hom_left, IsPullback.isoPullback_hom_fst]

/-- Inserting the flag given by the forward map recovers the refining flag. -/
@[reassoc (attr := simp)]
theorem flagGapIso_hom_left_flagGapLift :
    (E.flagGapIso hE F hF he hq hb s t).hom.left ≫ E.flagGapLift hE F hF he hq hb s t =
      pullback.fst (E.obj.intermediateFlagBundle q d).hom F := by
  rw [← flagGapIso_inv_left_fst, Over.hom_left_inv_left_assoc]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

end
