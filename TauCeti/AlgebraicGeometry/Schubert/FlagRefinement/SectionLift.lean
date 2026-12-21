/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.BaseChange
public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.GlobalProduct
public import TauCeti.AlgebraicGeometry.Schubert.FlagRefinement.IntervalSheaf
public import TauCeti.AlgebraicGeometry.Schubert.RelativeFlag.Section

/-!
# Filling a gap in a section of a flag bundle

Fix a section `F` of a flag bundle and two compatible families of Grassmannian
kernels `U ≤ V`. Suppose they bound the missing steps of an intermediate flag
on every affine open. Then the flag bundle of the interval sheaf `V / U` classifies
lifts of `F` to the intermediate flag bundle. The insertion maps glue because
`flagIntervalSectionsEquiv` commutes with restriction and the intrinsic affine
insertion commutes with change of chart. The ambient sheaf need only be quasi-coherent.

Adapted from `Grassmannians.Refinement.SectionOrder` and
`Grassmannians.Refinement.BundleGaps` in Richard Eager's unpublished Lean
formalization of Grassmannians.
-/

public section

open CategoryTheory Limits Module.Grassmannian TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.FlagRefinement

namespace AlgebraicGeometry.Scheme.Hom

open Modules

noncomputable section

universe u

variable {X : Scheme.{u}} {E : X.Modules} [E.IsQuasicoherent]
  {m n k a b : ℕ} {q : Fin n → ℕ} {e : Fin m → Fin n}
  {U : ∀ W : X.affineOpens, G(a + b, Γ(E, W); Γ(X, W))}
  {V : ∀ W : X.affineOpens, G(b, Γ(E, W); Γ(X, W))}
  {r : Fin k → ℕ} (F : X ⟶ E.flagBundle (q ∘ e))
  (hF : F ≫ E.flagBundleToBase (q ∘ e) = 𝟙 X)
  (hU : E.IsCompatibleFlagStep U) (hV : E.IsCompatibleFlagStep V)

local notation "Q" => E.flagIntervalSheaf U V hU hV

-- A section of the interval sheaf over the larger open gives the same class
-- whether we restrict before or after identifying sections with the interval module.
private theorem flagBundleChartMap_interval {W W' : X.affineOpens} (i : W'.val ≤ W.val)
    (h : (U W).toSubmodule ≤ (V W).toSubmodule) (r : Fin k → ℕ) :
    letI := restrictionAlgebra i
    letI := restrictionModule E i
    haveI := isScalarTower_restriction E i
    let h' := hU.toSubmodule_le hV i h
    let hc := isBaseChange_flagIntervalRestrict h h' (hU.eq_span i (fun _ ↦ rfl)).ge
      (hV.eq_span i (fun _ ↦ rfl))
    (Q).flagBundleChartMap r i ≫
        (IsBaseChange.ofEquiv (E.flagIntervalSectionsEquiv U V hU hV W h).symm).flagSchemeHom r =
      (IsBaseChange.ofEquiv (E.flagIntervalSectionsEquiv U V hU hV W' h').symm).flagSchemeHom r ≫
        hc.flagSchemeHom r := by
  let _ := restrictionAlgebra i
  let _ := restrictionModule E i
  have _ := isScalarTower_restriction E i
  let _ := restrictionModule (Q) i
  have _ := isScalarTower_restriction (Q) i
  let h' := hU.toSubmodule_le hV i h
  have hc := isBaseChange_flagIntervalRestrict h h' (hU.eq_span i (fun _ ↦ rfl)).ge
    (hV.eq_span i (fun _ ↦ rfl))
  have hq := (Q).isBaseChange_sectionsRestrictionLinearMap W.property W'.property i (fun _ ↦ rfl)
  have he := IsBaseChange.ofEquiv (E.flagIntervalSectionsEquiv U V hU hV W h).symm
  rw [flagBundleChartMap_eq, he.flagSchemeHom_comp hq (he.comp hq) r (fun _ ↦ rfl)]
  dsimp only
  symm
  apply hc.flagSchemeHom_comp
  intro s
  simp only [LinearEquiv.coe_toLinearMap, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    sectionsRestrictionLinearMap_apply, LinearEquiv.symm_apply_eq,
    E.flagIntervalSectionsEquiv_map U V hU hV i (fun _ ↦ rfl) h,
    LinearEquiv.apply_symm_apply]

section Chart

variable {j : Fin k → Fin n}
  (g : ∀ W : X.affineOpens, Gap ((F.sectionsFlag hF W).baseChange Γ(X, W)) j
    ((U W).baseChange Γ(X, W)) ((V W).baseChange Γ(X, W)) r)

/-- The local insertion for a gap: pass from sections to the quotient of kernels,
then apply the intrinsic insertion. -/
private abbrev intervalLift (W : X.affineOpens) :
    (Q).flagBundleChart r W ⟶ E.flagBundleChart q W :=
  (IsBaseChange.ofEquiv
    (E.flagIntervalSectionsEquiv U V hU hV W (g W).intrinsic_le).symm).flagSchemeHom r ≫
      (g W).intrinsicFamilyEquiv.lift

-- The kernel comparison for F is in terms of the presheaf map. Write it using
-- the linear restriction map to apply the affine change-of-chart theorem.
private theorem flagBundleChartMap_intervalLift {W W' : X.affineOpens} (i : W'.val ≤ W.val) :
    (Q).flagBundleChartMap r i ≫ intervalLift F hF hU hV g W =
      intervalLift F hF hU hV g W' ≫ E.flagBundleChartMap q i := by
  let _ := restrictionAlgebra i
  let _ := restrictionModule E i
  have _ := isScalarTower_restriction E i
  have hf := E.isBaseChange_sectionsRestrictionLinearMap W.property W'.property i (fun _ ↦ rfl)
  have hs (l : Fin m) :
      Submodule.span Γ(X, W') (E.sectionsRestrictionLinearMap i (fun _ ↦ rfl) ''
        ((F.sectionsFlag hF W).val l).toSubmodule) ≤
          ((F.sectionsFlag hF W').val l).toSubmodule := by
    rw [funext (sectionsRestrictionLinearMap_apply E i (fun _ ↦ rfl)),
      F.toSubmodule_sectionsFlag_eq_span hF i l]
  rw [intervalLift, intervalLift, ← Category.assoc, flagBundleChartMap_interval hU hV i]
  -- The transferred gap and g W' are proofs of the same condition.
  rw [Category.assoc, (g W).flagSchemeHom_comp_intrinsicFamilyEquiv_lift hf hs
      (hU.eq_span i (fun _ ↦ rfl)).ge (hV.eq_span i (fun _ ↦ rfl)).ge,
    Category.assoc, flagBundleChartMap_eq]

private theorem isPullback_intervalLift (W : X.affineOpens) :
    IsPullback (intervalLift F hF hU hV g W) (flagScheme Γ(X, W) Γ(Q, W) r).hom
      (flagSchemeForget Γ(X, W) Γ(E, W) q (g W).left_strictMono.monotone).left
      (flagSchemeHomEquiv.symm ((F.sectionsFlag hF W).baseChange Γ(X, W))).left := by
  have H := (IsBaseChange.ofEquiv
    (E.flagIntervalSectionsEquiv U V hU hV W (g W).intrinsic_le).symm).isPullback_flagSchemeHom r
  -- The linear equivalence is over the identity on the base ring.
  simpa only [Spec.algebraMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
    Category.id_comp] using H.paste_horiz (g W).intrinsicFamilyEquiv.isPullback_lift

end Chart

/-- Suppose two compatible families of kernels bound a gap on every affine open.
Then the interval flag bundle is the pullback of the intermediate flag bundle
along the given section. The chart formula specifies the insertion map uniquely.
The equality of rank lists reindexes the retained steps inside the intermediate list. -/
theorem existsUnique_isPullback_intermediateFlagBundle (d : IntermediateSteps e)
    {j : Fin k → Fin d.length}
    (g : ∀ W : X.affineOpens,
      let h := (congrArg (fun f ↦ q ∘ f) d.entries_comp_retain.symm).trans
        (Function.comp_assoc q d.entries d.retain).symm
      let G : GrassmannianFlag Γ(X, W) Γ(E, W) ((q ∘ d.entries) ∘ d.retain) :=
        h ▸ F.sectionsFlag hF W
      Gap (q := q ∘ d.entries) (e := d.retain) (G.baseChange Γ(X, W)) j
        ((U W).baseChange Γ(X, W)) ((V W).baseChange Γ(X, W)) r) :
    ∃! f : (Q).flagBundle r ⟶ E.flagBundle (q ∘ d.entries),
      (∀ W : X.affineOpens, (Q).flagBundleι r W ≫ f =
        (IsBaseChange.ofEquiv
          (E.flagIntervalSectionsEquiv U V hU hV W (g W).intrinsic_le).symm).flagSchemeHom r ≫
            (g W).intrinsicFamilyEquiv.lift ≫ E.flagBundleι (q ∘ d.entries) W) ∧
        IsPullback f ((Q).flagBundleToBase r) (E.intermediateFlagBundle q d).hom F := by
  -- Express the retained list as the composite. Both rank transports now disappear.
  obtain ⟨l, u, v, hu, hv, rfl⟩ := d
  simp only [intermediateFlagBundle, Over.mk_hom, eqToHom_refl, Category.comp_id, ← Category.assoc]
  exact (existsUnique_isPullback_flagBundleForget_iff
    (q := q ∘ u) (he := hv) (F := F) _
    (intervalLift (q := q ∘ u) (e := v) F hF hU hV g)
    (F.flagSchemeHomEquiv_symm_baseChange_sectionsFlag_flagBundleι hF)).mpr
      ⟨fun i ↦ flagBundleChartMap_intervalLift (q := q ∘ u) (e := v) F hF hU hV g i,
        isPullback_intervalLift (q := q ∘ u) (e := v) F hF hU hV g⟩

end
end AlgebraicGeometry.Scheme.Hom
