/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Points

/-!
# Morphisms to a Weierstrass cubic defined by sections

Three generating sections of an invertible sheaf whose ratios satisfy a Weierstrass
equation define a morphism to its projective model.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace WeierstrassCurve

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (W : WeierstrassCurve R)
  (L : InvertibleSheaf X) (s : Fin 3 → Γ(L.obj, ⊤)) (c : R →+* Γ(X, ⊤))

/-- The homogeneous Weierstrass equation for three sections in their local trivializations. -/
abbrev SectionEquation : Prop :=
  ∀ i, (W.toProjective.map
    ((X.presheaf.map (L.obj.nonvanishingLocus (s i)).leTop.op).hom.comp c)).Equation
      (L.sectionRatio s i)

variable (h : W.SectionEquation L s c)

/-- The morphism to the cubic on the chart trivialized by the `i`th section. -/
@[expose]
def localProjModelMap (i : Fin 3) : (L.obj.nonvanishingLocus (s i)).toScheme ⟶ W.projModel :=
  (L.obj.nonvanishingLocus (s i)).toSpecΓ ≫ W.projModelPoint _ (h i)
    (by simp : IsUnit (L.sectionRatio s i i))

private theorem localProjModelMap_compat (i j : Fin 3) :
    X.homOfLE (inf_le_left : L.obj.nonvanishingLocus (s i) ⊓
        L.obj.nonvanishingLocus (s j) ≤ L.obj.nonvanishingLocus (s i)) ≫
        W.localProjModelMap L s c h i =
      X.homOfLE (inf_le_right : L.obj.nonvanishingLocus (s i) ⊓
        L.obj.nonvanishingLocus (s j) ≤ L.obj.nonvanishingLocus (s j)) ≫
        W.localProjModelMap L s c h j := by
  let U := L.obj.nonvanishingLocus (s i) ⊓ L.obj.nonvanishingLocus (s j)
  let a : Fin 3 → Γ(X, U) := fun k ↦
    X.presheaf.map (homOfLE inf_le_left).op (L.sectionRatio s i k)
  let b : Fin 3 → Γ(X, U) := fun k ↦
    X.presheaf.map (homOfLE inf_le_right).op (L.sectionRatio s j k)
  have hratio (k : Fin 3) : a j * b k = a k :=
    L.sectionRatio_mul_sectionRatio s j i k inf_le_right inf_le_left
  have hu : IsUnit (a j) := IsUnit.of_mul_eq_one (b i) <| by
    rw [hratio]
    simp [a]
  rw [localProjModelMap, localProjModelMap,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
  erw [WeierstrassCurve.SpecMap_projModelPoint, WeierstrassCurve.SpecMap_projModelPoint]
  apply congrArg (U.toSpecΓ ≫ ·)
  apply WeierstrassCurve.projModelPoint_eq_projModelPoint_iff.mpr
  constructor
  · ext r
    simp only [RingHom.comp_apply]
    change X.presheaf.map _ (X.presheaf.map _ (c r)) =
      X.presheaf.map _ (X.presheaf.map _ (c r))
    simp only [← Functor.map_comp_apply, ← op_comp]
    rfl
  · refine ⟨hu.unit, funext fun k ↦ ?_⟩
    change a k = (hu.unit : Γ(X, U)) * b k
    rw [hu.unit_spec, hratio]

variable (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤)

/-- A generating triple of sections satisfying the Weierstrass equation defines a morphism
to the projective cubic. -/
def projModelMapOfSections : X ⟶ W.projModel :=
  (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).glueMorphisms
    (W.localProjModelMap L s c h) (by
      intro i j
      change pullback.fst (L.obj.nonvanishingLocus (s i)).ι _ ≫ _ =
        pullback.snd _ (L.obj.nonvanishingLocus (s j)).ι ≫ _
      rw [← cancel_epi (isPullback_opens_inf _ _).isoPullback.hom,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc]
      exact W.localProjModelMap_compat L s c h i j)

/-- On a nonvanishing chart the morphism evaluates at the three section ratios. -/
@[reassoc (attr := simp)]
theorem ι_projModelMapOfSections (i : Fin 3) :
    (L.obj.nonvanishingLocus (s i)).ι ≫ W.projModelMapOfSections L s c h hcover =
      W.localProjModelMap L s c h i :=
  Scheme.Cover.ι_glueMorphisms (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)) _ _ i

/-- The morphism defined by the three sections has the prescribed base morphism. -/
@[reassoc (attr := simp)]
theorem projModelMapOfSections_projModelOver :
    W.projModelMapOfSections L s c h hcover ≫ W.projModelOver =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom c) := by
  refine (X.openCoverOfIsOpenCover _ (IsOpenCover.mk hcover)).hom_ext _ _ fun i ↦ ?_
  change Fin 3 at i
  change (L.obj.nonvanishingLocus (s i)).ι ≫ _ = (L.obj.nonvanishingLocus (s i)).ι ≫ _
  rw [W.ι_projModelMapOfSections_assoc L s c h hcover i, localProjModelMap, Category.assoc,
    projModelPoint_projModelOver, ← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top_assoc,
    ← Spec.map_comp]
  rfl

end WeierstrassCurve
