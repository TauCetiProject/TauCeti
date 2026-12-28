/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
public import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Derived.Pullback
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Scheme.Induction

/-!
# Total direct image and quasi-coherent cohomology

The total direct image along a quasi-compact quasi-separated morphism preserves quasi-coherent
cohomology (`Scheme.Hom.totalDirectImage_mem_DQCoh`). Open base change reduces the claim to an
affine target. Mayer–Vietoris induction on quasi-compact quasi-separated opens reduces it further
to an affine source, using the cone of the unit for one member of a two-open cover.
The induced triangulated functor on the full subcategories is `Scheme.Hom.totalDirectImageDQCoh`;
its composite with the inclusion is the ambient total direct image. It is the identity along the
identity (`Scheme.Hom.totalDirectImageDQCohIdIso`) and compatible with composition
(`Scheme.Hom.totalDirectImageDQCohCompIso`).

For a morphism of affine schemes, the total direct image of a complex with quasi-coherent terms
is computed by taking its direct image termwise. This gives preservation of quasi-coherent
cohomology, since every object of the affine derived category with quasi-coherent cohomology
has a representative with quasi-coherent terms.

## References

* [Stacks Project, Lemma 36.3.5](https://stacks.math.columbia.edu/tag/06Z0), the affine equivalence.
* [Stacks Project, Lemma 36.4.1 (1)](https://stacks.math.columbia.edu/tag/08D5), quasi-coherence
  of the cohomology of total direct images.
-/

public section

open CategoryTheory Limits DerivedCategory AlgebraicGeometry Scheme.Modules HomologicalComplex
  TauCeti TauCeti.AlgebraicGeometry.Coherent

noncomputable section

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The unbounded total direct image along a morphism of affine schemes preserves
quasi-coherent cohomology. -/
private theorem totalDirectImage_mem_DQCoh_of_isAffine [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] [IsAffine X] [IsAffine Y]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh Y (f.totalDirectImage.obj K) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := DQCoh.exists_iso_Q_obj_of_isAffine hK
  obtain ⟨I, p, hp, hI⟩ := HasKInjectiveResolutions.exists_quasiIso_isKInjective P
  have := f.quasiIso_map_pushforward_of_isKInjective hP p
  let F := pushforward f
  refine (DQCoh Y).prop_of_iso
    ((asIso (Q.map ((F.mapHomologicalComplex (.up ℤ)).map p))) ≪≫
      (F.rightDerivedFunctorObjIso I).symm ≪≫
      f.totalDirectImage.mapIso ((asIso (Q.map p)).symm ≪≫ e)) ?_
  apply DQCoh.mem_iff.2
  exact (homologyIn_iff _).1 (homologyIn_Q_obj (P := Scheme.Modules.isQuasicoherent Y)
    (K := (F.mapHomologicalComplex (.up ℤ)).obj P) fun n ↦
      have := hP n
      inferInstanceAs ((F.obj (P.X n)).IsQuasicoherent))

open Pretriangulated

/-- Preservation of quasi-coherent cohomology by total direct image can be checked on the
two opens of a cover and on their intersection. -/
private theorem totalDirectImage_mem_DQCoh_of_two_opens
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    [HasDerivedCategory.{u} U.toScheme.Modules] [HasDerivedCategory.{u} V.toScheme.Modules]
    [HasDerivedCategory.{u} (U ⊓ V).toScheme.Modules]
    (hU : ∀ {K}, DQCoh U K → DQCoh Y ((U.ι ≫ f).totalDirectImage.obj K))
    (hV : ∀ {K}, DQCoh V K → DQCoh Y ((V.ι ≫ f).totalDirectImage.obj K))
    (hW : ∀ {K}, DQCoh (U ⊓ V : X.Opens) K → DQCoh Y (((U ⊓ V).ι ≫ f).totalDirectImage.obj K))
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh Y (f.totalDirectImage.obj K) := by
  obtain ⟨T₁, T₂, hT₁, hT₂, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩, ⟨e₄⟩, ⟨e₅⟩⟩ :=
    f.exists_totalDirectImage_two_opens_triangles U V hUV K
  have hC : DQCoh Y T₂.obj₃ :=
    (DQCoh Y).ext_of_isTriangulatedClosed₃ _ hT₂
      ((DQCoh Y).prop_of_iso e₄ (hV (DQCoh.restrict V.ι hK)))
      ((DQCoh Y).prop_of_iso e₅
        (hW (DQCoh.restrict _ (DQCoh.restrict U.ι hK))))
  exact (DQCoh Y).prop_of_iso e₁.symm
    ((DQCoh Y).ext_of_isTriangulatedClosed₁ _ hT₁
      ((DQCoh Y).prop_of_iso e₂ (hU (DQCoh.restrict U.ι hK)))
      ((DQCoh Y).prop_of_iso e₃ hC))

/-- Over an affine target, finite open induction reduces preservation of quasi-coherent
cohomology to the affine-source case. -/
private theorem totalDirectImage_mem_DQCoh_of_isAffineTarget
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [IsAffine Y] [QuasiCompact f] [QuasiSeparated f]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh Y (f.totalDirectImage.obj K) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let P (_ : Unit) {T : Scheme.{u}} (j : T ⟶ X) :=
    ∀ [HasDerivedCategory.{u} T.Modules] {L : DerivedCategory T.Modules},
      DQCoh T L → DQCoh Y ((j ≫ f).totalDirectImage.obj L)
  obtain ⟨_, h⟩ := Scheme.Opens.induction_on_isOpenImmersion_of_isCompact_isQuasiSeparated ⊤ P
    (fun _ _ _ ↦ ()) isCompact_univ isQuasiSeparated_univ
    (fun U hU ↦ ⟨(), fun j _ hj _ L hL ↦ by
      have := j.isAffine_of_isAffineOpen_opensRange (hj ▸ hU)
      exact (j ≫ f).totalDirectImage_mem_DQCoh_of_isAffine hL⟩)
    (fun j _ _ A B _ _ hAB _ _ _ hA hB hW _ L hL ↦
      (j ≫ f).totalDirectImage_mem_DQCoh_of_two_opens A B hAB
        (fun hM ↦ by simpa only [Category.assoc] using hA hM)
        (fun hM ↦ by simpa only [Category.assoc] using hB hM)
        (fun hM ↦ by simpa only [Category.assoc] using hW hM) hL)
  let j := (⊤ : X.Opens).ι
  have : IsIso j := by rw [show j = X.topIso.hom from X.topIso_hom.symm]; infer_instance
  exact (DQCoh Y).prop_of_iso
    ((j.totalDirectImageCompIsoOfIsOpenImmersion f).app _ ≪≫
      f.totalDirectImage.mapIso ((asIso j.derivedRestrictAdjunction.unit).symm.app K))
    (h j (by simp [j]) (DQCoh.restrict j hK))

/-- The total direct image along a quasi-compact quasi-separated morphism preserves
quasi-coherent cohomology on unbounded derived categories. -/
theorem totalDirectImage_mem_DQCoh
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [QuasiCompact f] [QuasiSeparated f] {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh Y (f.totalDirectImage.obj K) := by
  let V (i : Y.affineOpens) := i.val
  refine (DQCoh.mem_iff_of_iSup_eq_top V (iSup_affineOpens_eq_top Y)
    (f.totalDirectImage.obj K)).2 fun i ↦ ?_
  exact (DQCoh (V i)).prop_of_iso ((f.restrictTotalDirectImageIso (V i)).symm.app K)
    ((f ∣_ V i).totalDirectImage_mem_DQCoh_of_isAffineTarget (DQCoh.restrict _ hK))

/-- The total direct image of a quasi-compact quasi-separated morphism, as a functor between
the full derived categories of complexes with quasi-coherent cohomology. -/
abbrev totalDirectImageDQCoh [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] [QuasiCompact f] [QuasiSeparated f] :
    (DQCoh X).FullSubcategory ⥤ (DQCoh Y).FullSubcategory :=
  (DQCoh Y).lift ((DQCoh X).ι ⋙ f.totalDirectImage)
    fun K ↦ f.totalDirectImage_mem_DQCoh K.property

variable (X) in
/-- Total direct image along the identity acts as the identity on quasi-coherent complexes. -/
noncomputable def totalDirectImageDQCohIdIso [HasDerivedCategory.{w} X.Modules] :
    totalDirectImageDQCoh (𝟙 X) ≅ 𝟭 (DQCoh X).FullSubcategory :=
  Functor.fullyFaithfulCancelRight (DQCoh X).ι
    ((DQCoh X).liftCompιIso _ _ ≪≫
      Functor.isoWhiskerLeft (DQCoh X).ι (totalDirectImageIdIso X) ≪≫
      (DQCoh X).ι.rightUnitor ≪≫ (DQCoh X).ι.leftUnitor.symm)

variable (X) in
/-- The identity comparison on quasi-coherent complexes agrees with the ambient comparison
under the inclusion. -/
@[simp]
theorem totalDirectImageDQCohIdIso_hom_app_hom [HasDerivedCategory.{w} X.Modules]
    (K : (DQCoh X).FullSubcategory) :
    ((totalDirectImageDQCohIdIso X).hom.app K).hom =
      (totalDirectImageIdIso X).hom.app K.obj := by
  rw [← ObjectProperty.ι_map (DQCoh X), totalDirectImageDQCohIdIso,
    Functor.fullyFaithfulCancelRight_hom_app,
    Functor.map_preimage]
  simp [ObjectProperty.liftCompιIso]

variable (X) in
/-- The inverse identity comparison on quasi-coherent complexes agrees with the ambient
inverse comparison under the inclusion. -/
@[simp]
theorem totalDirectImageDQCohIdIso_inv_app_hom [HasDerivedCategory.{w} X.Modules]
    (K : (DQCoh X).FullSubcategory) :
    ((totalDirectImageDQCohIdIso X).inv.app K).hom =
      (totalDirectImageIdIso X).inv.app K.obj := by
  rw [← ObjectProperty.ι_map (DQCoh X), totalDirectImageDQCohIdIso,
    Functor.fullyFaithfulCancelRight_inv_app,
    Functor.map_preimage]
  simp [ObjectProperty.liftCompιIso]

section Comp

variable {Z : Scheme.{u}} (g : Y ⟶ Z) [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} Y.Modules] [HasDerivedCategory.{w''} Z.Modules]
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]

/-- Total direct image on quasi-coherent complexes along a composite is the composite of the total
direct images: `R(f ≫ g)_* ≅ Rf_* ⋙ Rg_*` on `D_QCoh`, for quasi-compact quasi-separated `f` and
`g`. -/
noncomputable def totalDirectImageDQCohCompIso :
    (f ≫ g).totalDirectImageDQCoh ≅ f.totalDirectImageDQCoh ⋙ g.totalDirectImageDQCoh :=
  Functor.fullyFaithfulCancelRight (DQCoh Z).ι
    ((DQCoh Z).liftCompιIso _ _ ≪≫
      Functor.isoWhiskerLeft (DQCoh X).ι (totalDirectImageCompIso f g) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((DQCoh Y).liftCompιIso _ _).symm g.totalDirectImage ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft f.totalDirectImageDQCoh ((DQCoh Z).liftCompιIso _ _).symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The composition comparison on quasi-coherent complexes agrees with the ambient comparison
under the inclusion. -/
@[simp]
theorem totalDirectImageDQCohCompIso_hom_app_hom (K : (DQCoh X).FullSubcategory) :
    ((totalDirectImageDQCohCompIso f g).hom.app K).hom =
      (totalDirectImageCompIso f g).hom.app K.obj := by
  rw [← ObjectProperty.ι_map (DQCoh Z), totalDirectImageDQCohCompIso,
    Functor.fullyFaithfulCancelRight_hom_app, Functor.map_preimage]
  simp [ObjectProperty.liftCompιIso]

/-- The inverse composition comparison on quasi-coherent complexes agrees with the ambient
inverse comparison under the inclusion. -/
@[simp]
theorem totalDirectImageDQCohCompIso_inv_app_hom (K : (DQCoh X).FullSubcategory) :
    ((totalDirectImageDQCohCompIso f g).inv.app K).hom =
      (totalDirectImageCompIso f g).inv.app K.obj := by
  rw [← ObjectProperty.ι_map (DQCoh Z), totalDirectImageDQCohCompIso,
    Functor.fullyFaithfulCancelRight_inv_app, Functor.map_preimage]
  simp [ObjectProperty.liftCompιIso]

end Comp

end AlgebraicGeometry.Scheme.Hom
