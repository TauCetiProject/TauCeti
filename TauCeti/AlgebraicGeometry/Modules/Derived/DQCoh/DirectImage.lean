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
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.Scheme.Induction

/-!
# Total direct image and quasi-coherent cohomology

The total direct image along a quasi-compact quasi-separated morphism preserves quasi-coherent
cohomology (`Scheme.Hom.totalDirectImage_mem_DQCoh`). Open base change reduces the claim to an
affine target. Mayer–Vietoris induction on quasi-compact quasi-separated opens reduces it further
to an affine source, using the cone of the unit for one member of a two-open cover.
The induced triangulated functor on the full subcategories is `Scheme.Hom.totalDirectImageDQCoh`;
its composite with the inclusion is the ambient total direct image.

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

universe u w w'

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
  let η := U.ι.derivedRestrictAdjunction.unit.app K
  obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle η
  have hz : IsZero (U.ι.derivedRestrict.obj C) :=
    (Triangle.isZero₃_iff_isIso₁ _ (U.ι.derivedRestrict.map_distinguished _ hT)).2
      (U.ι.isIso_derivedRestrict_map_unit K)
  have := isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hz
  let l := X.homOfLE (inf_le_left : U ⊓ V ≤ U)
  let r := X.homOfLE (inf_le_right : U ⊓ V ≤ V)
  let F := V.ι.derivedRestrict ⋙ (V.ι ≫ f).totalDirectImage
  have hC : DQCoh Y (F.obj C) := by
    refine (DQCoh Y).ext_of_isTriangulatedClosed₃ _ (F.map_distinguished _ hT)
      (hV (DQCoh.restrict V.ι hK)) ?_
    let e := U.restrictTotalDirectImageIsoInf V
    let e' := r.totalDirectImageCompIsoOfIsOpenImmersionOfEq (V.ι ≫ f)
      (by rw [← Category.assoc, X.homOfLE_ι inf_le_right])
    exact (DQCoh Y).prop_of_iso
      (e'.app _ ≪≫ (V.ι ≫ f).totalDirectImage.mapIso (e.symm.app _))
      (hW (DQCoh.restrict l (DQCoh.restrict U.ι hK)))
  have hFC : DQCoh Y (f.totalDirectImage.obj C) :=
    (DQCoh Y).prop_of_iso
      ((V.ι.totalDirectImageCompIsoOfIsOpenImmersion f).app _ ≪≫
        f.totalDirectImage.mapIso
          (asIso (V.ι.derivedRestrictAdjunction.unit.app C)).symm) hC
  exact (DQCoh Y).ext_of_isTriangulatedClosed₁ _ (f.totalDirectImage.map_distinguished _ hT)
    ((DQCoh Y).prop_of_iso ((U.ι.totalDirectImageCompIsoOfIsOpenImmersion f).app _)
      (hU (DQCoh.restrict U.ι hK))) hFC

/-- Over an affine target, finite open induction reduces preservation of quasi-coherent
cohomology to the affine-source case. -/
private theorem totalDirectImage_mem_DQCoh_of_isAffineTarget
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [IsAffine Y] [QuasiCompact f] [QuasiSeparated f]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh Y (f.totalDirectImage.obj K) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated f
  let P (U : X.Opens) := ∀ {T : Scheme.{u}} [HasDerivedCategory.{u} T.Modules]
    (j : T ⟶ X) [IsOpenImmersion j], j.opensRange = U →
      ∀ {L : DerivedCategory T.Modules}, DQCoh T L → DQCoh Y ((j ≫ f).totalDirectImage.obj L)
  have h : P ⊤ := Scheme.Opens.induction_on_isCompact_isQuasiSeparated ⊤ isCompact_univ
    isQuasiSeparated_univ (P := P)
    (fun U hU T _ j _ hj L hL ↦ by
      have := j.isAffine_of_isAffineOpen_opensRange (hj ▸ hU)
      exact (j ≫ f).totalDirectImage_mem_DQCoh_of_isAffine hL) (by
    intro U V _ _ _ hU hV hW T _ j _ hj L hL
    let A := j ⁻¹ᵁ U
    let B := j ⁻¹ᵁ V
    have hAB : A ⊔ B = ⊤ := by
      rw [← j.preimage_sup]
      exact j.preimage_eq_top_of_opensRange_le hj.le
    -- The induction hypotheses apply to the preimages, viewed as open subschemes of `X`.
    have range_preimage (W : X.Opens) (hW : W ≤ U ⊔ V) :
        ((j ⁻¹ᵁ W).ι ≫ j).opensRange = W :=
      j.opensRange_preimage_ι_comp_of_le (hW.trans hj.ge)
    refine (j ≫ f).totalDirectImage_mem_DQCoh_of_two_opens A B hAB (fun hM ↦ ?_)
      (fun hM ↦ ?_) (fun hM ↦ ?_) hL
    · rw [← Category.assoc]
      exact hU (A.ι ≫ j) (range_preimage U le_sup_left) hM
    · rw [← Category.assoc]
      exact hV (B.ι ≫ j) (range_preimage V le_sup_right) hM
    · rw [← Category.assoc]
      have e : j ⁻¹ᵁ (U ⊓ V) = A ⊓ B := j.preimage_inf
      exact hW ((A ⊓ B).ι ≫ j) (e ▸ range_preimage (U ⊓ V) (inf_le_left.trans le_sup_left)) hM)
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

@[simp]
lemma totalDirectImageDQCoh_obj_obj [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] [QuasiCompact f] [QuasiSeparated f]
    (K : (DQCoh X).FullSubcategory) :
    (f.totalDirectImageDQCoh.obj K).obj = f.totalDirectImage.obj K.obj := (rfl)

@[simp]
lemma totalDirectImageDQCoh_map_hom [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] [QuasiCompact f] [QuasiSeparated f]
    {K L : (DQCoh X).FullSubcategory} (a : K ⟶ L) :
    (f.totalDirectImageDQCoh.map a).hom = f.totalDirectImage.map a.hom := (rfl)

/-- Forgetting quasi-coherence after taking total direct image recovers the ambient total
direct image. -/
def totalDirectImageDQCohCompιIso [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] [QuasiCompact f] [QuasiSeparated f] :
    f.totalDirectImageDQCoh ⋙ (DQCoh Y).ι ≅ (DQCoh X).ι ⋙ f.totalDirectImage :=
  (DQCoh Y).liftCompιIso _ _

noncomputable instance [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [QuasiCompact f] [QuasiSeparated f] : f.totalDirectImageDQCoh.CommShift ℤ :=
  Functor.CommShift.ofComp f.totalDirectImageDQCohCompιIso ℤ

noncomputable instance [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [QuasiCompact f] [QuasiSeparated f] :
    NatTrans.CommShift f.totalDirectImageDQCohCompιIso.hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

instance [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules]
    [QuasiCompact f] [QuasiSeparated f] : f.totalDirectImageDQCoh.IsTriangulated := by
  rw [Functor.isTriangulated_iff_comp_right f.totalDirectImageDQCohCompιIso]
  infer_instance

variable (X) in
/-- Total direct image along the identity acts as the identity on quasi-coherent complexes. -/
noncomputable def totalDirectImageDQCohIdIso [HasDerivedCategory.{w} X.Modules] :
    totalDirectImageDQCoh (𝟙 X) ≅ 𝟭 (DQCoh X).FullSubcategory :=
  Functor.fullyFaithfulCancelRight (DQCoh X).ι
    (totalDirectImageDQCohCompιIso (𝟙 X) ≪≫
      Functor.isoWhiskerLeft (DQCoh X).ι (totalDirectImageIdIso X) ≪≫
      (DQCoh X).ι.rightUnitor ≪≫ (DQCoh X).ι.leftUnitor.symm)

end AlgebraicGeometry.Scheme.Hom
