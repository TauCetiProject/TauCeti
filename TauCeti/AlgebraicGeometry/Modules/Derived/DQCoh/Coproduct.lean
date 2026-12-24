/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.DirectImage
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Affine
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Colimit
import TauCeti.AlgebraicGeometry.Scheme.Induction
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Limits.Preserves.NatTrans
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products
import TauCeti.CategoryTheory.Triangulated.CoproductTriangle

/-!
# Total direct images commute with direct sums of quasi-coherent complexes

Let `f : X ⟶ Y` be a quasi-compact quasi-separated morphism of schemes. The total direct image
`Rf_* : D(𝒪_X) ⥤ D(𝒪_Y)` commutes with the coproducts of objects of `D_QCoh(𝒪_X)`
(`AlgebraicGeometry.Scheme.Hom.preservesColimit_totalDirectImage`): for every family `Lᵢ` of
complexes with quasi-coherent cohomology, the canonical map `⨁ Rf_* Lᵢ ⟶ Rf_* (⨁ Lᵢ)` is an
isomorphism. Equivalently, the restriction of `Rf_*` to `D_QCoh(𝒪_X)` preserves coproducts
(`AlgebraicGeometry.Scheme.Hom.preservesColimitsOfShape_totalDirectImage`). This is
[Stacks, Lemma 36.4.5](https://stacks.math.columbia.edu/tag/08DZ), the input that Brown
representability needs to construct the right adjoint of `Rf_*`.

The proof proceeds in the following steps. No boundedness of the complexes is assumed.

* For an affine morphism with affine source, a complex with quasi-coherent cohomology is
  represented by a complex with quasi-coherent terms, on which `Rf_*` is computed by applying
  `f_*` termwise (`Scheme.Hom.quasiIso_map_pushforward_of_isKInjective`). Direct sums of complexes
  are computed termwise, and `f_*` commutes with direct sums of quasi-coherent modules
  (`Scheme.Hom.preservesColimit_pushforward_of_isAffineHom`).
* The statement is local on the target, because restriction to an open is a left adjoint, it
  commutes with total direct images (`Scheme.Hom.restrictTotalDirectImageIso`), and isomorphisms
  in `D(𝒪_Y)` are detected on an open cover. Hence it holds for every affine morphism.
* For a cover of `X` by two opens `U` and `V`, the cone `C` of the unit `L ⟶ R(U.ι)_* (L|_U)`
  vanishes on `U`, so `Rf_* C` is the total direct image of `C|_V` along `V.ι ≫ f`. A
  triangulated functor commutes with the coproduct of the first objects of a family of
  distinguished triangles if it commutes with those of the second and third objects
  (`Pretriangulated.isIso_sigmaComparison_obj₁`). Hence the statement for `f` follows from those
  for `U.ι ≫ f`, `V.ι ≫ f` and the inclusion `U.ι`.
* For the inclusion of a quasi-compact open of an affine scheme, write the open as a finite union
  of basic opens and induct on their number. Adding one basic open `D(a)` is the two-open step,
  in which the inclusion of `D(a)` is an affine morphism. By locality on the target, the statement
  holds for every quasi-compact open immersion.
* Over an affine target, Mayer–Vietoris induction on the quasi-compact quasi-separated opens of
  `X` gives the general case, the inclusions of the opens being quasi-compact open immersions.

## References

* [Stacks Project, Lemma 36.4.5](https://stacks.math.columbia.edu/tag/08DZ).
-/

public section

open CategoryTheory Limits DerivedCategory AlgebraicGeometry Scheme.Modules HomologicalComplex
  TauCeti TauCeti.AlgebraicGeometry.Coherent Pretriangulated

noncomputable section

universe w w' w'' u

namespace AlgebraicGeometry.Scheme.Hom

section Categorical

variable {C D : Type*} [Category* C] [Category* D] {J : Type*} [Category* J]

/-- If `H` preserves the colimit of `K` and `H ⋙ G` does, then `G` preserves the colimit of
`K ⋙ H`. -/
private theorem preservesColimit_of_comp {E : Type*} [Category* E] {K : J ⥤ C} (H : C ⥤ D)
    (G : D ⥤ E) [HasColimit K] [PreservesColimit K H] [PreservesColimit K (H ⋙ G)] :
    PreservesColimit (K ⋙ H) G :=
  preservesColimit_of_preserves_colimit_cocone (isColimitOfPreserves H (colimit.isColimit K))
    (isColimitOfPreserves (H ⋙ G) (colimit.isColimit K))

end Categorical

variable {ι : Type w''} [Small.{u} ι]

/-- The functor `G` commutes with the coproducts, indexed by `ι`, of families of objects of
`D_QCoh(𝒪_X)`. -/
private def PreservesDQCohCoproducts (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]
    (ι : Type w'') {D : Type*} [Category* D] (G : DerivedCategory X.Modules ⥤ D) : Prop :=
  ∀ L : ι → DerivedCategory X.Modules, (∀ i, DQCoh X (L i)) →
    PreservesColimit (Discrete.functor L) G

/-- On a complex with quasi-coherent terms, the comparison from the termwise direct image along
an affine morphism to the total direct image is an isomorphism. -/
private theorem isIso_rightDerivedFunctorUnith_pushforward {X Y : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
    [IsAffineHom f] {P : CochainComplex X.Modules ℤ} (hP : ∀ n, (P.X n).IsQuasicoherent) :
    IsIso ((pushforward f).rightDerivedFunctorUnith.app
      ((HomotopyCategory.quotient _ _).obj P)) := by
  rw [Functor.rightDerivedFunctorUnith_app]
  have : IsIso (Qh.map (((pushforward f).mapHomotopyCategory _).map
      ((kInjectiveReplacementAdjunction _).unit.app ((HomotopyCategory.quotient _ _).obj P)))) := by
    obtain ⟨g, hg⟩ := (HomotopyCategory.quotient _ _).map_surjective
      ((kInjectiveReplacementAdjunction _).unit.app ((HomotopyCategory.quotient _ _).obj P))
    have := quasiIso_of_quotient_map_eq_kInjectiveReplacementAdjunction_unit_app g hg
    rw [isIso_Qh_map_iff, ← hg, Functor.mapHomotopyCategory_map,
      HomotopyCategory.quotient_map_mem_quasiIso_iff, HomologicalComplex.mem_quasiIso_iff]
    exact f.quasiIso_map_pushforward_of_isKInjective hP g
  infer_instance

/-- **The affine case.** For an affine morphism with affine source, the total direct image
commutes with coproducts of complexes with quasi-coherent cohomology. -/
private theorem preservesDQCohCoproducts_of_isAffine {X Y : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
    [IsAffine X] [IsAffineHom f] : PreservesDQCohCoproducts X ι f.totalDirectImage := by
  intro L hL
  have := hasCoproductsOfShape_of_small.{u} X.Modules ι
  have := hasCoproductsOfShape_of_small.{u} Y.Modules ι
  choose P hP e using fun i ↦ DQCoh.exists_iso_Q_obj_of_isAffine (hL i)
  let K : Discrete ι ⥤ CochainComplex X.Modules ℤ := Discrete.functor P
  let F := pushforward f
  let s := colimit.cocone K
  have hs : IsColimit s := colimit.isColimit K
  have hsn (n : ℤ) : IsColimit ((HomologicalComplex.eval _ _ n).mapCocone s) :=
    isColimitOfPreserves _ hs
  have hsP (n : ℤ) : (s.pt.X n).IsQuasicoherent :=
    TauCeti.AlgebraicGeometry.isQuasicoherent_of_isColimit
      (K := K ⋙ HomologicalComplex.eval _ _ n) (fun j ↦ hP j.as n) (hsn n)
  -- The termwise direct image preserves the coproduct, computed termwise.
  have h₁ : IsColimit ((F.mapHomologicalComplex (.up ℤ)).mapCocone s) :=
    HomologicalComplex.isColimitOfEval _ _ fun n ↦
      have := f.preservesColimit_pushforward_of_isAffineHom
        (K := K ⋙ HomologicalComplex.eval _ _ n) fun j ↦ hP j.as n
      isColimitOfPreserves F (hsn n)
  have : PreservesColimit K (F.mapHomologicalComplex (.up ℤ) ⋙ Q) :=
    preservesColimit_of_preserves_colimit_cocone hs (isColimitOfPreserves Q h₁)
  -- The comparison from the termwise direct image to the total direct image.
  let α : F.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ f.totalDirectImage :=
    Functor.whiskerLeft (F.mapHomologicalComplex (.up ℤ)) (quotientCompQhIso Y.Modules).inv ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).hom Qh ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft (HomotopyCategory.quotient _ _) F.rightDerivedFunctorUnith ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (quotientCompQhIso X.Modules).hom f.totalDirectImage
  have hα {M : CochainComplex X.Modules ℤ} (hM : ∀ n, (M.X n).IsQuasicoherent) :
      IsIso (α.app M) := by
    have := isIso_rightDerivedFunctorUnith_pushforward f hM
    simp only [α, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.associator_inv_app]
    infer_instance
  have : PreservesColimit K (Q ⋙ f.totalDirectImage) :=
    (preservesColimit_iff_of_natTrans α hs (fun j ↦ hα (hP j.as)) (hα hsP)).1 inferInstance
  have : PreservesColimit (K ⋙ Q) f.totalDirectImage := preservesColimit_of_comp Q _
  exact preservesColimit_of_iso_diagram _
    (Discrete.natIso fun i ↦ (e i.as).some : K ⋙ Q ≅ Discrete.functor L)

omit [Small.{u} ι] in
/-- Derived restriction along an open immersion is a left adjoint. Hence, if a functor out of the
derived category of the open commutes with the coproduct of the restrictions of a family, its
precomposition with restriction commutes with the coproduct of the family. -/
private theorem preservesColimit_derivedRestrict_comp {X Z : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Z.Modules] {E : Type*}
    [Category* E] (j : Z ⟶ X) [IsOpenImmersion j] (G : DerivedCategory Z.Modules ⥤ E)
    (L : ι → DerivedCategory X.Modules)
    [PreservesColimit (Discrete.functor fun i ↦ j.derivedRestrict.obj (L i)) G] :
    PreservesColimit (Discrete.functor L) (j.derivedRestrict ⋙ G) := by
  have := j.derivedRestrictAdjunction.leftAdjoint_preservesColimits
  have : PreservesColimit (Discrete.functor L ⋙ j.derivedRestrict) G :=
    preservesColimit_of_iso_diagram G (Discrete.natIso fun _ ↦ Iso.refl _ :
      Discrete.functor (fun i ↦ j.derivedRestrict.obj (L i)) ≅ Discrete.functor L ⋙ _)
  infer_instance

/-- **Locality on the target.** If the total direct images of the restrictions of `f` to the
members of an open cover of `Y` commute with coproducts of complexes with quasi-coherent
cohomology, so does the total direct image of `f`. -/
private theorem preservesDQCohCoproducts_of_iSup_eq_top {X Y : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
    {κ : Type*} (V : κ → Y.Opens) (hV : iSup V = ⊤)
    (h : ∀ k, PreservesDQCohCoproducts (f ⁻¹ᵁ V k) ι (f ∣_ V k).totalDirectImage) :
    PreservesDQCohCoproducts X ι f.totalDirectImage := by
  intro L hL
  have : IsIso (sigmaComparison f.totalDirectImage L) := by
    refine (Modules.isIso_derivedCategory_iff_of_iSup_eq_top V hV _).2 fun k ↦ ?_
    let R := (V k).ι.derivedRestrict
    have := (V k).ι.derivedRestrictAdjunction.leftAdjoint_preservesColimits
    have := h k _ fun i ↦ DQCoh.restrict (f ⁻¹ᵁ V k).ι (hL i)
    have := preservesColimit_derivedRestrict_comp (f ⁻¹ᵁ V k).ι (f ∣_ V k).totalDirectImage L
    have : PreservesColimit (Discrete.functor L) (f.totalDirectImage ⋙ R) :=
      preservesColimit_of_natIso _ (f.restrictTotalDirectImageIso (V k)).symm
    have h' := sigmaComparison_comp f.totalDirectImage R L
    have : IsIso (sigmaComparison R (fun i ↦ f.totalDirectImage.obj (L i)) ≫
        R.map (sigmaComparison f.totalDirectImage L)) := h' ▸ inferInstance
    exact IsIso.of_isIso_comp_left (sigmaComparison R fun i ↦ f.totalDirectImage.obj (L i)) _
  exact PreservesCoproduct.of_iso_comparison _ _

/-- **Affine morphisms.** The total direct image along an affine morphism commutes with
coproducts of complexes with quasi-coherent cohomology. -/
private theorem preservesDQCohCoproducts_of_isAffineHom {X Y : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
    [IsAffineHom f] : PreservesDQCohCoproducts X ι f.totalDirectImage :=
  preservesDQCohCoproducts_of_iSup_eq_top f (fun V : Y.affineOpens ↦ V.val)
    (iSup_affineOpens_eq_top Y) fun V ↦
      have : IsAffine (f ⁻¹ᵁ V.val) := V.property.preimage f
      preservesDQCohCoproducts_of_isAffine (f ∣_ V.val)

/-- Let `U` and `V` be opens covering `X`. On complexes vanishing on `U`, the total direct image
along `f` is the total direct image of the restriction to `V` along `V.ι ≫ f`. Hence, if the
latter commutes with coproducts of complexes with quasi-coherent cohomology, the former commutes
with the coproducts of such complexes vanishing on `U`. -/
private theorem preservesColimit_of_isZero_derivedRestrict {X Y : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hVf : PreservesDQCohCoproducts V ι (V.ι ≫ f).totalDirectImage)
    (C : ι → DerivedCategory X.Modules) (hC : ∀ i, DQCoh X (C i))
    (hCU : ∀ i, IsZero (U.ι.derivedRestrict.obj (C i))) :
    PreservesColimit (Discrete.functor C) f.totalDirectImage := by
  let α : f.totalDirectImage ⟶ V.ι.derivedRestrict ⋙ (V.ι ≫ f).totalDirectImage :=
    (Functor.leftUnitor _).inv ≫
      Functor.whiskerRight V.ι.derivedRestrictAdjunction.unit f.totalDirectImage ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft V.ι.derivedRestrict (V.ι.totalDirectImageCompIsoOfIsOpenImmersion f).inv
  have hα {Z : DerivedCategory X.Modules} (hZ : IsZero (U.ι.derivedRestrict.obj Z)) :
      IsIso (α.app Z) := by
    have := isIso_derivedRestrictAdjunction_unit_app_of_isZero hUV hZ
    simp only [α, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_hom_app, Functor.leftUnitor_inv_app]
    infer_instance
  have := U.ι.derivedRestrictAdjunction.leftAdjoint_preservesColimits
  have hpt : IsZero (U.ι.derivedRestrict.obj (∐ C)) :=
    ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i ↦ (hCU i).eq_of_src _ _)).of_iso
      (PreservesCoproduct.iso U.ι.derivedRestrict C)
  have := hVf _ fun i ↦ DQCoh.restrict V.ι (hC i)
  have := preservesColimit_derivedRestrict_comp V.ι (V.ι ≫ f).totalDirectImage C
  exact (preservesColimit_iff_of_natTrans α (colimit.isColimit _) (fun i ↦ hα (hCU i.as))
    (hα hpt)).2 inferInstance

/-- **The two-open step.** Let `U` and `V` be opens covering `X`, with `U ⟶ X` quasi-compact. If
the total direct images along `U.ι`, `U.ι ≫ f` and `V.ι ≫ f` commute with coproducts of
complexes with quasi-coherent cohomology, so does the total direct image along `f`. -/
private theorem preservesDQCohCoproducts_of_two_opens {X Y : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
    (U V : X.Opens) (hUV : U ⊔ V = ⊤) [QuasiCompact U.ι]
    (hU : PreservesDQCohCoproducts U ι U.ι.totalDirectImage)
    (hUf : PreservesDQCohCoproducts U ι (U.ι ≫ f).totalDirectImage)
    (hVf : PreservesDQCohCoproducts V ι (V.ι ≫ f).totalDirectImage) :
    PreservesDQCohCoproducts X ι f.totalDirectImage := by
  intro L hL
  -- The cone `C i` of the unit `L i ⟶ R(U.ι)_* (L i|_U)` vanishes on `U`.
  let η (i : ι) := U.ι.derivedRestrictAdjunction.unit.app (L i)
  choose C g δ hT using fun i ↦ distinguished_cocone_triangle (η i)
  let T (i : ι) := Triangle.mk (η i) (g i) (δ i)
  let M (i : ι) := U.ι.derivedRestrict.obj (L i)
  have hM (i : ι) : DQCoh U (M i) := DQCoh.restrict U.ι (hL i)
  have hC (i : ι) : DQCoh X (C i) :=
    (DQCoh X).ext_of_isTriangulatedClosed₃ _ (hT i) (hL i) (U.ι.totalDirectImage_mem_DQCoh (hM i))
  have hCU (i : ι) : IsZero (U.ι.derivedRestrict.obj (C i)) :=
    (Triangle.isZero₃_iff_isIso₁ _ (U.ι.derivedRestrict.map_distinguished _ (hT i))).2
      (U.ι.isIso_derivedRestrict_map_unit (L i))
  -- The second objects: `Rf_*` commutes with the coproduct of the `R(U.ι)_* (L i|_U)`.
  have h₂ : IsIso (sigmaComparison f.totalDirectImage fun i ↦ (T i).obj₂) := by
    have := hU M hM
    have := hUf M hM
    have : PreservesColimit (Discrete.functor M) (U.ι.totalDirectImage ⋙ f.totalDirectImage) :=
      preservesColimit_of_natIso _ (U.ι.totalDirectImageCompIsoOfIsOpenImmersion f)
    have : PreservesColimit (Discrete.functor M ⋙ U.ι.totalDirectImage) f.totalDirectImage :=
      preservesColimit_of_comp _ _
    have : PreservesColimit (Discrete.functor fun i ↦ (T i).obj₂) f.totalDirectImage :=
      preservesColimit_of_iso_diagram _ (Discrete.natIso fun _ ↦ Iso.refl _ :
        Discrete.functor M ⋙ U.ι.totalDirectImage ≅ Discrete.functor fun i ↦ (T i).obj₂)
    infer_instance
  -- The third objects vanish on `U`.
  have h₃ : IsIso (sigmaComparison f.totalDirectImage fun i ↦ (T i).obj₃) :=
    have := preservesColimit_of_isZero_derivedRestrict f U V hUV hVf C hC hCU
    inferInstanceAs (IsIso (sigmaComparison f.totalDirectImage C))
  have : IsIso (sigmaComparison f.totalDirectImage L) :=
    isIso_sigmaComparison_obj₁ f.totalDirectImage hT h₂ h₃
  exact PreservesCoproduct.of_iso_comparison f.totalDirectImage L

/-- An open immersion with quasi-compact image has quasi-compact source. -/
private theorem compactSpace_of_isCompact_opensRange {T X : Scheme.{u}} (j : T ⟶ X)
    [IsOpenImmersion j] (h : IsCompact (j.opensRange : Set X)) : CompactSpace T :=
  ⟨j.isOpenEmbedding.isCompact_iff.2 (by rwa [Set.image_univ])⟩

/-- **Quasi-compact opens of affine schemes.** Let `T ⟶ B` be an open immersion onto a finite union
of basic opens of an affine scheme. Its total direct image commutes with coproducts of complexes
with quasi-coherent cohomology. The proof is by induction on the number of basic opens: adding
a basic open `D(a)` is the two-open step, since the inclusion of `D(a)` is an affine morphism. -/
private theorem preservesDQCohCoproducts_of_eq_finset_sup_basicOpen {B : Scheme.{u}} [IsAffine B]
    {κ : Type*} (b : κ → Γ(B, ⊤)) (s : Finset κ) {T : Scheme.{u}} (j : T ⟶ B)
    [IsOpenImmersion j] (hj : j.opensRange = s.sup fun k ↦ B.basicOpen (b k)) :
    PreservesDQCohCoproducts T ι j.totalDirectImage := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    have : IsAffine j.opensRange.toScheme := by
      rw [hj, Finset.sup_empty]
      exact isAffineOpen_bot B
    have := IsAffine.of_isIso j.isoOpensRange.hom
    exact preservesDQCohCoproducts_of_isAffine j
  | insert a s _ ih =>
    rw [Finset.sup_insert] at hj
    let A := j ⁻¹ᵁ B.basicOpen (b a)
    let W := j ⁻¹ᵁ (s.sup fun k ↦ B.basicOpen (b k))
    have hAW : A ⊔ W = ⊤ := by rw [← j.preimage_sup, ← hj, j.preimage_opensRange]
    have range_preimage (O : B.Opens) (hO : O ≤ j.opensRange) :
        ((j ⁻¹ᵁ O).ι ≫ j).opensRange = O := by
      rw [opensRange_comp, Opens.opensRange_ι, j.image_preimage_eq_opensRange_inf,
        inf_eq_right.mpr hO]
    have : IsAffine A := by
      have : IsAffine (A.ι ≫ j).opensRange.toScheme := by
        rw [range_preimage _ (hj ▸ le_sup_left)]
        exact (isAffineOpen_top B).basicOpen (b a)
      exact IsAffine.of_isIso (A.ι ≫ j).isoOpensRange.hom
    have : IsAffineHom A.ι := IsAffineHom.of_comp A.ι j
    refine preservesDQCohCoproducts_of_two_opens j A W hAW
      (preservesDQCohCoproducts_of_isAffineHom A.ι) (preservesDQCohCoproducts_of_isAffine _) ?_
    exact ih (W.ι ≫ j) (range_preimage _ (hj ▸ le_sup_right))

/-- **Quasi-compact open immersions.** The total direct image along a quasi-compact open
immersion commutes with coproducts of complexes with quasi-coherent cohomology. -/
private theorem preservesDQCohCoproducts_of_isOpenImmersion {T Z : Scheme.{u}}
    [HasDerivedCategory.{w} T.Modules] [HasDerivedCategory.{w'} Z.Modules] (j : T ⟶ Z)
    [IsOpenImmersion j] [QuasiCompact j] : PreservesDQCohCoproducts T ι j.totalDirectImage :=
  preservesDQCohCoproducts_of_iSup_eq_top j (fun V : Z.affineOpens ↦ V.val)
    (iSup_affineOpens_eq_top Z) fun V ↦ by
      have : IsAffine V.val := V.property
      have : CompactSpace (j ⁻¹ᵁ V.val) :=
        isCompact_iff_compactSpace.mp (j.isCompact_preimage V.property.isCompact)
      obtain ⟨t, ht⟩ := (isAffineOpen_top V.val.toScheme).exists_finset_sup_basicOpen_eq
        (W := (j ∣_ V.val).opensRange) (isCompact_range (j ∣_ V.val).continuous) le_top
      exact preservesDQCohCoproducts_of_eq_finset_sup_basicOpen (fun k ↦ k.val) t (j ∣_ V.val)
        ht.symm

/-- **Affine targets.** Over an affine target, Mayer–Vietoris induction on the quasi-compact
quasi-separated opens of a quasi-compact quasi-separated source. -/
private theorem preservesDQCohCoproducts_of_isAffine_target {X Y : Scheme.{u}}
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) [IsAffine Y] [CompactSpace X]
    [QuasiSeparatedSpace X] : PreservesDQCohCoproducts X ι f.totalDirectImage := by
  let P (U : X.Opens) := ∀ {T : Scheme.{u}} (j : T ⟶ X) [IsOpenImmersion j], j.opensRange = U →
    PreservesDQCohCoproducts T ι (j ≫ f).totalDirectImage
  have h : P ⊤ := Scheme.Opens.induction_on_isCompact_isQuasiSeparated ⊤ isCompact_univ
    isQuasiSeparated_univ (P := P)
    (fun U hU T j _ hj ↦ by
      have : IsAffine j.opensRange.toScheme := hj ▸ hU
      have := IsAffine.of_isIso j.isoOpensRange.hom
      exact preservesDQCohCoproducts_of_isAffine (j ≫ f)) (by
    intro U V hU _ _ hPU hPV _ T j _ hj
    let A := j ⁻¹ᵁ U
    let B := j ⁻¹ᵁ V
    have hAB : A ⊔ B = ⊤ := by
      rw [← j.preimage_sup, ← hj, j.preimage_opensRange]
    have range_preimage (W : X.Opens) (hW : W ≤ U ⊔ V) :
        ((j ⁻¹ᵁ W).ι ≫ j).opensRange = W := by
      rw [opensRange_comp, Opens.opensRange_ι, j.image_preimage_eq_opensRange_inf, hj,
        inf_eq_right.mpr hW]
    -- The inclusion of `A` is quasi-compact: `A` is quasi-compact and `X` is quasi-separated,
    -- so `A ⟶ X` is quasi-compact, and `j` is separated.
    have : CompactSpace A := compactSpace_of_isCompact_opensRange (A.ι ≫ j)
      (by rw [range_preimage U le_sup_left]; exact hU)
    have : QuasiCompact A.ι := .of_comp A.ι j
    refine preservesDQCohCoproducts_of_two_opens (j ≫ f) A B hAB
      (preservesDQCohCoproducts_of_isOpenImmersion A.ι) ?_ ?_
    · rw [← Category.assoc]
      exact hPU (A.ι ≫ j) (range_preimage U le_sup_left)
    · rw [← Category.assoc]
      exact hPV (B.ι ≫ j) (range_preimage V le_sup_right))
  simpa using h (𝟙 X) (Scheme.Hom.opensRange_of_isIso _)

/-- **Total direct images commute with direct sums of quasi-coherent complexes.** For a
quasi-compact quasi-separated morphism `f : X ⟶ Y` and a family `Lᵢ` of objects of `D(𝒪_X)` with
quasi-coherent cohomology sheaves, the total direct image `Rf_*` preserves the coproduct of the
`Lᵢ`: the canonical map `⨁ Rf_* Lᵢ ⟶ Rf_* (⨁ Lᵢ)` is an isomorphism. The complexes may be
unbounded ([Stacks, Lemma 36.4.5](https://stacks.math.columbia.edu/tag/08DZ)). -/
theorem preservesColimit_totalDirectImage {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (L : ι → DerivedCategory X.Modules) (hL : ∀ i, DQCoh X (L i)) :
    PreservesColimit (Discrete.functor L) f.totalDirectImage :=
  preservesDQCohCoproducts_of_iSup_eq_top f (fun V : Y.affineOpens ↦ V.val)
    (iSup_affineOpens_eq_top Y) (fun V ↦ by
      have : IsAffine V.val := V.property
      have : CompactSpace (f ⁻¹ᵁ V.val) := QuasiCompact.compactSpace_of_compactSpace (f ∣_ V.val)
      have : QuasiSeparatedSpace (f ⁻¹ᵁ V.val) := quasiSeparatedSpace_of_quasiSeparated (f ∣_ V.val)
      exact preservesDQCohCoproducts_of_isAffine_target (f ∣_ V.val)) L hL

/-- The total direct image along a quasi-compact quasi-separated morphism, restricted to
`D_QCoh(𝒪_X)`, preserves coproducts. -/
instance preservesColimitsOfShape_totalDirectImage {X Y : Scheme.{u}}
    [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} Y.Modules] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (J : Type u) :
    PreservesColimitsOfShape (Discrete J) ((DQCoh X).ι ⋙ f.totalDirectImage) where
  preservesColimit {K} := by
    have := f.preservesColimit_totalDirectImage (fun j ↦ (K.obj ⟨j⟩).obj)
      fun j ↦ (K.obj ⟨j⟩).property
    have : PreservesColimit (K ⋙ (DQCoh X).ι) f.totalDirectImage :=
      preservesColimit_of_iso_diagram _ (Discrete.natIso fun _ ↦ Iso.refl _ :
        Discrete.functor (fun j ↦ (K.obj ⟨j⟩).obj) ≅ K ⋙ (DQCoh X).ι)
    infer_instance

end AlgebraicGeometry.Scheme.Hom
