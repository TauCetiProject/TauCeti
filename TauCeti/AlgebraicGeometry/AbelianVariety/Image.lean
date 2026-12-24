/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Over
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.AlgebraicGeometry.GroupScheme.Image
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.GeometricallyIntegral

/-!
# Images of homomorphisms of abelian varieties

The scheme-theoretic image of a homomorphism of abelian varieties is an abelian subvariety
of the target, over the original field. The homomorphism factors through the image by a
faithfully flat morphism. The image is minimal among closed subschemes through which the
underlying morphism factors, and extending the ground field preserves the factorization.

## Main declarations

* `AbelianVariety.image`, `AbelianVariety.toImage`, `AbelianVariety.imageι`:
  the image and its factorization.
* `AbelianVariety.imageLift`: the inclusion into any abelian subvariety through which
  the homomorphism factors.
* `AbelianVariety.exists_comp_imageι_eq`: an endomorphism of the target intertwined with `f` by
  an endomorphism of the source restricts to the image of `f`.
* `AbelianVariety.imageBaseChangeIso`: the image comparison over a field extension.

## References

* J. S. Milne, *Algebraic Groups*, Theorem 5.39 and Remark 5.42, for the image of a group
  homomorphism.
* The Stacks Project, Lemma 29.26.16, Tag 081I, for flat base change of scheme-theoretic images.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonObj AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- The abelian variety on the scheme-theoretic image of a homomorphism. Its group law is induced
by the group law of the target, and its ground field is the original field. -/
def image (f : A ⟶ B) : AbelianVariety K := by
  have : GeometricallyIntegral (Hom.toSchemeHom f ≫ B.toOver.hom) := by
    rw [Hom.toSchemeHom_comp_hom]
    infer_instance
  refine
    { toOver := (Hom.toOverHom f).imageOver
      grpObj := inferInstance
      isProper := ?_
      geometricallyIntegral := ?_ }
  · rw [Over.Hom.imageOver_hom]
    infer_instance
  · rw [Over.Hom.imageOver_hom]
    exact (Hom.toSchemeHom f).geometricallyIntegral_imageι_comp B.toOver.hom

/-- Over the ground field, the image abelian variety is the image in the slice category. -/
@[simp]
theorem image_toOver (f : A ⟶ B) : (image f).toOver = (Hom.toOverHom f).imageOver :=
  (rfl)

/-- The underlying scheme of the image abelian variety is the scheme-theoretic image. -/
@[simp]
theorem image_toScheme (f : A ⟶ B) : (image f).toScheme = (Hom.toSchemeHom f).image :=
  (congrArg Over.left (image_toOver f)).trans (Over.Hom.imageOver_left _)

/-- The inclusion of the image into the target abelian variety. -/
def imageι (f : A ⟶ B) : image f ⟶ B :=
  let i := (Hom.toOverHom f).imageιOver
  Hom.mk' i (IsMonHom.one_hom i) (IsMonHom.mul_hom i)

/-- The homomorphism from the source onto the image. -/
def toImage (f : A ⟶ B) : A ⟶ image f :=
  let q := (Hom.toOverHom f).toImageOver
  Hom.mk' q (IsMonHom.one_hom q) (IsMonHom.mul_hom q)

/-- The abelian image inclusion forgets to the inclusion over the ground field. -/
@[simp]
theorem toOverHom_imageι (f : A ⟶ B) :
    Hom.toOverHom (imageι f) = eqToHom (image_toOver f) ≫ (Hom.toOverHom f).imageιOver := by
  unfold imageι
  exact (Hom.toOverHom_mk' _ _ _).trans (Category.id_comp _).symm

/-- The map onto the abelian image forgets to the image factorization over the ground field. -/
@[simp]
theorem toOverHom_toImage (f : A ⟶ B) :
    Hom.toOverHom (toImage f) = (Hom.toOverHom f).toImageOver ≫ eqToHom (image_toOver f).symm := by
  unfold toImage
  exact (Hom.toOverHom_mk' _ _ _).trans (Category.comp_id _).symm

/-- On underlying schemes, the image inclusion is the scheme-theoretic image immersion. -/
@[simp]
theorem toSchemeHom_imageι (f : A ⟶ B) :
    Hom.toSchemeHom (imageι f) = eqToHom (image_toScheme f) ≫ (Hom.toSchemeHom f).imageι := by
  simpa only [Over.comp_left, Over.eqToHom_left, Over.Hom.imageιOver_left] using
    congrArg Over.Hom.left (toOverHom_imageι f)

/-- On underlying schemes, the homomorphism to the image is the canonical factorization. -/
@[simp]
theorem toSchemeHom_toImage (f : A ⟶ B) :
    Hom.toSchemeHom (toImage f) =
      (Hom.toSchemeHom f).toImage ≫ eqToHom (image_toScheme f).symm := by
  simpa only [Over.comp_left, Over.eqToHom_left, Over.Hom.toImageOver_left] using
    congrArg Over.Hom.left (toOverHom_toImage f)

/-- A homomorphism factors through its image abelian variety. -/
@[reassoc (attr := simp)]
theorem toImage_imageι (f : A ⟶ B) : toImage f ≫ imageι f = f := by
  apply Hom.ext
  simp

/-- The image is a closed subgroup of the target. -/
instance isClosedImmersion_imageι (f : A ⟶ B) : IsClosedImmersion (Hom.toSchemeHom (imageι f)) := by
  rw [toSchemeHom_imageι]
  infer_instance

/-- For every homomorphism of abelian varieties, the canonical map onto its scheme-theoretic
image is surjective. -/
instance surjective_toImage (f : A ⟶ B) : Surjective (Hom.toSchemeHom (toImage f)) := by
  have : UniversallyClosed (Hom.toSchemeHom f ≫ B.toOver.hom) := by
    rw [Hom.toSchemeHom_comp_hom]
    infer_instance
  have : UniversallyClosed (Hom.toSchemeHom f) :=
    UniversallyClosed.of_comp_of_isSeparated (Hom.toSchemeHom f) B.toOver.hom
  rw [toSchemeHom_toImage]
  infer_instance

/-- The surjective homomorphism to the image is flat. -/
instance flat_toImage (f : A ⟶ B) : Flat (Hom.toSchemeHom (toImage f)) :=
  AbelianVariety.flat_of_surjective (toImage f)

/-- The source-to-image map is schematically dominant. -/
instance isSchemeTheoreticallyDominant_toImage (f : A ⟶ B) :
    IsSchemeTheoreticallyDominant (Hom.toSchemeHom (toImage f)) := by
  rw [toSchemeHom_toImage]
  infer_instance

/-- The ideal of the abelian subvariety that is the image equals the ideal cut out by
the original homomorphism. -/
theorem ker_imageι (f : A ⟶ B) : (Hom.toSchemeHom (imageι f)).ker = (Hom.toSchemeHom f).ker := by
  rw [toSchemeHom_imageι, Scheme.Hom.ker_comp_of_isIso]
  exact Scheme.IdealSheafData.ker_subschemeι _

/-- The inclusion of the image into any abelian subvariety through which the homomorphism
factors, expressed by containment of the defining ideals. -/
def imageLift (f : A ⟶ B) (i : C ⟶ B) [IsClosedImmersion (Hom.toSchemeHom i)]
    (hi : (Hom.toSchemeHom i).ker ≤ (Hom.toSchemeHom f).ker) : (image f) ⟶ C := by
  let j := Hom.toOverHom i
  have : Mono j := Over.mono_of_mono_left j
  let l := closedImmersionOverLift j (Hom.toOverHom (imageι f)) ((ker_imageι f).symm ▸ hi)
  refine (Hom.equivPointed (image f) C).symm ⟨l, ?_⟩
  apply (cancel_mono j).mp
  simp only [l, j, Category.assoc, closedImmersionOverLift_comp, Hom.one_hom]

/-- The image lift commutes with the inclusions into the target. -/
@[reassoc (attr := simp)]
theorem imageLift_comp (f : A ⟶ B) (i : C ⟶ B) [IsClosedImmersion (Hom.toSchemeHom i)]
    (hi : (Hom.toSchemeHom i).ker ≤ (Hom.toSchemeHom f).ker) :
    imageLift f i hi ≫ i = (imageι f) := by
  apply Hom.toOverHom_injective
  rw [Hom.toOverHom_comp, imageLift, Hom.toOverHom_equivPointed_symm_apply]
  exact closedImmersionOverLift_comp _ _ _

/-- The lift from the scheme-theoretic image into a containing abelian subvariety is a
closed immersion. -/
instance isClosedImmersion_imageLift (f : A ⟶ B) (i : C ⟶ B)
    [IsClosedImmersion (Hom.toSchemeHom i)]
    (hi : (Hom.toSchemeHom i).ker ≤ (Hom.toSchemeHom f).ker) :
    IsClosedImmersion (Hom.toSchemeHom (imageLift f i hi)) := by
  have : IsClosedImmersion (Hom.toSchemeHom (imageLift f i hi) ≫ Hom.toSchemeHom i) := by
    rw [← Hom.toSchemeHom_comp, imageLift_comp]
    infer_instance
  exact IsClosedImmersion.of_comp _ (Hom.toSchemeHom i)

/-- The canonical map to the image followed by the image lift recovers the given factorization. -/
@[reassoc]
theorem toImage_imageLift (f : A ⟶ B) (i : C ⟶ B) [IsClosedImmersion (Hom.toSchemeHom i)]
    (hi : (Hom.toSchemeHom i).ker ≤ (Hom.toSchemeHom f).ker) (g : A ⟶ C) (hg : g ≫ i = f) :
    toImage f ≫ imageLift f i hi = g := by
  apply Hom.ext
  apply (cancel_mono (Hom.toSchemeHom i)).mp
  simp only [← Hom.toSchemeHom_comp, Category.assoc, imageLift_comp, toImage_imageι, hg]

/-- The image is the smallest abelian subvariety through which the homomorphism factors. -/
theorem existsUnique_image_factor (f : A ⟶ B) (i : C ⟶ B)
    [IsClosedImmersion (Hom.toSchemeHom i)] (g : A ⟶ C) (hg : g ≫ i = f) :
    ∃! l : image f ⟶ C, toImage f ≫ l = g ∧ l ≫ i = imageι f := by
  have hi : (Hom.toSchemeHom i).ker ≤ (Hom.toSchemeHom f).ker := by
    rw [← hg, Hom.toSchemeHom_comp]
    exact (Hom.toSchemeHom g).le_ker_comp (Hom.toSchemeHom i)
  refine ⟨imageLift f i hi, ⟨toImage_imageLift f i hi g hg, imageLift_comp f i hi⟩,
    fun l hl ↦ ?_⟩
  apply Hom.ext
  apply (cancel_mono (Hom.toSchemeHom i)).mp
  simpa only [← Hom.toSchemeHom_comp, imageLift_comp f] using congrArg Hom.toSchemeHom hl.2

/-- An endomorphism `d` of the target that an endomorphism `c` of the source intertwines with `f`,
`c ≫ f = f ≫ d`, restricts to the image of `f`: some endomorphism `e` of the image satisfies
`e ≫ imageι f = imageι f ≫ d`. -/
theorem exists_comp_imageι_eq (f : A ⟶ B) {c : A ⟶ A} {d : B ⟶ B} (h : c ≫ f = f ≫ d) :
    ∃ e : image f ⟶ image f, e ≫ imageι f = imageι f ≫ d := by
  -- Since `toImage f` is schematically dominant, the composite `imageι f ≫ d` vanishes on the
  -- ideal of the image, because `toImage f ≫ imageι f ≫ d = c ≫ toImage f ≫ imageι f`.
  have hi : (Hom.toSchemeHom (imageι f)).ker ≤ (Hom.toSchemeHom (imageι f ≫ d)).ker :=
    Scheme.Hom.ker_le_ker_of_comp_eq (Hom.toSchemeHom (toImage f)) _
      (Hom.toSchemeHom (c ≫ toImage f)) _ (by
        rw [← Hom.toSchemeHom_comp, ← Hom.toSchemeHom_comp, toImage_imageι_assoc, Category.assoc,
          toImage_imageι, h])
  exact ⟨toImage (imageι f ≫ d) ≫ imageLift _ (imageι f) hi, by
    rw [Category.assoc, imageLift_comp, toImage_imageι]⟩

section BaseChange

variable (L : Type u) [Field L] [Algebra K L]

/-- The slice comparison lifts to an isomorphism over the extended target. -/
private def imageBaseChangeComparison (f : A ⟶ B) :
    {e : image (Hom.baseChange f L) ≅ (image f).baseChange L //
      e.hom ≫ Hom.baseChange (imageι f) L = imageι (Hom.baseChange f L)} := by
  let b := Spec.map (CommRingCat.ofHom (algebraMap K L))
  let F := Over.pullback b
  let fL := Hom.baseChange f L
  let i := Hom.baseChange (imageι f) L
  let hf := Over.Hom.imageOver_congr (baseChange_toOver A L) (baseChange_toOver B L)
    (Hom.toOverHom_baseChange f L)
  let e : (image fL).toOver ≅ ((image f).baseChange L).toOver :=
    eqToIso ((image_toOver fL).trans hf.1) ≪≫
      Over.Hom.imageOverPullbackIso (Hom.toOverHom f) b ≪≫
      eqToIso (((baseChange_toOver (image f) L).trans (congrArg F.obj (image_toOver f))).symm)
  have he : e.hom ≫ Hom.toOverHom i = Hom.toOverHom (imageι fL) := by
    have hι : (Hom.toOverHom fL).imageιOver ≫ eqToHom (baseChange_toOver B L) =
        eqToHom hf.1 ≫ (F.map (Hom.toOverHom f)).imageιOver := hf.2
    apply (cancel_mono (eqToHom (baseChange_toOver B L))).mp
    rw [Hom.toOverHom_baseChange, toOverHom_imageι f, toOverHom_imageι fL,
      Functor.map_comp, eqToHom_map]
    simp only [e, Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
      eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Over.Hom.imageOverPullbackIso_hom_imageιOver]
    exact (eqToHom_trans_assoc (image_toOver fL) hf.1 _).symm.trans
      (congrArg (eqToHom (image_toOver fL) ≫ ·) hι.symm)
  have : Mono (Hom.toOverHom i) := Over.mono_of_mono_left _
  have : IsMonHom e.hom := isMonHom_of_one_hom e.hom (by
    apply (cancel_mono (Hom.toOverHom i)).mp
    simp only [Category.assoc, he, Hom.one_hom])
  refine ⟨InducedCategory.isoMk (CommGrp.mkIso' e), ?_⟩
  apply Hom.toOverHom_injective
  -- Both isomorphism constructors preserve the underlying forward map.
  exact (Hom.toOverHom_comp _ _).trans he

/-- The image of the extended homomorphism is canonically the extension of the image,
as an abelian subvariety of the extended target. -/
def imageBaseChangeIso (f : A ⟶ B) :
    image (Hom.baseChange f L) ≅ (image f).baseChange L :=
  (imageBaseChangeComparison L f).val

/-- The image comparison respects the inclusions into the extended target. -/
@[reassoc (attr := simp)]
theorem imageBaseChangeIso_hom_imageι (f : A ⟶ B) :
    (imageBaseChangeIso L f).hom ≫ Hom.baseChange (imageι f) L =
      imageι (Hom.baseChange f L) :=
  (imageBaseChangeComparison L f).property

/-- The image comparison respects the maps from the extended source. -/
@[reassoc (attr := simp)]
theorem toImage_imageBaseChangeIso_hom (f : A ⟶ B) :
    toImage (Hom.baseChange f L) ≫ (imageBaseChangeIso L f).hom =
      Hom.baseChange (toImage f) L := by
  apply Hom.ext
  apply (cancel_mono (Hom.toSchemeHom (Hom.baseChange (imageι f) L))).mp
  simp only [← Hom.toSchemeHom_comp, Category.assoc, imageBaseChangeIso_hom_imageι,
    toImage_imageι, ← Hom.baseChange_comp]

end BaseChange

/-- A nonzero homomorphism into an abelian variety whose only abelian subvarieties
are zero and itself is surjective. The zero homomorphism is written as `1`. -/
theorem surjective_of_ne_one_of_dim_eq_zero_or_isIso (f : A ⟶ B) (hf : f ≠ 1)
    (hB : ∀ {D : AbelianVariety K} (i : D ⟶ B), IsClosedImmersion (Hom.toSchemeHom i) →
      D.dim = 0 ∨ IsIso i) : Surjective (Hom.toSchemeHom f) := by
  obtain hz | hi := hB (imageι f) inferInstance
  · have hq : toImage f = 1 := ((isZero_iff_dim_eq_zero (image f)).mpr hz).eq_of_tgt _ _
    exact (hf (by rw [← toImage_imageι f, hq, Hom.one_comp])).elim
  · rw [← toImage_imageι f, Hom.toSchemeHom_comp]
    infer_instance

end TauCeti.AlgebraicGeometry.AbelianVariety
