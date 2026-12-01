/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import TauCeti.AlgebraicGeometry.Sites.Small

/-!
# Sections on a disjoint open cover of an étale scheme

For any sheaf on the small étale site, restriction along a disjoint open cover exhibits
the sections on the covered object as the product of the sections on the pieces.
The overlaps of distinct pieces are empty, so the compatibility conditions impose no
relations. This is the product of sections used for the strict-henselization fibre in
[Stacks Project, Proposition 59.55.2](https://stacks.math.columbia.edu/tag/03QP).

## Main declarations

* `AlgebraicGeometry.Scheme.Etale.isLimitSheafSectionsDisjointCover`: evaluation over a
  disjoint monomorphic étale cover is a product in the functor category on sheaves.
* `AlgebraicGeometry.Scheme.Etale.sheafSectionsDisjointCoverIso`: the natural restriction
  isomorphism to a chosen product.
* `AlgebraicGeometry.Scheme.Etale.isLimitSheafSectionsSigma` and
  `AlgebraicGeometry.Scheme.Etale.isLimitSheafSectionsSpecPi`: the coproduct and
  finite product ring cases.
* `AlgebraicGeometry.Scheme.Etale.isColimitSigma`: the disjoint union `Etale.sigma V` of a small
  family of étale `X`-schemes is their coproduct in the small étale site.
* `AlgebraicGeometry.Scheme.Etale.isLimitSectionsSigma`: restriction to the pieces of
  `Etale.sigma V` exhibits the sections of any sheaf as a product.
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme.Etale

universe u

variable {X : Scheme.{u}} {A : Type*} [Category* A]

private theorem disjointCover_compatible {ι : Type*} {U : X.Etale} {V : ι → X.Etale}
    (f : ∀ i, V i ⟶ U) [∀ i, Mono (f i).left]
    (h : Pairwise fun i j ↦ Disjoint (Set.range (f i).left) (Set.range (f j).left))
    (F : Sheaf (smallEtaleTopology X) A) {B : A} (s : ∀ i, B ⟶ F.obj.obj (op (V i)))
    {W : X.Etale} {i j : ι} (a : W ⟶ V i) (b : W ⟶ V j) (e : a ≫ f i = b ≫ f j) :
    s i ≫ F.obj.map a.op = s j ≫ F.obj.map b.op := by
  have e' : a.left ≫ (f i).left = b.left ≫ (f j).left :=
    congrArg (fun k : W ⟶ U ↦ k.left) e
  by_cases he : i = j
  · subst j
    have : a = b := MorphismProperty.Over.Hom.ext ((cancel_mono _).mp e')
    rw [this]
  · have : IsEmpty W.left := ⟨fun w ↦
      (Set.disjoint_left.mp (h he)) ⟨a.left w, rfl⟩
        ⟨b.left w, (congrArg (fun k : W.left ⟶ U.left ↦ k w) e').symm⟩⟩
    exact (F.isTerminalOfBotCover W (Scheme.bot_mem_smallGrothendieckTopology W)).hom_ext _ _

/-- Restriction to the pieces of a disjoint open cover in the small étale site
is a product cone for any sheaf of objects of `A`. -/
def isLimitSectionsDisjointCover {ι : Type*} {U : X.Etale} {V : ι → X.Etale}
    (f : ∀ i, V i ⟶ U) [∀ i, Mono (f i).left]
    (hcover : ⋃ i, Set.range (f i).left = Set.univ)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (Set.range (f i).left) (Set.range (f j).left))
    (F : Sheaf (smallEtaleTopology X) A) :
    IsLimit (Fan.mk (F.obj.obj (op U)) fun i ↦ F.obj.map (f i).op) := by
  have hf := (ofArrows_mem_smallEtaleTopology_iff f).2 hcover
  let glue (s : Fan (fun i ↦ F.obj.obj (op (V i)))) :=
    F.property.amalgamateOfArrows f hf s.proj
      (fun {_ _ _} a b e ↦ disjointCover_compatible f hdisjoint F s.proj a b e)
  refine Fan.IsLimit.mk _ glue (fun s i ↦ ?_) (fun s m hm ↦ ?_)
  · exact F.property.amalgamateOfArrows_map f hf s.proj _ i
  · exact F.property.hom_ext_ofArrows f hf fun i ↦
      (hm i).trans (F.property.amalgamateOfArrows_map f hf s.proj _ i).symm

/-- The restriction maps of a disjoint open cover exhibit evaluation at the covered
object as the product of the evaluation functors at the pieces. -/
def isLimitSheafSectionsDisjointCover {ι : Type*} {U : X.Etale} {V : ι → X.Etale}
    (f : ∀ i, V i ⟶ U) [∀ i, Mono (f i).left]
    (hcover : ⋃ i, Set.range (f i).left = Set.univ)
    (hdisjoint : Pairwise fun i j ↦ Disjoint (Set.range (f i).left) (Set.range (f j).left)) :
    IsLimit (Fan.mk ((sheafSections (smallEtaleTopology X) A).obj (op U))
      fun i ↦ (sheafSections (smallEtaleTopology X) A).map (f i).op) := by
  refine evaluationJointlyReflectsLimits _ fun F ↦ ?_
  refine (Fan.isLimitMapConeEquiv ((CategoryTheory.evaluation _ A).obj F) _ _).symm ?_
  exact isLimitSectionsDisjointCover f hcover hdisjoint F

section Product

variable {ι : Type*} {U : X.Etale} {V : ι → X.Etale}
  (f : ∀ i, V i ⟶ U) [∀ i, Mono (f i).left]
  (hcover : ⋃ i, Set.range (f i).left = Set.univ)
  (hdisjoint : Pairwise fun i j ↦ Disjoint (Set.range (f i).left) (Set.range (f j).left))
  [HasProduct (fun i ↦ (sheafSections (smallEtaleTopology X) A).obj (op (V i)))]

/-- The sections over a disjoint open cover are the product of the section functors
on its pieces, naturally in the sheaf. -/
def sheafSectionsDisjointCoverIso :
    (sheafSections (smallEtaleTopology X) A).obj (op U) ≅
      ∏ᶜ (fun i ↦ (sheafSections (smallEtaleTopology X) A).obj (op (V i))) :=
  (isLimitSheafSectionsDisjointCover f hcover hdisjoint).conePointUniqueUpToIso (limit.isLimit _)

/-- Each projection of the product comparison restricts to the corresponding piece. -/
@[reassoc (attr := simp)]
theorem sheafSectionsDisjointCoverIso_hom_π (i : ι) :
    (sheafSectionsDisjointCoverIso f hcover hdisjoint).hom ≫ Pi.π _ i =
      (sheafSections (smallEtaleTopology X) A).map (f i).op :=
  (isLimitSheafSectionsDisjointCover f hcover hdisjoint).conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) (Discrete.mk i)

end Product

section Coproduct

variable {ι : Type*} [Small.{u} ι] (Y : ι → Scheme.{u})

/-- A coproduct component, viewed as a morphism to the terminal object of the small
étale site of the coproduct. -/
def sigmaInclusion (i : ι) : Etale.mk (Sigma.ι Y i) ⟶ Etale.mk (𝟙 (∐ Y)) :=
  MorphismProperty.Over.homMk (Sigma.ι Y i) (Category.comp_id _)

/-- The underlying scheme map of a coproduct component is its inclusion. -/
@[simp]
theorem sigmaInclusion_left (i : ι) : (sigmaInclusion Y i).left = Sigma.ι Y i :=
  (rfl)

/-- The global sections functor of a disjoint union of schemes is the product of the
small étale section functors on its components. -/
def isLimitSheafSectionsSigma :
    IsLimit (Fan.mk ((sheafSections (smallEtaleTopology (∐ Y)) A).obj (op (Etale.mk (𝟙 _))))
      fun i ↦ (sheafSections (smallEtaleTopology (∐ Y)) A).map (sigmaInclusion Y i).op) := by
  have (i : ι) : Mono (sigmaInclusion Y i).left :=
    (sigmaInclusion_left Y i).symm ▸ inferInstanceAs (Mono (Sigma.ι Y i))
  apply isLimitSheafSectionsDisjointCover
  · ext x
    rw [Set.mem_iUnion]
    exact iff_true_intro ((sigmaOpenCover Y).exists_eq x)
  · intro i j hij
    -- The site-arrow inclusions have the same underlying maps as the coproduct inclusions.
    change Disjoint (Set.range (Sigma.ι Y i)) (Set.range (Sigma.ι Y j))
    simpa only [Scheme.Hom.coe_opensRange] using
      (TopologicalSpace.Opens.coe_disjoint).mpr
        (AlgebraicGeometry.disjoint_opensRange_sigmaι Y i j hij)

end Coproduct

section ProductRing

variable {ι : Type u} (R : ι → CommRingCat.{u})

/-- The inclusion of a component into the spectrum of a product ring is an arrow of the
small étale site. -/
def specPiInclusion (i : ι) :
    Etale.mk (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (R ·) i))) ⟶
      Etale.mk (𝟙 (Spec (.of (∀ j, R j)))) :=
  MorphismProperty.Over.homMk _ (Category.comp_id _)

/-- The underlying morphism of a product-ring component is the spectrum of the projection. -/
@[simp]
theorem specPiInclusion_left (i : ι) :
    (specPiInclusion R i).left = Spec.map (CommRingCat.ofHom (Pi.evalRingHom (R ·) i)) :=
  (rfl)

/-- Evaluation at the spectrum of a finite product of rings is the product of the
evaluation functors at the component spectra. -/
def isLimitSheafSectionsSpecPi [Finite ι] :
    IsLimit (Fan.mk ((sheafSections (smallEtaleTopology (Spec (.of (∀ j, R j)))) A).obj
      (op (Etale.mk (𝟙 _)))) fun i ↦ (sheafSections _ A).map (specPiInclusion R i).op) := by
  let f (i : ι) := Spec.map (CommRingCat.ofHom (Pi.evalRingHom (R ·) i))
  have hf (i : ι) : Mono (f i) := by
    dsimp only [f]
    rw [← ι_sigmaSpec]
    infer_instance
  have (i : ι) : Mono (specPiInclusion R i).left :=
    (specPiInclusion_left R i).symm ▸ hf i
  have hι (i : ι) (x : Spec (R i)) : f i x = sigmaSpec R (Sigma.ι (fun i ↦ Spec (R i)) i x) := by
    rw [← Scheme.Hom.comp_apply]
    exact congrArg (fun g : Spec (R i) ⟶ Spec (.of (∀ j, R j)) ↦ g x) (ι_sigmaSpec R i).symm
  have hbij : Function.Bijective (sigmaSpec R) := ConcreteCategory.bijective_of_isIso _
  have hcover : ⋃ i, Set.range (f i) = Set.univ := by
    ext x
    rw [Set.mem_iUnion]
    obtain ⟨z, rfl⟩ := hbij.surjective x
    obtain ⟨i, y, rfl⟩ := (sigmaOpenCover (fun i ↦ Spec (R i))).exists_eq z
    exact iff_true_intro ⟨i, y, hι i y⟩
  have hdisjoint : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j)) := by
    intro i j hij
    have hImage (k : ι) : sigmaSpec R '' Set.range (Sigma.ι (fun i ↦ Spec (R i)) k) =
        Set.range (f k) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun x ↦ (hι k x).symm)
    rw [← hImage i, ← hImage j]
    apply Set.disjoint_image_of_injective hbij.injective
    simpa only [Scheme.Hom.coe_opensRange] using
      (TopologicalSpace.Opens.coe_disjoint).mpr
        (AlgebraicGeometry.disjoint_opensRange_sigmaι (fun k ↦ Spec (R k)) i j hij)
  apply isLimitSheafSectionsDisjointCover
  · -- The underlying map of each site arrow is the spectrum of its ring projection.
    change (⋃ i, Set.range (f i)) = Set.univ
    exact hcover
  · -- The same underlying maps compute disjointness of the component images.
    change Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))
    exact hdisjoint

end ProductRing

section EtaleCoproduct

variable {ι : Type*} [Small.{u} ι] (V : ι → X.Etale)

/-- The coproduct of a small family of objects of the small étale site: the disjoint union of
the underlying schemes, étale over `X`. -/
def sigma : X.Etale :=
  Etale.mk (Sigma.desc fun i ↦ (V i).hom)

/-- The underlying scheme of the disjoint union is isomorphic to the coproduct of the underlying
schemes. -/
def sigmaLeftIso : (sigma V).left ≅ ∐ fun i ↦ (V i).left :=
  Iso.refl _

/-- Under `sigmaLeftIso`, the structure map of the disjoint union is induced by the structure maps
of the pieces. -/
@[simp]
theorem sigma_hom : (sigma V).hom = (sigmaLeftIso V).hom ≫ Sigma.desc fun i ↦ (V i).hom :=
  (rfl)

/-- The inclusion of a piece into the disjoint union in the small étale site. -/
def sigmaι (i : ι) : V i ⟶ sigma V :=
  MorphismProperty.Over.homMk (Sigma.ι (fun j ↦ (V j).left) i) (Sigma.ι_comp_desc _ i)

/-- Under `sigmaLeftIso`, the underlying scheme map of a disjoint-union inclusion is the coproduct
inclusion. -/
@[simp]
theorem sigmaι_left (i : ι) :
    (sigmaι V i).left = Sigma.ι (fun j ↦ (V j).left) i ≫ (sigmaLeftIso V).inv :=
  (rfl)

/-- The morphism out of the disjoint union induced by morphisms out of its pieces. -/
def sigmaDesc {U : X.Etale} (f : ∀ i, V i ⟶ U) : sigma V ⟶ U :=
  MorphismProperty.Over.homMk (Sigma.desc fun i ↦ (f i).left)
    (Sigma.hom_ext _ _ fun i ↦ (Sigma.ι_comp_desc_assoc _ i U.hom).trans
      ((MorphismProperty.Over.w (f i)).trans (Sigma.ι_comp_desc (fun j ↦ (V j).hom) i).symm))

/-- Under `sigmaLeftIso`, the underlying scheme map of `sigmaDesc` is the induced map out of the
coproduct. -/
@[simp]
theorem sigmaDesc_left {U : X.Etale} (f : ∀ i, V i ⟶ U) :
    (sigmaDesc V f).left = (sigmaLeftIso V).hom ≫ Sigma.desc fun i ↦ (f i).left :=
  (rfl)

/-- The induced map out of the disjoint union restricts to the given map on each piece. -/
@[reassoc (attr := simp)]
theorem sigmaι_sigmaDesc {U : X.Etale} (f : ∀ i, V i ⟶ U) (i : ι) :
    sigmaι V i ≫ sigmaDesc V f = f i :=
  MorphismProperty.Over.Hom.ext (Sigma.ι_comp_desc _ i)

/-- Two maps out of the disjoint union agree if they agree on every piece. -/
@[ext]
theorem sigma_hom_ext {U : X.Etale} {g h : sigma V ⟶ U}
    (H : ∀ i, sigmaι V i ≫ g = sigmaι V i ≫ h) : g = h :=
  MorphismProperty.Over.Hom.ext <| Sigma.hom_ext _ _ fun i ↦
    -- The underlying map of `sigmaι V i` is `Sigma.ι` by `sigmaι_left`.
    (MorphismProperty.Comma.comp_left (sigmaι V i) g).symm.trans <|
      (congrArg (fun φ ↦ φ.left) (H i)).trans (MorphismProperty.Comma.comp_left (sigmaι V i) h)

/-- The disjoint union with its inclusions is a coproduct in the small étale site. -/
def isColimitSigma : IsColimit (Cofan.mk (sigma V) (sigmaι V)) :=
  Cofan.IsColimit.mk _ (fun s ↦ sigmaDesc V s.inj) (fun s i ↦ sigmaι_sigmaDesc V s.inj i)
    fun s m hm ↦ sigma_hom_ext V fun i ↦ by rw [sigmaι_sigmaDesc, ← hm i, cofan_mk_inj]

/-- A finite disjoint union of affine étale `X`-schemes is affine. -/
instance isAffine_sigma_left [Finite ι] [∀ i, IsAffine (V i).left] :
    IsAffine (sigma V).left :=
  IsAffine.of_isIso (sigmaLeftIso V).hom

/-- The induced map out of the disjoint union is surjective when the pieces cover the target. -/
theorem surjective_sigmaDesc_left {U : X.Etale} (f : ∀ i, V i ⟶ U)
    (hcover : ⋃ i, Set.range (f i).left = Set.univ) : Surjective (sigmaDesc V f).left :=
  Surjective.sigmaDesc_of_union_range_eq_univ hcover

/-- Restriction to the pieces of a disjoint union in the small étale site exhibits the sections
of a sheaf as the product of its sections on the pieces. -/
def isLimitSectionsSigma (G : Sheaf (smallEtaleTopology X) A) :
    IsLimit (Fan.mk (G.obj.obj (op (sigma V))) fun i ↦ G.obj.map (sigmaι V i).op) := by
  let W (i : ι) := (V i).left
  let e := sigmaLeftIso V
  have hrange (i : ι) : Set.range (sigmaι V i).left = e.inv '' Set.range (Sigma.ι W i) := by
    rw [sigmaι_left, ← Set.range_comp]
    exact congrArg Set.range (funext fun x ↦ Scheme.Hom.comp_apply _ _ x)
  have (i : ι) : Mono (sigmaι V i).left := by
    rw [sigmaι_left]
    infer_instance
  apply isLimitSectionsDisjointCover
  · ext z
    rw [Set.mem_iUnion]
    obtain ⟨i, y, hy⟩ := (sigmaOpenCover W).exists_eq (e.hom z)
    exact iff_true_intro
      ⟨i, (hrange i).symm.subset ⟨e.hom z, ⟨y, hy⟩, Scheme.hom_inv_apply e z⟩⟩
  · intro i j hij
    rw [hrange, hrange]
    apply Set.disjoint_image_of_injective (Function.LeftInverse.injective (Scheme.inv_hom_apply e))
    simpa only [Scheme.Hom.coe_opensRange] using
      (TopologicalSpace.Opens.coe_disjoint).mpr
        (AlgebraicGeometry.disjoint_opensRange_sigmaι W i j hij)

end EtaleCoproduct

end AlgebraicGeometry.Scheme.Etale
