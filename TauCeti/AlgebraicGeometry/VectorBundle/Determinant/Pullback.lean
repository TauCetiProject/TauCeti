/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.LocallyConstant
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
-- Proof-only: the bodies of the full-subcategory lifts `determinant`, `FixedRank.pullback` and
-- `FiniteLocallyFreeSheaf.pullback` are not exposed.
import all TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import all TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import all TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-!
# Pullback of the determinant of a vector bundle

Let `f : X ⟶ Y` be a morphism of schemes and `E` a finite locally free sheaf of constant rank `r`
on `Y`. The canonical exterior-power comparison
`f^* (⋀ʳ E) ⟶ ⋀ʳ (f^* E)` is an isomorphism
(`AlgebraicGeometry.Scheme.Modules.isIso_pullbackExteriorPowerComparison`). It gives an
isomorphism of invertible sheaves `f^* (det E) ≅ det (f^* E)`, natural in `E`.

These comparisons are coherent: along the identity the comparison is induced by the identity
isomorphism of pullback, and along a composite `f ≫ g` it is the composite of the comparisons
along `g` and `f`, through the composition isomorphisms of pullback of invertible sheaves and of
fixed-rank sheaves.

Without a constant rank, the determinant `det E = ⋀^{rank E} E` is the exterior power in the
locally constant degree `rank E`. Its pullback is compared with `det (f^* E)` through the
exterior-power comparison `f^* (⋀^{rank E} E) ⟶ ⋀^{rank E ∘ f} (f^* E)`, again an isomorphism
(`TauCeti.AlgebraicGeometry.isIso_pullbackLocallyConstantExteriorPowerComparison`), and the
identification `rank (f^* E) = rank E ∘ f` (`FiniteLocallyFreeSheaf.rank_pullback`).

## Main declarations

* `FiniteLocallyFreeSheaf.pullbackDeterminantIso f r`: the natural isomorphism
  `f^* (det E) ≅ det (f^* E)` of invertible sheaves, for `E` of constant rank `r`;
* `FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_id`: compatibility with the identity
  isomorphisms of pullback;
* `FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_comp`: compatibility with the
  composition isomorphisms of pullback;
* `FiniteLocallyFreeSheaf.pullbackDetIso f E`: the isomorphism `f^* (det E) ≅ det (f^* E)` of
  invertible sheaves, for `E` of locally constant rank;
* `FiniteLocallyFreeSheaf.pullbackDetIsoOfIso f e`: for an isomorphism `e : f^* E ≅ E'`, the
  isomorphism `f^* (det E) ≅ det E'`;
* `LineBundleClass.pullback_mk_det f e`: for such an `e`, the pullback of the class of `det E` is
  the class of `det E'`;
* `FiniteLocallyFreeSheaf.pullbackDetIsoDeterminant f E hE`: for `f` landing in the locus where
  `E` has rank `r`, the isomorphism `f^* (det E) ≅ ⋀ʳ (f^* E)`;
* `FiniteLocallyFreeSheaf.pullbackDetIsoDeterminant_naturality`: it carries the pullback of the
  determinant of a morphism of equal-rank bundles to the top exterior power of its pullback, and
  `FiniteLocallyFreeSheaf.pullback_mapIso_detCongr_trans_pullbackDetIsoDeterminant` is its form for
  isomorphisms;
* `InvertibleSheaf.mem_essImage_pullback_iff_mem_essImage_pullback_toFiniteLocallyFree`: a line
  bundle is the pullback of a line bundle if and only if it is the pullback of a vector bundle.

## References

* [R. Hartshorne, *Algebraic Geometry*][hartshorne1977], Chapter II, Exercise 5.16
-/

public section

open CategoryTheory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf

variable {X Y Z : Scheme.{u}}

/-- Pulling back the determinant of a finite locally free sheaf of constant rank `r` is naturally
isomorphic to taking the determinant of its pullback: `f^* (det E) ≅ det (f^* E)`. The forward map
is the canonical exterior-power comparison `f^* (⋀ʳ E) ⟶ ⋀ʳ (f^* E)`. -/
def pullbackDeterminantIso (f : X ⟶ Y) (r : ℕ) :
    determinant Y r ⋙ InvertibleSheaf.pullback f ≅ FixedRank.pullback f ⋙ determinant X r :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _
      (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f r).app E.obj.obj) :))
    -- Both functors act on underlying sheaves by pullback and the `r`-th exterior power, so this is
    -- the naturality of the exterior-power comparison.
    fun φ ↦ ObjectProperty.hom_ext _
      ((Scheme.Modules.pullbackExteriorPowerComparison f r).naturality φ.hom.hom)

/-- On underlying sheaves, the forward map of `pullbackDeterminantIso` is the canonical
exterior-power comparison `f^* (⋀ʳ E) ⟶ ⋀ʳ (f^* E)`. -/
@[simp]
theorem pullbackDeterminantIso_hom_app_hom (f : X ⟶ Y) {r : ℕ} (E : FixedRank Y r) :
    ((pullbackDeterminantIso f r).hom.app E).hom =
      eqToHom (by
          simp only [Functor.comp_obj, InvertibleSheaf.pullback_obj_obj, determinant_obj_obj]
          rfl) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison f r).app E.obj.obj ≫
        eqToHom (by
          simp only [Functor.comp_obj, determinant_obj_obj, FixedRank.pullback_obj_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj]; rfl) :=
  -- Both `eqToHom`s are identities; they only record the object formulas of the lifts.
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- On underlying sheaves, the inverse map of `pullbackDeterminantIso` is the inverse of the
canonical exterior-power comparison `f^* (⋀ʳ E) ⟶ ⋀ʳ (f^* E)`. -/
@[simp]
theorem pullbackDeterminantIso_inv_app_hom (f : X ⟶ Y) {r : ℕ} (E : FixedRank Y r) :
    ((pullbackDeterminantIso f r).inv.app E).hom =
      eqToHom (by
          simp only [Functor.comp_obj, determinant_obj_obj, FixedRank.pullback_obj_obj,
            FiniteLocallyFreeSheaf.pullback_obj_obj]; rfl) ≫
        inv ((Scheme.Modules.pullbackExteriorPowerComparison f r).app E.obj.obj) ≫
        eqToHom (by
          simp only [Functor.comp_obj, InvertibleSheaf.pullback_obj_obj, determinant_obj_obj]
          rfl) :=
  ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The determinant pullback comparison along the identity is induced by the identity
isomorphisms of pullback of fixed-rank sheaves and of invertible sheaves. -/
@[reassoc]
theorem pullbackDeterminantIso_hom_app_id {r : ℕ} (E : FixedRank X r) :
    (pullbackDeterminantIso (𝟙 X) r).hom.app E ≫
        (determinant X r).map ((FixedRank.pullbackId X r).hom.app E) =
      (InvertibleSheaf.pullbackId X).hom.app ((determinant X r).obj E) := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackDeterminantIso_hom_app_hom,
    determinant_map_hom, FixedRank.pullbackId_hom_app_hom, InvertibleSheaf.pullbackId_hom_app_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
  -- On underlying sheaves this is `pullbackExteriorPowerComparison_id`: the remaining `eqToHom`s
  -- transport along the defining equalities of the lifts `determinant`, `FixedRank.pullback` and
  -- `InvertibleSheaf.pullback`, whose bodies are imported above, so they are identities.
  exact pullbackExteriorPowerComparison_id r E.obj.obj

/-- The determinant pullback comparison along a composite `f ≫ g` is the composite of the
comparisons along `g` and along `f`, through the composition isomorphisms of pullback of
fixed-rank sheaves and of invertible sheaves. -/
@[reassoc]
theorem pullbackDeterminantIso_hom_app_comp (f : X ⟶ Y) (g : Y ⟶ Z) {r : ℕ}
    (E : FixedRank Z r) :
    (pullbackDeterminantIso (f ≫ g) r).hom.app E ≫
        (determinant X r).map ((FixedRank.pullbackComp f g).inv.app E) =
      (InvertibleSheaf.pullbackComp f g).inv.app ((determinant Z r).obj E) ≫
        (InvertibleSheaf.pullback f).map ((pullbackDeterminantIso g r).hom.app E) ≫
        (pullbackDeterminantIso f r).hom.app ((FixedRank.pullback g).obj E) := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackDeterminantIso_hom_app_hom,
    determinant_map_hom, FixedRank.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullback_map]
  -- As in `pullbackDeterminantIso_hom_app_id`, the remaining `eqToHom`s are identities, and this is
  -- `pullbackExteriorPowerComparison_comp` on underlying sheaves.
  exact pullbackExteriorPowerComparison_comp f g r E.obj.obj

/-- **Pullback of the determinant in locally constant rank.** For a morphism of schemes
`f : X ⟶ Y` and a finite locally free sheaf `E` on `Y`, the pullback of `det E = ⋀^{rank E} E`
is the determinant of `f^* E`. The forward map is the exterior-power comparison
`f^* (⋀^{rank E} E) ⟶ ⋀^{rank E ∘ f} (f^* E)`,
followed by the identification `rank (f^* E) = rank E ∘ f`. -/
def pullbackDetIso (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (InvertibleSheaf.pullback f).obj (det E) ≅ det ((FiniteLocallyFreeSheaf.pullback f).obj E) :=
  ObjectProperty.isoMk _ <|
    eqToIso (by rw [InvertibleSheaf.pullback_obj_obj, det_obj, Functor.comp_obj]) ≪≫
      asIso ((pullbackLocallyConstantExteriorPowerComparison f E.rank).app E.obj) ≪≫
      eqToIso (by
        rw [det_obj, rank_pullback, FiniteLocallyFreeSheaf.pullback_obj_obj, Functor.comp_obj])

/-- On underlying sheaves, the forward map of `pullbackDetIso` is the exterior-power comparison
`f^* (⋀^{rank E} E) ⟶ ⋀^{rank E ∘ f} (f^* E)`, followed by the identification
`rank (f^* E) = rank E ∘ f`. -/
@[simp]
theorem pullbackDetIso_hom_hom (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullbackDetIso f E).hom.hom =
      eqToHom (by rw [InvertibleSheaf.pullback_obj_obj, det_obj, Functor.comp_obj]) ≫
        (pullbackLocallyConstantExteriorPowerComparison f E.rank).app E.obj ≫
        eqToHom (by
          rw [det_obj, rank_pullback, FiniteLocallyFreeSheaf.pullback_obj_obj, Functor.comp_obj]) :=
  (rfl)

/-- On underlying sheaves, the inverse map of `pullbackDetIso` is the inverse of the
exterior-power comparison `f^* (⋀^{rank E} E) ⟶ ⋀^{rank E ∘ f} (f^* E)`, preceded by the
identification `rank (f^* E) = rank E ∘ f`. -/
@[simp]
theorem pullbackDetIso_inv_hom (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    (pullbackDetIso f E).inv.hom =
      eqToHom (by
          rw [det_obj, rank_pullback, FiniteLocallyFreeSheaf.pullback_obj_obj, Functor.comp_obj]) ≫
        inv ((pullbackLocallyConstantExteriorPowerComparison f E.rank).app E.obj) ≫
        eqToHom (by rw [InvertibleSheaf.pullback_obj_obj, det_obj, Functor.comp_obj]) :=
  (rfl)

/-- Pullback exterior-power naturality, with the degrees on the source and target identified. -/
private theorem pullbackExteriorPower_naturality_of_rank_eq (f : X ⟶ Y)
    {a b : LocallyConstant Y ℕ} {a' b' : LocallyConstant X ℕ}
    (h : a = b) (ha : a' = a.comap f.base.hom) (hb : b' = b.comap f.base.hom)
    {M N : Y.Modules} (φ : M ⟶ N) :
    (Scheme.Modules.pullback f).map ((AlgebraicGeometry.locallyConstantExteriorPower a).map φ ≫
        eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj N) h)) ≫
      (pullbackLocallyConstantExteriorPowerComparison f b).app N ≫
      eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj
        ((Scheme.Modules.pullback f).obj N)) hb.symm) =
    (pullbackLocallyConstantExteriorPowerComparison f a).app M ≫
      eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj
        ((Scheme.Modules.pullback f).obj M)) ha.symm) ≫
      (AlgebraicGeometry.locallyConstantExteriorPower a').map ((Scheme.Modules.pullback f).map φ) ≫
      eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj
        ((Scheme.Modules.pullback f).obj N)) (ha.trans ((congrArg
          (fun r : LocallyConstant Y ℕ ↦ r.comap f.base.hom) h).trans hb.symm))) := by
  subst b a' b'
  simpa only [Functor.comp_map, Functor.map_id, eqToHom_refl, Category.id_comp,
    Category.comp_id] using
    (pullbackLocallyConstantExteriorPowerComparison f a).naturality φ

private theorem pullbackDet_obj (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) :
    ((InvertibleSheaf.pullback f).obj E.det).obj =
      (Scheme.Modules.pullback f).obj
        ((AlgebraicGeometry.locallyConstantExteriorPower E.rank).obj E.obj) :=
  (InvertibleSheaf.pullback_obj_obj f E.det).trans
    (congrArg (Scheme.Modules.pullback f).obj (det_obj E))

private theorem detPullback_obj (f : X ⟶ Y) (F : FiniteLocallyFreeSheaf Y) :
    (AlgebraicGeometry.locallyConstantExteriorPower ((pullback f).obj F).rank).obj
      ((Scheme.Modules.pullback f).obj F.obj) = ((pullback f).obj F).det.obj :=
  (congrArg (AlgebraicGeometry.locallyConstantExteriorPower ((pullback f).obj F).rank).obj
    (pullback_obj_obj f F).symm).trans (det_obj ((pullback f).obj F)).symm

private theorem pullbackDetMap_comp_comparison (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) (h : E.rank = F.rank) :
    ((InvertibleSheaf.pullback f).map (detMap φ h)).hom ≫ (pullbackDetIso f F).hom.hom =
      eqToHom (pullbackDet_obj f E) ≫
        ((Scheme.Modules.pullback f).map
          ((AlgebraicGeometry.locallyConstantExteriorPower E.rank).map φ.hom ≫
            eqToHom (congrArg
              (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj F.obj) h)) ≫
          (pullbackLocallyConstantExteriorPowerComparison f F.rank).app F.obj ≫
          eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj
          ((Scheme.Modules.pullback f).obj F.obj)) (rank_pullback f F).symm)) ≫
        eqToHom (detPullback_obj f F) := by
  simp only [InvertibleSheaf.pullback_map, detMap_hom, pullbackDetIso_hom_hom,
    Category.assoc, Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]

private theorem comparison_comp_pullbackDetMap (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) (h : E.rank = F.rank) :
    (pullbackDetIso f E).hom.hom ≫ (detMap ((FiniteLocallyFreeSheaf.pullback f).map φ)
        ((rank_pullback f E).trans ((congrArg
          (fun r : LocallyConstant Y ℕ ↦ r.comap f.base.hom) h).trans
          (rank_pullback f F).symm))).hom =
      eqToHom (pullbackDet_obj f E) ≫
        ((pullbackLocallyConstantExteriorPowerComparison f E.rank).app E.obj ≫
          eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj
            ((Scheme.Modules.pullback f).obj E.obj)) (rank_pullback f E).symm) ≫
          (AlgebraicGeometry.locallyConstantExteriorPower ((pullback f).obj E).rank).map
            ((Scheme.Modules.pullback f).map φ.hom) ≫
          eqToHom (congrArg (fun r ↦ (AlgebraicGeometry.locallyConstantExteriorPower r).obj
            ((Scheme.Modules.pullback f).obj F.obj)) ((rank_pullback f E).trans
              ((congrArg (fun r : LocallyConstant Y ℕ ↦ r.comap f.base.hom) h).trans
                (rank_pullback f F).symm)))) ≫ eqToHom (detPullback_obj f F) := by
  simp only [pullbackDetIso_hom_hom, detMap_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    Category.assoc, Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_trans]

/-- The determinant comparison for pullback is natural for maps of equal-rank bundles. -/
@[reassoc]
theorem pullbackDetIso_naturality (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) (h : E.rank = F.rank) :
    (InvertibleSheaf.pullback f).map (detMap φ h) ≫ (pullbackDetIso f F).hom =
      (pullbackDetIso f E).hom ≫ detMap ((FiniteLocallyFreeSheaf.pullback f).map φ)
        ((rank_pullback f E).trans ((congrArg
          (fun r : LocallyConstant Y ℕ ↦ r.comap f.base.hom) h).trans
          (rank_pullback f F).symm)) := by
  apply ObjectProperty.hom_ext
  have hs := congrArg (fun k ↦ eqToHom (pullbackDet_obj f E) ≫ k ≫ eqToHom (detPullback_obj f F))
    (pullbackExteriorPower_naturality_of_rank_eq f h (rank_pullback f E) (rank_pullback f F) φ.hom)
  exact (pullbackDetMap_comp_comparison f φ h).trans
    (hs.trans (comparison_comp_pullbackDetMap f φ h).symm)

/-- The determinant of an isomorphism `e : f^* E ≅ E'` of finite locally free sheaves, as an
isomorphism `f^* (det E) ≅ det E'`: the comparison `pullbackDetIso` followed by the determinant
congruence of `e`. -/
def pullbackDetIsoOfIso (f : X ⟶ Y) {E : FiniteLocallyFreeSheaf Y} {E' : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ E') :
    (InvertibleSheaf.pullback f).obj (det E) ≅ det E' :=
  pullbackDetIso f E ≪≫ detCongr e

/-- `pullbackDetIsoOfIso f e` is the comparison `pullbackDetIso` followed by the determinant of
`e`. -/
lemma pullbackDetIsoOfIso_def (f : X ⟶ Y) {E : FiniteLocallyFreeSheaf Y}
    {E' : FiniteLocallyFreeSheaf X} (e : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ E') :
    pullbackDetIsoOfIso f e = pullbackDetIso f E ≪≫ detCongr e :=
  (rfl)

/-- **The determinant over a locus of constant rank.** For a morphism `f : X ⟶ Y` such that `E` has
rank `r` at every point of the image of `f`, the pullback of `det E` is the top exterior power
`⋀ʳ (f^* E)`: the comparison `pullbackDetIso` of the pulled-back determinant with `det (f^* E)`,
followed by `detIsoDeterminant` for the fixed-rank pullback `pullbackFixedRank f E hE`. For the
inclusion of an open `U` on which `E` has constant rank `r`, this is `(det E)|_U ≅ ⋀ʳ (E|_U)`. -/
def pullbackDetIsoDeterminant (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) {r : ℕ}
    (hE : ∀ x, E.rank (f x) = r) :
    (InvertibleSheaf.pullback f).obj (det E) ≅ (determinant X r).obj (pullbackFixedRank f E hE) :=
  pullbackDetIso f E ≪≫ eqToIso (congrArg det (pullbackFixedRank_obj f E hE).symm) ≪≫
    detIsoDeterminant (pullbackFixedRank f E hE)

/-- The forward map of `pullbackDetIsoDeterminant` is the comparison `pullbackDetIso` followed,
through `pullbackFixedRank_obj`, by `detIsoDeterminant`. -/
theorem pullbackDetIsoDeterminant_hom (f : X ⟶ Y) (E : FiniteLocallyFreeSheaf Y) {r : ℕ}
    (hE : ∀ x, E.rank (f x) = r) :
    (pullbackDetIsoDeterminant f E hE).hom =
      (pullbackDetIso f E).hom ≫ eqToHom (congrArg det (pullbackFixedRank_obj f E hE).symm) ≫
        (detIsoDeterminant (pullbackFixedRank f E hE)).hom :=
  (rfl)

/-- **Naturality of the determinant over a locus of constant rank.** For a morphism `φ : E ⟶ F` of
finite locally free sheaves of equal rank, both of rank `r` at every point of the image of
`f : X ⟶ Y`, the identifications `f^* (det E) ≅ ⋀ʳ (f^* E)` and `f^* (det F) ≅ ⋀ʳ (f^* F)` of
`pullbackDetIsoDeterminant` carry the pullback of `det φ` to `⋀ʳ (f^* φ)`, the top exterior power of
`pullbackFixedRankMap f φ hE hF`. -/
@[reassoc]
theorem pullbackDetIsoDeterminant_naturality (f : X ⟶ Y) {E F : FiniteLocallyFreeSheaf Y}
    (φ : E ⟶ F) (h : E.rank = F.rank) {r : ℕ} (hE : ∀ x, E.rank (f x) = r)
    (hF : ∀ x, F.rank (f x) = r) :
    (InvertibleSheaf.pullback f).map (detMap φ h) ≫ (pullbackDetIsoDeterminant f F hF).hom =
      (pullbackDetIsoDeterminant f E hE).hom ≫
        (determinant X r).map (pullbackFixedRankMap f φ hE hF) := by
  rw [pullbackDetIsoDeterminant_hom, pullbackDetIsoDeterminant_hom,
    pullbackDetIso_naturality_assoc, Category.assoc, Category.assoc,
    ← detIsoDeterminant_naturality]
  refine congrArg ((pullbackDetIso f E).hom ≫ ·) ?_
  rw [← detMap_eqToHom (pullbackFixedRank_obj f F hF).symm,
    ← detMap_eqToHom (pullbackFixedRank_obj f E hE).symm, ← detMap_comp_assoc, ← detMap_comp_assoc]
  -- The underlying module of `pullbackFixedRank f E hE` is by definition the module pullback of
  -- `E`, as is that of `(pullback f).obj E`, so all transports are identities.
  have hφ : (pullback f).map φ ≫ eqToHom (pullbackFixedRank_obj f F hF).symm =
      eqToHom (pullbackFixedRank_obj f E hE).symm ≫ (pullbackFixedRankMap f φ hE hF).hom := by
    ext1
    exact (pullbackFixedRankMap_hom_hom f φ hE hF).symm
  simp only [hφ]

/-- `pullbackDetIsoDeterminant_naturality` for an isomorphism `e : E ≅ F`, as an equality of
isomorphisms: the identifications `f^* (det E) ≅ ⋀ʳ (f^* E)` and `f^* (det F) ≅ ⋀ʳ (f^* F)` carry
the pullback of `detCongr e` to `⋀ʳ` of `pullbackFixedRankIso f e hE hF`. -/
theorem pullback_mapIso_detCongr_trans_pullbackDetIsoDeterminant (f : X ⟶ Y)
    {E F : FiniteLocallyFreeSheaf Y} (e : E ≅ F) {r : ℕ} (hE : ∀ x, E.rank (f x) = r)
    (hF : ∀ x, F.rank (f x) = r) :
    (InvertibleSheaf.pullback f).mapIso (detCongr e) ≪≫ pullbackDetIsoDeterminant f F hF =
      pullbackDetIsoDeterminant f E hE ≪≫
        (determinant X r).mapIso (pullbackFixedRankIso f e hE hF) :=
  Iso.ext <| by
    rw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_hom,
      pullbackFixedRankIso_hom, detCongr_hom_eq_detMap]
    exact pullbackDetIsoDeterminant_naturality f e.hom _ hE hF

end FiniteLocallyFreeSheaf

/-- **Pullback of determinant classes.** If the finite locally free sheaf `E'` is isomorphic to the
pullback `f^* E`, then the class of `det E'` is the pullback of the class of `det E`. -/
theorem LineBundleClass.pullback_mk_det {X Y : Scheme.{u}} (f : X ⟶ Y)
    {E : FiniteLocallyFreeSheaf Y} {E' : FiniteLocallyFreeSheaf X}
    (e : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ E') :
    LineBundleClass.pullback f (.mk E.det) = .mk E'.det := by
  rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (FiniteLocallyFreeSheaf.pullbackDetIsoOfIso f e)⟩

namespace InvertibleSheaf

variable {X Y : Scheme.{u}} {f : X ⟶ Y}

/-- For any morphism `f : X ⟶ Y`, an invertible sheaf on `X` is the pullback of an invertible sheaf
on `Y` as soon as it is the pullback of a finite locally free sheaf `F`, namely of the determinant
of `F`. So a criterion for finite locally free sheaves to be pullbacks applies to line bundles. -/
theorem mem_essImage_pullback_iff_mem_essImage_pullback_toFiniteLocallyFree
    {L : InvertibleSheaf X} :
    (pullback f).essImage L ↔
      (FiniteLocallyFreeSheaf.pullback f).essImage ((toFiniteLocallyFree X).obj L) := by
  constructor
  · rintro ⟨N, ⟨e⟩⟩
    exact ⟨_, ⟨pullbackToFiniteLocallyFreeIso f N ≪≫ (toFiniteLocallyFree X).mapIso e⟩⟩
  · rintro ⟨F, ⟨e⟩⟩
    exact ⟨F.det, ⟨FiniteLocallyFreeSheaf.pullbackDetIsoOfIso f e ≪≫ detToFiniteLocallyFreeIso L⟩⟩

end InvertibleSheaf

end

end AlgebraicGeometry

end TauCeti
