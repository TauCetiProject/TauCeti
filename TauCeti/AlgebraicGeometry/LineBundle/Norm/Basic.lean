/-
Copyright (c) 2026 Axel Delaval. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Fibers.Finite
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-!
# The norm line of a finite locally free morphism

For a finite locally free morphism `f : X ⟶ Y`, the norm of an invertible sheaf `L` is
`det(f_* L) ⊗ det(f_* 𝒪_X)ᵛ`. The two determinants use the locally constant ranks of the direct
images, so the construction also applies when the degree varies across connected components.

## References

* [Stacks Project, Tag 0BD2](https://stacks.math.columbia.edu/tag/0BD2)
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]

namespace InvertibleSheaf

private abbrev pushforwardDet (L : InvertibleSheaf X) : InvertibleSheaf Y :=
  FiniteLocallyFreeSheaf.det
    ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L))

private def pushforwardDetCongr {L M : InvertibleSheaf X} (e : L ≅ M) :
    pushforwardDet f L ≅ pushforwardDet f M :=
  FiniteLocallyFreeSheaf.detCongr
    ((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).mapIso e)

/-- The norm line of `L` along the finite locally free morphism `f`. -/
def norm (L : InvertibleSheaf X) : InvertibleSheaf Y :=
  tensorProduct (pushforwardDet f L) (dual (pushforwardDet f (trivial X)))

/-- The norm of the trivial line bundle is canonically trivial. -/
def normTrivialIso : norm f (trivial X) ≅ trivial Y :=
  tensorDualIso _

/-- Tensoring the norm line with `det(f_* 𝒪_X)` recovers `det(f_* L)`. -/
def normDetIso (L : InvertibleSheaf X) :
    tensorProduct (norm f L) (FiniteLocallyFreeSheaf.det ((FiniteLocallyFreeSheaf.pushforward f).obj
      ((toFiniteLocallyFree X).obj (trivial X)))) ≅
      FiniteLocallyFreeSheaf.det ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj L)) :=
  let D := pushforwardDet f (trivial X)
  tensorProductAssoc _ _ _ ≪≫
    tensorProductCongrRight (tensorProductComm (dual D) D ≪≫ tensorDualIso D) ≪≫
    tensorTrivialRightIso _

private def pushforwardPullbackIso {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (FiniteLocallyFreeSheaf.pullback g).obj
        ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)) ≅
      (FiniteLocallyFreeSheaf.pushforward f').obj
        ((toFiniteLocallyFree X').obj ((pullback g').obj L)) := by
  letI : L.obj.IsQuasicoherent := ((toQuasicoherent X).obj L).property
  have := Scheme.Modules.isIso_pushforwardBaseChange_app_of_isAffineHom H L.obj
  apply ObjectProperty.isoMk _
  exact eqToIso (by
    rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pushforward_obj_obj]
    rfl) ≪≫
    asIso ((Scheme.Modules.pushforwardBaseChange H.toCommSq).app L.obj) ≪≫
    eqToIso (by
      rw [FiniteLocallyFreeSheaf.pushforward_obj_obj]
      apply congrArg ((Scheme.Modules.pushforward f').obj)
      exact (pullback_obj_obj g' L).symm)

private def pushforwardDetPullbackIso {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (pullback g).obj (pushforwardDet f L) ≅ pushforwardDet f' ((pullback g').obj L) :=
  FiniteLocallyFreeSheaf.pullbackDetIso g _ ≪≫
    FiniteLocallyFreeSheaf.detCongr (pushforwardPullbackIso f H L)

/-- The norm line commutes with arbitrary base change via the pullback comparisons for
determinants, direct images along finite morphisms, and duals. -/
def normBaseChangeIso {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (L : InvertibleSheaf X) :
    (pullback g).obj (norm f L) ≅ norm f' ((pullback g').obj L) :=
  let D := pushforwardDet f (trivial X)
  let e := pushforwardDetPullbackIso f H (trivial X) ≪≫
    pushforwardDetCongr f' (pullbackTrivialIso g')
  pullbackTensorProductIso g (pushforwardDet f L) (dual D) ≪≫
    tensorProductCongrLeft (pushforwardDetPullbackIso f H L) ≪≫
    tensorProductCongrRight (pullbackDualIso g D ≪≫ dualCongr e)

private def pushforwardDetIdIso (L : InvertibleSheaf X) : pushforwardDet (𝟙 X) L ≅ L :=
  let E := (toFixedRankOne X).obj L
  FiniteLocallyFreeSheaf.detCongr
    ((FiniteLocallyFreeSheaf.pushforwardId X).app ((toFiniteLocallyFree X).obj L)) ≪≫
    eqToIso (congrArg FiniteLocallyFreeSheaf.det (toFixedRankOne_obj_obj X L).symm) ≪≫
    FiniteLocallyFreeSheaf.detIsoDeterminant E ≪≫
    ObjectProperty.isoMk _ (eqToIso rfl ≪≫
      (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso
        ((FiniteLocallyFreeSheaf.determinantOneIso X).app E) ≪≫
      eqToIso (congrArg (·.obj) (toFixedRankOne_obj_obj X L)))

/-- The ranks of the direct images of an invertible sheaf and the trivial line bundle along a
finite locally free morphism agree, since both bundles are trivial on each finite residue fibre. -/
theorem rank_pushforward_eq_rank_pushforward_trivial (L : InvertibleSheaf X) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)).rank =
      ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank := by
  ext y
  let g := Y.fromSpecResidueField y
  let f' := f.fiberToSpecResidueField y
  let g' := f.fiberι y
  let H : IsPullback g' f' f g := IsPullback.of_hasPullback f g
  have := f.isArtinianScheme_fiber_of_isFinite_fiberToSpecResidueField y
  let L' := (pullback g').obj L
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp
    (LineBundleClass.eq_one_of_discreteTopology (LineBundleClass.mk L'))
  let e' : L' ≅ (pullback g').obj (trivial X) := ObjectProperty.isoMk _
    (e ≪≫ (trivialObjIsoUnit _).symm) ≪≫ (pullbackTrivialIso g').symm
  let h := pushforwardPullbackIso f H L ≪≫
    (toFiniteLocallyFree _ ⋙ FiniteLocallyFreeSheaf.pushforward f').mapIso e' ≪≫
    (pushforwardPullbackIso f H (trivial X)).symm
  have heq := FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((Scheme.Modules.isFiniteLocallyFree _).ι.mapIso h)
  let z : Spec (.of (Y.residueField y)) := IsLocalRing.closedPoint _
  have hp := congrArg (fun r : LocallyConstant _ ℕ ↦ r z) heq
  have hr (E : FiniteLocallyFreeSheaf Y) :
      ((FiniteLocallyFreeSheaf.pullback g).obj E).rank z = E.rank y :=
    (FiniteLocallyFreeSheaf.rank_pullback_apply g E z).trans
      (congrArg E.rank (Y.fromSpecResidueField_apply y z))
  exact (hr _).symm.trans (hp.trans (hr _))

private def pushforwardDetRankIso (L : InvertibleSheaf X) :
    (pushforwardDet f L).obj ≅
      (locallyConstantExteriorPower ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank).obj
          ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)).obj :=
  eqToIso (FiniteLocallyFreeSheaf.det_obj _) ≪≫
    eqToIso (congrArg (fun r ↦ (locallyConstantExteriorPower r).obj _)
      (rank_pushforward_eq_rank_pushforward_trivial f L))

private def pushforwardDetMap {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    pushforwardDet f L ⟶ pushforwardDet f M :=
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  ObjectProperty.homMk ((pushforwardDetRankIso f L).hom ≫
    (locallyConstantExteriorPower (F.obj (trivial X)).rank).map (F.map φ).hom ≫
    (pushforwardDetRankIso f M).inv)

private theorem pushforwardDetMap_id (L : InvertibleSheaf X) :
    pushforwardDetMap f (𝟙 L) = 𝟙 (pushforwardDet f L) := by
  ext1
  simp [pushforwardDetMap]

private theorem pushforwardDetMap_comp {L M N : InvertibleSheaf X} (φ : L ⟶ M) (ψ : M ⟶ N) :
    pushforwardDetMap f (φ ≫ ψ) = pushforwardDetMap f φ ≫ pushforwardDetMap f ψ := by
  ext1
  simp [pushforwardDetMap]

private def pushforwardDetFixedExteriorPowerIso (L : InvertibleSheaf X) {n : ℕ}
    (hn : ∀ y, ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank y = n) :
    (pushforwardDet f L).obj ≅ (SheafOfModules.exteriorPower Y.sheaf n).obj
      ((FiniteLocallyFreeSheaf.pushforward f).obj ((toFiniteLocallyFree X).obj L)).obj :=
  pushforwardDetRankIso f L ≪≫
    (locallyConstantExteriorPowerIso _ hn).app _

private theorem pushforwardDetFixedExteriorPowerIso_naturality {L M : InvertibleSheaf X}
    (φ : L ⟶ M) {n : ℕ}
    (hn : ∀ y, ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank y = n) :
    (pushforwardDetMap f φ).hom ≫ (pushforwardDetFixedExteriorPowerIso f M hn).hom =
      (pushforwardDetFixedExteriorPowerIso f L hn).hom ≫
        (SheafOfModules.exteriorPower Y.sheaf n).map
          (((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ).hom) := by
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let e := locallyConstantExteriorPowerIso (F.obj (trivial X)).rank hn
  -- Expose the common-degree transport and its inverse in the composite.
  change ((pushforwardDetRankIso f L).hom ≫
      (locallyConstantExteriorPower (F.obj (trivial X)).rank).map (F.map φ).hom ≫
      (pushforwardDetRankIso f M).inv) ≫
      ((pushforwardDetRankIso f M).hom ≫ e.hom.app (F.obj M).obj) =
    ((pushforwardDetRankIso f L).hom ≫ e.hom.app (F.obj L).obj) ≫
      (SheafOfModules.exteriorPower Y.sheaf n).map (F.map φ).hom
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact (congrArg ((pushforwardDetRankIso f L).hom ≫ ·) (e.hom.naturality (F.map φ).hom)).trans
    (Category.assoc _ _ _).symm

private def pushforwardDetSectionsEquiv (L : InvertibleSheaf X) {U : Y.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (hn : ∀ y,
      ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank y = n) :
    Γ((pushforwardDet f L).obj, U) ≃ₗ[Γ(Y, U)]
      ⋀[Γ(Y, U)]^n Γ(((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj L)).obj, U) := by
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let E : FiniteLocallyFreeSheaf Y := F.obj L
  exact (((Scheme.Modules.sectionsFunctor U).mapIso
    (pushforwardDetFixedExteriorPowerIso f L hn)).toLinearEquiv).trans
    (E.obj.exteriorPowerSectionsEquiv hU n).symm

private theorem pushforwardDetSectionsEquiv_naturality {L M : InvertibleSheaf X}
    (φ : L ⟶ M) {U : Y.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (hn : ∀ y, ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).rank y = n)
    (s : Γ((pushforwardDet f L).obj, U)) :
    pushforwardDetSectionsEquiv f M hU hn ((pushforwardDetMap f φ).hom.app U s) =
      ModuleCat.exteriorPower.map ((Scheme.Modules.sectionsFunctor U).map
        (((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ).hom)) n
        (pushforwardDetSectionsEquiv f L hU hn s) := by
  let F := toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f
  let E : FiniteLocallyFreeSheaf Y := F.obj L
  let G : FiniteLocallyFreeSheaf Y := F.obj M
  let S := Scheme.Modules.sectionsFunctor U
  let ψ := (F.map φ).hom
  let eL := pushforwardDetFixedExteriorPowerIso f L hn
  let eM := pushforwardDetFixedExteriorPowerIso f M hn
  let t := pushforwardDetSectionsEquiv f L hU hn s
  apply (G.obj.exteriorPowerSectionsEquiv hU n).injective
  have h : S.map (pushforwardDetMap f φ).hom ≫ S.map eM.hom =
      S.map eL.hom ≫ S.map ((SheafOfModules.exteriorPower Y.sheaf n).map ψ) := by
    erw [← S.map_comp (pushforwardDetMap f φ).hom eM.hom,
      ← S.map_comp eL.hom ((SheafOfModules.exteriorPower Y.sheaf n).map ψ)]
    exact congrArg S.map (pushforwardDetFixedExteriorPowerIso_naturality f φ hn)
  have ht : E.obj.exteriorPowerSectionsEquiv hU n t = S.map eL.hom s := by
    -- The determinant comparison uses the inverse of the exterior-power sections equivalence.
    change (E.obj.exteriorPowerSectionsEquiv hU n)
      ((E.obj.exteriorPowerSectionsEquiv hU n).symm (S.map eL.hom s)) = _
    exact LinearEquiv.apply_symm_apply _ _
  have h' := congrArg (fun k ↦ k t) (E.obj.exteriorPowerSections_naturality ψ U n)
  -- Unfold the composite comparison so the inverse cancels before evaluating naturality.
  change (G.obj.exteriorPowerSectionsEquiv hU n)
    ((G.obj.exteriorPowerSectionsEquiv hU n).symm
      (S.map eM.hom (S.map (pushforwardDetMap f φ).hom s))) =
    G.obj.exteriorPowerSectionsEquiv hU n (ModuleCat.exteriorPower.map (S.map ψ) n t)
  rw [LinearEquiv.apply_symm_apply]
  calc
    _ = S.map ((SheafOfModules.exteriorPower Y.sheaf n).map ψ) (S.map eL.hom s) :=
      ConcreteCategory.congr_hom h s
    _ = _ := by
      erw [← ht, E.obj.exteriorPowerSectionsEquiv_apply hU n t,
        G.obj.exteriorPowerSectionsEquiv_apply hU n (ModuleCat.exteriorPower.map (S.map ψ) n t)]
      exact h'.symm

private def normTensorIso (L : InvertibleSheaf X) : norm f L ≅
    pushforwardDet f L ⊗ dual (pushforwardDet f (trivial X)) :=
  tensorProductIsoTensor _ _

/-- A morphism of line bundles induces a morphism of their norm lines. -/
def normMap {L M : InvertibleSheaf X} (φ : L ⟶ M) : norm f L ⟶ norm f M :=
  let D := dual (pushforwardDet f (trivial X))
  (normTensorIso f L).hom ≫ (pushforwardDetMap f φ ⊗ₘ 𝟙 D) ≫ (normTensorIso f M).inv

/-- The norm map sends identity morphisms to identities. -/
@[simp] theorem normMap_id (L : InvertibleSheaf X) : normMap f (𝟙 L) = 𝟙 (norm f L) := by
  simp only [normMap, pushforwardDetMap_id, id_tensorHom_id, Category.id_comp, Iso.hom_inv_id]

/-- The norm map preserves composition of line-bundle morphisms. -/
@[simp] theorem normMap_comp {L M N : InvertibleSheaf X} (φ : L ⟶ M) (ψ : M ⟶ N) :
    normMap f (φ ≫ ψ) = normMap f φ ≫ normMap f ψ := by
  simp only [normMap, pushforwardDetMap_comp, Category.assoc, Iso.inv_hom_id_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id]

/-- The determinant norm as a functor on invertible sheaves. -/
def normFunctor : InvertibleSheaf X ⥤ InvertibleSheaf Y where
  obj := norm f
  map := normMap f
  map_id := normMap_id f
  map_comp := normMap_comp f

/-- The determinant norm functor sends an invertible sheaf to its norm line. -/
@[simp] theorem normFunctor_obj (L : InvertibleSheaf X) :
    (normFunctor f).obj L = norm f L := by
  unfold normFunctor
  rfl

/-- The determinant norm functor sends a morphism to the induced norm map. -/
@[simp] theorem normFunctor_map {L M : InvertibleSheaf X} (φ : L ⟶ M) :
    (normFunctor f).map φ =
      eqToHom (normFunctor_obj f L) ≫ normMap f φ ≫ eqToHom (normFunctor_obj f M).symm := by
  let eL : norm f L = norm f L := normFunctor_obj f L
  let eM : norm f M = norm f M := (normFunctor_obj f M).symm
  -- Both transports are reflexive after evaluating the functor on its objects.
  change normMap f φ = eqToHom eL ≫ normMap f φ ≫ eqToHom eM
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The norm of a global section of `L`, viewed as a section of the norm line. Its defining
morphism is the determinant of the direct image of `𝒪_X ⟶ L`, tensored with
the dual of `det(f_* 𝒪_X)`. -/
def sectionNorm (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) : Γ((norm f L).obj, ⊤) :=
  let φ : trivial X ⟶ L := ObjectProperty.homMk
    ((trivialObjIsoUnit X).hom ≫ L.obj.unitHomEquivTop.symm s)
  (norm f L).obj.unitHomEquivTop <|
    (trivialObjIsoUnit Y).inv ≫ (normTrivialIso f).inv.hom ≫ (normMap f φ).hom

/-- The section norm is the morphism induced by applying the norm and the unit trivialization
to the morphism from the trivial line representing the section. -/
theorem sectionNorm_def (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    let φ : trivial X ⟶ L := ObjectProperty.homMk
      ((trivialObjIsoUnit X).hom ≫ L.obj.unitHomEquivTop.symm s)
    sectionNorm f L s = (norm f L).obj.unitHomEquivTop
      ((trivialObjIsoUnit Y).inv ≫ (normTrivialIso f).inv.hom ≫ (normMap f φ).hom) := by
  unfold sectionNorm
  rfl

private def normDetHomEquiv (L : InvertibleSheaf X) :
    ((pushforwardDet f (trivial X)).obj ⟶ (pushforwardDet f L).obj) ≃ Γ((norm f L).obj, ⊤) :=
  let D := pushforwardDet f (trivial X)
  let A := (SheafOfModules.isInvertible Y).ι
  let a := (trivialObjIsoUnit Y).symm ≪≫ A.mapIso (normTrivialIso f).symm ≪≫
    A.mapIso (normTensorIso f (trivial X))
  let b := A.mapIso (normTensorIso f L).symm
  let H : (tensorRight D.dual.obj).FullyFaithful :=
    tensorRightDualEquivalence_functor D ▸ D.tensorRightDualEquivalence.fullyFaithfulFunctor
  H.homEquiv.trans <|
    a.symm.homCongr b |>.trans (norm f L).obj.unitHomEquivTop

private theorem normDetHomEquiv_pushforwardDetMap (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤)) :
    let φ : trivial X ⟶ L := ObjectProperty.homMk
      ((trivialObjIsoUnit X).hom ≫ L.obj.unitHomEquivTop.symm s)
    normDetHomEquiv f L (pushforwardDetMap f φ).hom = sectionNorm f L s := by
  let φ : trivial X ⟶ L := ObjectProperty.homMk
    ((trivialObjIsoUnit X).hom ≫ L.obj.unitHomEquivTop.symm s)
  let D := (pushforwardDet f (trivial X)).dual
  let b := (normTensorIso f (trivial X)).hom
  let c := (normTensorIso f L).inv
  let a := (trivialObjIsoUnit Y).inv
  let e := (normTrivialIso f).inv.hom
  let h := pushforwardDetMap f φ
  have hn : normMap f φ = b ≫ (h ▷ D) ≫ c := by
    unfold normMap
    exact congrArg (fun k ↦ b ≫ k ≫ c) (tensorHom_id h D)
  have hs : sectionNorm f L s =
      (norm f L).obj.unitHomEquivTop (a ≫ e ≫ b.hom ≫ (h.hom ▷ D.obj) ≫ c.hom) :=
    congrArg (fun k : norm f (trivial X) ⟶ norm f L ↦
      (norm f L).obj.unitHomEquivTop (a ≫ e ≫ k.hom)) hn
  -- The Hom equivalence composes the unit and tensor identifications before evaluating.
  change (norm f L).obj.unitHomEquivTop
    ((a ≫ e ≫ b.hom) ≫ (h.hom ▷ D.obj) ≫ c.hom) = sectionNorm f L s
  erw [Category.assoc a (e ≫ b.hom), Category.assoc e b.hom]
  exact hs.symm

private theorem pushforwardTrivialRankEq {n : ℕ} (hn : ∀ y, f.finrank y = n) (y : Y) :
    ((FiniteLocallyFreeSheaf.pushforward f).obj
      ((toFiniteLocallyFree X).obj (trivial X))).rank y = n := by
  let e := (toFiniteLocallyFree X).mapIso (trivialIsoTensorUnit X) ≪≫
    (Functor.Monoidal.εIso (toFiniteLocallyFree X)).symm
  have h := FiniteLocallyFreeSheaf.rank_eq_of_iso ((Scheme.Modules.isFiniteLocallyFree Y).ι.mapIso
    ((FiniteLocallyFreeSheaf.pushforward f).mapIso e))
  exact (congrArg (fun r : LocallyConstant Y ℕ ↦ r y) h).trans
    ((FiniteLocallyFreeSheaf.rank_pushforward_unit_apply f y).trans (hn y))

/-- On an affine base where `f` has constant degree `n`, sections of the norm line are linear
maps between the top exterior powers of the sections of the two direct images. -/
def normSectionsEquiv [IsAffine Y] (L : InvertibleSheaf X) {n : ℕ}
    (hn : ∀ y, f.finrank y = n) :
    Γ((norm f L).obj, ⊤) ≃
      ((⋀[Γ(Y, ⊤)]^n Γ(((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj (trivial X))).obj, ⊤)) →ₗ[Γ(Y, ⊤)]
       ⋀[Γ(Y, ⊤)]^n Γ(((FiniteLocallyFreeSheaf.pushforward f).obj
        ((toFiniteLocallyFree X).obj L)).obj, ⊤)) :=
  let hr := pushforwardTrivialRankEq f hn
  (normDetHomEquiv f L).symm.trans <|
    (QuasicoherentSheaf.affineSectionsHomEquiv
      (pushforwardDet f (trivial X)).obj (pushforwardDet f L).obj).trans <|
      (LinearEquiv.arrowCongr (pushforwardDetSectionsEquiv f (trivial X) (isAffineOpen_top Y) hr)
        (pushforwardDetSectionsEquiv f L (isAffineOpen_top Y) hr)).toEquiv

/-- In the affine description of the norm line, a section norm is the exterior power of the
map on global sections induced by the section. -/
theorem normSectionsEquiv_sectionNorm [IsAffine Y] (L : InvertibleSheaf X)
    (s : Γ(L.obj, ⊤)) {n : ℕ} (hn : ∀ y, f.finrank y = n) :
    let φ : trivial X ⟶ L := ObjectProperty.homMk
      ((trivialObjIsoUnit X).hom ≫ L.obj.unitHomEquivTop.symm s)
    normSectionsEquiv f L hn (sectionNorm f L s) = exteriorPower.map n
      ((Scheme.Modules.sectionsFunctor ⊤).map
        (((toFiniteLocallyFree X ⋙ FiniteLocallyFreeSheaf.pushforward f).map φ).hom)).hom := by
  let φ : trivial X ⟶ L := ObjectProperty.homMk
    ((trivialObjIsoUnit X).hom ≫ L.obj.unitHomEquivTop.symm s)
  let hY := isAffineOpen_top Y
  let hr := pushforwardTrivialRankEq f hn
  let e := pushforwardDetSectionsEquiv f (trivial X) hY hr
  -- Name the unit-to-bundle morphism in the theorem statement and its determinant formula.
  change normSectionsEquiv f L hn (sectionNorm f L s) = exteriorPower.map n _
  have h := normDetHomEquiv_pushforwardDetMap f L s
  change normDetHomEquiv f L (pushforwardDetMap f φ).hom = sectionNorm f L s at h
  rw [← h]
  simp only [normSectionsEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    QuasicoherentSheaf.affineSectionsHomEquiv_apply]
  apply LinearMap.ext
  intro x
  -- Conjugation of the section map is application between the two exterior-power comparisons.
  change pushforwardDetSectionsEquiv f L hY hr ((pushforwardDetMap f φ).hom.app ⊤ (e.symm x)) =
    ModuleCat.exteriorPower.map _ n x
  rw [pushforwardDetSectionsEquiv_naturality f φ hY hr]
  exact congrArg (ModuleCat.exteriorPower.map _ n) (e.apply_symm_apply x)

/-- A nowhere vanishing section has a nowhere vanishing norm. -/
theorem nonvanishingLocus_sectionNorm_eq_top (L : InvertibleSheaf X) (s : Γ(L.obj, ⊤))
    (hs : L.obj.nonvanishingLocus s = ⊤) :
    (norm f L).obj.nonvanishingLocus (sectionNorm f L s) = ⊤ := by
  have hu := TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (L.obj.sectionsEquivTop.symm s)
    fun W ↦ by
      rw [PresheafOfModules.sections.eval, Scheme.Modules.sectionsEquivTop_symm_val]
      exact (Scheme.Modules.le_nonvanishingLocus_iff s (𝟙 ⊤)).mp hs.ge W.unop W.unop.leTop
  have hc : L.obj.unitHomEquivTop.symm s =
      L.obj.unitHomEquiv.symm (L.obj.sectionsEquivTop.symm s) := by
    apply L.obj.unitHomEquivTop.injective
    rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_eq_sectionsEquivTop,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hIso : IsIso (L.obj.unitHomEquivTop.symm s) := hc ▸ hu
  let φ : trivial X ≅ L := ObjectProperty.isoMk _
    (trivialObjIsoUnit X ≪≫ @asIso X.Modules _ _ _ (L.obj.unitHomEquivTop.symm s) hIso)
  let e : SheafOfModules.unit Y.ringCatSheaf ≅ (norm f L).obj :=
    (trivialObjIsoUnit Y).symm ≪≫
    (SheafOfModules.isInvertible Y).ι.mapIso ((normTrivialIso f).symm ≪≫ (normFunctor f).mapIso φ)
  let one : Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤) := (1 : Γ(Y, ⊤))
  have he : sectionNorm f L s = Scheme.Modules.Hom.app e.hom ⊤ one := by
    rw [sectionNorm_def, Scheme.Modules.unitHomEquivTop_apply]
    rfl
  exact (congrArg (norm f L).obj.nonvanishingLocus he).trans
    ((Scheme.Modules.nonvanishingLocus_hom_app e one).trans
      ((Scheme.Modules.nonvanishingLocus_unit (1 : Γ(Y, ⊤))).trans
        (Y.basicOpen_of_isUnit isUnit_one)))

end InvertibleSheaf

/-- The norm of a line-bundle class along a finite locally free morphism. -/
def lineBundleNorm : LineBundleClass X → LineBundleClass Y :=
  LineBundleClass.lift (LineBundleClass.mk ∘ InvertibleSheaf.norm f) fun _ _ ⟨e⟩ ↦
    LineBundleClass.mk_eq_mk_iff.mpr
      ⟨(SheafOfModules.isInvertible Y).ι.mapIso
        ((InvertibleSheaf.normFunctor f).mapIso (ObjectProperty.isoMk _ e))⟩

/-- The norm of a represented class is represented by its norm line. -/
@[simp] theorem lineBundleNorm_mk (L : InvertibleSheaf X) :
    lineBundleNorm f (LineBundleClass.mk L) = LineBundleClass.mk (InvertibleSheaf.norm f L) :=
  LineBundleClass.lift_mk L

/-- The norm of the identity class is the identity class. -/
@[simp] theorem lineBundleNorm_one : lineBundleNorm f 1 = 1 := by
  rw [← LineBundleClass.mk_trivial (X := X), lineBundleNorm_mk,
    ← LineBundleClass.mk_trivial (X := Y), LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y).ι.mapIso (InvertibleSheaf.normTrivialIso f)⟩

/-- The class of the norm line is the quotient of the two determinant classes. -/
theorem lineBundleNorm_det (L : InvertibleSheaf X) :
    lineBundleNorm f (LineBundleClass.mk L) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((InvertibleSheaf.toFiniteLocallyFree X).obj L))) /
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det ((FiniteLocallyFreeSheaf.pushforward f).obj
        ((InvertibleSheaf.toFiniteLocallyFree X).obj (InvertibleSheaf.trivial X)))) := by
  rw [lineBundleNorm_mk, InvertibleSheaf.norm, LineBundleClass.mk_tensorProduct, div_eq_mul_inv,
    LineBundleClass.inv_mk]

/-- The norm along the identity is the identity on line-bundle classes. -/
@[simp] theorem lineBundleNorm_id (c : LineBundleClass X) : lineBundleNorm (𝟙 X) c = c := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [lineBundleNorm_det]
  have h (M : InvertibleSheaf X) : LineBundleClass.mk
      (FiniteLocallyFreeSheaf.det ((FiniteLocallyFreeSheaf.pushforward (𝟙 X)).obj
        ((InvertibleSheaf.toFiniteLocallyFree X).obj M))) = LineBundleClass.mk M :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨(SheafOfModules.isInvertible X).ι.mapIso
      (InvertibleSheaf.pushforwardDetIdIso M)⟩
  rw [h, h, LineBundleClass.mk_trivial, div_one]

/-- The norm of a line-bundle class commutes with arbitrary base change. -/
theorem lineBundleNorm_baseChange {X' Y' : Scheme.{u}}
    {f' : X' ⟶ Y'} {g : Y' ⟶ Y} {g' : X' ⟶ X} (H : IsPullback g' f' f g)
    [IsFinite f'] [Flat f'] [LocallyOfFinitePresentation f'] (c : LineBundleClass X) :
    LineBundleClass.pullback g (lineBundleNorm f c) =
      lineBundleNorm f' (LineBundleClass.pullback g' c) := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [lineBundleNorm_mk, LineBundleClass.pullback_mk, LineBundleClass.pullback_mk,
    lineBundleNorm_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y').ι.mapIso (InvertibleSheaf.normBaseChangeIso f H L)⟩

end

end TauCeti.AlgebraicGeometry
