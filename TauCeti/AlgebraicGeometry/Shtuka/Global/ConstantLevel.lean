/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Shtuka.Global.Level
public import TauCeti.AlgebraicGeometry.Stack.VectorBundle.Level

/-!
# Level structures on constant shtukas

Let `X` be a scheme over a finite field `k`, and let `i : N ⟶ X` be a morphism, in the applications
the inclusion of a finite subscheme of a curve. A full level structure along `N` on a vector bundle
`V` of rank `n` on `X` is a trivialization `i^* V ≅ 𝒪_N^n`. It defines a full level structure on the
constant shtuka of `V` over any base `S`, for legs which avoid `N`. Over a connected `Spec Ω` every
level structure on the constant shtuka arises from exactly one level structure on `V`, compatibly
with the action of `GL_n(Γ(N, 𝒪_N))`: a trivialization over `Spec Ω × N` that commutes with the
Frobenius is defined over `N`.

Let `X` be proper and `Ω` a separably closed extension of `k`. Shtukas without legs over `Spec Ω`
are constant, by Lang's theorem (`TauCeti.AlgebraicGeometry.GlobalShtuka.isEquivalence_ofBundle`).
So the groupoid of shtukas without legs with full level structure along `N` is the groupoid of
vector bundles on `X` with full level structure along `N`, that is, the groupoid of `k`-points of
the stack `Bun_{n,N}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.GlobalShtuka.ofBundleRestrictLevel`: the restriction to `N` of a
  constant shtuka is constant;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.ofBundle`: the level structure on a
  constant shtuka defined by a level structure on the bundle, with its trivializations
  (`trivialization_ofBundle_hom`), its restriction to a smaller level (`restrict_ofBundle`), its
  naturality in the bundle (`ofBundle_mapIso_trans`) and its equivariance (`ofBundle_smul`);
* `TauCeti.AlgebraicGeometry.GlobalShtuka.LevelStructure.ofBundleEquiv`: over a connected `Spec Ω`
  this is a bijection;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.WithLevel.isEquivalence_ofBundle`: over a separably closed
  field, for `X` proper and without legs, shtukas with level structure are equivalent to vector
  bundles on `X` with level structure;
* `TauCeti.AlgebraicGeometry.GlobalShtuka.levelStackPointsEquivalence`: they are equivalent to the
  `k`-points of `TauCeti.AlgebraicGeometry.vectorBundleLevelStack`, the point defined by a bundle
  on `X` with level structure corresponding to its constant shtuka
  (`objEquivOfIsIsoInverseCompLevelStackPointsEquivalenceFunctor`).

## References

* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), Definition 2.1 and §8.
* S. Lang, *Algebraic groups over finite fields*, Amer. J. Math. 78 (1956), 555–563.
-/

public section

open CategoryTheory Limits Matrix

universe w u

namespace TauCeti.AlgebraicGeometry.GlobalShtuka

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme
open FiniteLocallyFreeSheaf (FixedRank pullbackFreeIso
  pullback_map_pullbackCompIsoOfCommSq_comp_pullbackFreeIso_hom_of_comp_eq)

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] {a : ℕ}
  {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))} {I : Type w} [Fintype I] {m : ℕ}
  {ha : Nat.card k = p ^ a} {c : I → Fin m} {n : ℕ} {x : I → (S ⟶ Over.mk f)}
  {N N' : Over (Spec (.of k))} {i : N ⟶ Over.mk f}

/-- **Restricting a constant shtuka to `N`** gives the constant shtuka of the restricted bundle. -/
def ofBundleRestrictLevel (h : LegsAvoid c x i) :
    ofBundle ha c n x ⋙ restrictLevel i h ≅
      FixedRank.pullback i.left ⋙ ofBundle ha (PEmpty.elim : PEmpty.{1} → Fin m) n
        (PEmpty.elim : PEmpty.{1} → (S ⟶ Over.mk N.hom)) :=
  ofBundlePullback _ _ _ (levelMap_commSq S i)

@[simp] theorem ofBundleRestrictLevel_hom_app_hom_hom_app (h : LegsAvoid c x i)
    (V : FixedRank X n) (j : Fin (m + 1)) :
    ((ofBundleRestrictLevel (ha := ha) h).hom.app V).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (levelMap_commSq S i)).hom.app V.obj :=
  ofBundlePullback_hom_app_hom_hom_app _ _ _ (levelMap_commSq S i) V j

@[simp] theorem ofBundleRestrictLevel_inv_app_hom_hom_app (h : LegsAvoid c x i)
    (V : FixedRank X n) (j : Fin (m + 1)) :
    ((ofBundleRestrictLevel (ha := ha) h).inv.app V).hom.hom.app j =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (levelMap_commSq S i)).inv.app V.obj :=
  ofBundlePullback_inv_app_hom_hom_app _ _ _ (levelMap_commSq S i) V j

namespace LevelStructure

/-- **The level structure on a constant shtuka** defined by a level structure on the bundle. -/
def ofBundle (h : LegsAvoid c x i) {V : FixedRank X n}
    (φ : (FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) :
    LevelStructure h ((GlobalShtuka.ofBundle ha c n x).obj V) :=
  (ofBundleRestrictLevel h).app V ≪≫ (GlobalShtuka.ofBundle ha _ n _).mapIso φ ≪≫
    ofBundleFreeIso ha _ n _

@[simp] theorem trivialization_ofBundle_hom (h : LegsAvoid c x i) {V : FixedRank X n}
    (φ : (FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) (j : Fin (m + 1)) :
    (trivialization (ofBundle (ha := ha) h φ) j).hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (levelMap_commSq S i)).hom.app V.obj ≫
        (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom N.hom)).map φ.hom.hom ≫
          (pullbackFreeIso (pullback.snd S.hom N.hom) _).hom := by
  rw [trivialization_hom, ofBundle, Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    comp_hom_hom_app, comp_hom_hom_app, ofBundleRestrictLevel_hom_app_hom_hom_app,
    ofBundle_map_hom_hom_app, ofBundleFreeIso_hom_hom_hom_app]
  -- The two sides are composed at the bundles of the restricted shtukas and at pullbacks of `V` and
  -- of `𝒪^n`, which agree by definition.
  rfl

/-- The inverse form of `trivialization_ofBundle_hom`. -/
@[simp] theorem trivialization_ofBundle_inv (h : LegsAvoid c x i) {V : FixedRank X n}
    (φ : (FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) (j : Fin (m + 1)) :
    (trivialization (ofBundle (ha := ha) h φ) j).inv =
      (pullbackFreeIso (pullback.snd S.hom N.hom) _).inv ≫
        (FiniteLocallyFreeSheaf.pullback (pullback.snd S.hom N.hom)).map φ.inv.hom ≫
          (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (levelMap_commSq S i)).inv.app V.obj := by
  rw [trivialization_inv, ofBundle, Iso.trans_inv, Iso.trans_inv, Category.assoc, Iso.app_inv,
    Functor.mapIso_inv, comp_hom_hom_app, comp_hom_hom_app,
    ofBundleRestrictLevel_inv_app_hom_hom_app, ofBundle_map_hom_hom_app,
    ofBundleFreeIso_inv_hom_hom_app]
  -- As in `trivialization_ofBundle_hom`.
  rfl

/-- The level structure on a constant shtuka is natural in the bundle: transporting `φ` along an
isomorphism `e` of bundles transports the level structure along the isomorphism of constant shtukas
defined by `e`. -/
@[simp] theorem ofBundle_mapIso_trans (h : LegsAvoid c x i) {V W : FixedRank X n} (e : V ≅ W)
    (φ : (FixedRank.pullback i.left).obj W ≅ FixedRank.free N.left n) :
    ofBundle (ha := ha) h ((FixedRank.pullback i.left).mapIso e ≪≫ φ) =
      (restrictLevel i h).mapIso ((GlobalShtuka.ofBundle ha c n x).mapIso e) ≪≫ ofBundle h φ := by
  have hn := (ofBundleRestrictLevel (ha := ha) h).hom.naturality e.hom
  simp only [Functor.comp_map] at hn
  refine Iso.ext ?_
  simp only [ofBundle, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, reassoc_of% hn]

/-- Restricting to `N'` the level structure on a constant shtuka defined by a level structure `φ` on
the bundle gives the level structure defined by the restriction of `φ`. -/
@[simp] theorem restrict_ofBundle (h : LegsAvoid c x i) {V : FixedRank X n}
    (φ : (FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) (u : N' ⟶ N)
    {i' : N' ⟶ Over.mk f} (hu : u ≫ i = i') (h' : LegsAvoid c x i') :
    (ofBundle (ha := ha) h φ).restrict u hu h' =
      ofBundle h' (eqToIso (congrArg (fun q ↦ (FixedRank.pullback q.left).obj V) hu.symm) ≪≫
        ((FixedRank.pullbackComp u.left i.left).app V).symm ≪≫
          (FixedRank.pullback u.left).mapIso φ ≪≫ FixedRank.pullbackFreeIso n u.left) := by
  refine ext_of_trivialization 0 (Iso.ext ?_)
  have hV := FixedRank.eqToHom_comp_pullbackComp_inv_app_hom (congrArg Over.Hom.left hu) V
  rw [ObjectProperty.FullSubcategory.comp_hom] at hV
  have hφ : (eqToIso (congrArg (fun q ↦ (FixedRank.pullback q.left).obj V) hu.symm) ≪≫
      ((FixedRank.pullbackComp u.left i.left).app V).symm ≪≫
        (FixedRank.pullback u.left).mapIso φ ≪≫ FixedRank.pullbackFreeIso n u.left).hom.hom =
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfEq (congrArg Over.Hom.left hu)).inv.app V.obj ≫
        (FiniteLocallyFreeSheaf.pullback u.left).map φ.hom.hom ≫
          (pullbackFreeIso u.left _).hom := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Iso.app_inv,
      ← Category.assoc, ObjectProperty.FullSubcategory.comp_hom,
      ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, hV,
      Functor.mapIso_hom, FixedRank.pullbackFreeIso_hom_hom]
    -- The pullback of a morphism of sheaves of fixed rank is that of the underlying one, by
    -- definition.
    rfl
  rw [trivialization_restrict_hom, trivialization_ofBundle_hom, trivialization_ofBundle_hom, hφ]
  exact pullback_map_pullbackCompIsoOfCommSq_comp_pullbackFreeIso_hom_of_comp_eq
    (levelMap_commSq S i) (levelMap_commSq S i') (levelMap_commSq (f := N.hom) S u)
    (levelMap_comp hu) (congrArg Over.Hom.left hu) φ.hom.hom

section Connected

variable {Ω : Type u} [CommRing Ω] [Algebra k Ω] [ConnectedSpace (PrimeSpectrum Ω)]
  {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)}

/-- **Level structures on a constant shtuka are level structures on the bundle.** Let `Ω` be a
`k`-algebra with connected spectrum. A level structure along `N` on the constant shtuka over
`Spec Ω` of a bundle `V` on `X` comes from a unique trivialization of the restriction of `V` to `N`:
the trivializations over `Spec Ω × N` that commute with the Frobenius are defined over `N`. -/
def ofBundleEquiv (h : LegsAvoid c y i) (V : FixedRank X n) :
    ((FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) ≃
      LevelStructure h ((GlobalShtuka.ofBundle ha c n y).obj V) :=
  have : Nonempty (Over.mk (Spec.algebraMap k Ω)).left :=
    inferInstanceAs (Nonempty (PrimeSpectrum Ω))
  (Functor.FullyFaithful.ofFullyFaithful (GlobalShtuka.ofBundle ha
    (PEmpty.elim : PEmpty.{1} → Fin m) n
    (PEmpty.elim : PEmpty.{1} → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk N.hom)))).isoEquiv.trans
      (((ofBundleRestrictLevel h).app V).symm.isoCongr (ofBundleFreeIso ha _ n _))

@[simp] theorem ofBundleEquiv_apply (h : LegsAvoid c y i) {V : FixedRank X n}
    (φ : (FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) :
    ofBundleEquiv (ha := ha) h V φ = ofBundle h φ := (rfl)

@[simp] theorem ofBundleEquiv_symm_ofBundle (h : LegsAvoid c y i) {V : FixedRank X n}
    (φ : (FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) :
    (ofBundleEquiv (ha := ha) h V).symm (ofBundle h φ) = φ := by
  rw [← ofBundleEquiv_apply, Equiv.symm_apply_apply]

@[simp] theorem ofBundle_ofBundleEquiv_symm (h : LegsAvoid c y i) {V : FixedRank X n}
    (ψ : LevelStructure h ((GlobalShtuka.ofBundle ha c n y).obj V)) :
    ofBundle h ((ofBundleEquiv h V).symm ψ) = ψ := by
  rw [← ofBundleEquiv_apply, Equiv.apply_symm_apply]

/-- The level structure on a constant shtuka defined by a level structure on the bundle is
equivariant for the action of `GL_n(Γ(N, 𝒪_N))`. -/
@[simp] theorem ofBundle_smul (h : LegsAvoid c y i) {V : FixedRank X n}
    (A : GL (Fin n) Γ(N.left, ⊤))
    (φ : (FixedRank.pullback i.left).obj V ≅ FixedRank.free N.left n) :
    ofBundle (ha := ha) h (FixedRank.generalLinearGroupMulEquivAutFree N.left n A • φ) =
      levelGroupMulEquiv m ha n N Ω A • ofBundle h φ := by
  refine ext_of_trivialization 0 (Iso.ext ?_)
  rw [trivialization_smul_hom, trivialization_ofBundle_hom, trivialization_ofBundle_hom,
    Aut.smul_iso_hom, ObjectProperty.FullSubcategory.comp_hom,
    FixedRank.generalLinearGroupMulEquivAutFree_apply_asIso_hom_hom]
  have hA (ψ : (FiniteLocallyFreeSheaf.pullback i.left).obj V.obj ⟶
      FiniteLocallyFreeSheaf.free N.left (ULift.{u} (Fin n))) :
      (FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (levelMap_commSq _ i)).hom.app V.obj ≫
          (FiniteLocallyFreeSheaf.pullback _).map (ψ ≫ FiniteLocallyFreeSheaf.freeMatrixHom
            (A.val.submatrix ULift.down ULift.down)) ≫ (pullbackFreeIso _ _).hom =
        ((FiniteLocallyFreeSheaf.pullbackCompIsoOfCommSq (levelMap_commSq _ i)).hom.app V.obj ≫
          (FiniteLocallyFreeSheaf.pullback _).map ψ ≫ (pullbackFreeIso _ _).hom) ≫
            FiniteLocallyFreeSheaf.freeMatrixHom ((A.val.submatrix ULift.down ULift.down).map
              (pullback.snd (Over.mk (Spec.algebraMap k Ω)).hom N.hom).appTop) := by
    simp only [Functor.map_comp, Category.assoc,
      FiniteLocallyFreeSheaf.pullback_map_freeMatrixHom_comp_pullbackFreeIso_hom]
  -- The sheaves underlying `i^* V` and `𝒪^n` are those in the type of `ψ`, by definition.
  exact hA φ.hom.hom

end Connected

end LevelStructure

namespace WithLevel

variable (ha) in
/-- **The constant shtuka of a vector bundle with level structure**, as a functor to shtukas with
level structure. The level structure is `LevelStructure.ofBundle`. -/
-- Exposed, since the shtuka of an object of the image occurs in the type of its level structure.
@[expose]
def ofBundle (h : LegsAvoid c x i) : FixedRank.WithLevel n i.left ⥤ WithLevel ha n h :=
  CostructuredArrow.coreMap₂ (ofBundleRestrictLevel h) (ofBundleFreeIso ha _ n _)

@[simp] theorem ofBundle_obj_shtuka (h : LegsAvoid c x i) (V : FixedRank.WithLevel n i.left) :
    ((ofBundle ha h).obj V).shtuka = (GlobalShtuka.ofBundle ha c n x).obj V.bundle := rfl

@[simp] theorem ofBundle_obj_levelStructure (h : LegsAvoid c x i)
    (V : FixedRank.WithLevel n i.left) :
    ((ofBundle ha h).obj V).levelStructure = LevelStructure.ofBundle h V.trivialization :=
  CostructuredArrow.coreMap₂_obj_hom_iso ..

@[simp] theorem ofBundle_map_left_iso (h : LegsAvoid c x i) {V W : FixedRank.WithLevel n i.left}
    (g : V ⟶ W) :
    ((ofBundle ha h).map g).left.iso = (GlobalShtuka.ofBundle ha c n x).mapIso g.left.iso := (rfl)

/-- **Shtukas without legs with level structure come from the curve.** Let `X` be proper over the
finite field `k`, let `N ⟶ X` be any morphism, and let `Ω` be a separably closed extension of `k`.
If the modifications are defined everywhere, in particular if there are no legs, the global shtukas
of rank `n` over `Spec Ω` with full level structure along `N` are equivalent to the vector bundles
of rank `n` on `X` with full level structure along `N`. -/
theorem isEquivalence_ofBundle {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f]
    {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)} (hU : ∀ j, legsCompl c y j = ⊤)
    (h : LegsAvoid c y i) : (ofBundle (n := n) ha h).IsEquivalence := by
  have : Nonempty (Over.mk (Spec.algebraMap k Ω)).left :=
    inferInstanceAs (Nonempty (Spec (.of Ω)))
  have := GlobalShtuka.isEquivalence_ofBundle (ha := ha) (n := n) hU
  exact CostructuredArrow.isEquivalence_coreMap₂ _ _

end WithLevel

section Points

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] [Algebra k Ω] [IsProper f]
  {y : I → (Over.mk (Spec.algebraMap k Ω) ⟶ Over.mk f)}

variable (ha n) in
/-- **Shtukas without legs are the `𝔽_q`-points of `Bun_{n,N}`.** Let `X` be proper over the finite
field `k` and let `Ω` be a separably closed extension of `k`. If the modifications are defined
everywhere, in particular if there are no legs, the groupoid of `k`-points of the stack of vector
bundles of rank `n` on `X` with full level structure along `N` is equivalent to the groupoid of
global shtukas of rank `n` over `Spec Ω` with full level structure along `N`. Here the `k`-points
are the points over any `T` isomorphic to `Spec k`, in particular over `T = Spec k`. -/
def levelStackPointsEquivalence (T : Over (Spec (.of k))) [IsIso T.hom]
    (hU : ∀ j, legsCompl c y j = ⊤) (h : LegsAvoid c y i) :
    (vectorBundleLevelStack n i).obj (.mk (.op T)) ≌ WithLevel ha n h :=
  have := WithLevel.isEquivalence_ofBundle (ha := ha) (n := n) hU h
  (vectorBundleLevelStack.objEquivOfIsIso n i T).trans (WithLevel.ofBundle ha h).asEquivalence

variable (ha n) in
/-- The equivalence `levelStackPointsEquivalence` sends the point of the stack defined by a vector
bundle on `X` with level structure to its constant shtuka. -/
def objEquivOfIsIsoInverseCompLevelStackPointsEquivalenceFunctor (T : Over (Spec (.of k)))
    [IsIso T.hom] (hU : ∀ j, legsCompl c y j = ⊤) (h : LegsAvoid c y i) :
    (vectorBundleLevelStack.objEquivOfIsIso n i T).inverse ⋙
      (levelStackPointsEquivalence ha n T hU h).functor ≅ WithLevel.ofBundle ha h :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (vectorBundleLevelStack.objEquivOfIsIso n i T).counitIso _ ≪≫ Functor.leftUnitor _

end Points

end

end TauCeti.AlgebraicGeometry.GlobalShtuka
