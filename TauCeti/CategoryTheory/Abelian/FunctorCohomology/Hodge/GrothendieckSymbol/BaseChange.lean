/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.BaseChange
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.GrothendieckSymbol
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.UniversalPoints

/-!
# Grothendieck's symbol is compatible with base change

Let `f : E →+* k` be a homomorphism of commutative rings. Affine `d`-space over `E`, restricted
to `k`-algebras, is affine `d`-space over `k`, with the same unimodular locus
(`RingHom.affineSpaceRestrictScalarsIso`, `RingHom.unimodular_whiskerLeft_restrictScalars`). This
identifies the relative chains of `(𝔸^d, 𝔸^d ∖ 0)` over `E`, restricted to `k`-algebras, with
those over `k`. Base change along `f` takes Grothendieck's symbol over `E` to the pull-back of the
symbol over `k` along this identification.

## Main definitions and results

* `RingHom.symbolBaseChangeIso`: the identification of the relative chains of `(𝔸^d, 𝔸^d ∖ 0)`
  over `E`, restricted to `k`-algebras, with those over `k`, characterized by
  `RingHom.whiskerLeft_cokernel_π_symbolBaseChangeIso_hom` and unfolded by
  `RingHom.symbolBaseChangeIso_hom_def`.
* `TauCeti.CommAlgCat.HodgePair.hodgeCohomologyBaseChange_symbolClass`: the base change of
  `symbolClass d` over `E` is the pull-back of `symbolClass d` over `k` along
  `(f.symbolBaseChangeIso d).hom`.

The proof compares the symbol cocycles over `E` and over `k` along the comparison of witnessed
chains `Functor.witnessedComparison`, and concludes with `Witnessed.map_cocycleClass`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC): declaration
  `New.Variety.symbolClass_baseChange` in `src/Lib/Cohomology/Hodge/FixedPointFormula.lean`, stated
  there for a field extension `E` of `k` in characteristic zero. Here it is stated for any ring
  homomorphism, with base change given by `CategoryTheory.Functor.hodgeCohomologyBaseChange`.
-/

public section

open CategoryTheory Limits MonoidalCategory Abelian TauCeti.Abelian TauCeti.FunctorOfPoints
  TauCeti.CommAlgCat

universe t t' u

namespace RingHom

variable {E k : Type u} [CommRing E] [CommRing k] (f : E →+* k) (d : ℕ)

/-- The relative chains of `(𝔸^d, 𝔸^d ∖ 0)` over `E`, restricted to `k`-algebras, are those over
`k`. -/
noncomputable def symbolBaseChangeIso :
    CommAlgCat.restrictScalars f ⋙
        cokernel (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι AddCommGrpCat.free) ≅
      cokernel (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι AddCommGrpCat.free) :=
  (unimodular.{u, 0, u} E (Fin d)).whiskerLeftCokernelFreeIso _ ≪≫
    ((unimodular.{u, 0, u} E (Fin d)).whiskerLeft _).relativeFreeIso _
      (f.affineSpaceRestrictScalarsIso (Fin d)) (f.unimodular_whiskerLeft_restrictScalars (Fin d))

/-- `f.symbolBaseChangeIso d` is the map of relative free functors induced by
`f.affineSpaceRestrictScalarsIso`, after restricting the cokernel along restriction of scalars. -/
lemma symbolBaseChangeIso_hom_def :
    (f.symbolBaseChangeIso d).hom =
      ((unimodular.{u, 0, u} E (Fin d)).whiskerLeftCokernelFreeIso _).hom ≫
        ((unimodular.{u, 0, u} E (Fin d)).whiskerLeft _).relativeFreeMap _
          (f.affineSpaceRestrictScalarsIso (Fin d)).hom
          (f.unimodular_whiskerLeft_restrictScalars (Fin d)).le := by
  rw [symbolBaseChangeIso, Iso.trans_hom, Subfunctor.relativeFreeIso_hom]

/-- `f.symbolBaseChangeIso d` is induced by `f.affineSpaceRestrictScalarsIso` on generators. -/
@[reassoc (attr := simp)]
lemma whiskerLeft_cokernel_π_symbolBaseChangeIso_hom :
    (CommAlgCat.restrictScalars f).whiskerLeft
        (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι AddCommGrpCat.free)) ≫
      (f.symbolBaseChangeIso d).hom =
    Functor.whiskerRight (f.affineSpaceRestrictScalarsIso (Fin d)).hom AddCommGrpCat.free ≫
      cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} k (Fin d)).ι AddCommGrpCat.free) := by
  rw [symbolBaseChangeIso_hom_def,
    Subfunctor.whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom_assoc,
    Subfunctor.π_comp_relativeFreeMap]

end RingHom

namespace TauCeti.CommAlgCat.HodgePair

variable {E k : Type u} [CommRing E] [CommRing k] (f : E →+* k) (d : ℕ)

/-- Affine `d`-space on the square-zero extensions of Hodge pairs over `k` maps to that over `E`
along restriction of scalars: `f.affineSpaceRestrictScalarsIso` followed by
`f.hodgePairRestrictScalarsSqZeroExtIso`, both the identity on points. -/
private noncomputable def affineSpaceHRestrictScalars :
    (sqZeroExt ⋙ opOp (_root_.CommAlgCat.{u} k) ⋙ affineSpaceFunctor.{u, 0, u} k (Fin d)) ⟶
      f.hodgePairRestrictScalars ⋙
        (sqZeroExt ⋙ opOp (_root_.CommAlgCat.{u} E) ⋙ affineSpaceFunctor.{u, 0, u} E (Fin d)) :=
  sqZeroExt.whiskerLeft (f.affineSpaceRestrictScalarsIso (Fin d)).inv ≫
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv _ ≫
        (Functor.associator _ _ _).hom

private lemma affineSpaceHRestrictScalars_app_apply (X : HodgePair.{u} k)
    (x : (sqZeroExt ⋙ opOp (_root_.CommAlgCat.{u} k) ⋙
      affineSpaceFunctor.{u, 0, u} k (Fin d)).obj X) :
    (affineSpaceHRestrictScalars f d).app X x = x := by
  simp only [affineSpaceHRestrictScalars, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
    ConcreteCategory.comp_apply, CategoryTheory.id_apply]
  -- `erw`: the tuple is typed through the composite functors, not as a point of affine space.
  erw [opOp_comp_affineSpaceFunctor_map_apply, RingHom.affineSpaceRestrictScalarsIso_inv_app_apply]
  funext i
  exact f.hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply X (x i)

private lemma symbolRel_restrictScalars (X : HodgePair.{u} k)
    (p₁ p₂ : (sqZeroExt ⋙ opOp (_root_.CommAlgCat.{u} k) ⋙
      affineSpaceFunctor.{u, 0, u} k (Fin d)).obj X)
    (hp : (p₁, p₂) ∈ (symbolRel (k := k) d).obj X) :
    ((affineSpaceHRestrictScalars f d).app X p₁, (affineSpaceHRestrictScalars f d).app X p₂) ∈
      (symbolRel (k := E) d).obj (f.hodgePairRestrictScalars.obj X) := by
  rw [affineSpaceHRestrictScalars_app_apply, affineSpaceHRestrictScalars_app_apply]
  have h := mem_symbolRel_iff.1 hp
  -- `h` is the relation over `k`, which reads the same over `E` on the same tuples.
  exact mem_symbolRel_iff.2 h

/-- The comparison of witnessed chains of the symbol relations. -/
private noncomputable abbrev symbolRelComparison (m : ℕ) :=
  Functor.freeComparisonMap f.hodgePairRestrictScalars
    (Functor.witnessedComparison f.hodgePairRestrictScalars (symbolRel (k := E) d)
      (symbolRel (k := k) d) (affineSpaceHRestrictScalars f d) (affineSpaceHRestrictScalars f d)
      (symbolRel_restrictScalars f d) m)

private lemma symbolRelComparison_reindex {m n : ℕ} (g : Fin m → Fin n) :
    Functor.whiskerRight (Witnessed.reindex (symbolRel (k := k) d) g) AddCommGrpCat.free ≫
        symbolRelComparison f d m =
      symbolRelComparison f d n ≫
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.hodgePairRestrictScalars).map
          (Functor.whiskerRight (Witnessed.reindex (symbolRel (k := E) d) g) AddCommGrpCat.free) :=
  Functor.witnessedComparison_reindex _ _ _ _ _ _ g

/-- The symbol cocycle over `E`, compared to `k`, is the symbol cocycle over `k`. -/
private lemma cokernelMap_comp_symbolCocycle :
    Witnessed.cokernelMap ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
        f.hodgePairRestrictScalars) (symbolRelComparison f d)
        (symbolRelComparison_reindex f d) d ≫
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.hodgePairRestrictScalars).map
        (symbolCocycle (k := E) d) ≫ f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom =
      symbolCocycle (k := k) d := by
  refine (cancel_epi (cokernel.π (Witnessed.boundary (symbolRel (k := k) d) d))).1 ?_
  rw [Witnessed.cokernel_π_cokernelMap_assoc, ← Functor.map_comp_assoc,
    cokernel_π_symbolCocycle, cokernel_π_symbolCocycle]
  refine AddCommGrpCat.free_natTrans_ext fun X t ↦ ?_
  rw [symbolCochain_app_freeMk]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskeringLeft_obj_map,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    CategoryTheory.id_apply]
  rw [f.hodgePairRestrictScalarsExteriorAddCommGrpIso_hom_app_apply]
  -- `erw`: as in `whiskerRight_inv_affineSpace_free`, the objects are composites of functors.
  erw [AddCommGrpCat.free_map_apply, symbolCochain_app_freeMk]
  simp only [Functor.witnessedComparison_app_val_fst, Functor.witnessedComparison_app_val_snd,
    affineSpaceHRestrictScalars_app_apply]
  -- Both sides are the same determinant of the same witnesses, in the same exterior algebra:
  -- the base algebra of `f.hodgePairRestrictScalars.obj X` is that of `X`.
  rfl

/-- Unimodular tuples over `k` are unimodular over `E` along `affineSpaceHRestrictScalars`. -/
private lemma unimodular_whiskerLeft_le_preimage_affineSpaceHRestrictScalars :
    (unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt ≤
      (((unimodular.{u, 0, u} E (Fin d)).whiskerLeft sqZeroExt).whiskerLeft
        f.hodgePairRestrictScalars).preimage (affineSpaceHRestrictScalars f d) := fun X x hx ↦ by
  rw [Subfunctor.mem_whiskerLeft_obj_iff] at hx
  rw [Subfunctor.preimage_obj, Set.mem_preimage, Subfunctor.mem_whiskerLeft_obj_iff,
    Subfunctor.mem_whiskerLeft_obj_iff, affineSpaceHRestrictScalars_app_apply]
  -- The same tuple over the same algebra, with scalars restricted along `f`.
  exact (mem_unimodular_iff E).2 ((mem_unimodular_iff k).1 hx)

/-- The comparison of the relative chains of `(𝔸^d, 𝔸^d ∖ 0)` on square-zero extensions of Hodge
pairs, from `k` to `E`. -/
private noncomputable def symbolHComparison :
    cokernel (Functor.whiskerRight ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).ι
        AddCommGrpCat.free) ⟶
      f.hodgePairRestrictScalars ⋙ cokernel (Functor.whiskerRight
        ((unimodular.{u, 0, u} E (Fin d)).whiskerLeft sqZeroExt).ι AddCommGrpCat.free) :=
  ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).relativeFreeMap _
      (affineSpaceHRestrictScalars f d)
      (unimodular_whiskerLeft_le_preimage_affineSpaceHRestrictScalars f d) ≫
    (((unimodular.{u, 0, u} E (Fin d)).whiskerLeft sqZeroExt).whiskerLeftCokernelFreeIso
      f.hodgePairRestrictScalars).inv

@[reassoc]
private lemma cokernel_π_symbolHComparison :
    cokernel.π _ ≫ symbolHComparison f d =
      Functor.freeComparisonMap f.hodgePairRestrictScalars (affineSpaceHRestrictScalars f d) ≫
        f.hodgePairRestrictScalars.whiskerLeft (cokernel.π _) := by
  rw [symbolHComparison, Subfunctor.π_comp_relativeFreeMap_assoc,
    ← Subfunctor.whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom f.hodgePairRestrictScalars
      ((unimodular.{u, 0, u} E (Fin d)).whiskerLeft sqZeroExt), Category.assoc, Iso.hom_inv_id,
    Category.comp_id]
  -- `freeComparisonMap` appends the associator of functor composition, an identity.
  ext X : 2
  simp

private lemma symbolHComparison_fromRelative :
    cokernel.π (Functor.whiskerRight ((unimodular.{u, 0, u} k (Fin d)).whiskerLeft sqZeroExt).ι
        AddCommGrpCat.free) ≫ symbolHComparison f d ≫
      ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.hodgePairRestrictScalars).map
        (Witnessed.fromRelative (exists_symbolRel (k := E) d)) =
      Functor.whiskerRight (Witnessed.functorZeroIso (symbolRel (k := k) d)).inv
          AddCommGrpCat.free ≫ symbolRelComparison f d 0 ≫
        ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.hodgePairRestrictScalars).map
          (cokernel.π (Witnessed.boundary (symbolRel (k := E) d) 0)) := by
  have hsq := (Functor.whiskerRight_functorZeroIso_inv_comp_freeComparisonMap
    f.hodgePairRestrictScalars (symbolRel (k := E) d) (symbolRel (k := k) d)
    (affineSpaceHRestrictScalars f d) (affineSpaceHRestrictScalars f d)
    (symbolRel_restrictScalars f d)).symm
  rw [cokernel_π_symbolHComparison_assoc, Functor.whiskeringLeft_obj_map,
    Functor.whiskeringLeft_obj_map, ← Functor.whiskerLeft_comp, Witnessed.cokernel_π_fromRelative,
    Functor.whiskerLeft_comp, reassoc_of% hsq]
  -- The remaining whiskerings differ only by the associators of functor composition, which are
  -- identities.
  rfl

/-- On generators, restricting `𝔸^d` over `E` to square-zero extensions of Hodge pairs over `k`
factors through `f.affineSpaceRestrictScalarsIso` and `affineSpaceHRestrictScalars`. -/
private lemma whiskerRight_inv_affineSpace_free :
    Functor.whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv
      ((opOp (_root_.CommAlgCat.{u} E) ⋙ affineSpaceFunctor.{u, 0, u} E (Fin d)) ⋙
        AddCommGrpCat.free) =
    sqZeroExt.whiskerLeft (Functor.whiskerRight (f.affineSpaceRestrictScalarsIso (Fin d)).hom
      AddCommGrpCat.free) ≫
      Functor.freeComparisonMap f.hodgePairRestrictScalars (affineSpaceHRestrictScalars f d) := by
  ext X : 2
  refine AddCommGrpCat.free_hom_ext fun x ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, CategoryTheory.id_apply]
  -- `erw`: the objects are written as composites of functors, which `rw` does not unfold to
  -- the `AddCommGrpCat.free.obj` form of `AddCommGrpCat.free_map_apply`.
  erw [AddCommGrpCat.free_map_apply, AddCommGrpCat.free_map_apply,
    AddCommGrpCat.free_map_apply]
  refine congrArg AddCommGrpCat.freeMk ?_
  -- `erw` again because of the composite functors; both maps are the identity on points.
  erw [opOp_comp_affineSpaceFunctor_map_apply, RingHom.affineSpaceRestrictScalarsIso_hom_app_apply,
    affineSpaceHRestrictScalars_app_apply]
  funext i
  exact f.hodgePairRestrictScalarsSqZeroExtIso_inv_app_hom_apply X (x i)

/-- The comparison maps of relative chains are compatible with restricting the cokernels to
square-zero extensions. -/
private lemma whiskerRight_inv_comp_symbolHComparison :
    Functor.whiskerRight f.hodgePairRestrictScalarsSqZeroExtIso.inv
        (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι AddCommGrpCat.free)) ≫
      f.hodgePairRestrictScalars.whiskerLeft
        ((unimodular.{u, 0, u} E (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom =
    sqZeroExt.whiskerLeft ((f.symbolBaseChangeIso d).hom) ≫
      ((unimodular.{u, 0, u} k (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom ≫
        symbolHComparison f d := by
  have : Epi ((sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).whiskerLeft
      (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι
        AddCommGrpCat.free))) := by
    have (X : HodgePair.{u} k) : Epi (((sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).whiskerLeft
        (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι
          AddCommGrpCat.free))).app X) :=
      by dsimp; infer_instance
    exact NatTrans.epi_of_epi_app _
  refine (cancel_epi ((sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).whiskerLeft
      (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι
        AddCommGrpCat.free)))).1 ?_
  -- `h1` and `h2` reassociate whiskerings; `Functor.whiskerLeft_twice` would insert associators,
  -- which are identities, so both hold componentwise by `rfl`.
  have h1 : (f.hodgePairRestrictScalars ⋙ sqZeroExt).whiskerLeft
        (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι AddCommGrpCat.free)) ≫
      f.hodgePairRestrictScalars.whiskerLeft
        ((unimodular.{u, 0, u} E (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom =
      f.hodgePairRestrictScalars.whiskerLeft (sqZeroExt.whiskerLeft
        (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι AddCommGrpCat.free)) ≫
          ((unimodular.{u, 0, u} E (Fin d)).whiskerLeftCokernelFreeIso sqZeroExt).hom) := by
    ext
    rfl
  have h2 : (sqZeroExt ⋙ _root_.CommAlgCat.restrictScalars f).whiskerLeft
        (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι AddCommGrpCat.free)) ≫
      sqZeroExt.whiskerLeft ((f.symbolBaseChangeIso d).hom) =
      sqZeroExt.whiskerLeft ((_root_.CommAlgCat.restrictScalars f).whiskerLeft
        (cokernel.π (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι AddCommGrpCat.free)) ≫
          (f.symbolBaseChangeIso d).hom) := by
    ext
    rfl
  rw [← Category.assoc, Functor.whiskerLeft_comp_whiskerRight, Category.assoc, h1,
    Subfunctor.whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom,
    whiskerRight_inv_affineSpace_free, reassoc_of% h2,
    RingHom.whiskerLeft_cokernel_π_symbolBaseChangeIso_hom, Functor.whiskerLeft_comp_assoc,
    Subfunctor.whiskerLeft_cokernel_π_whiskerLeftCokernelFreeIso_hom_assoc,
    cokernel_π_symbolHComparison, Category.assoc]

variable [HasExt.{t} (HodgePair.{u} E ⥤ AddCommGrpCat.{u})]
  [HasExt.{t'} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- **Grothendieck's symbol is compatible with base change.** The base change along `f : E →+* k`
of the symbol over `E` is the pull-back of the symbol over `k` along the comparison of relative
chains. -/
@[simp]
theorem hodgeCohomologyBaseChange_symbolClass :
    (cokernel (Functor.whiskerRight (unimodular.{u, 0, u} E (Fin d)).ι
        AddCommGrpCat.free)).hodgeCohomologyBaseChange.{t, t'} f d (symbolClass.{t} (k := E) d) =
      NatTrans.hodgeCohomologyPullback ((f.symbolBaseChangeIso d).hom) d
        (symbolClass.{t'} (k := k) d) := by
  apply (ExtWithAction.toExt _).injective
  have hmap := Witnessed.map_cocycleClass (exists_symbolRel (k := E) d)
    (exists_symbolRel (k := k) d)
    ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj f.hodgePairRestrictScalars)
    f.hodgePairRestrictScalarsExteriorAddCommGrpIso.hom (symbolRelComparison f d)
    (symbolHComparison_fromRelative f d) (symbolRelComparison_reindex f d) (symbolCocycle d)
  rw [cokernelMap_comp_symbolCocycle] at hmap
  rw [Functor.toExt_hodgeCohomologyBaseChange, NatTrans.toExt_hodgeCohomologyPullback,
    toExt_symbolClass, toExt_symbolClass, Functor.extComparison_apply, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_first_deg_zero, ← Ext.comp_assoc_of_first_deg_zero,
    Ext.mk₀_comp_mk₀, Functor.whiskeringLeft_obj_map, whiskerRight_inv_comp_symbolHComparison,
    ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_first_deg_zero, ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_first_deg_zero, hmap]

end TauCeti.CommAlgCat.HodgePair
