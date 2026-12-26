/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.DirectLimit
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Comp
public import TauCeti.CategoryTheory.Bicategory.Functor.FilteredTwoColimit.Desc

/-!
# Finite comodules over a directed colimit are a 2-colimit

Let `(Cᵢ, fᵢⱼ)` be a directed system of `R`-coalgebras with colimit `L`. Corestriction along the
transition maps makes `i ↦ FGComoduleCat R Cᵢ` a pseudofunctor
(`TauCeti.FGComoduleCat.stagePseudofunctor`). Its 2-colimit has the pairs `(i, V)` of a stage and a
finite `Cᵢ`-comodule as objects, and a morphism is a morphism of comodules at a common later stage,
up to equality at a still later stage. Corestriction to `L` gives a functor from this 2-colimit to
the finite `L`-comodules. It is fully faithful, and it is an equivalence if `R` is a Noetherian
ring. The transition maps need not be injective.

For the coordinate rings of an inverse system of affine group schemes, the finite representations of
the limit are the 2-colimit of the finite representations of the stages.

## Main definitions

* `TauCeti.FGComoduleCat.stagePseudofunctor`: the finite comodules of the stages.
* `TauCeti.FGComoduleCat.stageCocone`: their corestrictions to the colimit.
* `TauCeti.FGComoduleCat.directLimitEquivalence`: the equivalence of the 2-colimit with the finite
  comodules over the colimit.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, proof of Proposition 2.14.
* A. Huber, S. Müller-Stach, *Periods and Nori motives*, §7.3.
-/

public section

open CategoryTheory Bicategory Module.DirectLimit TauCeti.CategoryTheory

universe u v w x

namespace TauCeti.FGComoduleCat

section Semiring

variable {R : Type u} [CommSemiring R] {ι : Type w} [Preorder ι]
  {C : ι → Type v} [∀ i, AddCommMonoid (C i)] [∀ i, Module R (C i)] [∀ i, Coalgebra R (C i)]
  (f : ∀ i j, i ≤ j → C i →ₗc[R] C j) [DirectedSystem C fun i j h ↦ (f i j h : C i →ₗ[R] C j)]

include f in
private theorem transition_self (i : ι) (h : i ≤ i) : f i i h = CoalgHom.id R (C i) :=
  CoalgHom.ext fun x ↦ DirectedSystem.map_self (f := fun i j h ↦ (f i j h : C i →ₗ[R] C j)) x

private theorem transition_comp {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) (hik : i ≤ k) :
    f i k hik = (f j k hjk).comp (f i j hij) :=
  CoalgHom.ext fun x ↦
    (DirectedSystem.map_map (f := fun i j h ↦ (f i j h : C i →ₗ[R] C j)) hij hjk x).symm

/-- The finite comodules over the stages of a directed system of coalgebras, with corestriction
along the transition maps. -/
-- Exposed: the objects of the stages are used as finite comodules.
@[expose, simps! obj map mapComp]
noncomputable def stagePseudofunctor : LocallyDiscrete ι ⥤ᵖ Cat := by
  refine LocallyDiscrete.mkPseudofunctor
    (fun i ↦ Cat.of (FGComoduleCat.{u, v, x} R (C i)))
    (fun {i j} a ↦ (corestrict (f i j (leOfHom a))).toCatHom)
    (fun i ↦ Cat.Hom.isoMk
      (corestrictCongr (by exact transition_self f i _) ≪≫ corestrictId R (C i)))
    (fun {i j k} a b ↦ Cat.Hom.isoMk
      (corestrictCongr (by exact transition_comp f (leOfHom a) (leOfHom b) _) ≪≫
        (f i j (leOfHom a)).corestrictCompIso (f j k (leOfHom b)))) ?_ ?_ ?_
  all_goals
    intros
    ext1
    refine NatTrans.ext (funext fun V ↦ hom_ext_toLinearMap ?_)
    simp [-ObjectProperty.FullSubcategory.comp_hom, -InducedCategory.comp_hom, -corestrict_map_hom]
    -- Corestriction keeps the module, so composites of identity maps remain.
    rfl

private theorem stagePseudofunctor_mapComp_hom_toLinearMap {i j k : ι} (a : i ⟶ j) (b : j ⟶ k)
    (V : FGComoduleCat.{u, v, x} R (C i)) :
    (((stagePseudofunctor.{u, v, w, x} f).mapComp a.toLoc b.toLoc).hom.toNatTrans.app V :
      (corestrict (f i k (leOfHom (a ≫ b)))).obj V ⟶
        (corestrict (f j k (leOfHom b))).obj
          ((corestrict (f i j (leOfHom a))).obj V)).hom.toLinearMap = LinearMap.id := by
  rw [stagePseudofunctor_mapComp]
  simp [-ObjectProperty.FullSubcategory.comp_hom, -InducedCategory.comp_hom]
  -- Corestriction keeps the module, so composites of identity maps remain.
  rfl

private theorem stagePseudofunctor_compIso_hom {i j k : ι} (a : i ⟶ j) (b : j ⟶ k)
    (V : (stagePseudofunctor.{u, v, w, x} f).obj (.mk i)) :
    ((stagePseudofunctor.{u, v, w, x} f).compIso a b (a ≫ b) rfl V).hom =
      ((stagePseudofunctor.{u, v, w, x} f).mapComp a.toLoc b.toLoc).hom.toNatTrans.app V := by
  rw [Pseudofunctor.compIso_hom, ← Pseudofunctor.mapComp'_eq_mapComp]
  rfl

/-- The coherence isomorphisms of `stagePseudofunctor` for a composite are the identity on the
underlying modules. -/
theorem stagePseudofunctor_compIso_hom_toLinearMap {i j k : ι} (a : i ⟶ j) (b : j ⟶ k) (c : i ⟶ k)
    (h : a ≫ b = c) (V : FGComoduleCat.{u, v, x} R (C i)) :
    ((stagePseudofunctor.{u, v, w, x} f).compIso a b c h V).hom.hom.toLinearMap =
      LinearMap.id := by
  subst h
  exact (congrArg (fun g : (corestrict (f i k (leOfHom (a ≫ b)))).obj V ⟶
    (corestrict (f j k (leOfHom b))).obj ((corestrict (f i j (leOfHom a))).obj V) ↦
      g.hom.toLinearMap) (stagePseudofunctor_compIso_hom f a b V)).trans
    (stagePseudofunctor_mapComp_hom_toLinearMap f a b V)

variable [DecidableEq ι]

/-- Corestriction to a later stage and then to the colimit is corestriction to the colimit. -/
-- Exposed for the components of `stageCocone`.
@[expose]
noncomputable def stageIso {i j : ι} (h : i ≤ j) :
    corestrict.{u, v, v, x} (f i j h) ⋙ corestrict (ofCoalgHom f j) ≅ corestrict (ofCoalgHom f i) :=
  ((f i j h).corestrictCompIso (ofCoalgHom f j)).symm ≪≫ corestrictCongr (ofCoalgHom_comp f h)

omit [DirectedSystem C fun i j h ↦ (f i j h : C i →ₗ[R] C j)] in
/-- The components of `stageIso` are the identity on the underlying modules. -/
@[simp]
theorem stageIso_hom_app_toLinearMap {i j : ι} (h : i ≤ j) (V : FGComoduleCat.{u, v, x} R (C i)) :
    ((stageIso f h).hom.app V).hom.toLinearMap = LinearMap.id := by
  simp [stageIso, -ObjectProperty.FullSubcategory.comp_hom, -InducedCategory.comp_hom]
  -- Corestriction keeps the module, so composites of identity maps remain.
  rfl

omit [DirectedSystem C fun i j h ↦ (f i j h : C i →ₗ[R] C j)] in
/-- The components of the inverse of `stageIso` are the identity on the underlying modules. -/
@[simp]
theorem stageIso_inv_app_toLinearMap {i j : ι} (h : i ≤ j) (V : FGComoduleCat.{u, v, x} R (C i)) :
    ((stageIso f h).inv.app V).hom.toLinearMap = LinearMap.id := by
  simp [stageIso, -ObjectProperty.FullSubcategory.comp_hom, -InducedCategory.comp_hom]
  -- Corestriction keeps the module, so composites of identity maps remain.
  rfl

/-- Corestriction of the finite comodules of the stages to the colimit. -/
-- Exposed: the functor on a stage is used as corestriction to the colimit.
@[expose]
noncomputable def stageCocone : FilteredTwoColimit.Cocone (stagePseudofunctor.{u, v, w, x} f)
    (FGComoduleCat.{u, max v w, x} R
      (Module.DirectLimit C fun i j h ↦ (f i j h : C i →ₗ[R] C j))) where
  app j := corestrict (ofCoalgHom f j)
  iso a := stageIso f (leOfHom a)
  iso_comp_hom_app a b c h V := hom_ext_toLinearMap <|
    -- All these morphisms are the identity on the underlying module of `V`.
    (stageIso_hom_app_toLinearMap f (leOfHom c) V).trans (congrArg₂ (· ∘ₗ ·)
      (congrArg₂ (· ∘ₗ ·) (stageIso_hom_app_toLinearMap f (leOfHom a) V)
        (stageIso_hom_app_toLinearMap f (leOfHom b) ((corestrict (f _ _ (leOfHom a))).obj V)))
      (stagePseudofunctor_compIso_hom_toLinearMap f a b c h V)).symm

variable [IsDirectedOrder ι]

/-- The functor from the 2-colimit of the finite comodules of the stages to the finite comodules
over the colimit is faithful. -/
instance faithful_desc_stageCocone :
    (FilteredTwoColimit.desc (stageCocone.{u, v, w, x} f)).Faithful :=
  FilteredTwoColimit.faithful_desc _ fun j ↦
    inferInstanceAs (corestrict (ofCoalgHom f j)).Faithful

/-- A morphism over the colimit between finite comodules of one stage is a morphism of comodules of
a later stage. -/
theorem exists_corestrict_hom_of_stage {k : ι} {V W : FGComoduleCat.{u, v, x} R (C k)}
    (g : (corestrict (ofCoalgHom f k)).obj V ⟶ (corestrict (ofCoalgHom f k)).obj W) :
    ∃ (l : ι) (h : k ≤ l) (φ : (corestrict (f k l h)).obj V ⟶ (corestrict (f k l h)).obj W),
      φ.hom.toLinearMap = g.hom.toLinearMap := by
  let : Comodule R (Module.DirectLimit C fun i j h ↦ (f i j h : C i →ₗ[R] C j)) V :=
    Comodule.Corestrict (ofCoalgHom f k)
  let : Comodule R (Module.DirectLimit C fun i j h ↦ (f i j h : C i →ₗ[R] C j)) W :=
    Comodule.Corestrict (ofCoalgHom f k)
  let g' : Comodule.Hom R (Module.DirectLimit C fun i j h ↦ (f i j h : C i →ₗ[R] C j)) V W := g.hom
  obtain ⟨l, h, hl⟩ := g'.exists_map_lTensor_comp_coact_eq (f := f) (i := k)
    inferInstance inferInstance rfl rfl
  exact ⟨l, h, ObjectProperty.homMk { toLinearMap := g'.toLinearMap, map_coact := hl }, rfl⟩

/-- A morphism over the colimit between finite comodules of the stages `i` and `j` is a morphism of
comodules of a common later stage. -/
theorem exists_corestrict_hom {i j : ι} (V : FGComoduleCat.{u, v, x} R (C i))
    (W : FGComoduleCat.{u, v, x} R (C j))
    (g : (corestrict (ofCoalgHom f i)).obj V ⟶ (corestrict (ofCoalgHom f j)).obj W) :
    ∃ (l : ι) (hil : i ≤ l) (hjl : j ≤ l)
      (φ : (corestrict (f i l hil)).obj V ⟶ (corestrict (f j l hjl)).obj W),
      (stageIso f hil).inv.app V ≫ (corestrict (ofCoalgHom f l)).map φ ≫
        (stageIso f hjl).hom.app W = g := by
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  obtain ⟨l, hkl, φ, hφ⟩ := exists_corestrict_hom_of_stage f
    ((stageIso f hik).hom.app V ≫ g ≫ (stageIso f hjk).inv.app W)
  refine ⟨l, hik.trans hkl, hjk.trans hkl,
    (corestrictCongr (transition_comp f hik hkl _) ≪≫
      (f i k hik).corestrictCompIso (f k l hkl)).hom.app V ≫ φ ≫
    (corestrictCongr (transition_comp f hjk hkl _) ≪≫
      (f j k hjk).corestrictCompIso (f k l hkl)).inv.app W, hom_ext_toLinearMap ?_⟩
  simp [hφ, -ObjectProperty.FullSubcategory.comp_hom, -InducedCategory.comp_hom,
    -corestrict_map_hom]
  -- Corestriction keeps the module, so composites of identity maps remain.
  rfl

/-- The functor from the 2-colimit of the finite comodules of the stages to the finite comodules
over the colimit is full. -/
instance full_desc_stageCocone : (FilteredTwoColimit.desc (stageCocone.{u, v, w, x} f)).Full :=
  (FilteredTwoColimit.full_desc_iff _).2 fun i j V W g ↦ by
    obtain ⟨k, hik, hjk, φ, hφ⟩ := exists_corestrict_hom f V W g
    exact ⟨k, homOfLE hik, homOfLE hjk, φ, hφ⟩

end Semiring

section Ring

variable {R : Type u} [CommRing R] [IsNoetherianRing R] {ι : Type w} [Preorder ι] [DecidableEq ι]
  [IsDirectedOrder ι] [Nonempty ι]
  {C : ι → Type v} [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Coalgebra R (C i)]
  (f : ∀ i j, i ≤ j → C i →ₗc[R] C j) [DirectedSystem C fun i j h ↦ (f i j h : C i →ₗ[R] C j)]

/-- Over a Noetherian ring, every finite comodule over the colimit comes from a stage. -/
theorem exists_corestrict_iso (M : FGComoduleCat.{u, max v w, x} R
      (Module.DirectLimit C fun i j h ↦ (f i j h : C i →ₗ[R] C j))) :
    ∃ (i : ι) (V : FGComoduleCat.{u, v, x} R (C i)),
      Nonempty ((corestrict (ofCoalgHom f i)).obj V ≅ M) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup R
  have : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  obtain ⟨i, σ, hσ⟩ := Comodule.exists_comoduleFactor_ofCoalgHom (f := f) (M := M)
  let V : FGComoduleCat.{u, v, x} R (C i) := of M
  exact ⟨i, V, ⟨isoOfLinearEquiv (LinearEquiv.refl R M)
    -- The corestriction of `V` has the module `M` and the coaction `(id ⊗ ofᵢ) ∘ σ`.
    (by exact TensorProduct.map_refl_id_comp_of_eq hσ)⟩⟩

/-- Over a Noetherian ring, the functor from the 2-colimit of the finite comodules of the stages to
the finite comodules over the colimit is an equivalence. -/
instance isEquivalence_desc_stageCocone :
    (FilteredTwoColimit.desc (stageCocone.{u, v, w, x} f)).IsEquivalence where
  essSurj := (FilteredTwoColimit.essSurj_desc_iff _).2 (exists_corestrict_iso f)

/-- **Finite comodules over a directed colimit of coalgebras are the 2-colimit of the finite
comodules over the stages**, over a Noetherian ring. -/
noncomputable def directLimitEquivalence :
    FilteredTwoColimit (stagePseudofunctor.{u, v, w, x} f) ≌ FGComoduleCat.{u, max v w, x} R
      (Module.DirectLimit C fun i j h ↦ (f i j h : C i →ₗ[R] C j)) :=
  (FilteredTwoColimit.desc (stageCocone f)).asEquivalence

@[simp]
theorem directLimitEquivalence_functor :
    (directLimitEquivalence.{u, v, w, x} f).functor =
      FilteredTwoColimit.desc (stageCocone f) :=
  (rfl)

end Ring

end TauCeti.FGComoduleCat
