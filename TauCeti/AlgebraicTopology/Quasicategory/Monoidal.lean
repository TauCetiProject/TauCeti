/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.Assoc
public import TauCeti.AlgebraicTopology.Quasicategory.InfinityOperad.CoCartesianFibration
import TauCeti.CategoryTheory.CategoryOfOperators.Nerve.Projection

/-!
# Monoidal quasicategories

A monoidal quasicategory is a coCartesian fibration of `∞`-operads `p : C^⊗ ⟶ N(Assoc^⊗)` over the
associative `∞`-operad (`SSet.MonoidalQuasicategory`). Concretely, it is a coCartesian fibration
such that for every `n` the functors `C_⟨n⟩ ⟶ C_⟨1⟩` associated to the projections
`TauCeti.Assoc.ρ i` together give a categorical equivalence `C_⟨n⟩ ⟶ ∏_{i < n} C_⟨1⟩`
(`SSet.monoidalQuasicategory_iff`). The fibre `C = C_⟨1⟩` is the underlying quasicategory, the
tensor product is the functor associated to the map `⟨2⟩ ⟶ ⟨1⟩` whose word is `[0, 1]`, and the
unit is the functor associated to the active map `⟨0⟩ ⟶ ⟨1⟩`.

A symmetric monoidal quasicategory has an underlying monoidal quasicategory, its base change along
the forgetful map `N(Assoc^⊗) ⟶ N(Fin_*)`
(`SSet.SymmetricMonoidal.monoidalQuasicategory_of_isPullback`), with the same underlying
quasicategory up to the isomorphism of fibres `SSet.fiber.isoOfIsPullback`.

A monoidal functor is a map over `N(Assoc^⊗)` preserving all coCartesian edges, and a lax monoidal
functor is one preserving the coCartesian edges over inert maps. The second is the same as a map of
`∞`-operads over `N(Assoc^⊗)`, since every edge of `N(Assoc^⊗)` over an inert map is coCartesian
(`TauCeti.Assoc.isCoCartesian_of_inert`).

## Main definitions

* `SSet.MonoidalQuasicategory p`: the map `p : C^⊗ ⟶ N(Assoc^⊗)` is a monoidal quasicategory.
* `SSet.MonoidalQuasicategory.MonoidalFunctor`, `SSet.MonoidalQuasicategory.LaxMonoidalFunctor`:
  monoidal and lax monoidal functors. Their identities and composites are those of
  `SSet.CoCartesianFunctor` and `SSet.InfinityOperad.HomOver`.

## Main results

* `SSet.monoidalQuasicategory_iff`: the Segal condition for the projections of `Assoc^⊗`.
* `SSet.SymmetricMonoidal.monoidalQuasicategory_of_isPullback`: the underlying monoidal
  quasicategory of a symmetric monoidal quasicategory.

## References

* J. Lurie, *Higher Algebra*, Definition 4.1.1.10 and Definition 2.1.3.7.
-/

public section

universe u

open CategoryTheory Limits Simplicial TauCeti

namespace TauCeti.Assoc

/-- The edge of `N(Assoc^⊗)` given by a morphism over an inert map is coCartesian. -/
lemma isCoCartesian_edgeMk_of_isInert {a b : Assoc.{u}} (φ : a ⟶ b) (hφ : φ.base.IsInert) :
    (nerve.edgeMk φ).IsCoCartesian (nerveMap toFinPointed.{u}) :=
  have := isStronglyCocartesian_of_isInert φ hφ
  nerve.isCoCartesian_edgeMk_of_isStronglyCocartesian toFinPointed φ.base φ

/-- Every edge of `N(Assoc^⊗)` over an inert map of finite pointed sets is coCartesian. -/
lemma isCoCartesian_of_inert {x y : (nerve Assoc.{u}) _⦋0⦌} (e : SSet.Edge x y)
    (he : FinPointed.inert (e.map (nerveMap toFinPointed.{u})).edge.hom) :
    e.IsCoCartesian (nerveMap toFinPointed.{u}) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
  -- The map of `Fin_*` given by the image of the edge of `φ` is `φ.base` by definition.
  exact isCoCartesian_edgeMk_of_isInert φ ((FinPointed.inert_iff _).1 he)

/-- An edge of `N(Assoc^⊗)` starting at `⟨n⟩` and lying over the inert projection `ρ i` is the edge
of `Assoc.ρ i`. -/
private lemma edge_eq_of_map_edge {a : Assoc.{u}} {x : (nerve Assoc.{u}) _⦋0⦌} (i : Fin a.len)
    (e : SSet.Edge (nerveEquiv.symm a) x)
    (he : (e.map (nerveMap toFinPointed.{u})).edge =
      (nerve.edgeMk (FinPointed.ρ (n := FinPointed.mk a.len) i)).edge) :
    e.edge = (nerve.edgeMk (ρ i)).edge := by
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective e
  have h := ComposableArrows.mk₁_eq_mk₁_iff.1 ((nerveMap_app_mk₁ toFinPointed φ).symm.trans he)
  obtain rfl : b = mk 1 := Assoc.ext (congrArg (fun f ↦ f.right.len) h)
  have hφ : φ.base = FinPointed.ρ i := (Arrow.mk_inj _ _).1 h
  obtain rfl : φ = ρ i := Hom.ext_of_isInert (hφ.trans (ρ_base i).symm)
    (by rw [hφ]; exact FinPointed.isInert_ρ (n := FinPointed.mk a.len) i)
  rfl

end TauCeti.Assoc

namespace SSet

variable {X X' Y : SSet.{u}}

/-- A monoidal quasicategory: a coCartesian fibration of `∞`-operads `p : C^⊗ ⟶ N(Assoc^⊗)` over the
associative `∞`-operad. Its underlying quasicategory is the fibre over `⟨1⟩`. -/
abbrev MonoidalQuasicategory (p : X ⟶ nerve Assoc.{u}) : Prop :=
  OperadicCoCartesianFibration.{u} (nerveMap Assoc.toFinPointed.{u}) p

/-- **The Segal condition for monoidal quasicategories**: a coCartesian fibration
`p : C^⊗ ⟶ N(Assoc^⊗)` is a monoidal quasicategory exactly when, for every `n`, the functors
associated to the projections `Assoc.ρ i : ⟨n⟩ ⟶ ⟨1⟩` give a categorical equivalence
`C_⟨n⟩ ⟶ ∏_{i < n} C_⟨1⟩`. -/
theorem monoidalQuasicategory_iff (p : X ⟶ nerve Assoc.{u}) [CoCartesianFibration p] :
    MonoidalQuasicategory p ↔
      ∀ a : Assoc.{u}, IsSegalAlong p fun i : Fin a.len ↦ nerve.edgeMk (Assoc.ρ i) := by
  refine ⟨fun h a ↦ ?_, fun h ↦ { isSegalAlong := fun {n y} L ↦ ?_ }⟩
  · exact h.isSegalAlong (n := FinPointed.mk a.len) (y := nerveEquiv.symm a)
      { app_eq := nerveMap_app_nerveEquiv_symm _ _
        color := _
        edge i := nerve.edgeMk (Assoc.ρ i)
        isCoCartesian i := Assoc.isCoCartesian_edgeMk_of_isInert _ (by
          rw [Assoc.ρ_base]
          exact FinPointed.isInert_ρ (n := FinPointed.mk a.len) i)
        map_edge i := congrArg Edge.edge (Assoc.edgeMk_ρ_map_toFinPointed a i) }
  · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective y
    obtain rfl : FinPointed.mk a.len = n := nerveEquiv.symm.injective
      ((nerveMap_app_nerveEquiv_symm _ _).symm.trans L.app_eq)
    exact (h a).of_edge_eq fun i ↦ (Assoc.edge_eq_of_map_edge i (L.edge i) (L.map_edge i)).symm

/-- **The underlying monoidal quasicategory of a symmetric monoidal quasicategory**: the base change
of a symmetric monoidal quasicategory along the forgetful map `N(Assoc^⊗) ⟶ N(Fin_*)` is a monoidal
quasicategory. -/
theorem SymmetricMonoidal.monoidalQuasicategory_of_isPullback {p : X ⟶ nerve FinPointed.{u}}
    [SymmetricMonoidal p] {t : X' ⟶ X} {p' : X' ⟶ nerve Assoc.{u}}
    (sq : IsPullback t p' p (nerveMap Assoc.toFinPointed.{u})) : MonoidalQuasicategory p' :=
  SymmetricMonoidal.operadicCoCartesianFibration_of_isPullback sq

namespace MonoidalQuasicategory

/-! ### Monoidal and lax monoidal functors -/

variable (p : X ⟶ nerve Assoc.{u}) (q : Y ⟶ nerve Assoc.{u})

/-- A monoidal functor from `p : C^⊗ ⟶ N(Assoc^⊗)` to `q : D^⊗ ⟶ N(Assoc^⊗)`: a map over
`N(Assoc^⊗)` preserving coCartesian edges. -/
abbrev MonoidalFunctor :=
  CoCartesianFunctor p q

/-- A lax monoidal functor from `p : C^⊗ ⟶ N(Assoc^⊗)` to `q : D^⊗ ⟶ N(Assoc^⊗)`: a map of
`∞`-operads over `N(Assoc^⊗)`. -/
abbrev LaxMonoidalFunctor :=
  InfinityOperad.HomOver.{u} (nerveMap Assoc.toFinPointed.{u}) p q

variable {p q}

/-- The underlying functor `C_⟨1⟩ ⟶ D_⟨1⟩` of a monoidal functor. -/
abbrev MonoidalFunctor.underlying (F : MonoidalFunctor p q) :
    (fiber p (nerveEquiv.symm (Assoc.mk 1)) : SSet) ⟶
      (fiber q (nerveEquiv.symm (Assoc.mk 1)) : SSet) :=
  F.fiberMap _

/-- A monoidal functor is lax monoidal. -/
abbrev MonoidalFunctor.toLax [InnerFibration p] (F : MonoidalFunctor p q) :
    LaxMonoidalFunctor p q :=
  F.toHomOver fun _ _ ↦ Assoc.isCoCartesian_of_inert

/-- The underlying functor `C_⟨1⟩ ⟶ D_⟨1⟩` of a lax monoidal functor. -/
abbrev LaxMonoidalFunctor.underlying (F : LaxMonoidalFunctor p q) :
    (fiber p (nerveEquiv.symm (Assoc.mk 1)) : SSet) ⟶
      (fiber q (nerveEquiv.symm (Assoc.mk 1)) : SSet) :=
  F.fiberMap _

/-- **Lax monoidal functors are the maps over `N(Assoc^⊗)` preserving the coCartesian edges over
inert maps.** -/
def LaxMonoidalFunctor.equivInert [InnerFibration p] [InnerFibration q] :
    LaxMonoidalFunctor p q ≃ {f : {f : X ⟶ Y // f ≫ q = p} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        FinPointed.inert (e.map (p ≫ nerveMap Assoc.toFinPointed.{u})).edge.hom →
          (e.map f.val).IsCoCartesian q} where
  toFun F := ⟨⟨F.hom, F.hom_comp⟩, fun _ _ e he hinert ↦
    F.isCoCartesian_map_of_inert (fun _ _ ↦ Assoc.isCoCartesian_of_inert) e he hinert⟩
  invFun f := .ofInert (fun _ _ ↦ Assoc.isCoCartesian_of_inert) f.val.val f.val.property f.property
  left_inv _ := InfinityOperad.HomOver.ext (InfinityOperad.HomOver.ofInert_hom _ _ _ _)
  right_inv _ := Subtype.ext (Subtype.ext (InfinityOperad.HomOver.ofInert_hom _ _ _ _))

/-- The preserving map of a lax monoidal functor is its underlying map. -/
@[simp]
lemma LaxMonoidalFunctor.equivInert_apply_val_val [InnerFibration p] [InnerFibration q]
    (F : LaxMonoidalFunctor p q) : dsimp% (equivInert F).val.val = F.hom :=
  (rfl)

/-- The lax monoidal functor given by a map preserving the coCartesian edges over inert maps has
that underlying map. -/
@[simp]
lemma LaxMonoidalFunctor.equivInert_symm_apply_hom [InnerFibration p] [InnerFibration q]
    (f : {f : {f : X ⟶ Y // f ≫ q = p} //
      ∀ ⦃x y : X _⦋0⦌⦄ (e : Edge x y), e.IsCoCartesian p →
        FinPointed.inert (e.map (p ≫ nerveMap Assoc.toFinPointed.{u})).edge.hom →
          (e.map f.val).IsCoCartesian q}) :
    dsimp% (equivInert.symm f).hom = f.val.val :=
  InfinityOperad.HomOver.ofInert_hom _ _ _ _

end MonoidalQuasicategory

end SSet
