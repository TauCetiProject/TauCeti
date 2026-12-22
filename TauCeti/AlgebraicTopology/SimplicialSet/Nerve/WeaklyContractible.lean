/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import TauCeti.AlgebraicTopology.SimplicialSet.Nerve.NatTrans
public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Weakly contractible nerves

A natural transformation `η : F ⟶ G` induces a simplicial homotopy from `nerveMap F` to
`nerveMap G` (`CategoryTheory.NatTrans.nerveHomotopy`). Homotopy of maps into a Kan complex is
an equivalence relation, so functors joined by a zigzag of natural transformations, in either
direction, induce homotopic maps into every Kan complex after composing with a map out of the
nerve of their target (`CategoryTheory.Zigzag.nonempty_homotopy_nerveMap_comp`).

Hence a category whose identity functor is joined by a zigzag to a constant functor has a weakly
contractible nerve (`CategoryTheory.Zigzag.isWeaklyContractible_nerve`): every map from
the nerve to a Kan complex is homotopic to a constant map. In particular this holds for a
category with a terminal or an initial object
(`CategoryTheory.Limits.IsTerminal.isWeaklyContractible_nerve`,
`CategoryTheory.Limits.IsInitial.isWeaklyContractible_nerve`). This is the simplicial form of
Quillen's observation that such categories have contractible classifying spaces
(`TauCeti.CategoryTheory.contractibleSpace_classifyingSpace_of_zigzag`).

For an endofunctor `J` of `D` with natural transformations `ι : J ⟶ 𝟭 D` and `τ` from `J` to a
constant functor, the category `StructuredArrow x (Functor.diag D)` of objects `Y` with maps
`x.1 ⟶ Y` and `x.2 ⟶ Y` has a weakly contractible nerve whenever the components of `ι` at `x.1`
and `x.2` are split epimorphisms
(`CategoryTheory.Functor.isWeaklyContractible_nerve_structuredArrow_diag`): applying `J` and
precomposing with sections of `ι` gives an endofunctor of this category, which `ι` and `τ` join to
the identity functor and to a constant functor.

## References

* D. Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Math. 341 (1973), §1, Prop. 2 and
  its Corollaries 1 and 2.
-/

public section

open CategoryTheory SSet Simplicial CategoryTheory.Prod

universe v u

namespace CategoryTheory.Zigzag

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-- Functors joined by a zigzag of natural transformations induce homotopic maps from the nerve
of the source to a Kan complex `Z`, after composition with any map `g` from the nerve of the
target to `Z`. -/
theorem nonempty_homotopy_nerveMap_comp {F G : C ⥤ D} (h : Zigzag F G)
    {Z : SSet.{max u v}} [KanComplex Z] (g : nerve D ⟶ Z) :
    Nonempty (Homotopy (nerveMap F ≫ g) (nerveMap G ≫ g)) := by
  induction h with
  | refl => exact ⟨.ofEq rfl⟩
  | tail _ hzag ih =>
    obtain ⟨H⟩ := ih
    obtain ⟨⟨η⟩⟩ | ⟨⟨η⟩⟩ := hzag
    · exact H.nonempty_trans (η.nerveHomotopy.postcomp g)
    · obtain ⟨H'⟩ := (η.nerveHomotopy.postcomp g).nonempty_symm
      exact H.nonempty_trans H'

/-- A category whose identity functor is joined by a zigzag of natural transformations to the
constant functor at some object has a weakly contractible nerve. -/
theorem isWeaklyContractible_nerve {c : C}
    (h : Zigzag (𝟭 C) ((Functor.const C).obj c)) : IsWeaklyContractible (nerve C) := by
  let x : (nerve C) _⦋0⦌ := nerve.objEquiv.symm (nerveEquiv.symm c)
  let p := stdSimplex.isTerminalObj₀.from (nerve C)
  rw [isWeaklyContractible_iff_isWeakHomotopyEquivalence p,
    isWeakHomotopyEquivalence_iff_homotopy]
  refine fun Z _ ↦ ⟨fun g ↦ ⟨const (g.app _ x), ?_⟩, fun f f' ⟨H⟩ ↦ ?_⟩
  · -- The zigzag gives a homotopy from `g` to the constant map at the image of `x`.
    obtain ⟨H⟩ := h.nonempty_homotopy_nerveMap_comp g
    rw [TauCeti.nerveMap_id, Category.id_comp, TauCeti.nerveMap_const, const_comp] at H
    obtain ⟨H⟩ := H.nonempty_symm
    rw [comp_const]
    exact ⟨H⟩
  · -- Restricting a homotopy between maps through `Δ[0]` along `x` recovers the two maps.
    have hx : (const x : Δ[0] ⟶ nerve C) ≫ p = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
    have H' := H.precomp (const x : Δ[0] ⟶ nerve C)
    rw [← Category.assoc, ← Category.assoc, hx, Category.id_comp, Category.id_comp] at H'
    exact ⟨H'⟩

end CategoryTheory.Zigzag

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- A category with a terminal object has a weakly contractible nerve: the arrows to the terminal
object form a natural transformation from the identity functor to a constant functor. -/
theorem IsTerminal.isWeaklyContractible_nerve {t : C} (ht : IsTerminal t) :
    IsWeaklyContractible (nerve C) :=
  Zigzag.isWeaklyContractible_nerve (c := t)
    (Zigzag.of_hom ((Functor.isTerminalConst C ht).from (𝟭 C)))

/-- A category with an initial object has a weakly contractible nerve: the arrows from the initial
object form a natural transformation from a constant functor to the identity functor. -/
theorem IsInitial.isWeaklyContractible_nerve {i : C} (hi : IsInitial i) :
    IsWeaklyContractible (nerve C) :=
  Zigzag.isWeaklyContractible_nerve (c := i)
    (Zigzag.of_inv ((Functor.isInitialConst C hi).to (𝟭 C)))

end CategoryTheory.Limits

namespace CategoryTheory.Functor

section StructuredArrowDiag

variable {D : Type u} [Category.{v} D] (J : D ⥤ D) (ι : J ⟶ 𝟭 D) {d : D}
  (τ : J ⟶ (Functor.const D).obj d) (x : D × D) [IsSplitEpi (ι.app x.1)] [IsSplitEpi (ι.app x.2)]

/-- The endofunctor of `StructuredArrow x (Functor.diag D)` applying `J` to an object `Y` with
maps `x.1 ⟶ Y` and `x.2 ⟶ Y`, precomposed with the sections of `ι` at `x.1` and `x.2`. -/
private noncomputable def coneFunctor :
    StructuredArrow x (Functor.diag D) ⥤ StructuredArrow x (Functor.diag D) :=
  -- The composites `Functor.diag D ⋙ J.prod J` and `J ⋙ Functor.diag D` agree by definition.
  StructuredArrow.map₂ (F := J) (G := J.prod J)
    (section_ (ι.app x.1) ×ₘ section_ (ι.app x.2)) (𝟙 (J ⋙ Functor.diag D))

/-- The object `d` of `StructuredArrow x (Functor.diag D)`, with the maps given by `τ`. -/
private noncomputable def coneObj : StructuredArrow x (Functor.diag D) :=
  StructuredArrow.mk (Y := d)
    ((section_ (ι.app x.1) ≫ τ.app x.1) ×ₘ (section_ (ι.app x.2) ≫ τ.app x.2))

/-- `ι` gives a natural transformation from `coneFunctor` to the identity functor. -/
private noncomputable def coneFunctorToId : coneFunctor J ι x ⟶ 𝟭 _ where
  app A := StructuredArrow.homMk (ι.app A.right) (by
    have h₁ := ι.naturality A.hom.1
    have h₂ := ι.naturality A.hom.2
    dsimp at h₁ h₂ ⊢
    ext <;> simp [coneFunctor, h₁, h₂])
  naturality _ _ φ := by ext; exact ι.naturality φ.right

/-- `τ` gives a natural transformation from `coneFunctor` to the constant functor at `coneObj`. -/
private noncomputable def coneFunctorToConst :
    coneFunctor J ι x ⟶ (Functor.const _).obj (coneObj J ι τ x) where
  app A := StructuredArrow.homMk (τ.app A.right) (by
    have h₁ := τ.naturality A.hom.1
    have h₂ := τ.naturality A.hom.2
    dsimp at h₁ h₂ ⊢
    ext <;> simp [coneFunctor, coneObj, h₁, h₂])
  naturality _ _ φ := by ext; exact τ.naturality φ.right

include ι τ in
/-- Let `J` be an endofunctor of `D` with natural transformations `ι : J ⟶ 𝟭 D` and `τ` from `J`
to the constant functor at `d`. If the components of `ι` at the two components of `x : D × D` are
split epimorphisms, then the category of objects `Y` with maps `x.1 ⟶ Y` and `x.2 ⟶ Y` has a
weakly contractible nerve: `ι` and `τ` join its identity functor to a constant functor. -/
theorem isWeaklyContractible_nerve_structuredArrow_diag :
    IsWeaklyContractible (nerve (StructuredArrow x (Functor.diag D))) :=
  Zigzag.isWeaklyContractible_nerve (c := coneObj J ι τ x)
    ((Zigzag.of_inv (coneFunctorToId J ι x)).trans (Zigzag.of_hom (coneFunctorToConst J ι τ x)))

end StructuredArrowDiag

end CategoryTheory.Functor
