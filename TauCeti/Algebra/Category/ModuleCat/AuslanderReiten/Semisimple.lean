/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.CategoryTheory.Preadditive.Radical.IrreducibleMorphismQuiver.Valued
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Preadditive.Schur
import TauCeti.Algebra.Category.ModuleCat.Indecomposable
import TauCeti.Algebra.Category.ModuleCat.RepresentationFinite

/-!
# Weak components of the valued Auslander–Reiten quiver of a semisimple ring

Over a semisimple ring every indecomposable module is simple, and Schur's lemma leaves no
irreducible maps between simple modules. Thus every vertex of the valued quiver is its own weak
component. In particular, the valued quiver of finitely generated modules over the product of
two fields has exactly two weak components, corresponding to the simple modules of the two
factors.

The description uses the definition of the valued Auslander–Reiten quiver in Auslander, Reiten
and Smalø, *Representation Theory of Artin Algebras*, Cambridge University Press (1995),
§VII.1, p. 225. The product example illustrates the indecomposability hypothesis in their
connectedness criterion, Theorem VII.2.1.
-/

public section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace TauCeti.IrreducibleMorphismQuiver

universe u v w

variable {R : Type u} {A : Type v} [CommRing R] [Ring A] [Algebra R A] [IsSemisimpleRing A]

/-- The valued quiver of any class of modules over a semisimple ring has no arrows. -/
@[simp]
theorem valuationMatrix_eq_none_of_isSemisimpleRing (P : ObjectProperty (ModuleCat.{w} A))
    (a b : IrreducibleMorphismQuiver R P) : valuationMatrix R P a b = none := by
  have hsimple (x : IrreducibleMorphismQuiver R P) : Simple x.representative :=
    (simple_iff_isSimpleModule' _).mpr
      ((indecomposable_iff_isIndecomposableModule _).mp x.representative_property.2).isSimpleModule
  have := hsimple a
  have := hsimple b
  have : Subsingleton (irreducibleMorphismSpace R a.representative b.representative) :=
    subsingleton_irreducibleMorphismSpace_iff.mpr fun _ hf ↦
      hf.not_isIso (isIso_of_hom_simple hf.ne_zero)
  rw [valuationMatrix_eq_none_iff, irreducibleMorphismValuation_fst,
    Module.finrank_zero_of_subsingleton]
  simp

variable (R) in
/-- Each vertex of the valued quiver of a class of modules over a semisimple ring gives a
distinct weak component, and every weak component is of this form. -/
noncomputable def equivWeaklyConnectedComponentOfIsSemisimpleRing
    (P : ObjectProperty (ModuleCat.{w} A)) :
    IrreducibleMorphismQuiver R P ≃
      Quiver.WeaklyConnectedComponent (ValuedQuiver (valuationMatrix R P)) :=
  Equiv.ofBijective (fun a ↦ Quiver.WeaklyConnectedComponent.mk (ValuedQuiver.of a)) (by
    constructor
    · intro a b hab
      obtain ⟨p⟩ := (Quiver.WeaklyConnectedComponent.eq _ _).mp hab
      cases p with
      | nil => rfl
      | cons _ f =>
        rcases f with f | f
        all_goals simpa using ValuedQuiver.eq_some_valuation f
    · intro c
      have hs : Function.Surjective (Quiver.WeaklyConnectedComponent.mk :
          ValuedQuiver (valuationMatrix R P) → _) := Quotient.mk_surjective
      obtain ⟨⟨a⟩, rfl⟩ := hs c
      exact ⟨a, rfl⟩)

/-- The component equivalence sends each vertex to the component of that vertex. -/
@[simp]
theorem equivWeaklyConnectedComponentOfIsSemisimpleRing_apply
    (P : ObjectProperty (ModuleCat.{w} A)) (a : IrreducibleMorphismQuiver R P) :
    equivWeaklyConnectedComponentOfIsSemisimpleRing R P a =
      Quiver.WeaklyConnectedComponent.mk (ValuedQuiver.of a) :=
  (rfl)

/-- The inverse component equivalence recovers the vertex from its component. -/
@[simp]
theorem equivWeaklyConnectedComponentOfIsSemisimpleRing_symm_mk
    (P : ObjectProperty (ModuleCat.{w} A)) (a : IrreducibleMorphismQuiver R P) :
    (equivWeaklyConnectedComponentOfIsSemisimpleRing R P).symm
      (Quiver.WeaklyConnectedComponent.mk (ValuedQuiver.of a)) = a := by
  rw [← equivWeaklyConnectedComponentOfIsSemisimpleRing_apply, Equiv.symm_apply_apply]

/-- For fields `k` and `ℓ` that are algebras over a commutative ring `R`, the valued
Auslander–Reiten quiver of `k × ℓ` over `R` has exactly two weak components. -/
theorem card_weaklyConnectedComponent_valuationMatrix_prod_field (R : Type*) [CommRing R]
    (k ℓ : Type*) [Field k] [Field ℓ] [Algebra R k] [Algebra R ℓ]
    [Small.{w} k] [Small.{w} ℓ] :
    Nat.card (Quiver.WeaklyConnectedComponent
      (ValuedQuiver (valuationMatrix R fun M : ModuleCat.{w} (k × ℓ) ↦
        Module.Finite (k × ℓ) M))) = 2 :=
  calc _ = Nat.card (IrreducibleMorphismQuiver R fun M : ModuleCat.{w} (k × ℓ) ↦
          Module.Finite (k × ℓ) M) :=
        (Nat.card_congr (equivWeaklyConnectedComponentOfIsSemisimpleRing R _)).symm
    _ = Nat.card (Skeleton (ObjectProperty.FullSubcategory
          fun M : ModuleCat.{w} (k × ℓ) ↦ Module.Finite (k × ℓ) M ∧ Indecomposable M)) :=
        Nat.card_congr IrreducibleMorphismQuiver.equivSkeleton
    _ = 2 := card_skeleton_finite_indecomposable_prod_field k ℓ

end TauCeti.IrreducibleMorphismQuiver
