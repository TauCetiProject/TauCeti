/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Category.ULift

/-!
# Diagrams from chains in a preorder

An assignment of a string of composable arrows to each finite nonempty chain in a
preorder determines a unique diagram if it commutes with reindexing. This is full
faithfulness of the nerve, applied after lifting both categories to a common universe.
-/

open Opposite
open scoped Simplicial

universe u v w

namespace CategoryTheory.nerve

/-- A compatible family of strings indexed by the chains of a preorder is the family
of restrictions of a unique functor. The universes of the preorder, the objects and
the morphisms of the target category may be chosen independently. -/
public theorem existsUnique_orderDiagram {I : Type w} [Preorder I] {C : Type u} [Category.{v} C]
    (s : ∀ {n : ℕ}, (Fin (n + 1) →o I) → ComposableArrows C n)
    (h : ∀ {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (f : Fin (n + 1) →o I),
      s (f.comp α) = α.monotone.functor ⋙ s f) :
    ∃! F : I ⥤ C, ∀ {n : ℕ} (f : Fin (n + 1) →o I), f.monotone.functor ⋙ F = s f := by
  let i : I ⥤ AsSmall.{max u v} I := AsSmall.up
  let p : AsSmall.{max u v} I ⥤ I := AsSmall.down
  let j : C ⥤ AsSmall.{w} C := AsSmall.up
  let q : AsSmall.{w} C ⥤ C := AsSmall.down
  let φ : nerveFunctor.obj (Cat.of (AsSmall.{max u v} I)) ⟶
      nerveFunctor.obj (Cat.of (AsSmall.{w} C)) := {
    app _ := TypeCat.ofHom fun x ↦ s (x ⋙ p).toOrderHom ⋙ j
    naturality _ _ θ := by
      refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
      exact congrArg (· ⋙ j) (h θ.unop.toOrderHom (x ⋙ p).toOrderHom) }
  obtain ⟨F, hF⟩ := nerveFunctor.map_surjective φ
  refine ⟨i ⋙ F.toFunctor ⋙ q, ?_, ?_⟩
  · intro n f
    exact congrArg (· ⋙ q) (ConcreteCategory.congr_hom (NatTrans.congr_app hF (op ⦋n⦌))
      (f.monotone.functor ⋙ i))
  · intro G hG
    have e : nerveFunctor.map (p ⋙ G ⋙ j).toCatHom = φ := by
      refine NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
      exact congrArg (· ⋙ j) (hG (x ⋙ p).toOrderHom)
    exact congrArg (fun H ↦ i ⋙ H.toFunctor ⋙ q)
      (nerveFunctor.map_injective (e.trans hF.symm))

end CategoryTheory.nerve
