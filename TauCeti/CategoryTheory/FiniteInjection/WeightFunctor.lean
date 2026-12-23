/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.CategoryTheory.Types.Basic
public import TauCeti.CategoryTheory.FiniteInjection
import Mathlib.Logic.Function.Basic

/-!
# Extension of weights along finite injections

`TauCeti.FinInj.weightFunctor M` sends a finite set to its `M`-valued weight functions and
extends them by zero along each injection.
-/

public section

open CategoryTheory

namespace TauCeti.FinInj

/-- The covariant functor `Fin n ↦ (Fin n → M)` extending weight vectors by `0` along
injections. -/
noncomputable abbrev weightFunctor (M : Type v) [Zero M] : FinInj ⥤ Type v where
  obj m := Fin m.len → M
  map f := TypeCat.ofHom fun w ↦ Function.extend (FinInj.toEmbedding f) w 0
  map_id X := by
    have h : ⇑(FinInj.toEmbedding (𝟙 X)) = id := funext (FinInj.id_apply X)
    apply TypeCat.homEquiv.injective
    -- TypeCat.homEquiv forgets the ofHom wrapper, leaving the extension function.
    change (fun w : Fin X.len → M ↦ Function.extend (FinInj.toEmbedding (𝟙 X)) w 0) = id
    rw [h]
    exact funext fun w ↦ Function.extend_id w 0
  map_comp {X Y Z} f g := by
    have h : ⇑(FinInj.toEmbedding (f ≫ g)) =
        FinInj.toEmbedding g ∘ FinInj.toEmbedding f := funext (FinInj.comp_apply f g)
    refine TypeCat.homEquiv.injective (funext fun w ↦ ?_)
    -- Evaluation of TypeCat.ofHom exposes extension along the composite embedding.
    change Function.extend (FinInj.toEmbedding (f ≫ g)) w 0 = _
    rw [h]
    exact Function.Injective.extend_comp (FinInj.toEmbedding f).injective
      (FinInj.toEmbedding g).injective w (0 : Fin Z.len → M)

/-- A finite injection acts on weight functions by extension by zero. -/
theorem weightFunctor_map_apply {M : Type v} [Zero M] {X Y : FinInj} (f : X ⟶ Y)
    (w : Fin X.len → M) :
    (weightFunctor M).map f w = Function.extend (FinInj.toEmbedding f) w 0 := (rfl)

/-- The weight functor extends a weight vector by zero along an injection. -/
@[simp↓]
theorem weightFunctor_map_homMk_apply {M : Type v} [Zero M] {m n : ℕ} (f : Fin m ↪ Fin n)
    (w : Fin m → M) :
    (weightFunctor M).map (FinInj.homMk f) w = Function.extend f w 0 := by
  rw [weightFunctor_map_apply, FinInj.toEmbedding_homMk]

end TauCeti.FinInj
