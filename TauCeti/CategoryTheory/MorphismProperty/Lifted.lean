/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.MorphismProperty.LiftingProperty
public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem

/-!
# Left lifting of morphism classes along adjunctions

For an adjunction `V ⊣ G`, left lifting against the image under `G` of a class `T` is
equivalent, after applying `V`, to left lifting against `T`. If `(L, R)` is a weak
factorization system, this identifies the inverse image of `L` along `V` with a left lifting
class. The inverse image is therefore closed under taking `rlp` followed by `llp`, and its
pair with its right lifting class is a weak factorization system whenever it has
factorizations.
-/

public section

namespace CategoryTheory

universe vK vM uK uM

variable {K : Type uK} [Category.{vK} K] {M : Type uM} [Category.{vM} M]

namespace Adjunction

open MorphismProperty

variable {V : K ⥤ M} {G : M ⥤ K} (adj : V ⊣ G)

include adj

/-- For `V ⊣ G`, a morphism has the left lifting property against all images under `G` of
morphisms in `T` exactly when its image under `V` has the left lifting property against `T`. -/
lemma llp_map (T : MorphismProperty M) :
    (T.map G).llp = T.llp.inverseImage V := by
  ext A B f
  constructor
  · intro hf X Y p hp
    exact (adj.hasLiftingProperty_iff f p).2 (hf _ (T.map_mem_map G p hp))
  · intro hf X Y p hp
    obtain ⟨X', Y', p', hp', ⟨e⟩⟩ := hp
    -- The map class closes the strict image under `G` by an isomorphism of arrows.
    exact (HasLiftingProperty.iff_of_arrow_iso_right f e).1
      ((adj.hasLiftingProperty_iff f p').1 (hf _ hp'))

end Adjunction

namespace MorphismProperty

/-- The left-lifted left class along a functor. Its right class is the right lifting class of
this morphism property. -/
@[expose]
def leftLifted (L : MorphismProperty M) (V : K ⥤ M) : MorphismProperty K :=
  L.inverseImage V

/-- Membership in the left-lifted left class is membership of the image morphism. This
bi-implication supplies both the introduction and elimination directions. -/
@[simp]
lemma leftLifted_iff (L : MorphismProperty M) (V : K ⥤ M) {X Y : K} (f : X ⟶ Y) :
    leftLifted L V f ↔ L (V.map f) :=
  Iff.rfl

/-- For a weak factorization system `(L, R)` and a left adjoint `V`, the left-lifted left class
is closed under `rlp` followed by `llp`. The transposition uses Mathlib's chosen right adjoint
`V.rightAdjoint`; no additional choice of a right adjoint is part of the statement. -/
lemma leftLifted_llp_rlp (L R : MorphismProperty M) [IsWeakFactorizationSystem L R]
    (V : K ⥤ M) [V.IsLeftAdjoint] :
    (L.inverseImage V).rlp.llp = L.inverseImage V := by
  let G := V.rightAdjoint
  let adj : V ⊣ G := Adjunction.ofIsLeftAdjoint V
  have h : L.inverseImage V = (R.map G).llp := by
    -- Adjunction transposition changes the generating right class, and `R.llp = L`.
    rw [adj.llp_map, llp_eq_of_wfs L R]
  -- This exhibits the left side as `W.llp.rlp.llp`, to which the Galois identity applies.
  rw [h, llp_rlp_llp]

/-- The left-lifted pair is a weak factorization system whenever this exact pair has
factorizations. -/
lemma isWeakFactorizationSystem_leftLifted (L R : MorphismProperty M)
    [IsWeakFactorizationSystem L R] (V : K ⥤ M) [V.IsLeftAdjoint]
    [HasFactorization (L.inverseImage V) (L.inverseImage V).rlp] :
    IsWeakFactorizationSystem (L.inverseImage V) (L.inverseImage V).rlp where
  rlp := rfl
  llp := leftLifted_llp_rlp L R V

end MorphismProperty

end CategoryTheory
