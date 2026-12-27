/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Set.Finite.Lattice
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Coordinates in a semidirect product

This file gives the coordinates of the evaluation of a word at a tuple in a semidirect product
`N ⋊ Q` for the trivial action. It also shows that, if `Q` acts through a finite group of
automorphisms, conjugation preserves the sets of elements with finitely many `N`-coordinates.

## Main results

* `SemidirectProduct.freeGroupLift_mk`: for the trivial action, words are evaluated in each
  coordinate.
* `SemidirectProduct.finite_image_left_image_conj_iff`: conjugation preserves finiteness of the set
  of `N`-coordinates, if `Q` acts through a finite group.
-/

public section

namespace SemidirectProduct

variable {N Q : Type*} [Group N] [Group Q]

/-- For the trivial action, a word is evaluated in each coordinate. -/
theorem freeGroupLift_mk {ι : Type*} (x : ι → N) (s : ι → Q) (w : FreeGroup ι) :
    FreeGroup.lift (fun i ↦ (⟨x i, s i⟩ : N ⋊[(1 : Q →* MulAut N)] Q)) w =
      ⟨FreeGroup.lift x w, FreeGroup.lift s w⟩ := by
  let e : N ⋊[(1 : Q →* MulAut N)] Q ≃* N × Q := mulEquivProd
  exact SemidirectProduct.ext
    (FreeGroup.hom_map_lift ((MonoidHom.fst N Q).comp e.toMonoidHom) _ w)
    (FreeGroup.hom_map_lift ((MonoidHom.snd N Q).comp e.toMonoidHom) _ w)

/-- If `Q` acts on `N` through a finite group of automorphisms, conjugation in `N ⋊ Q` preserves the
sets of elements with finitely many `N`-coordinates. -/
@[simp]
theorem finite_image_left_image_conj_iff {φ : Q →* MulAut N} [Finite φ.range] {S : Set (N ⋊[φ] Q)}
    (x : N ⋊[φ] Q) : (left '' (MulAut.conj x '' S)).Finite ↔ (left '' S).Finite := by
  have key (y : N ⋊[φ] Q) {T : Set (N ⋊[φ] Q)} (hT : (left '' T).Finite) :
      (left '' (MulAut.conj y '' T)).Finite := by
    -- The coordinate of `y * z * y⁻¹` depends only on that of `z` and on an automorphism in the
    -- range of `φ`.
    refine (hT.image2 (fun n e ↦ y.left * φ y.right n * e y.left⁻¹)
      (Set.toFinite (φ.range : Set (MulAut N)))).subset ?_
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z.left, ⟨z, hz, rfl⟩, φ (y.right * z.right * y.right⁻¹), ⟨_, rfl⟩, by simp⟩
  refine ⟨fun h ↦ ?_, key x⟩
  simpa [Set.image_image, mul_assoc] using key x⁻¹ h

end SemidirectProduct
