/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.GroupTheory.Coset.Card
import TauCeti.GroupTheory.DoubleCoset.Basic

/-!
# Iwahori double-coset cells

The image of the standard Iwahori under a ring homomorphism defines a double coset of
each invertible matrix. Its image in the left coset space is the Iwahori cell.
-/

public section

open Matrix TauCeti DoubleCoset

namespace RingHom

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
  {R K : Type*} [CommRing R] [IsLocalRing R] [CommRing K]

/-- The cell `I g I / I` in the left coset space of the image of the standard Iwahori. -/
def iwahoriCell (f : R →+* K) (g : GL ι K) :
    Set (GL ι K ⧸ (iwahori ι R).map (GeneralLinearGroup.map f)) :=
  QuotientGroup.mk '' doubleCoset g ((iwahori ι R).map (GeneralLinearGroup.map f))
    ((iwahori ι R).map (GeneralLinearGroup.map f))

/-- The Iwahori cell is the image of its double coset in the left coset space. -/
theorem iwahoriCell_def (f : R →+* K) (g : GL ι K) :
    iwahoriCell f g =
      QuotientGroup.mk '' doubleCoset g ((iwahori ι R).map (GeneralLinearGroup.map f))
        ((iwahori ι R).map (GeneralLinearGroup.map f)) :=
  (rfl)

/-- A left coset belongs to the Iwahori cell of `g` exactly when its representative lies in
`I g I`. -/
@[simp]
theorem mk_mem_iwahoriCell_iff (f : R →+* K) (g x : GL ι K) :
    QuotientGroup.mk x ∈ iwahoriCell f g ↔
      x ∈ doubleCoset g ((iwahori ι R).map (GeneralLinearGroup.map f))
        ((iwahori ι R).map (GeneralLinearGroup.map f)) := by
  rw [iwahoriCell_def]
  exact Subgroup.mk_mem_image_iff_of_forall_mul_mem fun _ hx _ hk ↦
    DoubleCoset.mul_mem_doubleCoset_of_mem_right
      (K := (iwahori ι R).map (GeneralLinearGroup.map f)) hx hk

end RingHom
