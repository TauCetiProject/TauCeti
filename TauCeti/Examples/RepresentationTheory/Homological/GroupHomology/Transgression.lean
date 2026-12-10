/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Transgression

/-!
# The sign of bar transgression over `𝔽₃`

For the Heisenberg projection onto the two noncentral coordinates, the ordered bar class
of the two coordinate generators transgresses to the central coordinate `2`. The commutator
of the lifts has coordinate `1`, so this example distinguishes the two signs.
-/

public section

open scoped commutatorElement

namespace TauCeti.Examples

open HeisenbergGroup TauCeti.groupHomology MonoidHom.KerCoinvariants

/-- The ordered torus class transgresses to the central coordinate `2` of the Heisenberg group
over `𝔽₃`. -/
theorem barTransgression_heisenberg_zmod_three :
    (((equivKerOfLeCenter (projXY (R := ZMod 3))
        (ker_projXY.trans_le zAxis_le_center))
      (barTransgression (q := projXY) (by
        intro a
        exact ⟨⟨a.toAdd.1, a.toAdd.2, 0⟩, by simp [projXY_apply]⟩)
        (homologicalCommutator ℤ (Commute.all
          (projXY (⟨1, 0, 0⟩ : HeisenbergGroup (ZMod 3))) (projXY ⟨0, 1, 0⟩)))).toMul :
      HeisenbergGroup (ZMod 3))).z = 2 := by
  rw [barTransgression_homologicalCommutator (q := projXY (R := ZMod 3)),
    toMul_ofMul, equivKerOfLeCenter_mk]
  simp only [commutatorElement_eq]
  decide

end TauCeti.Examples
