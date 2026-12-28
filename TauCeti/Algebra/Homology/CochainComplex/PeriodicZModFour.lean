/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import TauCeti.Examples.Algebra.Homology.UnboundedFlat
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Algebra.Module.ZMod.Injective

/-!
# An acyclic complex of injectives over ℤ/4

The acyclic complex `TauCeti.UnboundedFlat.complex` has injective terms
(`TauCeti.UnboundedFlat.injective_complex_X`) but fails to be K-injective
(`TauCeti.UnboundedFlat.not_isKInjective_complex`). Thus the lower bound in
`CochainComplex.isKInjective_of_injective` cannot be dropped.

## References

* J. Lurie, *Higher Algebra*, §1.3.5, for the injective model on unbounded complexes.
-/

public section

open CategoryTheory

namespace TauCeti.UnboundedFlat

/-- Each term is injective because ℤ/4 is self-injective. -/
instance injective_complex_X (n : ℤ) : Injective (complex.X n) := by
  rw [complex, alternatingMulRightComplex_X]
  exact Module.injective_object_of_injective_module _ _

/-- A contracting homotopy would express one in ℤ/4 as a sum of two even elements. -/
theorem not_isKInjective_complex : ¬ complex.IsKInjective := by
  intro h
  let H := CochainComplex.IsKInjective.homotopyZero (𝟙 complex) acyclic_complex
  have eq := H.comm_apply_of_rel (ComplexShape.up_mk (0 : ℤ) 1 rfl)
    (ComplexShape.up_mk (-1 : ℤ) 0 rfl) 1
  -- Expose the linear maps to evaluate both differentials on elements of ℤ/4.
  change (1 : ZMod 4) = (H.hom 1 0).hom ((complex.d 0 1).hom 1) +
    (complex.d (-1) 0).hom ((H.hom 0 (-1)).hom 1) + 0 at eq
  have hd {i j : ℤ} (hij : i + 1 = j) (x : ZMod 4) :
      (complex.d i j).hom x = x * 2 := by
    simpa only [ite_self] using
      alternatingMulRightComplex_d_apply (a := (2 : ZMod 4)) (b := 2)
        (by decide) (by decide) hij x
  rw [hd (i := 0) (j := 1) rfl, hd (i := -1) (j := 0) rfl,
    add_zero, mul_two, map_add] at eq
  have odd : ∀ a b : ZMod 4, 1 ≠ a + a + b * 2 := by decide
  exact odd _ _ eq

end TauCeti.UnboundedFlat
