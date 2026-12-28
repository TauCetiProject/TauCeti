/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.RingTheory.Extension.SquareZero
public import TauCeti.RingTheory.Extension.SquareZero.Conormal

/-!
# The conormal map of `ℤ/4 → ℤ/2`

The kernel of `ℤ → ℤ/2` is `I = 2ℤ`, and `I/I² = 2ℤ/4ℤ`. The extension `ℤ/4 → ℤ/2` of `ℤ/2` by
`ℤ/2` over `ℤ`, with kernel inclusion `m ↦ 2m`, has the conormal map sending the class of `2` to
`1`: the image of `2` in `ℤ/4` is the image of `1` under the kernel inclusion. This map is nonzero,
which recovers that `ℤ/4 → ℤ/2` does not split.

## Main results

* `TauCeti.SquareZeroExtension.zmodFour_conormalMap_mk_two`: the conormal map of `ℤ/4 → ℤ/2` sends
  the class of `2` to `1`.
* `TauCeti.SquareZeroExtension.zmodFour_conormalMap_ne_zero`: this conormal map is nonzero.
-/

public section

namespace TauCeti

namespace SquareZeroExtension

open Algebra

variable (h : Function.Surjective (Algebra.ofId ℤ (ZMod 2)))

/-- The conormal map of `ℤ/4 → ℤ/2` sends the class of `2 ∈ 2ℤ` to `1`. -/
theorem zmodFour_conormalMap_mk_two (hr : (2 : ℤ) ∈ RingHom.ker (algebraMap ℤ (ZMod 2))) :
    zmodFour.conormalMap h (Extension.Cotangent.mk ⟨2, hr⟩) = 1 :=
  -- The kernel inclusion sends `1` to `2`, which is also the image of `2 ∈ ℤ` in `ℤ/4`.
  (zmodFour.conormalMap_mk_eq_iff h hr).2 (by decide : (2 * ((1 : ZMod 2).val : ZMod 4)) = 2)

/-- The conormal map of `ℤ/4 → ℤ/2` is nonzero. -/
theorem zmodFour_conormalMap_ne_zero : zmodFour.conormalMap h ≠ 0 := fun h0 ↦ by
  simpa [h0] using zmodFour_conormalMap_mk_two h (RingHom.mem_ker.2 (by decide))

end SquareZeroExtension

end TauCeti
