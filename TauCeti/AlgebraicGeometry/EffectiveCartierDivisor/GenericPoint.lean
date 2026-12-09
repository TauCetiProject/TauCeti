/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.GenericPoint
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Generic points of irreducible effective Cartier divisors

Let `D` be an effective Cartier divisor on a locally Noetherian scheme `X` whose subscheme is
irreducible. Since the generic point `η` of `D` has no proper generization in `D`, its image in `X`
is a point of codimension one of `X` (`IsEffectiveCartier.coheight_subschemeι_of_isMax`), and it
is the only point of codimension one of `X` that lies on `D`.

This is how an irreducible effective Cartier divisor determines a prime divisor of `X`.

## References

* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/EffectiveCartierDivisor/Integral.lean`.
-/

public section

open Order TopologicalSpace

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} [IsLocallyNoetherian X] {I : X.IdealSheafData} [IrreducibleSpace I.subscheme]

/-- **An irreducible effective Cartier divisor has codimension one.** The image of the generic
point of an irreducible effective Cartier divisor is a point of codimension one of the ambient
locally Noetherian scheme. -/
theorem IsEffectiveCartier.coheight_subschemeι_genericPoint (hI : I.IsEffectiveCartier) :
    coheight (I.subschemeι (genericPoint I.subscheme)) = 1 :=
  hI.coheight_subschemeι_of_isMax TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint

/-- The image of the generic point is the only point of codimension one of `X` on an irreducible
effective Cartier divisor. -/
theorem IsEffectiveCartier.mem_support_iff_eq_subschemeι_genericPoint
    (hI : I.IsEffectiveCartier) {x : X} (hx : coheight x = 1) :
    x ∈ I.support ↔ x = I.subschemeι (genericPoint I.subscheme) := by
  let η := I.subschemeι (genericPoint I.subscheme)
  rw [← SetLike.mem_coe, I.support_eq_closure_subschemeι_genericPoint,
    ← specializes_iff_mem_closure]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ specializes_refl _⟩
  by_contra hne
  -- A proper specialization of `η` would have codimension at least two.
  have hle := coheight_add_one_le (show x < η from ⟨h, fun hs ↦ hne (hs.antisymm h).eq⟩)
  rw [hx, hI.coheight_subschemeι_genericPoint] at hle
  norm_num at hle

end AlgebraicGeometry.Scheme.IdealSheafData
