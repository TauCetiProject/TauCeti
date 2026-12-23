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
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

/-!
# Generic points of irreducible effective Cartier divisors

Let `D` be an effective Cartier divisor on a locally Noetherian scheme `X` whose subscheme is
irreducible. Since the generic point `η` of `D` has no proper generization in `D`, its image in `X`
is a point of codimension one of `X` (`IsEffectiveCartier.coheight_subschemeι_of_isMax`), and it
is the only point of codimension one of `X` that lies on `D`.

This is how an irreducible effective Cartier divisor determines a prime divisor of `X`.
An integral effective Cartier divisor has stalk order one at this point, without any
Noetherian hypothesis.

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

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme} {I : X.IdealSheafData}

/-- An integral effective Cartier divisor has order one at its generic point. -/
@[simp]
theorem IsEffectiveCartier.stalkOrder_subschemeι_genericPoint (hI : I.IsEffectiveCartier)
    [IsIntegral I.subscheme] :
    I.stalkOrder (I.subschemeι (genericPoint I.subscheme)) = 1 := by
  let η := I.subschemeι (genericPoint I.subscheme)
  obtain ⟨a, ha, heq⟩ := hI.exists_stalkIdeal_eq_span_singleton η
  have hmax : IsLocalRing.maximalIdeal (X.presheaf.stalk η) = Ideal.span {a} :=
    I.stalkIdeal_subschemeι_genericPoint.symm.trans heq
  rw [stalkOrder_def, heq, Ideal.localOrder_span_singleton_eq_one_iff]
  refine ⟨hmax.symm ▸ Ideal.mem_span_singleton_self a, ?_⟩
  intro hsq
  rw [hmax, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hsq
  obtain ⟨r, hr⟩ := hsq
  have hunit : a * r = 1 := ha.isLeftRegular (by
    dsimp only
    rw [← mul_assoc, ← pow_two, ← hr, mul_one])
  exact ((IsLocalRing.mem_maximalIdeal a).mp (hmax.symm ▸ Ideal.mem_span_singleton_self a))
    (isUnit_iff_dvd_one.mpr ⟨r, hunit.symm⟩)

end AlgebraicGeometry.Scheme.IdealSheafData
