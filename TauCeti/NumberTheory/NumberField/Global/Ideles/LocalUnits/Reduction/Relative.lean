/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalUnits.Reduction.Basic
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Residue.Product

/-!
# Reduction of local units at a product modulus

Let `K` be a number field, `p` a nonzero natural number and `𝔣` a modulus of `K` with
finite part prime to `(p)`. At every level `n`, including zero, the residue of the extended
tuple has component modulo `(pⁿ)` given by local reduction and component one at `𝔣`.

The product modulus calculation is adapted from Tau Ceti PR #65190.
-/

public section

open NumberField IsDedekindDomain FiniteAdeleRing

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [NeZero p] {𝔣 : Modulus K}
  (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 K)}))

/-- If `p ≠ 0` and `𝔣.finitePart` is prime to `(p)`, reduction at every level `n`, including
zero, gives the residue modulo `(pⁿ)` extended by one at `𝔣`. -/
theorem unitsMap_integralAdelesToQuotient_toIntegralAdelesUnits
    (u : LocalUnitsAt (𝓞 K) K p) (n : ℕ) :
    Units.map (integralAdelesToQuotient K
        (Modulus.spanNat K (p ^ n) * 𝔣).finitePart_ne_bot).toMonoidHom
        (toIntegralAdelesUnits (𝓞 K) K p u) =
      IsCoprime.extendResidueUnit (𝔮 := Modulus.spanNat K (p ^ n)) (𝔣 := 𝔣)
        (by rw [Modulus.spanNat_pow_finitePart]; exact hc.symm.pow_left)
        (reduction (𝓞 K) K p n u) := by
  -- The finite part of the spanNat modulus is definitionally the span used by reduction.
  apply (IsCoprime.eq_extendResidueUnit_iff _ _ _).mpr
  constructor <;> apply Units.ext
  · simpa only [coe_finiteUnitsMap, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, factor_integralAdelesToQuotient] using!
      (coe_reduction (𝓞 K) K p n u).symm
  · simp [integralAdelesToQuotient_toIntegralAdelesUnits_eq_one_of_isCoprime K p _ hc]

end TauCeti.GlobalNumberFields.LocalUnitsAt
