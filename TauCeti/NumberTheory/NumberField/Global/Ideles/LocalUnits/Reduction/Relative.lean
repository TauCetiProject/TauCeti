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

For nonzero `p` and a base with finite part prime to `(p)`, extension by one agrees
with extension of the residue at every level, including zero.
-/

public section

open NumberField IsDedekindDomain FiniteAdeleRing

namespace TauCeti.GlobalNumberFields.LocalUnitsAt

variable {K : Type*} [Field K] [NumberField K] (p : ℕ) [NeZero p] {𝔣 : Modulus K}
  (hc : IsCoprime 𝔣.finitePart (Ideal.span {(p : 𝓞 K)}))

/-- If `p ≠ 0` and `𝔣.finitePart` is prime to `(p)`, reduction at every level `n`, including
zero, gives the residue modulo `(pⁿ)` extended by one at `𝔣`. -/
theorem unitsMap_integralAdelesToQuotient_toIntegralAdeles (u : LocalUnitsAt K p) (n : ℕ) :
    Units.map (integralAdelesToQuotient K
        (Modulus.spanNat K (p ^ n) * 𝔣).finitePart_ne_bot).toMonoidHom (toIntegralAdeles K p u) =
      (Modulus.isCoprime_spanNat_pow_finitePart p hc n).extendResidueUnit (reduction K p n u) := by
  rw [IsCoprime.eq_extendResidueUnit_iff]
  constructor <;> apply Units.ext <;>
    simp [integralAdelesToQuotient_toIntegralAdeles_eq_one_of_isCoprime K p _ hc]

end TauCeti.GlobalNumberFields.LocalUnitsAt
