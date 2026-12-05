/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.Residue.Translate
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.Nilpotent

/-!
# Tests: the Auslander–Reiten translate over `ℤ/p²ℤ`

For a prime `p`, the Auslander–Reiten translate of the residue field `ℤ/pℤ` over `ℤ/p²ℤ` is
`ℤ/pℤ`, computed with any coefficient module `E` of Matlis duality. This is the case
`R = ℤ/p²ℤ`, `ε = p` of `FGModuleCat.nonempty_arTranslate_residueFG_iso`.
-/

open CategoryTheory IsLocalRing

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **`τ (ℤ/pℤ) ≅ ℤ/pℤ` over `ℤ/p²ℤ`**, for every coefficient module `E` of Matlis duality. The
residue sequence `0 ⟶ ℤ/pℤ ⟶ ℤ/p²ℤ ⟶ ℤ/pℤ ⟶ 0` is almost split, so its left-hand end is the
translate of its right-hand end. -/
example (E : Type) [AddCommGroup E] [Module (ZMod (p ^ 2)) E] [Module.Injective (ZMod (p ^ 2)) E]
    [Module.Finite (ZMod (p ^ 2)) E] (hE : ∀ 𝔪 : Ideal (ZMod (p ^ 2)), 𝔪.IsMaximal →
      Module.length (ZMod (p ^ 2)) (ZMod (p ^ 2) ⧸ 𝔪 →ₗ[ZMod (p ^ 2)] E) = 1) :
    Nonempty (FGModuleCat.arTranslate.{0, 0, 0} (ZMod (p ^ 2)) E (residueFG (ZMod (p ^ 2))) ≅
      residueFG (ZMod (p ^ 2))) :=
  FGModuleCat.nonempty_arTranslate_residueFG_iso (ZMod.maximalIdeal_prime_pow_eq_span p 2)
    (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl)
    (ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two) E hE

end TauCeti
