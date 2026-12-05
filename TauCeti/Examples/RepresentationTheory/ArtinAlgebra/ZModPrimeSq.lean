/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Algebra.Category.FGModuleCat.AlmostSplit.Sequence
import TauCeti.Algebra.Category.FGModuleCat.Residue.AlmostSplit
import TauCeti.Algebra.Category.FGModuleCat.Residue.Indecomposable
import TauCeti.CategoryTheory.AlmostSplit.Sequence
import TauCeti.CategoryTheory.AlmostSplit.Uniqueness
import TauCeti.Data.ZMod.LocalRing
import TauCeti.Data.ZMod.Nilpotent
import TauCeti.RingTheory.MatlisDuality.Semilocal

/-!
# Tests: the Auslander–Reiten translate over `ℤ/p²ℤ`

For a prime `p`, the Auslander–Reiten translate of the residue field `ℤ/pℤ` over `ℤ/p²ℤ` is
`ℤ/pℤ`, computed with any coefficient module `E` of Matlis duality, for instance one given by
`TauCeti.exists_injective_finite_length_quotient_linearMap_eq_one`. The almost-split sequence
ending at `ℤ/pℤ` is the residue sequence `0 ⟶ ℤ/pℤ ⟶ ℤ/p²ℤ ⟶ ℤ/pℤ ⟶ 0`
(`TauCeti.isAlmostSplit_residueSequence`), and almost-split sequences with the same right-hand
end have isomorphic left-hand ends.
-/

open CategoryTheory IsLocalRing

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- **`τ (ℤ/pℤ) ≅ ℤ/pℤ` over `ℤ/p²ℤ`**, for every coefficient module `E` of Matlis duality. The
residue sequence `0 ⟶ ℤ/pℤ ⟶ ℤ/p²ℤ ⟶ ℤ/pℤ ⟶ 0` is almost split, and so is the sequence
`0 ⟶ τ (ℤ/pℤ) ⟶ Y ⟶ ℤ/pℤ ⟶ 0` of the Auslander–Reiten theorem; their left-hand ends agree. -/
example (E : Type) [AddCommGroup E] [Module (ZMod (p ^ 2)) E] [Module.Injective (ZMod (p ^ 2)) E]
    [Module.Finite (ZMod (p ^ 2)) E] (hE : ∀ 𝔪 : Ideal (ZMod (p ^ 2)), 𝔪.IsMaximal →
      Module.length (ZMod (p ^ 2)) (ZMod (p ^ 2) ⧸ 𝔪 →ₗ[ZMod (p ^ 2)] E) = 1) :
    Nonempty (FGModuleCat.arTranslate.{0, 0, 0} (ZMod (p ^ 2)) E (residueFG (ZMod (p ^ 2))) ≅
      residueFG (ZMod (p ^ 2))) := by
  have hm := ZMod.maximalIdeal_prime_pow_eq_span p 2
  have hε : (p : ZMod (p ^ 2)) * p = 0 := by
    rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le p le_rfl
  have hε₀ : (p : ZMod (p ^ 2)) ≠ 0 := by
    simpa using ZMod.natCast_self_pow_ne_zero (Fact.out : p.Prime).one_lt one_lt_two
  have hS' := isAlmostSplit_residueSequence hm hε hε₀
  obtain ⟨Y, i, q, h, hS⟩ := FGModuleCat.exists_isAlmostSplit_arTranslate (ZMod (p ^ 2)) E hE
    (residueFG (ZMod (p ^ 2))) (indecomposable_residueFG _) hS'.not_projective_X₃
  exact hS.nonempty_iso_X₁ hS' (Iso.refl _)

end TauCeti
