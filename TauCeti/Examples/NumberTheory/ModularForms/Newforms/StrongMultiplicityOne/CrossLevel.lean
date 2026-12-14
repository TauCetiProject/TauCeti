/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.CrossLevel

/-!
# Checks for strong multiplicity one across levels

* Doubling a newform `f` gives a cusp form with `a₁ = 2`. A newform has `a₁ = 1`, so no newform
  of any level has the function `2 f`. Strong multiplicity one across levels,
  `Newform.exists_level_eq_and_χ_eq_and_coe_eq_of_forall_notMem_prime_qExpansion_coeff_eq`,
  concludes equality, not proportionality; it is cited here as context and is not applied.
-/

public section

open TauCeti HeckeRing.GL2 UpperHalfPlane

namespace TauCeti.Examples.CrossLevel

/-- `a₁(2 f) = 2` for a newform `f`, so no newform of any level has the function `2 f`. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : Newform N k) :
    (qExpansion 1 ⇑((2 : ℂ) • f.toCuspForm)).coeff 1 = 2 ∧
      ∀ (M : ℕ) [NeZero M] (g : Newform M k), ⇑g.toCuspForm ≠ ⇑((2 : ℂ) • f.toCuspForm) := by
  have h₂ : (qExpansion 1 ⇑((2 : ℂ) • f.toCuspForm)).coeff 1 = 2 := by
    rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos
      (one_mem_strictPeriods_Gamma1_map N), PowerSeries.coeff_smul, f.qExpansion_coeff_one,
      smul_eq_mul, mul_one]
  refine ⟨h₂, fun M _ g hg ↦ ?_⟩
  have h₁ := g.qExpansion_coeff_one
  rw [hg, h₂] at h₁
  norm_num at h₁

end TauCeti.Examples.CrossLevel
