/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Cyclotomic.Completion
import TauCeti.NumberTheory.NumberField.Cyclotomic.Four.Basic
public import TauCeti.NumberTheory.NumberField.PadicIntegralAlgebra.Semilocal
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Semilocal
import TauCeti.RingTheory.NormTrace.Pi

/-!
# The integral algebra of the Gaussian field at five

Since `5 ≡ 1 mod 4`, the local degrees of `ℚ(i) = ℚ(ζ₄)` at five are one. The two local
coordinates split the integral algebra and give its determinant norm by multiplication.
-/

public section

open IsDedekindDomain NumberField TauCeti.Cyclotomic TauCeti.NumberField
open scoped AdicCompletionExtension

namespace TauCeti.Examples.CyclotomicCompletionFive

/-- The prime used for the split calculation. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local notation "F" => complexField 4

example : ∃ e : PadicIntegralAlgebra F 5 ≃A[ℤ_[5]] (Fin 2 → ℤ_[5]),
    ∀ x, Algebra.norm ℤ_[5] x = e x 0 * e x 1 := by
  let v := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨5, Nat.prime_five⟩
  let Places := {w : HeightOneSpectrum (𝓞 F) // w.asIdeal.LiesOver v.asIdeal}
  let f := PadicIntegralAlgebra.semilocalEquivPiPadicInt F 5 fun w ↦ by
    rw [← v.finrank_adicCompletion_of_finite (K := ℚ) (L := F) w.val]
    exact finrank_adicCompletion_eq_one w.val 5 (by decide)
  let : Fintype Places := Fintype.ofFinite _
  have h : Fintype.card Places = 2 := by
    rw [← Module.finrank_pi ℤ_[5], ← f.toAlgEquiv.toLinearEquiv.finrank_eq,
      PadicIntegralAlgebra.finrank_eq, TauCeti.finrank_eq_two_of_isCyclotomicExtension_four]
  let e := f.toAlgEquiv.trans
    (AlgEquiv.piCongrLeft' ℤ_[5] (fun _ ↦ ℤ_[5]) (Fintype.equivFinOfCardEq h))
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  refine ⟨⟨e, he, he.continuous_symm_of_equiv_compact_to_t2⟩, fun x ↦ ?_⟩
  rw [← Algebra.norm_eq_of_algEquiv e, TauCeti.Algebra.norm_pi, Fin.prod_univ_two]
  simp

end TauCeti.Examples.CyclotomicCompletionFive
