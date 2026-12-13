/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Complex.MaximalIdeal
import TauCeti.RingTheory.Perfectoid.Cyclotomic.PowerSeries

/-!
# Checks for the cyclotomic maps `ℤ_p⟦T⟧ → A_inf`

For the ring of integers `𝓞_ℂ_[p]` of `ℂ_[p]`, the tilt contains a primitive root system `ε`,
and for every `j` the map `ℤ_p⟦T⟧ → A_inf = W(𝓞_ℂ_[p]♭)`, `T ↦ [ε ^ (1 / p ^ j)] - 1`, exists
and is faithfully flat.
-/

open PowerSeries TauCeti.Perfectoid

namespace TauCeti.CyclotomicPowerSeriesChecks

/-- Over `𝓞_ℂ_[p]`, the cyclotomic map `T ↦ [ε ^ (1 / p ^ j)] - 1` exists and is faithfully flat
for every `j`. -/
example (p : ℕ) [Fact p.Prime] :
    ∃ ε : PreTilt 𝓞_ℂ_[p] p, ∀ j : ℕ, ∃ ψ : ℤ_[p]⟦X⟧ →+* WittVector p (PreTilt 𝓞_ℂ_[p] p),
      ψ X = mu p ((frobeniusEquiv (PreTilt 𝓞_ℂ_[p] p) p).symm^[j] ε) ∧ ψ.FaithfullyFlat := by
  obtain ⟨ε, hε⟩ := PreTilt.exists_isPrimitiveRootSystem (A := 𝓞_ℂ_[p]) (p := p)
  refine ⟨ε, fun j ↦ ?_⟩
  obtain ⟨ψ, hψ, -⟩ := hε.existsUnique_ringHom_apply_X_eq_mu j
  exact ⟨ψ, hψ, hε.faithfullyFlat_of_apply_X_eq_mu j hψ⟩

end TauCeti.CyclotomicPowerSeriesChecks
