/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor

/-!
# Moments of contractions of Fock vectors

Let `e : ι₁ ⊕ ι₂ ≃ ι` split the coordinates of the signs `ε` into those of `ε₁` and `ε₂`. A bounded
functional `T` on `𝓕(ε₁)` defines the contraction `T ⊗ 1 : 𝓕(ε) → 𝓕(ε₂)`, the bounded map with
`(T ⊗ 1)(v ⊗ w) = T(v) w` (`TauCeti.HeisenbergDatum.OrthogonalSum.contraction`). This file bounds
the moments of a contraction by those of the vector, so contractions preserve finite moments.

If a functional on `𝓕(ε)` is `T(v) M(w)` on external products, its value at `u` is
`M((T ⊗ 1) u)` (`TauCeti.HeisenbergDatum.OrthogonalSum.apply_contraction`). For theta functionals
this reads an integral of theta values on `𝓕(ε)` over the group of the second factor as a theta
integral on `𝓕(ε₂)`, at a vector that has finite moments when `u` does.

## Main results

* `TauCeti.Fock.moment_contraction_le`: `M_N((T ⊗ 1) u) ≤ ‖T‖ ‖vac‖ M_N(vac) M_N(u)`.
* `TauCeti.Fock.HasFiniteMoments.contraction`: contractions preserve finite moments.

## References

Adapted from `New.Exchange.integrable_and_isSchwartzVector_coherentSlice` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). The source treats the splitting of the target
of a dual pair and states finiteness only; here the splitting is arbitrary and the moments are
bounded.
-/

public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.Fock

open ReproducingModel HeisenbergDatum

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι}

/-- The moments of a contraction are bounded by those of the vector:
`M_N((T ⊗ 1) u) ≤ ‖T‖ ‖vac‖ M_N(vac) M_N(u)`. -/
theorem moment_contraction_le (he : ε ∘ e = Sum.elim ε₁ ε₂) (T : FockSpace ε₁ →L[ℂ] ℂ) (N : ℕ)
    (u : FockSpace ε) :
    moment N ((coordSum he).contraction (μ₂ := measure ι₂) T u) ≤
      ‖T‖ₑ * ‖(vacuum : FockSpace ε₁)‖ₑ * moment N (vacuum : FockSpace ε₂) * moment N u := by
  rw [OrthogonalSum.contraction_eq_integral]
  refine (moment_integral_le N).trans (lintegral_moment_smul_le (fun y ↦ ?_) u)
  -- The second part of `y` is no longer than `y`, and `|T(ϱ(y₁) vac)| ≤ ‖T‖ ‖vac‖`.
  obtain ⟨⟨a, b⟩, rfl⟩ := (coordSum he).equiv.surjective y
  have h_norm : ‖b‖ₑ ≤ ‖(coordSum he).equiv (a, b)‖ₑ := by
    refine eNorm_le_iff_norm_le.2 ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_)
    simpa using norm_le_pi_norm (coordSumEquiv ι₁ ι₂ e (a, b)) (e (.inr j))
  have h_coeff : ‖T (heisenbergRep a vacuum)‖ₑ ≤ ‖T‖ₑ * ‖(vacuum : FockSpace ε₁)‖ₑ := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      HeisenbergDatum.Representation.norm_apply] using
      ENNReal.ofReal_le_ofReal (T.le_opNorm (heisenbergRep a vacuum))
  rw [ContinuousAddEquiv.symm_apply_apply, moment_smul]
  calc ‖T (heisenbergRep a vacuum)‖ₑ * moment N (heisenbergRep b (vacuum : FockSpace ε₂))
      ≤ ‖T‖ₑ * ‖(vacuum : FockSpace ε₁)‖ₑ *
          ((1 + ‖b‖ₑ) ^ N * moment N (vacuum : FockSpace ε₂)) := by
        gcongr
        exact moment_heisenbergRep_le N b _
    _ ≤ ‖T‖ₑ * ‖(vacuum : FockSpace ε₁)‖ₑ *
          ((1 + ‖(coordSum he).equiv (a, b)‖ₑ) ^ N * moment N (vacuum : FockSpace ε₂)) := by
        gcongr
    _ = _ := by ring

/-- The contraction of a Fock vector with finite moments has finite moments. -/
theorem HasFiniteMoments.contraction (he : ε ∘ e = Sum.elim ε₁ ε₂) (T : FockSpace ε₁ →L[ℂ] ℂ)
    {u : FockSpace ε} (hu : HasFiniteMoments u) :
    HasFiniteMoments ((coordSum he).contraction (μ₂ := measure ι₂) T u) :=
  hasFiniteMoments_iff.2 fun N ↦ by
    have h_vac := (hasFiniteMoments_vacuum (ε := ε₂)).moment_ne_top N
    have hu_N := hu.moment_ne_top N
    exact ne_top_of_le_ne_top (by finiteness) (moment_contraction_le he T N u)

end TauCeti.Fock
