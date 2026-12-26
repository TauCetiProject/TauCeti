/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Moment
public import TauCeti.Analysis.HeisenbergModel.Fock.Tensor

/-!
# Moments of external products of Fock vectors

For a splitting `e : ι₁ ⊕ ι₂ ≃ ι` of the coordinates compatible with the signs, the moments of the
external product `v ⊗ w` of Fock vectors `v ∈ 𝓕(ε₁)` and `w ∈ 𝓕(ε₂)` satisfy
`M_N(v ⊗ w) ≤ M_N(v) M_N(w)`, because `1 + max a b ≤ (1 + a) (1 + b)` for the sup norms `a`, `b`
of the two parts of the coordinates. In particular external products of vectors with finite
moments have finite moments.

## Main results

* `TauCeti.Fock.moment_boxProd_le`: `M_N(v ⊗ w) ≤ M_N(v) M_N(w)`.
* `TauCeti.Fock.HasFiniteMoments.boxProd`: external products preserve finite moments.

## Provenance

Adapted from `New.Exchange.isSchwartzVector_realBoxProd` in
`src/New/Determinant/Exchange/RealVectors.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0),
where the moment inequality is a step of the proof.
-/

public section

open MeasureTheory

namespace TauCeti.Fock

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂]
  [DecidableEq ι₂] {ε : ι → ℤˣ} {ε₁ : ι₁ → ℤˣ} {ε₂ : ι₂ → ℤˣ} {e : ι₁ ⊕ ι₂ ≃ ι}

/-- The moments are submultiplicative on external products: `M_N(v ⊗ w) ≤ M_N(v) M_N(w)`. -/
theorem moment_boxProd_le (he : ε ∘ e = Sum.elim ε₁ ε₂) (N : ℕ) (v : FockSpace ε₁)
    (w : FockSpace ε₂) : moment N (boxProd he v w) ≤ moment N v * moment N w := by
  have h_weight (x : (ι₁ → ℂ) × (ι₂ → ℂ)) :
      1 + ‖coordSumEquiv ι₁ ι₂ e x‖ ≤ (1 + ‖x.1‖) * (1 + ‖x.2‖) := by
    rw [norm_coordSumEquiv, Prod.norm_def]
    nlinarith [max_le_add_of_nonneg (norm_nonneg x.1) (norm_nonneg x.2),
      mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)]
  have hv := ReproducingModel.continuous v
  have hw := ReproducingModel.continuous w
  have h_pres := (coordSum he).measurePreserving_equiv (μ := measure ι) (μ₁ := measure ι₁)
    (μ₂ := measure ι₂)
  rw [moment_eq_lintegral_ofReal, moment_eq_lintegral_ofReal, moment_eq_lintegral_ofReal,
    ← lintegral_prod_mul (by fun_prop) (by fun_prop), ← h_pres.lintegral_comp_emb
      (coordSum he).equiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding]
  refine lintegral_mono fun x ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), coordSum_equiv, boxProd_apply, norm_mul,
    mul_mul_mul_comm, ← mul_pow]
  gcongr
  exact h_weight x

/-- External products of Fock vectors with finite moments have finite moments. -/
theorem HasFiniteMoments.boxProd (he : ε ∘ e = Sum.elim ε₁ ε₂) {v : FockSpace ε₁}
    {w : FockSpace ε₂} (hv : HasFiniteMoments v) (hw : HasFiniteMoments w) :
    HasFiniteMoments (boxProd he v w) :=
  hasFiniteMoments_iff.2 fun N ↦ ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (hv.moment_ne_top N) (hw.moment_ne_top N)) (moment_boxProd_le he N v w)

end TauCeti.Fock
