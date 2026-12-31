/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

/-!
# Restricted Boltzmann machines: exchanging the two layers

The energy of a restricted Boltzmann machine treats its two layers symmetrically. Exchanging the
roles of the visible units `ι` and the hidden units `κ`, transposing the weights and exchanging
the two bias vectors gives the *transposed machine* `transposeParams θ : Params κ ι`, whose
energy at `(h, v)` is the energy of `θ` at `(v, h)`. Its joint law is the image of the joint law
of `θ` under the swap of coordinates, so its visible law is the hidden law of `θ` and its hidden
law is the visible law of `θ`; its two conditional kernels are those of `θ`, exchanged.

The transposed machine is the initialisation of the second layer of a deep belief network with
tied weights: the visible law of that second machine is then the hidden law of the first.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.transposeParams`: the transposed machine, as a linear
  isometric equivalence `Params ι κ ≃ₗᵢ[ℝ] Params κ ι`.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.energy_transposeParams`: the energy of the transposed
  machine at `(h, v)` is the energy of `θ` at `(v, h)`.
* `TauCeti.RestrictedBoltzmannMachine.hiddenKernel_transposeParams`,
  `TauCeti.RestrictedBoltzmannMachine.visibleKernel_transposeParams`: the conditional kernels are
  exchanged.
* `TauCeti.RestrictedBoltzmannMachine.jointLaw_transposeParams`: the joint law of the transposed
  machine is the image of the joint law under `Prod.swap`.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_transposeParams`,
  `TauCeti.RestrictedBoltzmannMachine.hiddenLaw_transposeParams`: the marginal laws are
  exchanged.

## References

* G. E. Hinton, S. Osindero and Y.-W. Teh, *A fast learning algorithm for deep belief nets*,
  Neural Computation **18** (2006), 1527–1554, §3 and §4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The transposed restricted Boltzmann machine, with visible units `κ` and hidden units `ι`:
the weight between its hidden unit `j` and its visible unit `i` is the weight `W i j` of `θ`, its
visible biases are the hidden biases of `θ` and its hidden biases are the visible biases of `θ`.
It is the permutation of coordinates induced by the exchange of the index sets. -/
def transposeParams : Params ι κ ≃ₗᵢ[ℝ] Params κ ι :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ ((Equiv.prodComm κ ι).sumCongr (Equiv.sumComm ι κ))

/-- The weight between hidden unit `j` and visible unit `i` of the transposed machine is the
weight between hidden unit `i` and visible unit `j` of `θ`. -/
@[simp]
theorem transposeParams_inl (θ : Params ι κ) (j : ι) (i : κ) :
    transposeParams θ (Sum.inl (j, i)) = θ (Sum.inl (i, j)) := by
  simp [transposeParams, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The visible biases of the transposed machine are the hidden biases of `θ`. -/
@[simp]
theorem transposeParams_inr_inl (θ : Params ι κ) (i : κ) :
    transposeParams θ (Sum.inr (Sum.inl i)) = θ (Sum.inr (Sum.inr i)) := by
  simp [transposeParams, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- The hidden biases of the transposed machine are the visible biases of `θ`. -/
@[simp]
theorem transposeParams_inr_inr (θ : Params ι κ) (j : ι) :
    transposeParams θ (Sum.inr (Sum.inr j)) = θ (Sum.inr (Sum.inl j)) := by
  simp [transposeParams, LinearIsometryEquiv.piLpCongrLeft_apply]

/-- Transposition is its own inverse. -/
@[simp]
theorem transposeParams_symm :
    (transposeParams : Params ι κ ≃ₗᵢ[ℝ] Params κ ι).symm = transposeParams := by
  simp [transposeParams, LinearIsometryEquiv.piLpCongrLeft_symm]

/-- Transposing twice gives back the machine. -/
@[simp]
theorem transposeParams_transposeParams (θ : Params ι κ) :
    transposeParams (transposeParams θ) = θ := by
  rw [← transposeParams_symm (ι := κ), LinearIsometryEquiv.apply_symm_apply]

/-- The energy of the transposed machine at `(h, v)` is the energy of `θ` at `(v, h)`. -/
@[simp]
theorem energy_transposeParams (θ : Params ι κ) (h : κ → Bool) (v : ι → Bool) :
    energy (transposeParams θ) h v = energy θ v h := by
  simp only [energy_def, transposeParams_inl, transposeParams_inr_inl, transposeParams_inr_inr]
  rw [Finset.sum_comm]
  simp only [mul_right_comm _ (bit h _) (bit v _)]
  ring

/-- The hidden field of the transposed machine is the visible field of `θ`. -/
@[simp]
theorem hiddenField_transposeParams (θ : Params ι κ) (h : κ → Bool) (j : ι) :
    hiddenField (transposeParams θ) h j = visibleField θ h j := by
  simp [hiddenField_def, visibleField_def]

/-- The visible field of the transposed machine is the hidden field of `θ`. -/
@[simp]
theorem visibleField_transposeParams (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    visibleField (transposeParams θ) v i = hiddenField θ v i := by
  simp [hiddenField_def, visibleField_def]

/-- The conditional law of the hidden layer of the transposed machine is the conditional law of
the visible layer of `θ`. -/
@[simp]
theorem hiddenKernel_transposeParams (θ : Params ι κ) :
    hiddenKernel (transposeParams θ) = visibleKernel θ := by
  ext1 h
  simp [hiddenKernel_apply, visibleKernel_apply]

/-- The conditional law of the visible layer of the transposed machine is the conditional law of
the hidden layer of `θ`. -/
@[simp]
theorem visibleKernel_transposeParams (θ : Params ι κ) :
    visibleKernel (transposeParams θ) = hiddenKernel θ := by
  ext1 v
  simp [hiddenKernel_apply, visibleKernel_apply]

/-- The joint law of the transposed machine is the image of the joint law of `θ` under the swap
of coordinates. -/
@[simp]
theorem jointLaw_transposeParams (θ : Params ι κ) :
    jointLaw (transposeParams θ) = (jointLaw θ).map Prod.swap :=
  Measure.ext_of_measureReal_singleton fun ⟨h, v⟩ ↦ by
    classical
    rw [measureReal_def (Measure.map _ _), map_swap_jointLaw_singleton, ← measureReal_def,
      jointLaw_real_singleton, jointLaw_real_singleton, Finset.sum_comm]
    simp only [energy_transposeParams]

/-- The visible law of the transposed machine is the hidden law of `θ`. -/
@[simp]
theorem visibleLaw_transposeParams (θ : Params ι κ) :
    visibleLaw (transposeParams θ) = hiddenLaw θ := by
  rw [visibleLaw_def, hiddenLaw_def, ← Measure.fst, ← Measure.snd, jointLaw_transposeParams,
    Measure.fst_map_swap]

/-- The hidden law of the transposed machine is the visible law of `θ`. -/
@[simp]
theorem hiddenLaw_transposeParams (θ : Params ι κ) :
    hiddenLaw (transposeParams θ) = visibleLaw θ := by
  rw [hiddenLaw_def, visibleLaw_def, ← Measure.snd, ← Measure.fst, jointLaw_transposeParams,
    Measure.snd_map_swap]

end TauCeti.RestrictedBoltzmannMachine
