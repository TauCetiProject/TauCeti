/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RestrictedBoltzmannMachine.Laws

/-!
# Restricted Boltzmann machines: the transposed machine

The energy of a restricted Boltzmann machine treats its two layers symmetrically, so exchanging
their roles gives another machine. For parameters `θ` with visible units `ι` and hidden units
`κ`, the transposed machine `transposeParams θ` has visible units `κ` and hidden units `ι`: the
weight between its hidden unit `j` and its visible unit `i` is the weight `W i j` of `θ`, its
visible biases are the hidden biases of `θ`, and its hidden biases are the visible biases of `θ`.
Its energy is that of `θ` with the arguments exchanged,
`energy (transposeParams θ) h v = energy θ v h`, so its joint law is the image of the joint law
of `θ` under the swap of coordinates. In particular the visible law of the transposed machine is
the hidden law of `θ`, and its two conditional kernels are those of `θ` with the layers
exchanged.

In a deep belief network the transposed machine is the natural initialization of the next layer
(the tied weights of Hinton, Osindero and Teh): a second machine whose visible units are the
hidden units of `θ` starts out as `transposeParams θ`, whose visible law reproduces the hidden
law of `θ` exactly.

## Main definitions

* `TauCeti.RestrictedBoltzmannMachine.transposeParams`: the machine with the two layers
  exchanged.

## Main results

* `TauCeti.RestrictedBoltzmannMachine.energy_transposeParams`: the energy of the transposed
  machine is the energy of `θ` with the configurations exchanged.
* `TauCeti.RestrictedBoltzmannMachine.hiddenKernel_transposeParams`,
  `TauCeti.RestrictedBoltzmannMachine.visibleKernel_transposeParams`: the conditional kernels
  are exchanged.
* `TauCeti.RestrictedBoltzmannMachine.jointLaw_transposeParams`: the joint law of the
  transposed machine is the image of the joint law under `Prod.swap`.
* `TauCeti.RestrictedBoltzmannMachine.visibleLaw_transposeParams`,
  `TauCeti.RestrictedBoltzmannMachine.hiddenLaw_transposeParams`: the visible law of the
  transposed machine is the hidden law of `θ`, and conversely.

## References

* G. E. Hinton, S. Osindero and Y.-W. Teh, *A fast learning algorithm for deep belief nets*,
  Neural Computation **18** (2006), 1527–1554, §3 and §4.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.RestrictedBoltzmannMachine

variable {ι κ : Type*}

/-- The transposed machine: visible units `κ`, hidden units `ι`, the weight between its hidden
unit `j` and its visible unit `i` equal to the weight `W i j` of `θ`, its visible biases the
hidden biases of `θ` and its hidden biases the visible biases of `θ`. -/
def transposeParams (θ : Params ι κ) : Params κ ι :=
  WithLp.toLp 2 (Sum.elim (fun p : ι × κ ↦ θ (Sum.inl (p.2, p.1)))
    (Sum.elim (fun i : κ ↦ θ (Sum.inr (Sum.inr i))) (fun j : ι ↦ θ (Sum.inr (Sum.inl j)))))

/-- The weight between hidden unit `j` and visible unit `i` of the transposed machine is the
weight between hidden unit `i` and visible unit `j` of `θ`. -/
@[simp]
theorem transposeParams_inl (θ : Params ι κ) (j : ι) (i : κ) :
    transposeParams θ (Sum.inl (j, i)) = θ (Sum.inl (i, j)) :=
  (rfl)

/-- The visible biases of the transposed machine are the hidden biases of `θ`. -/
@[simp]
theorem transposeParams_inr_inl (θ : Params ι κ) (i : κ) :
    transposeParams θ (Sum.inr (Sum.inl i)) = θ (Sum.inr (Sum.inr i)) :=
  (rfl)

/-- The hidden biases of the transposed machine are the visible biases of `θ`. -/
@[simp]
theorem transposeParams_inr_inr (θ : Params ι κ) (j : ι) :
    transposeParams θ (Sum.inr (Sum.inr j)) = θ (Sum.inr (Sum.inl j)) :=
  (rfl)

/-- Transposing twice gives back the original machine. -/
@[simp]
theorem transposeParams_transposeParams (θ : Params ι κ) :
    transposeParams (transposeParams θ) = θ := by
  ext (⟨i, j⟩ | j | i) <;> rfl

variable [Fintype ι] [Fintype κ]

/-- The energy of the transposed machine is the energy of `θ` with the two configurations
exchanged. -/
@[simp]
theorem energy_transposeParams (θ : Params ι κ) (h : κ → Bool) (v : ι → Bool) :
    energy (transposeParams θ) h v = energy θ v h := by
  simp only [energy_def, transposeParams_inl, transposeParams_inr_inl, transposeParams_inr_inr]
  rw [Finset.sum_comm]
  simp only [mul_right_comm]
  ring

omit [Fintype ι] in
/-- The field of hidden unit `j` of the transposed machine is the field of visible unit `j` of
`θ`. -/
@[simp]
theorem hiddenField_transposeParams (θ : Params ι κ) (h : κ → Bool) (j : ι) :
    hiddenField (transposeParams θ) h j = visibleField θ h j := by
  simp only [hiddenField_def, visibleField_def, transposeParams_inl, transposeParams_inr_inr]

omit [Fintype κ] in
/-- The field of visible unit `i` of the transposed machine is the field of hidden unit `i` of
`θ`. -/
@[simp]
theorem visibleField_transposeParams (θ : Params ι κ) (v : ι → Bool) (i : κ) :
    visibleField (transposeParams θ) v i = hiddenField θ v i := by
  simp only [hiddenField_def, visibleField_def, transposeParams_inl, transposeParams_inr_inl]

/-- The hidden kernel of the transposed machine is the visible kernel of `θ`. -/
@[simp]
theorem hiddenKernel_transposeParams (θ : Params ι κ) :
    hiddenKernel (transposeParams θ) = visibleKernel θ := by
  ext1 h
  simp only [hiddenKernel_apply, visibleKernel_apply, hiddenField_transposeParams]

/-- The visible kernel of the transposed machine is the hidden kernel of `θ`. -/
@[simp]
theorem visibleKernel_transposeParams (θ : Params ι κ) :
    visibleKernel (transposeParams θ) = hiddenKernel θ := by
  ext1 v
  simp only [hiddenKernel_apply, visibleKernel_apply, visibleField_transposeParams]

/-- The joint law of the transposed machine is the image of the joint law of `θ` under the swap
of coordinates. -/
theorem jointLaw_transposeParams (θ : Params ι κ) :
    jointLaw (transposeParams θ) = (jointLaw θ).map Prod.swap :=
  Measure.ext_of_measureReal_singleton fun ⟨h, v⟩ ↦ by
    classical
    rw [jointLaw_real_singleton, measureReal_def, map_swap_jointLaw_singleton, ← measureReal_def,
      jointLaw_real_singleton, Finset.sum_comm]
    simp only [energy_transposeParams]

/-- The visible law of the transposed machine is the hidden law of `θ`. -/
@[simp]
theorem visibleLaw_transposeParams (θ : Params ι κ) :
    visibleLaw (transposeParams θ) = hiddenLaw θ := by
  rw [visibleLaw_def, ← Measure.fst, jointLaw_transposeParams, Measure.fst_map_swap,
    Measure.snd, hiddenLaw_def]

/-- The hidden law of the transposed machine is the visible law of `θ`. -/
@[simp]
theorem hiddenLaw_transposeParams (θ : Params ι κ) :
    hiddenLaw (transposeParams θ) = visibleLaw θ := by
  rw [hiddenLaw_def, ← Measure.snd, jointLaw_transposeParams, Measure.snd_map_swap,
    Measure.fst, visibleLaw_def]

end TauCeti.RestrictedBoltzmannMachine
