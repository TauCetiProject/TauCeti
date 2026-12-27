/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Channel.Defs
public import TauCeti.Probability.Kernel.Matrix.Basic

/-!
# Channels and Markov kernels

The singleton masses of a Markov kernel into a finite alphabet with measurable singletons, read
off by `ProbabilityTheory.Kernel.toMatrix`, form a channel. On a discrete input space, every
channel into such an alphabet arises in this way.

## Main statements

* `ProbabilityTheory.Kernel.isChannel_toMatrix`: the real singleton masses of a Markov kernel into
  a finite alphabet with measurable singletons form a channel.
* `TauCeti.isChannel_iff_exists_toMatrix`: on a discrete input space, and with measurable
  singletons in the output alphabet, a matrix is a channel exactly when it is the matrix of a
  Markov kernel.

## References

* Yury Polyanskiy and Yihong Wu, *Information Theory: From Coding to Learning*, prepublication
  version of 16 August 2024.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] [Fintype B]
  [MeasurableSingletonClass B]

namespace ProbabilityTheory.Kernel

/-- The real singleton masses `κ a {b}` of a Markov kernel `κ` form a channel. -/
theorem isChannel_toMatrix (κ : Kernel A B) [IsMarkovKernel κ] :
    IsChannel fun a b => (κ.toMatrix a b : ℝ) where
  nonneg _ _ := NNReal.coe_nonneg _
  sum_eq_one a := by
    simp only [Kernel.toMatrix_apply, ENNReal.coe_toNNReal_eq_toReal, ← measureReal_def,
      sum_measureReal_singleton, Finset.coe_univ, probReal_univ]

end ProbabilityTheory.Kernel

namespace TauCeti

/-- On a discrete input space, a matrix is a channel exactly when it is the matrix of a Markov
kernel. -/
theorem isChannel_iff_exists_toMatrix [DiscreteMeasurableSpace A] {W : A → B → ℝ} :
    IsChannel W ↔ ∃ κ : Kernel A B, IsMarkovKernel κ ∧ ∀ a b, (κ.toMatrix a b : ℝ) = W a b := by
  refine ⟨fun hW => ?_, fun ⟨κ, _, hκ⟩ => ?_⟩
  · have h1 (a : A) : ∑ b, ENNReal.ofReal (W a b) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => hW.nonneg a b, hW.sum_eq_one,
        ENNReal.ofReal_one]
    refine ⟨Kernel.ofPMF fun a => PMF.ofFintype _ (h1 a), inferInstance, fun a b => ?_⟩
    rw [Kernel.toMatrix_apply, Kernel.ofPMF_apply_singleton, PMF.ofFintype_apply,
      ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal (hW.nonneg a b)]
  · obtain rfl : W = fun a b => (κ.toMatrix a b : ℝ) := funext₂ fun a b => (hκ a b).symm
    exact κ.isChannel_toMatrix

end TauCeti
