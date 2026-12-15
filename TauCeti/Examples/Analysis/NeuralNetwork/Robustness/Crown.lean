/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.Crown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A worked CROWN certificate for a two-neuron ReLU network

Let `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` be the network with `W₁ = [[1, 0], [1, 1]]` and
`W₂ = [[1, -1], [0, 0]]`. At `x₀ = (1, -1)` the logits are `(1, 0)`, so `f` predicts the class
`0` with margin `1`. Consider the box `Set.Icc (x₀ - ε) (x₀ + ε)`, which for `0 ≤ ε` is the closed
`ℓ∞` ball of radius `ε` about `x₀`; for `ε < 0` it is empty, and any certificate on it is vacuous.

For `0 < ε ≤ 1` the interval bounds of the pre-activations on the box are `[1 - ε, 1 + ε]` and
`[-2ε, 2ε]`: the first hidden neuron is active and the second is unstable. The output
coefficients of the gap `f x 0 - f x 1` on the hidden neurons are `(1, -1)`, so the second neuron
is relaxed by its upper chord, of slope `1 / 2`. The CROWN lower bound of the gap is then the
affine function `x ↦ (1/2, -1/2) ⬝ᵥ x - ε`, whatever the lower slopes, and its least value on the
box is `1 - 2ε`. So CROWN certifies the box for every `0 < ε < 1 / 2`, while for
`1 / 2 ≤ ε ≤ 1` the least value is not positive and CROWN gives no certificate.

The pre-activation and CROWN computations hold over every linearly ordered field; the
certificate is stated over `ℝ`.

## Main declarations

* `TauCeti.Examples.Crown.ibpAffine_eq`: the interval bounds of the pre-activations.
* `TauCeti.Examples.Crown.crownBound_eq`: the CROWN lower bound of the gap.
* `TauCeti.Examples.Crown.isLeast_crownBound`: its least value `1 - 2ε` on the box.
* `TauCeti.Examples.Crown.certifiedOn_Icc`: the certificate on the box for `ε < 1 / 2`.

## References

* H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
  robustness certification with general activation functions*, NeurIPS 2018, arXiv:1811.00866.
-/

public section

open Set Matrix

namespace TauCeti.Examples.Crown

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- For the first layer `W₁ = [[1, 0], [1, 1]]` with zero bias, the interval bounds of the
pre-activations on the box `Icc ((1, -1) - ε) ((1, -1) + ε)` are `[1 - ε, 1 + ε]` and
`[-2ε, 2ε]`. For `0 ≤ ε` this box is the closed `ℓ∞` ball of radius `ε` about `(1, -1)`; for
`ε < 0` it is empty. -/
theorem ibpAffine_eq (ε : 𝕜) :
    ibpAffine !![1, 0; 1, 1] 0 (![1, -1] - Function.const _ ε) (![1, -1] + Function.const _ ε) =
      (![1 - ε, -(2 * ε)], ![1 + ε, 2 * ε]) := by
  ext p <;> fin_cases p <;>
    simp [ibpAffine_fst, ibpAffine_snd, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail] <;>
      ring

/-- For `0 < ε ≤ 1`, the CROWN lower bound of the gap `f x 0 - f x 1` of the network
`f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with `W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]`, for the
pre-activation bounds `[1 - ε, 1 + ε]` and `[-2ε, 2ε]`, has the slope `(1/2, -1/2)` and the offset
`-ε`, whatever the lower slopes `α`. -/
theorem crownBound_eq {ε : 𝕜} (hε : 0 < ε) (hε₁ : ε ≤ 1) (α : Fin 2 → 𝕜) :
    crownBound !![1, 0; 1, 1] 0 !![1, -1; 0, 0] 0 (Pi.single 0 1 - Pi.single 1 1)
      ![1 - ε, -(2 * ε)] ![1 + ε, 2 * ε] α = (![1 / 2, -1 / 2], -ε) := by
  have ha : (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → 𝕜) ᵥ* !![1, -1; 0, 0] = ![1, -1] := by
    ext p
    fin_cases p <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  have h₁ : crownRelax (1 : 𝕜) (1 - ε) (1 + ε) (α 0) = (1, 0) :=
    crownRelax_of_nonneg (by linarith)
  have h₂ : crownRelax (-1 : 𝕜) (-(2 * ε)) (2 * ε) (α 1) = (1 / 2, ε) := by
    rw [crownRelax_of_neg_of_pos_of_neg (by linarith) (by linarith) (by norm_num)]
    have h : 2 * ε - -(2 * ε) = 4 * ε := by ring
    rw [h, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  ext p
  · fin_cases p <;> simp [crownBound_fst, h₁, h₂, vecMul, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · simp [crownBound_snd, ha, h₁, h₂, dotProduct, Fin.sum_univ_two]

/-- For `0 < ε ≤ 1`, the least value on the box of radius `ε` about `(1, -1)` of the CROWN lower
bound of the gap `f x 0 - f x 1` of the network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with
`W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` is `1 - 2ε`. It is positive exactly when
`ε < 1 / 2`. -/
theorem isLeast_crownBound {ε : 𝕜} (hε : 0 < ε) (hε₁ : ε ≤ 1) (α : Fin 2 → 𝕜) :
    IsLeast ((fun x ↦
        (crownBound !![1, 0; 1, 1] 0 !![1, -1; 0, 0] 0 (Pi.single 0 1 - Pi.single 1 1)
          ![1 - ε, -(2 * ε)] ![1 + ε, 2 * ε] α).1 ⬝ᵥ x +
        (crownBound !![1, 0; 1, 1] 0 !![1, -1; 0, 0] 0 (Pi.single 0 1 - Pi.single 1 1)
          ![1 - ε, -(2 * ε)] ![1 + ε, 2 * ε] α).2) ''
        Icc (![1, -1] - Function.const _ ε) (![1, -1] + Function.const _ ε))
      (1 - 2 * ε) := by
  rw [crownBound_eq hε hε₁]
  have h := (monotone_id.add_const (-ε)).map_isLeast
    (isLeast_dotProduct_image_Icc (![1 / 2, -1 / 2] : Fin 2 → 𝕜) ![1, -1] hε.le)
  have hv : (![1 / 2, -1 / 2] : Fin 2 → 𝕜) ⬝ᵥ ![1, -1] -
      ε * ∑ q, |(![1 / 2, -1 / 2] : Fin 2 → 𝕜) q| = 1 - ε := by
    rw [Fin.sum_univ_two]
    norm_num [dotProduct, Fin.sum_univ_two, abs_of_pos]
  rw [image_image, hv, id_eq, show (1 : 𝕜) - ε + -ε = 1 - 2 * ε by ring] at h
  exact h

/-- **The CROWN certificate.** For `ε < 1 / 2`, the network `f x = W₂ *ᵥ relu (W₁ *ᵥ x)` with
`W₁ = [[1, 0], [1, 1]]` and `W₂ = [[1, -1], [0, 0]]` is certified with class `0` on the box
`Icc ((1, -1) - ε) ((1, -1) + ε)`, by its CROWN lower bound. For `0 ≤ ε` this box is the closed
`ℓ∞` ball of radius `ε` about `(1, -1)`; for `ε < 0` it is empty and the certificate is vacuous. -/
theorem certifiedOn_Icc {ε : ℝ} (hε : ε < 1 / 2) :
    CertifiedOn (fun x ↦ !![(1 : ℝ), -1; 0, 0] *ᵥ fun p ↦ max 0 ((!![(1 : ℝ), 0; 1, 1] *ᵥ x) p))
      (Icc (![1, -1] - Function.const _ ε) (![1, -1] + Function.const _ ε)) 0 := by
  -- The box grows with its radius, so it suffices to certify the radius `δ = max ε (1 / 4)`,
  -- where the least value `1 - 2δ` of the CROWN lower bound of the gap is positive.
  set δ := max ε (1 / 4)
  have hδ : 0 < δ := lt_max_of_lt_right (by norm_num)
  have hδ₁ : δ < 1 / 2 := max_lt hε (by norm_num)
  have hεδ : Function.const (Fin 2) ε ≤ Function.const _ δ := fun _ ↦ le_max_left _ _
  refine CertifiedOn.mono ?_ (Icc_subset_Icc (sub_le_sub_left hεδ _) (add_le_add_right hεδ _))
  simpa only [add_zero] using certifiedOn_Icc_of_crownBound (i := 0)
    (W₁ := !![(1 : ℝ), 0; 1, 1]) (b₁ := 0) (W₂ := !![(1 : ℝ), -1; 0, 0]) (b₂ := 0)
    (l := ![1 - δ, -(2 * δ)]) (u := ![1 + δ, 2 * δ]) (α := fun _ _ ↦ 0)
    (fun _ _ _ _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    (fun x hx ↦ by simpa only [ibpAffine_eq] using
      mulVec_add_mem_ibpAffine (W := !![(1 : ℝ), 0; 1, 1]) (b := 0) hx)
    (fun j hj ↦ by
      obtain rfl := Fin.eq_one_of_ne_zero j hj
      rw [crownBound_eq hδ (by linarith)]
      norm_num [dotProduct, Fin.sum_univ_two]
      linarith)

end TauCeti.Examples.Crown
