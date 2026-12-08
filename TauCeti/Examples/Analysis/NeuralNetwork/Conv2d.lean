/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Worked examples: convolution layers and transposed convolutions

Small single-channel layers test `TauCeti.conv2d`, `TauCeti.convTranspose2d` and
`TauCeti.conv2d_adjoint`.

* A `2 × 1` kernel with stride `2` and no padding on a `3 × 1` image with one output entry: the
  layer is `x ↦ W₀ x₀ + W₁ x₁`, and its transposed convolution sends `y` to `(W₀ y, W₁ y, 0)`.
  The last row is never read, and the transposed convolution puts `0` there; this is the extra zero
  `a = (h + 2p - kh) mod s = 1` of Dumoulin and Visin.
* With the machine-learning output size, `s (oh - 1) + a + kh - 2p = h` (Dumoulin–Visin,
  Relationship 14), here for `h = 6`, `kh = 3`, `s = 2`, `p = 1`, `oh = 3`, `a = 1`.
* The adjoint is not the convolution with the unflipped kernel: for a `2 × 1` kernel with stride
  `1` and no padding on a `2 × 1` image, the transposed convolution sends `y` to
  `(W₀ y₀, W₁ y₀ + W₀ y₁)` while `conv2d 1 0 W` sends it to `(W₀ y₀ + W₁ y₁, W₀ y₁)`.
-/

public section

open Finset

namespace TauCeti.Conv2dExamples

/-! ### A strided layer whose last row is never read -/

section Strided

variable (W : Fin 1 → Fin 1 → Fin 2 → Fin 1 → ℝ)

/-- The stride-`2` layer with a `2 × 1` kernel on a `3 × 1` image reads the first two rows. -/
theorem conv2d_stride_two (x : Fin 1 → Fin 3 → Fin 1 → ℝ) :
    (conv2d 2 0 W x : Fin 1 → Fin 1 → Fin 1 → ℝ) 0 0 0 =
      W 0 0 0 0 * x 0 0 0 + W 0 0 1 0 * x 0 1 0 := by
  rw [conv2d_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
  congr 2
  · exact padRead_coe x 0 0 0
  · exact padRead_coe x 0 1 0

/-- Its transposed convolution sends `y` to `(W₀ y, W₁ y, 0)`. -/
theorem convTranspose2d_stride_two (y : Fin 1 → Fin 1 → Fin 1 → ℝ) :
    (convTranspose2d 2 0 W y : Fin 1 → Fin 3 → Fin 1 → ℝ) 0 0 0 = W 0 0 0 0 * y 0 0 0 ∧
      (convTranspose2d 2 0 W y : Fin 1 → Fin 3 → Fin 1 → ℝ) 0 1 0 = W 0 0 1 0 * y 0 0 0 ∧
      (convTranspose2d 2 0 W y : Fin 1 → Fin 3 → Fin 1 → ℝ) 0 2 0 = 0 := by
  simp [convTranspose2d_apply_eq_sum, upsampleRead_def, Fin.sum_univ_two]

/-- The adjoint identity for this layer, as an instance of `conv2d_adjoint`. -/
example (x : Fin 1 → Fin 3 → Fin 1 → ℝ) (y : Fin 1 → Fin 1 → Fin 1 → ℝ) :
    (W 0 0 0 0 * x 0 0 0 + W 0 0 1 0 * x 0 1 0) * y 0 0 0 =
      x 0 0 0 * (W 0 0 0 0 * y 0 0 0) + x 0 1 0 * (W 0 0 1 0 * y 0 0 0) + x 0 2 0 * 0 := by
  have := conv2d_adjoint 2 0 W x y
  simp only [Fin.sum_univ_one, Fin.sum_univ_three, conv2d_stride_two] at this
  obtain ⟨h₀, h₁, h₂⟩ := convTranspose2d_stride_two W y
  rw [this, h₀, h₁, h₂]

end Strided

/-! ### The output size of Dumoulin and Visin -/

/-- Relationship 14 of Dumoulin and Visin at `h = 6`, `kh = 3`, `s = 2`, `p = 1`: the output size
is `oh = ⌊(6 + 2 - 3) / 2⌋ + 1 = 3`, the extra zeros number `a = (6 + 2 - 3) mod 2 = 1`, and
`s (oh - 1) + a + kh - 2p = h`. -/
example : (6 + 2 * 1 - 3) / 2 + 1 = 3 ∧ (6 + 2 * 1 - 3) % 2 = 1 ∧ 2 * (3 - 1) + 1 + 3 - 2 * 1 = 6 :=
  ⟨rfl, rfl, rfl⟩

/-! ### The adjoint is not the unflipped convolution -/

section Unflipped

variable (W : Fin 1 → Fin 1 → Fin 2 → Fin 1 → ℝ) (y : Fin 1 → Fin 2 → Fin 1 → ℝ)

/-- The transposed convolution of the stride-one layer with a `2 × 1` kernel on a `2 × 1` image
sends `y` to `(W₀ y₀, W₁ y₀ + W₀ y₁)`. -/
theorem convTranspose2d_stride_one :
    (convTranspose2d 1 0 W y : Fin 1 → Fin 2 → Fin 1 → ℝ) 0 0 0 = W 0 0 0 0 * y 0 0 0 ∧
      (convTranspose2d 1 0 W y : Fin 1 → Fin 2 → Fin 1 → ℝ) 0 1 0 =
        W 0 0 1 0 * y 0 0 0 + W 0 0 0 0 * y 0 1 0 := by
  simp [convTranspose2d_apply_eq_sum, Fin.sum_univ_two, padRead_eq_sum, add_comm]

/-- The convolution with the unflipped kernel sends `y` to `(W₀ y₀ + W₁ y₁, W₀ y₁)`. -/
theorem conv2d_stride_one :
    (conv2d 1 0 W y : Fin 1 → Fin 2 → Fin 1 → ℝ) 0 0 0 = W 0 0 0 0 * y 0 0 0 + W 0 0 1 0 * y 0 1 0 ∧
      (conv2d 1 0 W y : Fin 1 → Fin 2 → Fin 1 → ℝ) 0 1 0 = W 0 0 0 0 * y 0 1 0 := by
  simp [conv2d_apply, Fin.sum_univ_two, padRead_eq_sum]

/-- The two differ for the kernel `W = (0, 1)` at `y = (1, 0)`. -/
example : ∃ (W : Fin 1 → Fin 1 → Fin 2 → Fin 1 → ℝ) (y : Fin 1 → Fin 2 → Fin 1 → ℝ),
    (convTranspose2d 1 0 W y : Fin 1 → Fin 2 → Fin 1 → ℝ) ≠ conv2d 1 0 W y := by
  refine ⟨fun _ _ a _ => a, fun _ u _ => if u = 0 then 1 else 0, fun h => ?_⟩
  have h₁ := congrFun (congrFun (congrFun h 0) 1) 0
  rw [(convTranspose2d_stride_one _ _).2, (conv2d_stride_one _ _).2] at h₁
  norm_num at h₁

end Unflipped

end TauCeti.Conv2dExamples
