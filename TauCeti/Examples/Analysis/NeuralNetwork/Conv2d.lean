/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.SamePadding
public import TauCeti.Analysis.NeuralNetwork.Conv2d.SupNorm
public import TauCeti.Analysis.NeuralNetwork.Conv2d.Torus
import Mathlib.Algebra.BigOperators.Fin

/-!
# Worked examples: convolution layers and transposed convolutions

Small convolution layers test `TauCeti.conv2d`, `TauCeti.convTranspose2d`,
`TauCeti.conv2d_adjoint`, `TauCeti.conv2d_same_adjoint_iff_odd`,
`TauCeti.norm_conv2d_le_and_attained`, `TauCeti.sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq` and
`TauCeti.sum_sq_conv2d_le`.

* A `2 × 1` kernel with stride `2` and no padding on a `3 × 1` image with one output entry: the
  layer is `x ↦ W₀ x₀ + W₁ x₁`, and its transposed convolution sends `y` to `(W₀ y, W₁ y, 0)`.
  The last row is never read, and the transposed convolution puts `0` there; this is the extra zero
  `a = (h + 2p - kh) mod s = 1` of Dumoulin and Visin.
* With the machine-learning output size, `s (oh - 1) + a + kh - 2p = h` (Dumoulin–Visin,
  Relationship 14), here for `h = 6`, `kh = 3`, `s = 2`, `p = 1`, `oh = 3`, `a = 1`.
* The adjoint is not the convolution with the unflipped kernel: for a `2 × 1` kernel with stride
  `1` and no padding on a `2 × 1` image, the transposed convolution sends `y` to
  `(W₀ y₀, W₁ y₀ + W₀ y₁)` while `conv2d 1 0 W` sends it to `(W₀ y₀ + W₁ y₁, W₀ y₁)`.
* Same padding needs an odd kernel (`TauCeti.conv2d_same_adjoint_iff_odd`): the `2 × 2` kernel with
  the single entry `W 0 0 0 0 = 1` and padding `0` gives the identity layer on `2 × 2` images, while
  the convolution with its flipped kernel reads `y` at `(u + 1, v + 1)`. For the empty kernel
  (`k = 0`) both pairings vanish, so the positivity of `k` is needed.
* Without an output window inside the image, the sup-norm bound of
  `TauCeti.norm_conv2d_le_and_attained` may be strict: with stride `1` and no padding on a `1 × 1`
  image, the second tap of the `2 × 1` kernel `(1, 1)` reads outside the image, so the layer is
  `x ↦ x`, of norm `1`, while the largest absolute row sum of the kernel is `2`.
* A `3 × 3` kernel with padding `1` is its own same-padded case, and a `4 × 4` kernel with
  padding `1` is not.
* The `2 × 2` layer with stride `2` and no padding on a `2h × 2w` image: the windows tile the
  image, and the transposed convolution places `W o c a b * y o i j` at `(2i + a, 2j + b)`
  (`TauCeti.convTranspose2d_apply_of_le_stride`).
* Both hypotheses of the `ℓ²` bound `TauCeti.sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq` by the
  circular convolution are needed. With stride `0`, the `1 × 1` kernel `1` on a `2 × 2` image
  repeats `x 0 0 0` in all nine output entries, while its circular convolution on
  `ZMod 2 × ZMod 2` is the identity. On the one-point torus, too small for a `2 × 1` kernel on a
  `1 × 1` image, the kernel `(1, -1)` wraps to `0`, while the layer with padding `1` is not `0`;
  on `ZMod 2 × ZMod 1` the bound holds.
* For the identity kernel `W o c = [o = c]` with `1 × 1` taps, every symbol of the wrapped kernel is
  the identity matrix, so `σ = 1` in `TauCeti.sum_sq_conv2d_le`, and the largest absolute row sum of
  `TauCeti.norm_conv2d_le_and_attained` is `1` as well.
* With same padding `⌊(k - 1)/2⌋` for a `k × k` kernel, the bound `TauCeti.sum_sq_conv2d_le`
  applies on the `(h + k - 1) × (w + k - 1)` torus, with the same bound for strides `1` and `2`.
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
  simp [conv2d_apply, Fin.sum_univ_two, Fin.sum_univ_three, padRead_eq_sum]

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

/-! ### Same padding with an even kernel -/

section EvenKernel

/-- The `2 × 2` kernel with the single entry `W 0 0 0 0 = 1`. -/
noncomputable def unitKernel : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℝ :=
  fun _ _ a b => if a = 0 ∧ b = 0 then 1 else 0

/-- With stride one and no padding, the kernel `unitKernel` gives the identity layer on `2 × 2`
images, which is its own adjoint. -/
theorem conv2d_unitKernel (x : Fin 1 → Fin 2 → Fin 2 → ℝ) :
    (conv2d 1 0 unitKernel x : Fin 1 → Fin 2 → Fin 2 → ℝ) = x := by
  ext c u v
  simp [conv2d_apply, unitKernel, Fin.sum_univ_two, Fin.fin_one_eq_zero c]

/-- The same-padded convolution with the flipped kernel instead reads `y` at `(u + 1, v + 1)`. -/
theorem conv2d_flipTranspose_unitKernel (y : Fin 1 → Fin 2 → Fin 2 → ℝ) (c : Fin 1)
    (u v : Fin 2) :
    (conv2d 1 0 (flipTranspose unitKernel) y : Fin 1 → Fin 2 → Fin 2 → ℝ) c u v =
      padRead y 0 (u + 1) (v + 1) := by
  simp [conv2d_apply, unitKernel, Fin.sum_univ_two, Fin.fin_one_eq_zero c]

/-- The two differ at the array `y` with the single entry `y 0 1 1 = 1`. -/
example : ∃ y : Fin 1 → Fin 2 → Fin 2 → ℝ,
    (conv2d 1 0 (flipTranspose unitKernel) y : Fin 1 → Fin 2 → Fin 2 → ℝ) ≠ y := by
  refine ⟨fun _ u v => if u = 1 ∧ v = 1 then 1 else 0, fun h => ?_⟩
  have h₀ := congrFun (congrFun (congrFun h 0) 0) 0
  rw [conv2d_flipTranspose_unitKernel, show ((0 : Fin 2) : ℤ) + 1 = ((1 : Fin 2) : ℤ) by simp,
    padRead_coe] at h₀
  simp at h₀

/-- Without a positive kernel size the identity of `conv2d_same_adjoint_iff_odd` holds although
`0` is even: both pairings vanish. -/
example {O C h w : ℕ} (W : Fin O → Fin C → Fin 0 → Fin 0 → ℝ) (x : Fin C → Fin h → Fin w → ℝ)
    (y : Fin O → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i, ∑ j, conv2d 1 ((0 - 1) / 2) W x o i j * y o i j =
      ∑ c, ∑ u, ∑ v, x c u v * conv2d 1 ((0 - 1) / 2) (flipTranspose W) y c u v := by
  simp [conv2d_apply]

end EvenKernel

/-! ### A tap outside the image -/

section TapOutside

/-- The `2 × 1` kernel `(1, 1)`. -/
def onesKernel : Fin 1 → Fin 1 → Fin 2 → Fin 1 → ℝ :=
  fun _ _ _ _ => 1

/-- Every entry of `onesKernel` is `1`. -/
@[simp]
theorem onesKernel_apply (o c : Fin 1) (a : Fin 2) (b : Fin 1) : onesKernel o c a b = 1 := by
  simp [onesKernel]

/-- With stride one and no padding on a `1 × 1` image, the second tap of the `2 × 1` kernel
`(1, 1)` reads outside the image, so the layer is the identity. -/
theorem conv2d_tap_outside (x : Fin 1 → Fin 1 → Fin 1 → ℝ) :
    (conv2d 1 0 onesKernel x : Fin 1 → Fin 1 → Fin 1 → ℝ) = x := by
  ext o i j
  simp [conv2d_apply, Fin.sum_univ_two, padRead_eq_sum, Fin.fin_one_eq_zero]

/-- The largest absolute row sum of the kernel `(1, 1)` is `2`, but the layer sends inputs of norm
at most `1` to outputs of norm less than `2`: in this example, where no output window lies inside
the image (`s · 0 + kh = 2 > h + p = 1`), the bound of `norm_conv2d_le_and_attained` is not
attained. -/
example : (⨆ o : Fin 1, ∑ c : Fin 1, ∑ a : Fin 2, ∑ b : Fin 1,
      |onesKernel o c a b|) = 2 ∧
    ∀ x : Fin 1 → Fin 1 → Fin 1 → ℝ, ‖x‖ ≤ 1 →
      ‖(conv2d 1 0 onesKernel x : Fin 1 → Fin 1 → Fin 1 → ℝ)‖ < 2 := by
  refine ⟨by norm_num, fun x hx => ?_⟩
  rw [conv2d_tap_outside]
  linarith

end TapOutside

/-! ### Same padding with a `3 × 3` and a `4 × 4` kernel -/

section SamePadding

variable {O C h w : ℕ}

/-- A `3 × 3` kernel with stride `1` and padding `1` is a same-padded layer: its adjoint is the
convolution with the same padding of the flipped, channel-transposed kernel. -/
example (W : Fin O → Fin C → Fin 3 → Fin 3 → ℝ) (x : Fin C → Fin h → Fin w → ℝ)
    (y : Fin O → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i, ∑ j, conv2d 1 1 W x o i j * y o i j =
      ∑ c, ∑ u, ∑ v, x c u v * conv2d 1 1 (flipTranspose W) y c u v :=
  conv2d_same_adjoint_of_odd (k := 3) ⟨1, rfl⟩ W x y

/-- A `4 × 4` kernel with stride `1` and padding `1 = ⌊(4 - 1) / 2⌋` is not: on nonempty images
with at least one channel on each side, some layer is not adjoint to the convolution with the same
padding of its flipped kernel. -/
example (hO : 0 < O) (hC : 0 < C) (hh : 0 < h) (hw : 0 < w) :
    ¬∀ (W : Fin O → Fin C → Fin 4 → Fin 4 → ℝ) (x : Fin C → Fin h → Fin w → ℝ)
        (y : Fin O → Fin h → Fin w → ℝ),
        ∑ o, ∑ i, ∑ j, conv2d 1 1 W x o i j * y o i j =
          ∑ c, ∑ u, ∑ v, x c u v * conv2d 1 1 (flipTranspose W) y c u v := fun hadj =>
  Nat.not_odd_iff_even.2 (by decide)
    ((conv2d_same_adjoint_iff_odd (k := 4) (by norm_num) hh hw hh hw hO hC).1 hadj)

end SamePadding

/-! ### A `2 × 2` kernel with stride `2`: windows that tile the image -/

section NonOverlapping

variable {O C h w : ℕ} (W : Fin O → Fin C → Fin 2 → Fin 2 → ℝ) (y : Fin O → Fin h → Fin w → ℝ)

/-- For the `2 × 2` layer with stride `2` and no padding on a `2h × 2w` image with output size
`h × w`, the windows do not overlap and cover the image: the transposed convolution places
`W o c a b * y o i j` at `(2i + a, 2j + b)`, so every input entry receives exactly one term from
each output channel. -/
theorem convTranspose2d_two_two (c : Fin C) (u : Fin (2 * h)) (v : Fin (2 * w)) :
    convTranspose2d 2 0 W y c u v =
      ∑ o, W o c ⟨u % 2, by omega⟩ ⟨v % 2, by omega⟩ * y o ⟨u / 2, by omega⟩ ⟨v / 2, by omega⟩ :=
  convTranspose2d_apply_of_le_stride 2 0 W le_rfl le_rfl y c (by push_cast; omega)
    (by push_cast; omega)

/-- The entry at `(2i + a, 2j + b)` is `∑ o, W o c a b * y o i j`. -/
example (c : Fin C) (i : Fin h) (j : Fin w) (a b : Fin 2) :
    (convTranspose2d 2 0 W y : Fin C → Fin (2 * h) → Fin (2 * w) → ℝ) c ⟨2 * i + a, by omega⟩
        ⟨2 * j + b, by omega⟩ =
      ∑ o, W o c a b * y o i j :=
  convTranspose2d_apply_of_le_stride 2 0 W le_rfl le_rfl y c (by simp) (by simp)

end NonOverlapping

/-! ### The hypotheses of the `ℓ²` bound by a circular convolution -/

section L2Bound

open scoped Matrix.Norms.L2Operator

/-- The `1 × 1` kernel `1`. -/
def unitTap : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ :=
  fun _ _ _ _ => 1

/-- Wrapped onto the torus `ZMod 2 × ZMod 2`, the kernel `1` gives the identity matrix. -/
theorem circularConvMatrix_embedKernel_unitTap :
    circularConvMatrix (embedKernel 2 2 unitTap) = 1 := by
  ext ⟨o, r, t⟩ ⟨c, r', t'⟩
  simp [embedKernel_apply, unitTap, Matrix.one_apply, Fin.fin_one_eq_zero, sub_eq_zero, eq_comm]

/-- The positive stride is needed in `sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq`: with stride `0`,
all nine entries of the `3 × 3` output of the kernel `1` on a `2 × 2` image read `x 0 0 0`, so the
left side is `9` at the image with the single entry `x 0 0 0 = 1`, while the circular convolution
on `ZMod 2 × ZMod 2` is the identity, of norm `1`. The size conditions `h + kh ≤ n + 1` and
`w + kw ≤ n' + 1` hold, both reading `3 ≤ 3`. -/
example : ¬∀ x : Fin 1 → Fin 2 → Fin 2 → ℝ,
    ∑ o, ∑ i : Fin 3, ∑ j : Fin 3, conv2d 0 0 unitTap x o i j ^ 2 ≤
      ‖circularConvMatrix (embedKernel 2 2 unitTap)‖ ^ 2 *
        ∑ c, ∑ u : Fin 2, ∑ v : Fin 2, x c u v ^ 2 := by
  intro hle
  have h := hle fun _ u v => if u = 0 ∧ v = 0 then 1 else 0
  rw [circularConvMatrix_embedKernel_unitTap] at h
  simp [conv2d_apply, padRead_eq_sum, unitTap, Fin.sum_univ_succ, filter_eq'] at h
  norm_num at h

/-- The `2 × 1` kernel `(1, -1)`. -/
def diffKernel : Fin 1 → Fin 1 → Fin 2 → Fin 1 → ℝ :=
  fun _ _ a _ => if a = 0 then 1 else -1

/-- Wrapped onto the one-point torus, the kernel `(1, -1)` is `0`. -/
theorem circularConvMatrix_embedKernel_diffKernel :
    circularConvMatrix (embedKernel 1 1 diffKernel) = 0 := by
  ext ⟨o, r, t⟩ ⟨c, r', t'⟩
  simp [embedKernel_apply, diffKernel, Fin.sum_univ_two, Subsingleton.elim _ r]

/-- The size condition is needed in `sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq`: the kernel
`(1, -1)` with stride `1` and padding `1` sends a `1 × 1` image `x` to the `2 × 2` array with
`-x` and `x` in its second column, of square sum `2 x ^ 2`, while on the one-point torus, where
`h + kh = 3 > 2`, the wrapped kernel and its circular convolution are `0`. -/
example : ¬∀ x : Fin 1 → Fin 1 → Fin 1 → ℝ,
    ∑ o, ∑ i : Fin 2, ∑ j : Fin 2, conv2d 1 1 diffKernel x o i j ^ 2 ≤
      ‖circularConvMatrix (embedKernel 1 1 diffKernel)‖ ^ 2 *
        ∑ c, ∑ u : Fin 1, ∑ v : Fin 1, x c u v ^ 2 := by
  intro hle
  have h := hle fun _ _ _ => 1
  rw [circularConvMatrix_embedKernel_diffKernel] at h
  simp [conv2d_apply, padRead_eq_sum, diffKernel, Fin.sum_univ_succ] at h
  norm_num at h

/-- On the torus `ZMod 2 × ZMod 1`, which satisfies the size conditions, the same layer obeys the
bound. -/
example (x : Fin 1 → Fin 1 → Fin 1 → ℝ) :
    ∑ o, ∑ i : Fin 2, ∑ j : Fin 2, conv2d 1 1 diffKernel x o i j ^ 2 ≤
      ‖circularConvMatrix (embedKernel 2 1 diffKernel)‖ ^ 2 *
        ∑ c, ∑ u : Fin 1, ∑ v : Fin 1, x c u v ^ 2 :=
  sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq (n := 2) (n' := 1) one_ne_zero (by norm_num)
    (by norm_num) 1 diffKernel x

end L2Bound

/-! ### The identity kernel -/

section IdentityKernel

open scoped Matrix.Norms.L2Operator

variable {n n' : ℕ} [NeZero n] [NeZero n'] {C : ℕ}

/-- The identity kernel from `C` channels to `C` channels with `1 × 1` taps,
`W o c = [o = c]`. -/
def idKernel (C : ℕ) : Fin C → Fin C → Fin 1 → Fin 1 → ℝ :=
  fun o c _ _ ↦ if o = c then 1 else 0

/-- The entries of the identity kernel: `1` if `o = c`, and `0` otherwise. -/
@[simp]
theorem idKernel_apply (o c : Fin C) (a b : Fin 1) :
    idKernel C o c a b = if o = c then 1 else 0 := (rfl)

/-- Every symbol of the identity kernel, wrapped onto any torus, is the identity matrix. -/
theorem convSymbol_embedKernel_idKernel (u : ZMod n) (v : ZMod n') :
    convSymbol (embedKernel n n' (idKernel C)) u v = 1 := by
  ext o c
  rw [convSymbol_embedKernel]
  simp [Matrix.one_apply, apply_ite]

/-- With at least one channel, the largest operator norm `σ` of the symbols of the identity kernel
is `1`. -/
theorem norm_convSymbol_embedKernel_idKernel [NeZero C] :
    ‖fun f : ZMod n × ZMod n' ↦ convSymbol (embedKernel n n' (idKernel C)) f.1 f.2‖ = 1 := by
  simp only [convSymbol_embedKernel_idKernel]
  rw [pi_norm_const, norm_one]

/-- For the identity kernel, the bound `TauCeti.sum_sq_conv2d_le` reads `∑ conv² ≤ ∑ x²`. -/
example {h w oh ow s : ℕ} (hs : s ≠ 0) (p : ℕ)
    (x : Fin C → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i : Fin oh, ∑ j : Fin ow, conv2d s p (idKernel C) x o i j ^ 2 ≤
      ∑ c, ∑ u, ∑ v, x c u v ^ 2 := by
  obtain rfl | hC := eq_or_ne C 0
  · simp
  have : NeZero C := ⟨hC⟩
  simpa [norm_convSymbol_embedKernel_idKernel] using
    sum_sq_conv2d_le (n := h + 1) (n' := w + 1) (oh := oh) (ow := ow) hs (by omega) (by omega) p
      (idKernel C) x

/-- With at least one channel, the largest absolute row sum of the identity kernel is `1`. -/
theorem iSup_sum_abs_idKernel [NeZero C] :
    ⨆ o, ∑ c, ∑ a, ∑ b, |idKernel C o c a b| = 1 := by
  simp [apply_ite]

/-- For the identity kernel, the sup-norm bound of `TauCeti.norm_conv2d_le_and_attained` reads
`‖conv2d s p W x‖ ≤ ‖x‖`. -/
example {h w oh ow : ℕ} (s p : ℕ) (x : Fin C → Fin h → Fin w → ℝ) :
    ‖(conv2d s p (idKernel C) x : Fin C → Fin oh → Fin ow → ℝ)‖ ≤ ‖x‖ := by
  obtain rfl | hC := eq_or_ne C 0
  · exact (norm_of_subsingleton _).trans_le (norm_nonneg x)
  have : NeZero C := ⟨hC⟩
  have h := (norm_conv2d_le_and_attained (oh := oh) (ow := ow) s p (idKernel C)).1 x
  rwa [iSup_sum_abs_idKernel, one_mul] at h

end IdentityKernel

/-! ### The `ℓ²` bound with same padding -/

open scoped Matrix.Norms.L2Operator in
/-- With same padding `⌊(k - 1)/2⌋` and a `k × k` kernel, the bound `TauCeti.sum_sq_conv2d_le`
applies on the `(h + k - 1) × (w + k - 1)` torus for every positive stride, with a right side that
does not depend on the stride: strides `1` and `2` get the same bound. -/
example {O C h w oh ow k s : ℕ} [NeZero (h + k - 1)] [NeZero (w + k - 1)]
    (hs : s ≠ 0) (W : Fin O → Fin C → Fin k → Fin k → ℝ)
    (x : Fin C → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i : Fin oh, ∑ j : Fin ow, conv2d s ((k - 1) / 2) W x o i j ^ 2 ≤
      ‖fun f : ZMod (h + k - 1) × ZMod (w + k - 1) ↦
          convSymbol (embedKernel (h + k - 1) (w + k - 1) W) f.1 f.2‖ ^ 2 *
        ∑ c, ∑ u, ∑ v, x c u v ^ 2 :=
  sum_sq_conv2d_le hs (by omega) (by omega) _ W x

end TauCeti.Conv2dExamples
