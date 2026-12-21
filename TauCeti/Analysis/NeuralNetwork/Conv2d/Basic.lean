/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq

/-!
# Convolution layers and their adjoints

A convolution layer of a neural network, in the cross-correlation form used in machine learning,
sends an image `x : Fin C → Fin h → Fin w → R` with `C` channels to an array with `O` channels:
output channel `o` at position `(i, j)` is the sum over input channels `c` and kernel offsets
`(a, b)` of `W o c a b` times the input at `(s i + a - p, s j + b - p)`, where `s` is the stride,
`p` the zero padding, and positions outside the image read `0`. This file defines the layer, its
transposed convolution, and proves that the transposed convolution is the adjoint of the layer
for every stride, padding, kernel size, image size and output size.

The output size `oh × ow` is a free parameter, fixed by the type of the result. In machine
learning it is `⌊(h + 2p - kh) / s⌋ + 1` by `⌊(w + 2p - kw) / s⌋ + 1`, but no statement here
depends on a size formula. The stride `0` is allowed; it repeats one window.

## Main definitions

* `TauCeti.padRead x c m n`: the zero extension of channel `c` of `x` to `ℤ²`.
* `TauCeti.conv2d s p W x`: the convolution layer with stride `s` and padding `p`.
* `TauCeti.upsampleRead s y o m n`: the zero-upsampling of channel `o` of `y` by the stride `s`,
  read at `(m, n) ∈ ℤ²`.
* `TauCeti.flipTranspose W`: the kernel flipped in both offsets and transposed in its channels.
* `TauCeti.convTranspose2d s p W y`: the transposed convolution, which upsamples `y` by `s`, pads
  it by `kh - 1 - p` and `kw - 1 - p` (a crop when negative) and cross-correlates it with
  `flipTranspose W`.

## Main results

* `TauCeti.conv2d_adjoint`: `⟨conv2d s p W x, y⟩ = ⟨x, convTranspose2d s p W y⟩`, where the
  pairing of two arrays of the same shape is the sum of the products of their entries.
* `TauCeti.convTranspose2d_one`: with stride one, a `k × k` kernel and padding `p ≤ k - 1`, the
  transposed convolution is the convolution with padding `k - 1 - p` of `flipTranspose W`.
* `TauCeti.convTranspose2d_apply_of_le_stride`: for a kernel no larger than the stride
  (`kh ≤ s`, `kw ≤ s`) the windows do not overlap, and the transposed convolution places
  `∑ o, W o c a b * y o i j` at `(s i + a - p, s j + b - p)`.
* `TauCeti.convTranspose2d_apply_eq_zero`: a position in no window receives `0`.
* `TauCeti.conv2d_add_left`, `TauCeti.conv2d_add_right`, `TauCeti.convTranspose2d_add_left`,
  `TauCeti.convTranspose2d_add_right` and
  their `zero` and `smul` companions: `conv2d s p W x` is additive and homogeneous in `W` and in
  `x`, and `convTranspose2d s p W y` in `W` and in `y`.

## References

* V. Dumoulin and F. Visin, *A guide to convolution arithmetic for deep learning*,
  arXiv:1603.07285v2 (2018): §4.1 identifies the transposed convolution with the transpose of the
  matrix of the convolution, and Relationships 8–14 describe it as a convolution of the input
  with `s - 1` zeros inserted, padded by `k - p - 1`; Relationship 9 is `convTranspose2d_one`.
* I. Goodfellow, Y. Bengio and A. Courville, *Deep Learning*, MIT Press, 2016, §9.5,
  Eq. (9.13), for the unpadded strided layer.

## Prior formalizations

* B. Koonce, *Verified Deep Learning with Lean 4* (repository brettkoonce/lean4-mlir), proves on
  `Fin` arrays the input gradient of the same-padded stride-one layer as the entries of `fderiv`
  (`LeanMlir/Proofs/Architectures/CNN.lean`, `Proofs.conv2dHasVJP3_correct`) and the
  flipped-kernel input gradient of the stride-2 layer for odd kernels
  (`LeanMlir/Proofs/Architectures/ConvBackCertifiedTie.lean`,
  `Proofs.flatConvStride2Back_eq_vjp_backward`), special cases of `conv2d_adjoint`.
* TorchLean (repository lean-dojo/TorchLean, `TorchLean/NN/Op/Conv.lean`) proves the pairing
  identity `TorchLean.Tensor.inner_conv_eq_inner_convBackwardInput` for its `r`-dimensional
  convolution with stride, padding, dilation and groups, at the output size given by the size
  formula.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} {O C kh kw h w oh ow : ℕ}

/-! ### The zero extension of an image -/

section PadRead

/-- The zero-extended read of a multi-channel image `x`: the entry of channel `c` at the integer
position `(m, n)`, which is `x c m n` when `0 ≤ m < h` and `0 ≤ n < w`, and `0` elsewhere. -/
def padRead [Zero R] (x : Fin C → Fin h → Fin w → R) (c : Fin C) (m n : ℤ) : R :=
  if hm : 0 ≤ m ∧ m < h then
    if hn : 0 ≤ n ∧ n < w then x c ⟨m.toNat, by omega⟩ ⟨n.toNat, by omega⟩ else 0
  else 0

section Zero

variable [Zero R] (x : Fin C → Fin h → Fin w → R) (c : Fin C)

/-- Inside the image, `padRead` reads the entry of the image. -/
@[simp]
theorem padRead_coe (u : Fin h) (v : Fin w) : padRead x c u v = x c u v := by
  simp [padRead]

/-- Outside the image, `padRead` reads `0`. -/
theorem padRead_eq_zero {m n : ℤ} (hmn : ¬((0 ≤ m ∧ m < h) ∧ (0 ≤ n ∧ n < w))) :
    padRead x c m n = 0 := by
  unfold padRead
  split_ifs with hm hn
  · exact absurd ⟨hm, hn⟩ hmn
  all_goals rfl

end Zero

/-- The zero-extended read as a sum over the image of indicator terms. -/
theorem padRead_eq_sum [AddCommMonoid R] (x : Fin C → Fin h → Fin w → R) (c : Fin C) (m n : ℤ) :
    padRead x c m n =
      ∑ u : Fin h, ∑ v : Fin w, if (u : ℤ) = m ∧ (v : ℤ) = n then x c u v else 0 := by
  by_cases hmn : (0 ≤ m ∧ m < h) ∧ (0 ≤ n ∧ n < w)
  · obtain ⟨⟨hm₀, hm⟩, hn₀, hn⟩ := hmn
    have hu : ∀ u : Fin h, (u : ℤ) = m ↔ u = ⟨m.toNat, by omega⟩ := fun u => by
      simp only [Fin.ext_iff]; omega
    have hv : ∀ v : Fin w, (v : ℤ) = n ↔ v = ⟨n.toNat, by omega⟩ := fun v => by
      simp only [Fin.ext_iff]; omega
    simp [hu, hv, ite_and, sum_ite_irrel, padRead, hm₀, hm, hn₀, hn]
  · rw [padRead_eq_zero x c hmn]
    refine (sum_eq_zero fun u _ => sum_eq_zero fun v _ => ite_eq_right_iff.2 ?_).symm
    rintro ⟨rfl, rfl⟩
    exact absurd ⟨⟨by omega, by omega⟩, by omega, by omega⟩ hmn

/-- The zero-extended read is additive in the image. -/
@[simp]
theorem padRead_add [AddZeroClass R] (x x' : Fin C → Fin h → Fin w → R) :
    padRead (x + x') = padRead x + padRead x' := by
  ext c m n
  simp only [padRead, Pi.add_apply]
  split_ifs <;> simp

/-- The zero-extended read of the zero image is zero. -/
@[simp]
theorem padRead_zero [Zero R] : padRead (0 : Fin C → Fin h → Fin w → R) = 0 := by
  ext c m n
  simp only [padRead, Pi.zero_apply]
  split_ifs <;> rfl

/-- The zero-extended read commutes with scalar multiplication of the image. -/
@[simp]
theorem padRead_smul {M : Type*} [Zero R] [SMulZeroClass M R] (r : M)
    (x : Fin C → Fin h → Fin w → R) : padRead (r • x) = r • padRead x := by
  ext c m n
  simp only [padRead, Pi.smul_apply]
  split_ifs <;> simp

end PadRead

/-! ### Zero-upsampling by the stride -/

section UpsampleRead

variable [AddCommMonoid R]

/-- The zero-upsampling of `y` by the stride `s`, read at the integer position `(m, n)`: the sum
of the entries `y o i j` with `(s i, s j) = (m, n)`. For `s ≥ 1` this is a single entry or none. -/
def upsampleRead (s : ℕ) (y : Fin O → Fin oh → Fin ow → R) (o : Fin O) (m n : ℤ) : R :=
  ∑ i : Fin oh, ∑ j : Fin ow, if (s : ℤ) * i = m ∧ (s : ℤ) * j = n then y o i j else 0

variable (s : ℕ) (y : Fin O → Fin oh → Fin ow → R) (o : Fin O)

theorem upsampleRead_def (m n : ℤ) :
    upsampleRead s y o m n =
      ∑ i : Fin oh, ∑ j : Fin ow, if (s : ℤ) * i = m ∧ (s : ℤ) * j = n then y o i j else 0 :=
  (rfl)

/-- For a positive stride, the upsampled array reads `y o i j` at `(s i, s j)`. -/
@[simp]
theorem upsampleRead_mul (hs : s ≠ 0) (i : Fin oh) (j : Fin ow) :
    upsampleRead s y o ((s : ℤ) * i) ((s : ℤ) * j) = y o i j := by
  simp [upsampleRead, hs, Fin.val_inj, ite_and, sum_ite_irrel]

/-- The upsampled array reads `0` at positions that are not `s` times an index. -/
theorem upsampleRead_eq_zero {m n : ℤ}
    (hmn : ∀ (i : Fin oh) (j : Fin ow), (s : ℤ) * i = m → (s : ℤ) * j ≠ n) :
    upsampleRead s y o m n = 0 :=
  sum_eq_zero fun i _ => sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => (hmn i j h.1 h.2).elim

/-- The upsampled array reads `0` in rows that are not a multiple of the stride. -/
theorem upsampleRead_eq_zero_of_not_dvd_left {m : ℤ} (hm : ¬(s : ℤ) ∣ m) (n : ℤ) :
    upsampleRead s y o m n = 0 :=
  upsampleRead_eq_zero s y o fun i _ hi _ => hm ⟨i, hi.symm⟩

/-- The upsampled array reads `0` in columns that are not a multiple of the stride. -/
theorem upsampleRead_eq_zero_of_not_dvd_right (m : ℤ) {n : ℤ} (hn : ¬(s : ℤ) ∣ n) :
    upsampleRead s y o m n = 0 :=
  upsampleRead_eq_zero s y o fun _ j _ hj => hn ⟨j, hj.symm⟩

/-- With stride one, upsampling does nothing: `upsampleRead 1 y o` is the zero extension of
channel `o` of `y`. -/
@[simp]
theorem upsampleRead_one (m n : ℤ) : upsampleRead 1 y o m n = padRead y o m n := by
  simp [upsampleRead, padRead_eq_sum]

/-- Zero-upsampling is additive in the array. -/
@[simp]
theorem upsampleRead_add (y' : Fin O → Fin oh → Fin ow → R) :
    upsampleRead s (y + y') = upsampleRead s y + upsampleRead s y' := by
  ext o m n
  simp only [upsampleRead_def, Pi.add_apply, ite_add_zero, sum_add_distrib]

/-- Zero-upsampling of the zero array is zero. -/
@[simp]
theorem upsampleRead_zero : upsampleRead s (0 : Fin O → Fin oh → Fin ow → R) = 0 := by
  ext o m n
  simp [upsampleRead_def]

/-- Zero-upsampling commutes with scalar multiplication of the array. -/
@[simp]
theorem upsampleRead_smul {M : Type*} [DistribSMul M R] (r : M) :
    upsampleRead s (r • y) = r • upsampleRead s y := by
  ext o m n
  simp only [upsampleRead_def, Pi.smul_apply, smul_sum, smul_ite_zero]

end UpsampleRead

/-! ### Flipped, channel-transposed kernels -/

section FlipTranspose

/-- The kernel flipped in both offsets and transposed in its two channel indices,
`(c, o, a, b) ↦ W o c (kh - 1 - a) (kw - 1 - b)`, from `O` input channels to `C` output channels. -/
def flipTranspose (W : Fin O → Fin C → Fin kh → Fin kw → R) :
    Fin C → Fin O → Fin kh → Fin kw → R :=
  fun c o a b => W o c (Fin.rev a) (Fin.rev b)

@[simp]
theorem flipTranspose_apply (W : Fin O → Fin C → Fin kh → Fin kw → R) (c : Fin C) (o : Fin O)
    (a : Fin kh) (b : Fin kw) : flipTranspose W c o a b = W o c (Fin.rev a) (Fin.rev b) :=
  (rfl)

/-- Flipping and transposing a kernel twice gives it back. -/
@[simp]
theorem flipTranspose_flipTranspose (W : Fin O → Fin C → Fin kh → Fin kw → R) :
    flipTranspose (flipTranspose W) = W := by
  ext o c a b
  simp

end FlipTranspose

/-! ### The convolution layer and the transposed convolution -/

section Conv

variable [NonUnitalNonAssocSemiring R]

/-- The convolution layer with stride `s` and zero padding `p`, in the cross-correlation form
used in machine learning: output channel `o` at position `(i, j)` is the sum over input channels
`c` and kernel offsets `(a, b)` of `W o c a b` times the zero-extended input at
`(s i + a - p, s j + b - p)`. The output size `oh × ow` is a free parameter. -/
def conv2d (s p : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → R)
    (x : Fin C → Fin h → Fin w → R) : Fin O → Fin oh → Fin ow → R :=
  fun o i j => ∑ c, ∑ a, ∑ b,
    W o c a b * padRead x c ((s : ℤ) * i + a - p) ((s : ℤ) * j + b - p)

/-- The transposed convolution: upsample `y` by the stride `s`, pad it by `kh - 1 - p` and
`kw - 1 - p` (computed in `ℤ`, a crop when negative), and cross-correlate it with the kernel
`flipTranspose W`, flipped in both offsets and transposed in its two channel indices. -/
def convTranspose2d (s p : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → R)
    (y : Fin O → Fin oh → Fin ow → R) : Fin C → Fin h → Fin w → R :=
  fun c u v => ∑ o, ∑ a, ∑ b, flipTranspose W c o a b *
    upsampleRead s y o ((u : ℤ) + a - ((kh : ℤ) - 1 - p)) ((v : ℤ) + b - ((kw : ℤ) - 1 - p))

variable (s p : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → R)

theorem conv2d_apply (x : Fin C → Fin h → Fin w → R) (o : Fin O) (i : Fin oh) (j : Fin ow) :
    conv2d s p W x o i j = ∑ c, ∑ a, ∑ b,
      W o c a b * padRead x c ((s : ℤ) * i + a - p) ((s : ℤ) * j + b - p) :=
  (rfl)

theorem convTranspose2d_apply (y : Fin O → Fin oh → Fin ow → R) (c : Fin C) (u : Fin h)
    (v : Fin w) :
    convTranspose2d s p W y c u v = ∑ o, ∑ a, ∑ b, flipTranspose W c o a b *
      upsampleRead s y o ((u : ℤ) + a - ((kh : ℤ) - 1 - p)) ((v : ℤ) + b - ((kw : ℤ) - 1 - p)) :=
  (rfl)

/-- The transposed convolution with the flip of the kernel offsets undone: the tap `W o c a b`
reads the upsampled array at `(u - a + p, v - b + p)`. -/
theorem convTranspose2d_apply_eq_sum (y : Fin O → Fin oh → Fin ow → R) (c : Fin C) (u : Fin h)
    (v : Fin w) :
    convTranspose2d s p W y c u v = ∑ o, ∑ a, ∑ b,
      W o c a b * upsampleRead s y o ((u : ℤ) - (a - p)) ((v : ℤ) - (b - p)) := by
  rw [convTranspose2d_apply]
  refine sum_congr rfl fun o _ => Fintype.sum_equiv Fin.revPerm _ _ fun a =>
    Fintype.sum_equiv Fin.revPerm _ _ fun b => ?_
  have := Fin.val_rev a
  have := Fin.val_rev b
  have := a.isLt
  have := b.isLt
  rw [flipTranspose_apply, Fin.revPerm_apply, Fin.revPerm_apply]
  congr 2 <;> omega

/-- A position `(u, v)` that lies in the window of no output position, that is, is not of the form
`(s i + a - p, s j + b - p)`, receives nothing from the transposed convolution. -/
theorem convTranspose2d_apply_eq_zero (y : Fin O → Fin oh → Fin ow → R) (c : Fin C) (u : Fin h)
    (v : Fin w)
    (huv : ∀ (i : Fin oh) (j : Fin ow) (a : Fin kh) (b : Fin kw),
      (u : ℤ) = s * i + a - p → (v : ℤ) ≠ s * j + b - p) :
    convTranspose2d s p W y c u v = 0 := by
  rw [convTranspose2d_apply_eq_sum]
  refine sum_eq_zero fun o _ => sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  rw [upsampleRead_eq_zero s y o fun i j hi hj => huv i j a b (by omega) (by omega), mul_zero]

/-- **Kernels no larger than the stride.** When `kh ≤ s` and `kw ≤ s`, the windows of distinct
output positions do not overlap, and the transposed convolution places `W o c a b * y o i j` at
`(s i + a - p, s j + b - p)`: that position receives one term from each output channel `o`. -/
theorem convTranspose2d_apply_of_le_stride (hkh : kh ≤ s) (hkw : kw ≤ s)
    (y : Fin O → Fin oh → Fin ow → R) (c : Fin C) {u : Fin h} {v : Fin w} {i : Fin oh}
    {j : Fin ow} {a : Fin kh} {b : Fin kw} (hu : (u : ℤ) = s * i + a - p)
    (hv : (v : ℤ) = s * j + b - p) :
    convTranspose2d s p W y c u v = ∑ o, W o c a b * y o i j := by
  have hs : s ≠ 0 := by have := a.isLt; omega
  -- Two offsets below the stride whose difference is a multiple of the stride are equal.
  have key {e e' : ℕ} (he : e < s) (he' : e' < s) {t m : ℤ} (hdvd : (s : ℤ) ∣ m)
      (hm : m = s * t + (e - e')) : e' = e := by
    rw [hm] at hdvd
    exact (Nat.modEq_iff_dvd.2 ((dvd_add_right (dvd_mul_right _ _)).1 hdvd)).eq_of_lt_of_lt he' he
  rw [convTranspose2d_apply_eq_sum]
  refine sum_congr rfl fun o _ => ?_
  rw [Fintype.sum_eq_single a fun a' ha' => sum_eq_zero fun b' _ => ?_,
    Fintype.sum_eq_single b fun b' hb' => ?_]
  · rw [show (u : ℤ) - (a - p) = s * i by omega, show (v : ℤ) - (b - p) = s * j by omega,
      upsampleRead_mul s y o hs]
  · -- Another column offset `b'` reads the column `s j + b - b'`, not a multiple of the stride.
    refine mul_eq_zero_of_right _ (upsampleRead_eq_zero_of_not_dvd_right s y o _ fun hd => hb' ?_)
    exact Fin.ext (key (t := j) (by omega) (by omega) hd (by omega))
  · refine mul_eq_zero_of_right _ (upsampleRead_eq_zero_of_not_dvd_left s y o (fun hd => ha' ?_) _)
    exact Fin.ext (key (t := i) (by omega) (by omega) hd (by omega))

/-! #### Linearity in the kernel and in the input -/

/-- The convolution layer is additive in the kernel. -/
@[simp]
theorem conv2d_add_left (V : Fin O → Fin C → Fin kh → Fin kw → R)
    (x : Fin C → Fin h → Fin w → R) :
    (conv2d s p (W + V) x : Fin O → Fin oh → Fin ow → R) = conv2d s p W x + conv2d s p V x := by
  ext o i j
  simp only [conv2d_apply, Pi.add_apply, add_mul, sum_add_distrib]

/-- The convolution layer is additive in the input. -/
@[simp]
theorem conv2d_add_right (x x' : Fin C → Fin h → Fin w → R) :
    (conv2d s p W (x + x') : Fin O → Fin oh → Fin ow → R) = conv2d s p W x + conv2d s p W x' := by
  ext o i j
  simp only [conv2d_apply, padRead_add, Pi.add_apply, mul_add, sum_add_distrib]

/-- The convolution layer with the zero kernel is zero. -/
@[simp]
theorem conv2d_zero_left (x : Fin C → Fin h → Fin w → R) :
    (conv2d s p (0 : Fin O → Fin C → Fin kh → Fin kw → R) x : Fin O → Fin oh → Fin ow → R) = 0 := by
  ext o i j
  simp [conv2d_apply]

/-- The convolution layer sends the zero image to zero. -/
@[simp]
theorem conv2d_zero_right :
    (conv2d s p W (0 : Fin C → Fin h → Fin w → R) : Fin O → Fin oh → Fin ow → R) = 0 := by
  ext o i j
  simp [conv2d_apply]

/-- The convolution layer commutes with scalar multiplication of the kernel. -/
@[simp]
theorem conv2d_smul_left {M : Type*} [DistribSMul M R] [IsScalarTower M R R] (r : M)
    (x : Fin C → Fin h → Fin w → R) :
    (conv2d s p (r • W) x : Fin O → Fin oh → Fin ow → R) = r • conv2d s p W x := by
  ext o i j
  simp only [conv2d_apply, Pi.smul_apply, smul_mul_assoc, smul_sum]

/-- The convolution layer commutes with scalar multiplication of the input. -/
@[simp]
theorem conv2d_smul_right {M : Type*} [DistribSMul M R] [SMulCommClass M R R] (r : M)
    (x : Fin C → Fin h → Fin w → R) :
    (conv2d s p W (r • x) : Fin O → Fin oh → Fin ow → R) = r • conv2d s p W x := by
  ext o i j
  simp only [conv2d_apply, padRead_smul, Pi.smul_apply, mul_smul_comm, smul_sum]

/-- The transposed convolution is additive in the kernel. -/
@[simp]
theorem convTranspose2d_add_left (V : Fin O → Fin C → Fin kh → Fin kw → R)
    (y : Fin O → Fin oh → Fin ow → R) :
    (convTranspose2d s p (W + V) y : Fin C → Fin h → Fin w → R) =
      convTranspose2d s p W y + convTranspose2d s p V y := by
  ext c u v
  simp only [convTranspose2d_apply, flipTranspose_apply, Pi.add_apply, add_mul, sum_add_distrib]

/-- The transposed convolution is additive in the array it is applied to. -/
@[simp]
theorem convTranspose2d_add_right (y y' : Fin O → Fin oh → Fin ow → R) :
    (convTranspose2d s p W (y + y') : Fin C → Fin h → Fin w → R) =
      convTranspose2d s p W y + convTranspose2d s p W y' := by
  ext c u v
  simp only [convTranspose2d_apply, upsampleRead_add, Pi.add_apply, mul_add, sum_add_distrib]

/-- The transposed convolution with the zero kernel is zero. -/
@[simp]
theorem convTranspose2d_zero_left (y : Fin O → Fin oh → Fin ow → R) :
    (convTranspose2d s p (0 : Fin O → Fin C → Fin kh → Fin kw → R) y :
      Fin C → Fin h → Fin w → R) = 0 := by
  ext c u v
  simp [convTranspose2d_apply]

/-- The transposed convolution sends the zero array to zero. -/
@[simp]
theorem convTranspose2d_zero_right :
    (convTranspose2d s p W (0 : Fin O → Fin oh → Fin ow → R) : Fin C → Fin h → Fin w → R) = 0 := by
  ext c u v
  simp [convTranspose2d_apply]

/-- The transposed convolution commutes with scalar multiplication of the kernel. -/
@[simp]
theorem convTranspose2d_smul_left {M : Type*} [DistribSMul M R] [IsScalarTower M R R] (r : M)
    (y : Fin O → Fin oh → Fin ow → R) :
    (convTranspose2d s p (r • W) y : Fin C → Fin h → Fin w → R) =
      r • convTranspose2d s p W y := by
  ext c u v
  simp only [convTranspose2d_apply, flipTranspose_apply, Pi.smul_apply, smul_mul_assoc, smul_sum]

/-- The transposed convolution commutes with scalar multiplication of the array it is applied to. -/
@[simp]
theorem convTranspose2d_smul_right {M : Type*} [DistribSMul M R] [SMulCommClass M R R] (r : M)
    (y : Fin O → Fin oh → Fin ow → R) :
    (convTranspose2d s p W (r • y) : Fin C → Fin h → Fin w → R) =
      r • convTranspose2d s p W y := by
  ext c u v
  simp only [convTranspose2d_apply, upsampleRead_smul, Pi.smul_apply, mul_smul_comm, smul_sum]

end Conv

/-! ### The adjoint -/

/-- Reading the zero extension of `x` along the stride-`s` grid shifted by `(d, e)` is adjoint to
reading the upsampling of `y` by `s`, shifted by `(-d, -e)`. -/
theorem sum_padRead_mul_eq_sum_mul_upsampleRead [NonUnitalNonAssocSemiring R] (s : ℕ) (d e : ℤ)
    (x : Fin C → Fin h → Fin w → R) (c : Fin C) (y : Fin O → Fin oh → Fin ow → R) (o : Fin O) :
    ∑ i : Fin oh, ∑ j : Fin ow, padRead x c ((s : ℤ) * i + d) ((s : ℤ) * j + e) * y o i j =
      ∑ u : Fin h, ∑ v : Fin w, x c u v * upsampleRead s y o ((u : ℤ) - d) ((v : ℤ) - e) := by
  have key : ∀ (i : Fin oh) (j : Fin ow) (u : Fin h) (v : Fin w),
      ((u : ℤ) = s * i + d ∧ (v : ℤ) = s * j + e) ↔ ((s : ℤ) * i = u - d ∧ (s : ℤ) * j = v - e) :=
    fun i j u v => by omega
  -- Both sides sum `x c u v * y o i j` over the `(i, j, u, v)` with `(u, v) = s (i, j) + (d, e)`.
  simp only [padRead_eq_sum, upsampleRead_def, sum_mul, mul_sum, key, ite_zero_mul, mul_ite,
    mul_zero]
  simp_rw [sum_comm (s := (univ : Finset (Fin oh))), sum_comm (s := (univ : Finset (Fin ow)))]

/-- **The adjoint of a convolution layer is the transposed convolution.** For every stride `s`
(including `0`), padding `p`, kernel `W`, image `x` and array `y` of the output size,
`⟨conv2d s p W x, y⟩ = ⟨x, convTranspose2d s p W y⟩` for the pairings that sum the products of
entries. -/
theorem conv2d_adjoint [NonUnitalCommSemiring R] (s p : ℕ)
    (W : Fin O → Fin C → Fin kh → Fin kw → R) (x : Fin C → Fin h → Fin w → R)
    (y : Fin O → Fin oh → Fin ow → R) :
    ∑ o, ∑ i, ∑ j, conv2d s p W x o i j * y o i j =
      ∑ c, ∑ u, ∑ v, x c u v * convTranspose2d s p W y c u v := by
  -- Both sides are `∑ o c a b, W o c a b * ⟨shifted read of x, y⟩`; the summation orders are
  -- normalised by moving the sums over positions innermost.
  calc ∑ o, ∑ i, ∑ j, conv2d s p W x o i j * y o i j
      = ∑ o, ∑ c, ∑ a, ∑ b, W o c a b * ∑ i : Fin oh, ∑ j : Fin ow,
          padRead x c ((s : ℤ) * i + (a - p)) ((s : ℤ) * j + (b - p)) * y o i j := by
        simp only [conv2d_apply, sum_mul, mul_sum, mul_assoc, add_sub_assoc]
        simp_rw [sum_comm (s := (univ : Finset (Fin oh))), sum_comm (s := (univ : Finset (Fin ow)))]
    _ = ∑ o, ∑ c, ∑ a, ∑ b, W o c a b * ∑ u : Fin h, ∑ v : Fin w,
          x c u v * upsampleRead s y o ((u : ℤ) - (a - p)) ((v : ℤ) - (b - p)) := by
        simp only [sum_padRead_mul_eq_sum_mul_upsampleRead]
    _ = ∑ c, ∑ u, ∑ v, x c u v * convTranspose2d s p W y c u v := by
        simp only [convTranspose2d_apply_eq_sum, mul_sum, mul_left_comm (x _ _ _)]
        simp_rw [sum_comm (s := (univ : Finset (Fin O))), sum_comm (s := (univ : Finset (Fin h))),
          sum_comm (s := (univ : Finset (Fin w)))]

/-- With stride one and padding `p ≤ k - 1`, the transposed convolution of a `k × k` kernel `W`
is the convolution with padding `k - 1 - p` of the flipped, channel-transposed kernel. -/
theorem convTranspose2d_one [NonUnitalNonAssocSemiring R] {k p : ℕ} (hp : p ≤ k - 1)
    (W : Fin O → Fin C → Fin k → Fin k → R) :
    (convTranspose2d 1 p W : (Fin O → Fin oh → Fin ow → R) → Fin C → Fin h → Fin w → R) =
      conv2d 1 (k - 1 - p) (flipTranspose W) := by
  ext y c u v
  rw [convTranspose2d_apply, conv2d_apply]
  refine sum_congr rfl fun o _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have := a.isLt
  rw [upsampleRead_one]
  congr 2 <;> omega

end TauCeti
