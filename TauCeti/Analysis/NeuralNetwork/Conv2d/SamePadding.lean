/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.Basic

/-!
# Same padding and the parity of the kernel

A `k × k` convolution layer with stride `1` and padding `⌊(k - 1) / 2⌋` is said to use *same*
padding: on an `h × w` image with the output size `h × w`, every output position is the centre
(or, for even `k`, the position just above and to the left of the centre) of its window. A common
shortcut computes the input gradient of such a layer as the same-padded convolution with the
flipped, channel-transposed kernel `TauCeti.flipTranspose W`. This file shows that the shortcut is
correct exactly for odd kernels.

## Main results

* `TauCeti.convTranspose2d_one_of_odd`: for odd `k`, the transposed convolution with stride `1` and
  padding `⌊(k - 1) / 2⌋` is the convolution with the same padding of `flipTranspose W`.
* `TauCeti.conv2d_same_adjoint_of_odd`: hence, for odd `k`,
  `⟨conv2d 1 p W x, y⟩ = ⟨x, conv2d 1 p (flipTranspose W) y⟩` with `p = ⌊(k - 1) / 2⌋`.
* `TauCeti.conv2d_same_adjoint_iff_odd`: when the kernel size, the image and output sizes and both
  channel numbers are positive, this identity holds for every kernel, image and array if and only
  if `k` is odd. For even `k` the adjoint is the convolution with padding `p + 1`, which reads
  one position further along each axis.

## References

* V. Dumoulin and F. Visin, *A guide to convolution arithmetic for deep learning*,
  arXiv:1603.07285v2 (2018), Relationship 10: for odd `k`, stride `1` and padding `⌊k / 2⌋`, the
  transposed convolution is the convolution with the same padding.

## Prior formalizations

* B. Koonce, *Verified Deep Learning with Lean 4* (repository brettkoonce/lean4-mlir) proves on
  `Fin` arrays that for odd kernel sides the flipped same-padded convolution is the input gradient
  of the same-padded layer (`LeanMlir/Proofs/Architectures/ConvBackCertifiedTie.lean`,
  `Proofs.convFlatBack_eq_vjp_backward`), and for even kernels repairs the shortcut by extending
  the kernel by a zero row and column (`LeanMlir/Proofs/Architectures/EvenKernelConvBack.lean`,
  `Proofs.conv2d_padOdd_eq`, `Proofs.convFlatBack_padOdd_eq_vjp_backward`).
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} {O C h w oh ow : ℕ}

/-- For an odd kernel size `k`, the transposed convolution with stride `1` and padding
`⌊(k - 1) / 2⌋` is the convolution with the same padding of the flipped, channel-transposed
kernel. -/
theorem convTranspose2d_one_of_odd [NonUnitalNonAssocSemiring R] {k : ℕ} (hk : Odd k)
    (W : Fin O → Fin C → Fin k → Fin k → R) :
    (convTranspose2d 1 ((k - 1) / 2) W :
        (Fin O → Fin oh → Fin ow → R) → Fin C → Fin h → Fin w → R) =
      conv2d 1 ((k - 1) / 2) (flipTranspose W) := by
  obtain ⟨m, rfl⟩ := hk
  rw [convTranspose2d_one (by omega)]
  congr 1
  omega

/-- **Same padding with an odd kernel.** For an odd kernel size `k`, the adjoint of the
convolution layer with stride `1` and padding `⌊(k - 1) / 2⌋` is the convolution with the same
padding of the flipped, channel-transposed kernel, for every image and output size. -/
theorem conv2d_same_adjoint_of_odd [NonUnitalCommSemiring R] {k : ℕ} (hk : Odd k)
    (W : Fin O → Fin C → Fin k → Fin k → R) (x : Fin C → Fin h → Fin w → R)
    (y : Fin O → Fin oh → Fin ow → R) :
    ∑ o, ∑ i, ∑ j, conv2d 1 ((k - 1) / 2) W x o i j * y o i j =
      ∑ c, ∑ u, ∑ v, x c u v * conv2d 1 ((k - 1) / 2) (flipTranspose W) y c u v := by
  rw [conv2d_adjoint, convTranspose2d_one_of_odd hk]

/-- **Same padding and the parity of the kernel.** Let the kernel size `k`, the image sizes
`h, w`, the output sizes `oh, ow` and the channel numbers `O, C` be positive, and let
`p = ⌊(k - 1) / 2⌋`. Then `⟨conv2d 1 p W x, y⟩ = ⟨x, conv2d 1 p (flipTranspose W) y⟩` holds for
every `k × k` kernel `W`, image `x` and array `y` if and only if `k` is odd. With `oh = h` and
`ow = w` these are the same-padded layers whose output has the size of the input. -/
theorem conv2d_same_adjoint_iff_odd [CommSemiring R] [Nontrivial R] {k : ℕ} (hk : 0 < k)
    (hh : 0 < h) (hw : 0 < w) (hoh : 0 < oh) (how : 0 < ow) (hO : 0 < O) (hC : 0 < C) :
    (∀ (W : Fin O → Fin C → Fin k → Fin k → R) (x : Fin C → Fin h → Fin w → R)
        (y : Fin O → Fin oh → Fin ow → R),
        ∑ o, ∑ i, ∑ j, conv2d 1 ((k - 1) / 2) W x o i j * y o i j =
          ∑ c, ∑ u, ∑ v, x c u v * conv2d 1 ((k - 1) / 2) (flipTranspose W) y c u v) ↔
      Odd k := by
  refine ⟨fun hadj => ?_, fun hodd => conv2d_same_adjoint_of_odd hodd⟩
  -- For even `k = 2m`, single-entry arrays separate the two sides: the kernel tap at `(p, p)` reads
  -- `x` at the origin on the left, and the flipped tap reads `y` at `(1, 1)` on the right.
  by_contra hodd
  obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.1 hodd
  have hp : (m + m - 1) / 2 = m - 1 := by omega
  set p := (m + m - 1) / 2
  let o₀ : Fin O := ⟨0, hO⟩
  let c₀ : Fin C := ⟨0, hC⟩
  let a₀ : Fin (m + m) := ⟨p, by omega⟩
  let W : Fin O → Fin C → Fin (m + m) → Fin (m + m) → R :=
    fun o c a b => if o = o₀ ∧ c = c₀ ∧ a = a₀ ∧ b = a₀ then 1 else 0
  let x : Fin C → Fin h → Fin w → R :=
    fun c u v => if c = c₀ ∧ u = ⟨0, hh⟩ ∧ v = ⟨0, hw⟩ then 1 else 0
  let y : Fin O → Fin oh → Fin ow → R :=
    fun o i j => if o = o₀ ∧ i = ⟨0, hoh⟩ ∧ j = ⟨0, how⟩ then 1 else 0
  -- `x` reads `1` at the origin, and `y` reads `0` at `(1, 1)`.
  have hx : padRead x c₀ 0 0 = 1 := (padRead_coe x c₀ ⟨0, hh⟩ ⟨0, hw⟩).trans (by simp [x])
  have hy : padRead y o₀ 1 1 = 0 :=
    (padRead_eq_sum y o₀ 1 1).trans (sum_eq_zero fun u _ => sum_eq_zero fun v _ => by
      simp +contextual [y, Fin.ext_iff])
  have hL : ∑ o, ∑ i, ∑ j, conv2d 1 p W x o i j * y o i j = 1 := by
    simp [y, W, conv2d_apply, ite_and, a₀, hx]
  have hR : ∑ c, ∑ u, ∑ v, x c u v * conv2d 1 p (flipTranspose W) y c u v = 0 := by
    have hrev : ((m + m - (p + 1) : ℕ) : ℤ) - p = 1 := by omega
    simp [x, W, conv2d_apply, ite_and, a₀, Fin.rev_eq_iff, hrev, hy]
  exact one_ne_zero (hL.symm.trans ((hadj W x y).trans hR))

end TauCeti
