/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Conv2d.Basic
public import TauCeti.Analysis.NeuralNetwork.Conv2d.Circular
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Set.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Data.ZMod.ValMinAbs

/-!
# Zero-padded convolution layers and circular convolution on a torus

A zero-padded convolution layer `TauCeti.conv2d s p W` on `h × w` images is compared with the
circular cross-correlation on the torus `ZMod n × ZMod n'` with the kernel `W` wrapped onto the
torus. When `h + kh ≤ n + 1` and `w + kw ≤ n' + 1`, the full cross-correlation of the zero-extended
image with `W` takes its nonzero values in a box of at most `n × n'` integer positions, and on that
box it agrees with the circular cross-correlation of the image placed on the torus. A layer with a
positive stride reads each of these values at most once, so its energy is at most the energy of
the circular cross-correlation. With the operator norm of the circular convolution, computed from
the Fourier symbols of the wrapped kernel, this bounds the `ℓ²` norm of a zero-padded layer.

## Main definitions

* `TauCeti.embedKernel n n' W`: the kernel `W` wrapped onto `ZMod n × ZMod n'`; its value at
  `(r, t)` is the sum of the taps `W o c a b` with `a ≡ r (mod n)` and `b ≡ t (mod n')`.
* `TauCeti.torusPad n n' x`: the image `x` placed on `ZMod n × ZMod n'`; at `(r, t)` it reads the
  zero extension of `x` at `(r.val, t.val)`. When `n` and `n'` are positive these are the
  representatives `0 ≤ r.val < n` and `0 ≤ t.val < n'`, so it reads `x` where they lie in the
  image and `0` elsewhere.

## Main results

* `TauCeti.embedKernel_natCast`: when the kernel fits in the torus, the wrapped kernel reads the
  taps of the kernel.
* `TauCeti.map_embedKernel`: wrapping a kernel onto the torus commutes with applying an additive
  map to its entries.
* `TauCeti.sum_embedKernel_mul`: a sum against the wrapped kernel over the torus is the sum against
  the kernel over its taps.
* `TauCeti.convSymbol_embedKernel`: the symbol of the wrapped kernel is the two-dimensional
  Fourier transform of the kernel window.
* `TauCeti.torusPad_intCast`: away from the wrap-around, the image placed on the torus reads the
  zero extension of the image; `TauCeti.torusPad_natCast`: when the image fits in the torus, it
  reads the entries of the image.
* `TauCeti.sum_embedKernel_mul_torusPad_intCast`: on the box `-kh < t₁ < h`, `-kw < t₂ < w`, the
  circular cross-correlation at the residues of `(t₁, t₂)` is the full cross-correlation of the
  zero-extended image with `W` at `(t₁, t₂)`.
* `TauCeti.sum_sq_conv2d_le_sum_sq_circular`: for a positive stride, every padding and every
  output size, the sum of the squares of the entries of `conv2d s p W x` is at most the sum of the
  squares of the circular cross-correlation of `torusPad n n' x` with `embedKernel n n' W`.
* `TauCeti.sum_sq_torusPad_le`: placing the image on the torus does not increase its sum of
  squares.
* `TauCeti.sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq`: for a positive stride, a zero-padded layer
  on real images is bounded in `ℓ²` by the `ℓ²` operator norm of the matrix
  `TauCeti.circularConvMatrix (embedKernel n n' W)` of the circular convolution with the wrapped
  kernel.
* `TauCeti.sum_sq_conv2d_le`: for a positive stride, the sum of the squares of the entries of
  `conv2d s p W x` is at most `σ²` times that of `x`, where `σ` is the largest `ℓ²` operator norm
  of the symbols `TauCeti.convSymbol (embedKernel n n' W) u v`, that is the operator norm of the
  circular convolution with the wrapped kernel.

## References

* H. Sedghi, V. Gupta and P. M. Long, *The singular values of convolutional layers*, ICLR 2019,
  arXiv:1805.10408v2, §1 (p. 2): the circular layer as an approximation of the zero-padded one;
  `TauCeti.sum_sq_conv2d_le` is a one-sided comparison.
-/

public section

open Finset

namespace TauCeti

variable {R : Type*} {O C kh kw h w oh ow : ℕ}

/-! ### The kernel and the image on the torus -/

/-- The kernel `W` wrapped onto the torus `ZMod n × ZMod n'`: its value at `(r, t)` is the sum of
the taps `W o c a b` with `a ≡ r (mod n)` and `b ≡ t (mod n')`. -/
def embedKernel [AddCommMonoid R] (n n' : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → R) :
    Fin O → Fin C → ZMod n → ZMod n' → R :=
  fun o c r t => ∑ a : Fin kh, ∑ b : Fin kw,
    if ((a : ℕ) : ZMod n) = r ∧ ((b : ℕ) : ZMod n') = t then W o c a b else 0

/-- The entries of the wrapped kernel. -/
theorem embedKernel_apply [AddCommMonoid R] (n n' : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → R)
    (o : Fin O) (c : Fin C) (r : ZMod n) (t : ZMod n') :
    embedKernel n n' W o c r t = ∑ a : Fin kh, ∑ b : Fin kw,
      if ((a : ℕ) : ZMod n) = r ∧ ((b : ℕ) : ZMod n') = t then W o c a b else 0 :=
  (rfl)

/-- The image `x` placed on the torus `ZMod n × ZMod n'`: the entry of channel `c` at `(r, t)` is
the zero-extended read `padRead x c r.val t.val`. When `n` and `n'` are positive, `r.val` and
`t.val` are the representatives `0 ≤ r.val < n` and `0 ≤ t.val < n'`, so the entry is the entry of
`x` there when they lie in the image and `0` otherwise. -/
def torusPad [Zero R] (n n' : ℕ) (x : Fin C → Fin h → Fin w → R) :
    Fin C → ZMod n → ZMod n' → R :=
  fun c r t => padRead x c (r.val : ℤ) (t.val : ℤ)

/-- The entries of the image placed on the torus. -/
theorem torusPad_apply [Zero R] (n n' : ℕ) (x : Fin C → Fin h → Fin w → R) (c : Fin C)
    (r : ZMod n) (t : ZMod n') : torusPad n n' x c r t = padRead x c (r.val : ℤ) (t.val : ℤ) :=
  (rfl)

/-- When the kernel fits in the torus, the wrapped kernel reads `W o c a b` at the residues of `a`
and `b`. -/
@[simp]
theorem embedKernel_natCast [AddCommMonoid R] {n n' : ℕ} (hkh : kh ≤ n) (hkw : kw ≤ n')
    (W : Fin O → Fin C → Fin kh → Fin kw → R) (o : Fin O) (c : Fin C) (a : Fin kh) (b : Fin kw) :
    embedKernel n n' W o c ((a : ℕ) : ZMod n) ((b : ℕ) : ZMod n') = W o c a b := by
  have h₁ (a' : Fin kh) : ((a' : ℕ) : ZMod n) = (a : ℕ) ↔ a' = a := by
    rw [(CharP.natCast_injOn_Iio (ZMod n) n).eq_iff (a'.isLt.trans_le hkh)
      (a.isLt.trans_le hkh), Fin.val_inj]
  have h₂ (b' : Fin kw) : ((b' : ℕ) : ZMod n') = (b : ℕ) ↔ b' = b := by
    rw [(CharP.natCast_injOn_Iio (ZMod n') n').eq_iff (b'.isLt.trans_le hkw)
      (b.isLt.trans_le hkw), Fin.val_inj]
  simp only [embedKernel_apply, h₁, h₂, ite_and, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, ite_true]

/-- Wrapping the zero kernel onto the torus gives zero. -/
@[simp]
theorem embedKernel_zero [AddCommMonoid R] (n n' : ℕ) :
    embedKernel n n' (0 : Fin O → Fin C → Fin kh → Fin kw → R) = 0 := by
  ext o c r t
  simp [embedKernel_apply]

/-- Wrapping a kernel onto the torus is additive. -/
@[simp]
theorem embedKernel_add [AddCommMonoid R] (n n' : ℕ) (W V : Fin O → Fin C → Fin kh → Fin kw → R) :
    embedKernel n n' (W + V) = embedKernel n n' W + embedKernel n n' V := by
  ext o c r t
  simp only [embedKernel_apply, Pi.add_apply, ite_add_zero, sum_add_distrib]

/-- Wrapping a kernel onto the torus commutes with applying an additive map to its entries. -/
@[simp]
theorem map_embedKernel {S F : Type*} [AddCommMonoid R] [AddCommMonoid S] [FunLike F R S]
    [AddMonoidHomClass F R S] (f : F) (n n' : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → R)
    (o : Fin O) (c : Fin C) (r : ZMod n) (t : ZMod n') :
    f (embedKernel n n' W o c r t) = embedKernel n n' (fun o c a b ↦ f (W o c a b)) o c r t := by
  simp only [embedKernel_apply, map_sum, apply_ite f, map_zero]

/-- Placing the zero image on the torus gives zero. -/
@[simp]
theorem torusPad_zero [Zero R] (n n' : ℕ) :
    torusPad n n' (0 : Fin C → Fin h → Fin w → R) = 0 := by
  ext c r t
  simp [torusPad_apply]

/-- Placing an image on the torus is additive. -/
@[simp]
theorem torusPad_add [AddZeroClass R] (n n' : ℕ) (x y : Fin C → Fin h → Fin w → R) :
    torusPad n n' (x + y) = torusPad n n' x + torusPad n n' y := by
  ext c r t
  simp [torusPad_apply]

/-- A sum against the wrapped kernel over the torus is the sum against the kernel over its taps,
the tap `(a, b)` reading at the residues of `a` and `b`. -/
theorem sum_embedKernel_mul [NonUnitalNonAssocSemiring R] {n n' : ℕ} [NeZero n] [NeZero n']
    (W : Fin O → Fin C → Fin kh → Fin kw → R) (o : Fin O) (c : Fin C) (f : ZMod n → ZMod n' → R) :
    ∑ r : ZMod n, ∑ t : ZMod n', embedKernel n n' W o c r t * f r t =
      ∑ a : Fin kh, ∑ b : Fin kw, W o c a b * f (a : ℕ) (b : ℕ) := by
  simpa only [embedKernel_apply] using (sum_sum_mul_apply_eq_sum_sum_sum_ite_mul (W o c)
    (fun a _ => ((a : ℕ) : ZMod n)) (fun _ b => ((b : ℕ) : ZMod n')) f).symm

/-- The symbol of the wrapped kernel is the two-dimensional Fourier transform of the kernel
window: its entry `(o, c)` at the frequency `(u, v)` is the sum over the taps `(a, b)` of
`W o c a b e(u a / n) e(v b / n')`. No size condition is needed, since taps with the same residues
add up in both the wrapped kernel and the sum. The priority `high` makes `simp` use this formula
before the general `TauCeti.convSymbol_apply`. -/
@[simp high]
theorem convSymbol_embedKernel {n n' : ℕ} [NeZero n] [NeZero n']
    (W : Fin O → Fin C → Fin kh → Fin kw → ℝ) (u : ZMod n) (v : ZMod n') (o : Fin O) (c : Fin C) :
    convSymbol (embedKernel n n' W) u v o c = ∑ a : Fin kh, ∑ b : Fin kw,
      (W o c a b : ℂ) * ZMod.stdAddChar (u * ((a : ℕ) : ZMod n)) *
        ZMod.stdAddChar (v * ((b : ℕ) : ZMod n')) := by
  have h : ∀ p q, ((embedKernel n n' W o c p q : ℝ) : ℂ) =
      embedKernel n n' (fun o c a b ↦ (W o c a b : ℂ)) o c p q :=
    map_embedKernel Complex.ofRealHom n n' W o c
  simp only [convSymbol_apply, h, mul_assoc]
  exact sum_embedKernel_mul (fun o c a b ↦ (W o c a b : ℂ)) o c
    fun p q ↦ ZMod.stdAddChar (u * p) * ZMod.stdAddChar (v * q)

section Pad

variable [Zero R] (x : Fin C → Fin h → Fin w → R) (c : Fin C)

/-- If the first coordinate `m` lies in `[h - n, n)` and the second `m'` in `[w - n', n')`, the
zero extension of the image reads the same value at `(m, m')` and at the representatives of their
residues modulo `n` and `n'`. -/
theorem padRead_emod {n n' : ℕ} {m m' : ℤ} (hm₁ : h ≤ m + n) (hm₂ : m < n) (hm'₁ : w ≤ m' + n')
    (hm'₂ : m' < n') : padRead x c (m % n) (m' % n') = padRead x c m m' := by
  have key {n h : ℕ} {m : ℤ} (hm : h ≤ m + n) (hm' : m < n) :
      m % n = m ∨ (h ≤ m % n ∧ m < 0) := by
    rcases lt_or_ge m 0 with hneg | hpos
    · right
      have : m % n = m + n := by
        rw [← Int.add_mul_emod_self_right m 1 n, one_mul]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      omega
    · exact .inl (Int.emod_eq_of_lt hpos hm')
  rcases key hm₁ hm₂ with h₁ | h₁ <;> rcases key hm'₁ hm'₂ with h₂ | h₂
  · rw [h₁, h₂]
  all_goals rw [padRead_eq_zero _ _ (by omega), padRead_eq_zero _ _ (by omega)]

/-- Away from the wrap-around, the image placed on the torus reads the zero extension of the
image: if `m` lies in `[h - n, n)` and `m'` in `[w - n', n')`, then the entry at the residues of
`m` and `m'` is `padRead x c m m'`. -/
theorem torusPad_intCast {n n' : ℕ} {m m' : ℤ} (hm₁ : h ≤ m + n) (hm₂ : m < n)
    (hm'₁ : w ≤ m' + n') (hm'₂ : m' < n') :
    torusPad n n' x c (m : ZMod n) (m' : ZMod n') = padRead x c m m' := by
  -- For `n = 0` or `n' = 0` the hypotheses are contradictory.
  have : NeZero n := ⟨by rintro rfl; omega⟩
  have : NeZero n' := ⟨by rintro rfl; omega⟩
  rw [torusPad_apply, ZMod.val_intCast, ZMod.val_intCast, padRead_emod x c hm₁ hm₂ hm'₁ hm'₂]

/-- When the image fits in the torus, the image placed on the torus reads `x c u v` at the
residues of `u` and `v`. -/
@[simp]
theorem torusPad_natCast {n n' : ℕ} (hh : h ≤ n) (hw : w ≤ n') (u : Fin h) (v : Fin w) :
    torusPad n n' x c ((u : ℕ) : ZMod n) ((v : ℕ) : ZMod n') = x c u v := by
  rw [torusPad_apply, ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega),
    padRead_coe]

end Pad

/-- On the box `-kh < t₁ < h`, `-kw < t₂ < w`, if `h + kh ≤ n + 1` and `w + kw ≤ n' + 1`, the
circular cross-correlation of the image placed on the torus with the wrapped kernel, read at the
residues of `t₁` and `t₂`, is the full cross-correlation of the zero-extended image with the
kernel at `(t₁, t₂)`. -/
theorem sum_embedKernel_mul_torusPad_intCast [NonUnitalNonAssocSemiring R] {n n' : ℕ} [NeZero n]
    [NeZero n'] (hn : h + kh ≤ n + 1) (hn' : w + kw ≤ n' + 1)
    (W : Fin O → Fin C → Fin kh → Fin kw → R) (x : Fin C → Fin h → Fin w → R) (o : Fin O)
    {t₁ t₂ : ℤ} (h₁ : -(kh : ℤ) < t₁) (h₂ : t₁ < h) (h₃ : -(kw : ℤ) < t₂) (h₄ : t₂ < w) :
    ∑ c, ∑ d₁ : ZMod n, ∑ d₂ : ZMod n',
        embedKernel n n' W o c d₁ d₂ *
          torusPad n n' x c ((t₁ : ZMod n) + d₁) ((t₂ : ZMod n') + d₂) =
      ∑ c, ∑ a : Fin kh, ∑ b : Fin kw, W o c a b * padRead x c (t₁ + a) (t₂ + b) := by
  refine sum_congr rfl fun c _ => ?_
  rw [sum_embedKernel_mul (f := fun d₁ d₂ => torusPad n n' x c ((t₁ : ZMod n) + d₁)
    ((t₂ : ZMod n') + d₂))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have := a.isLt
  have := b.isLt
  have e₁ : (t₁ : ZMod n) + ((a : ℕ) : ZMod n) = ((t₁ + (a : ℕ) : ℤ) : ZMod n) := by
    rw [Int.cast_add, Int.cast_natCast]
  have e₂ : (t₂ : ZMod n') + ((b : ℕ) : ZMod n') = ((t₂ + (b : ℕ) : ℤ) : ZMod n') := by
    rw [Int.cast_add, Int.cast_natCast]
  simp only [e₁, e₂]
  rw [torusPad_intCast x c (by omega) (by omega) (by omega) (by omega)]

/-! ### The comparison of energies -/

section Energy

variable [Semiring R] [LinearOrder R] [IsOrderedRing R] [ExistsAddOfLE R]

/-- For a positive stride `s`, every padding `p` and every output size, if `h + kh ≤ n + 1` and
`w + kw ≤ n' + 1`, the sum of the squares of the entries of the zero-padded layer
`conv2d s p W x` is at most the sum of the squares of the entries of the circular
cross-correlation, on the torus `ZMod n × ZMod n'`, of the image placed on the torus with the
kernel wrapped onto it. -/
theorem sum_sq_conv2d_le_sum_sq_circular {n n' : ℕ} [NeZero n] [NeZero n'] {s : ℕ} (hs : s ≠ 0)
    (hn : h + kh ≤ n + 1) (hn' : w + kw ≤ n' + 1) (p : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → R)
    (x : Fin C → Fin h → Fin w → R) :
    ∑ o, ∑ i : Fin oh, ∑ j : Fin ow, conv2d s p W x o i j ^ 2 ≤
      ∑ o, ∑ r : ZMod n, ∑ t : ZMod n',
        (∑ c, ∑ d₁ : ZMod n, ∑ d₂ : ZMod n',
          embedKernel n n' W o c d₁ d₂ * torusPad n n' x c (r + d₁) (t + d₂)) ^ 2 := by
  refine sum_le_sum fun o _ => ?_
  -- The full cross-correlation of the zero-extended image with the kernel.
  set G : ℤ → ℤ → R := fun t₁ t₂ => ∑ c, ∑ a : Fin kh, ∑ b : Fin kw,
    W o c a b * padRead x c (t₁ + a) (t₂ + b) with hG
  -- The circular cross-correlation on the torus.
  set F : ZMod n → ZMod n' → R := fun r t => ∑ c, ∑ d₁ : ZMod n, ∑ d₂ : ZMod n',
    embedKernel n n' W o c d₁ d₂ * torusPad n n' x c (r + d₁) (t + d₂)
  -- The integer box outside which the full cross-correlation vanishes.
  let B : ℤ → ℤ → Prop := fun t₁ t₂ =>
    -(kh : ℤ) < t₁ ∧ t₁ < h ∧ -(kw : ℤ) < t₂ ∧ t₂ < w
  have hconv (i : Fin oh) (j : Fin ow) :
      conv2d s p W x o i j = G ((s : ℤ) * i - p) ((s : ℤ) * j - p) := by
    simp only [conv2d_apply, hG, sub_add_eq_add_sub]
  have hzero (t₁ t₂ : ℤ) (hB : ¬B t₁ t₂) : G t₁ t₂ = 0 := by
    refine sum_eq_zero fun c _ => sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
    have := a.isLt
    have := b.isLt
    rw [padRead_eq_zero _ _ (by simp only [B] at hB; omega), mul_zero]
  have hcirc (t₁ t₂ : ℤ) (hB : B t₁ t₂) : F t₁ t₂ = G t₁ t₂ :=
    sum_embedKernel_mul_torusPad_intCast hn hn' W x o hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  -- The positions read by the layer, and their residues on the torus.
  let φ : Fin oh × Fin ow → ℤ × ℤ := fun ij => ((s : ℤ) * ij.1 - p, (s : ℤ) * ij.2 - p)
  let e : Fin oh × Fin ow → ZMod n × ZMod n' := fun ij => ((φ ij).1, (φ ij).2)
  rw [← Fintype.sum_prod_type' (f := fun i j => conv2d s p W x o i j ^ 2),
    ← Fintype.sum_prod_type' (f := fun r t => F r t ^ 2),
    ← sum_filter_of_ne (p := fun ij => B (φ ij).1 (φ ij).2) fun ij _ hne => by
      by_contra hB
      have := hzero _ _ hB
      simp only [φ] at this
      exact hne (by simp [hconv, this])]
  refine sum_le_sum_of_injOn e ?_ (subset_univ _) ?_ fun _ _ _ => sq_nonneg _
  · rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, B, φ] at hij hij'
    simp only [e, φ, Prod.mk.injEq] at he
    -- Two integers of an interval of at most `n` integers with the same residue are equal.
    have hi := ZMod.eq_of_intCast_eq_of_natAbs_sub_lt (by omega) he.1
    have hj := ZMod.eq_of_intCast_eq_of_natAbs_sub_lt (by omega) he.2
    have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast hs
    simp only [sub_left_inj, mul_right_inj' hs', Nat.cast_inj, Fin.val_inj] at hi hj
    rw [hi, hj]
  · rintro ⟨i, j⟩ hij
    simp only [mem_filter, mem_univ, true_and] at hij
    simp only [e, φ, hconv]
    rw [hcirc _ _ hij]

/-- Placing the image on the torus does not increase its sum of squares: the entries of
`torusPad n n' x` are entries of `x` at distinct positions, or `0`. -/
theorem sum_sq_torusPad_le {n n' : ℕ} [NeZero n] [NeZero n'] (x : Fin C → Fin h → Fin w → R) :
    ∑ c, ∑ r : ZMod n, ∑ t : ZMod n', torusPad n n' x c r t ^ 2 ≤
      ∑ c, ∑ u : Fin h, ∑ v : Fin w, x c u v ^ 2 := by
  refine sum_le_sum fun c _ => ?_
  rcases eq_or_ne h 0 with rfl | hh
  · refine le_of_eq_of_le (sum_eq_zero fun r _ => sum_eq_zero fun t _ => ?_)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    rw [torusPad_apply, padRead_eq_zero _ _ (by omega)]
    simp
  rcases eq_or_ne w 0 with rfl | hw
  · refine le_of_eq_of_le (sum_eq_zero fun r _ => sum_eq_zero fun t _ => ?_)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    rw [torusPad_apply, padRead_eq_zero _ _ (by omega)]
    simp
  have : NeZero h := ⟨hh⟩
  have : NeZero w := ⟨hw⟩
  let e : ZMod n × ZMod n' → Fin h × Fin w := fun rt => (Fin.ofNat h rt.1.val, Fin.ofNat w rt.2.val)
  rw [← Fintype.sum_prod_type' (f := fun r t => torusPad n n' x c r t ^ 2),
    ← Fintype.sum_prod_type' (f := fun u v => x c u v ^ 2),
    ← sum_filter_of_ne (p := fun rt : ZMod n × ZMod n' => rt.1.val < h ∧ rt.2.val < w)
      fun rt _ hne => by
        by_contra hrt
        exact hne (by rw [torusPad_apply, padRead_eq_zero _ _ (by omega)]; simp)]
  refine sum_le_sum_of_injOn e ?_ (subset_univ _) ?_ fun _ _ _ => sq_nonneg _
  · rintro ⟨r, t⟩ hrt ⟨r', t'⟩ hrt' he
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hrt hrt'
    simp only [e, Prod.mk.injEq] at he
    rw [ZMod.val_injective n (Fin.ofNat_injOn_Iio le_rfl hrt.1 hrt'.1 he.1),
      ZMod.val_injective n' (Fin.ofNat_injOn_Iio le_rfl hrt.2 hrt'.2 he.2)]
  · rintro ⟨r, t⟩ hrt
    simp only [mem_filter, mem_univ, true_and] at hrt
    have h₁ : ((r.val : ℕ) : ℤ) = ((Fin.ofNat h r.val : Fin h) : ℕ) := by
      simp [Nat.mod_eq_of_lt hrt.1]
    have h₂ : ((t.val : ℕ) : ℤ) = ((Fin.ofNat w t.val : Fin w) : ℕ) := by
      simp [Nat.mod_eq_of_lt hrt.2]
    simp only [e, torusPad_apply, h₁, h₂, padRead_coe, le_refl]

end Energy

/-! ### The `ℓ²` bound by the circular convolution -/

section L2

open scoped Matrix.Norms.L2Operator

/-- **A zero-padded layer is bounded in `ℓ²` by the circular convolution.** For a positive stride
`s`, every padding `p` and every output size, if `h + kh ≤ n + 1` and `w + kw ≤ n' + 1`, the sum
of the squares of the entries of `conv2d s p W x` is at most `‖M‖ ^ 2` times the sum of the squares
of the entries of `x`, where `‖M‖` is the `ℓ²` operator norm of the matrix
`M = circularConvMatrix (embedKernel n n' W)` of the circular convolution on `ZMod n × ZMod n'`
with the kernel wrapped onto the torus. -/
theorem sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq {n n' : ℕ} [NeZero n] [NeZero n'] {s : ℕ}
    (hs : s ≠ 0) (hn : h + kh ≤ n + 1) (hn' : w + kw ≤ n' + 1) (p : ℕ)
    (W : Fin O → Fin C → Fin kh → Fin kw → ℝ) (x : Fin C → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i : Fin oh, ∑ j : Fin ow, conv2d s p W x o i j ^ 2 ≤
      ‖circularConvMatrix (embedKernel n n' W)‖ ^ 2 *
        ∑ c, ∑ u : Fin h, ∑ v : Fin w, x c u v ^ 2 := by
  -- The circular cross-correlation is `M *ᵥ y` for the image `y` placed on the torus, as a vector
  -- indexed by (channel, torus point), so its energy is at most `‖M‖ ^ 2` times that of `y`.
  have hcirc := (circularConvMatrix (embedKernel n n' W)).sum_norm_sq_mulVec_le
    fun z ↦ torusPad n n' x z.1 z.2.1 z.2.2
  simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type, circularConvMatrix_mulVec] at hcirc
  calc _ ≤ _ := sum_sq_conv2d_le_sum_sq_circular hs hn hn' p W x
    _ ≤ _ := hcirc
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_torusPad_le x) (sq_nonneg _)

/-- **The `ℓ²` bound of a zero-padded layer by a circular convolution.** For a positive stride
`s`, every padding `p` and every output size, if `h + kh ≤ n + 1` and `w + kw ≤ n' + 1`, then
`∑ (conv2d s p W x)² ≤ σ² ∑ x²`, where `σ` is the largest `ℓ²` operator norm of the symbols
`convSymbol (embedKernel n n' W) u v` over the `n n'` frequencies `(u, v)`. By
`TauCeti.l2_opNorm_circularConvMatrix`, `σ` is the `ℓ²` operator norm of the circular convolution
on `ZMod n × ZMod n'` with the kernel `W` wrapped onto the torus. -/
theorem sum_sq_conv2d_le {n n' : ℕ} [NeZero n] [NeZero n'] {s : ℕ} (hs : s ≠ 0)
    (hn : h + kh ≤ n + 1) (hn' : w + kw ≤ n' + 1) (p : ℕ) (W : Fin O → Fin C → Fin kh → Fin kw → ℝ)
    (x : Fin C → Fin h → Fin w → ℝ) :
    ∑ o, ∑ i : Fin oh, ∑ j : Fin ow, conv2d s p W x o i j ^ 2 ≤
      ‖fun f : ZMod n × ZMod n' ↦ convSymbol (embedKernel n n' W) f.1 f.2‖ ^ 2 *
        ∑ c, ∑ u, ∑ v, x c u v ^ 2 := by
  rw [← l2_opNorm_circularConvMatrix]
  exact sum_sq_conv2d_le_l2_opNorm_sq_mul_sum_sq hs hn hn' p W x

end L2

end TauCeti
