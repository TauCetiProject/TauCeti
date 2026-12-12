/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.ZMod
public import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import TauCeti.Data.ZMod.OrderOf
public import TauCeti.Data.ZMod.Pow

/-!
# Rader's reduction of a discrete Fourier transform of prime length

Let `p` be a prime and `g` a generator of the unit group of `ZMod p`, that is a unit of order
`p - 1`. The powers `g ^ u`, with `u` modulo `p - 1`, run once through the nonzero residues
modulo `p`, so the values of the transform of `a : ZMod p → ℂ` at the nonzero frequencies are

`â (g ^ v) = a 0 + ∑ u, a (g ^ (-u)) · w_p^{g ^ (v - u)}`, with `w_p = exp (-2πi / p)`.

The sum is a cyclic convolution of length `p - 1`: Rader's reduction turns a transform of prime
length `p` into a cyclic convolution of length `p - 1`, which can in turn be computed by fast
transforms of a convenient length. The remaining value `â 0 = ∑ j, a j` is Mathlib's
`ZMod.dft_apply_zero`.

The hypotheses are `p ≠ 0`, `p ≠ 1` and `orderOf g = p - 1`; they force `p` to be prime, since
`ZMod p` has at most `p - 1` units.

## Main results

* `TauCeti.dft_units_pow_val`: the transform at `g ^ v` as `a 0` plus a sum over `ZMod (p - 1)`,
  for sequences with values in a complex vector space.
* `Units.dft_rader`: **Rader's reduction**, the same sum as a cyclic convolution of length
  `p - 1`.

## References

* C. M. Rader, *Discrete Fourier transforms when the number of data samples is prime*,
  Proceedings of the IEEE 56 (1968), 1107–1108.
* G. Plonka, D. Potts, G. Steidl, M. Tasche, *Numerical Fourier Analysis*, Birkhäuser, 2018,
  §5.3.4, (5.35)–(5.43), pp. 271–273.
-/

public section

open scoped DiscreteConvolution

namespace TauCeti

variable {p : ℕ} [NeZero p] [NeZero (p - 1)]

/-- For a unit `g` of `ZMod p` of order `p - 1`, with `p ≠ 0` and `p ≠ 1` (so that `p` is prime
and `g` generates the unit group), the discrete Fourier transform of `a : ZMod p → E` at the
nonzero frequency `g ^ v` is `a 0 + ∑ u, w_p^{g ^ (v - u)} • a (g ^ (-u))`, the sum over `u`
modulo `p - 1`. -/
theorem dft_units_pow_val {E : Type*} [AddCommGroup E] [Module ℂ E] {g : (ZMod p)ˣ}
    (hg : orderOf g = p - 1) (a : ZMod p → E) (v : ZMod (p - 1)) :
    ZMod.dft a ((g ^ v.val : (ZMod p)ˣ) : ZMod p) =
      a 0 + ∑ u : ZMod (p - 1),
        ZMod.stdAddChar (-((g ^ (-u + v).val : (ZMod p)ˣ) : ZMod p)) •
          a ((g ^ (-u).val : (ZMod p)ˣ) : ZMod p) := by
  have hgp : g ^ (p - 1) = 1 := hg ▸ pow_orderOf_eq_one g
  rw [ZMod.dft_apply, sum_eq_add_sum_units_pow_val hg, zero_mul, neg_zero,
    AddChar.map_zero_eq_one, one_smul, ← Equiv.sum_comp (Equiv.neg (ZMod (p - 1)))]
  simp only [Equiv.neg_apply, pow_val_add hgp, Units.val_mul]

end TauCeti

namespace Units

variable {p : ℕ} [NeZero p] [NeZero (p - 1)]

/-- **Rader's reduction.** For a unit `g` of `ZMod p` of order `p - 1`, with `p ≠ 0` and
`p ≠ 1` (so that `p` is prime and `g` generates the unit group), the discrete Fourier transform
of `a : ZMod p → ℂ` at the nonzero frequency `g ^ v` is `a 0` plus the value at `v` of the
cyclic convolution of length `p - 1` of `u ↦ a (g ^ (-u))` with `u ↦ w_p^{g ^ u}`
(Plonka et al., (5.38)–(5.40)). -/
theorem dft_rader (g : (ZMod p)ˣ) (hg : orderOf g = p - 1) (a : ZMod p → ℂ)
    (v : ZMod (p - 1)) :
    ZMod.dft a ((g ^ v.val : (ZMod p)ˣ) : ZMod p) =
      a 0 + ((fun u : ZMod (p - 1) ↦ a ((g ^ (-u).val : (ZMod p)ˣ) : ZMod p)) ⋆ᵣ₊
        (fun u : ZMod (p - 1) ↦
          (ZMod.stdAddChar (-((g ^ u.val : (ZMod p)ˣ) : ZMod p)) : ℂ))) v := by
  rw [TauCeti.dft_units_pow_val hg, DiscreteConvolution.addRingConvolution_eq_tsum_neg_add,
    tsum_fintype]
  refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
  rw [smul_eq_mul, mul_comm]

end Units
