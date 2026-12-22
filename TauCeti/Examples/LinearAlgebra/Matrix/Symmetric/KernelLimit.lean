/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import TauCeti.LinearAlgebra.Matrix.Symmetric.KernelLimit
import Mathlib.Tactic.NormNum

/-!
# Examples of the symmetric nullity law over the field with two elements

Over `ZMod 2`, a uniformly random symmetric `2 × 2` matrix has a kernel of dimension `0`, `1`, `2`
with probabilities `1/2`, `3/8`, `1/8`; the last is the mass of the zero matrix, the only one with
a kernel of full dimension.
Specializing `TauCeti.tendsto_symmetricKernelLaw` and `TauCeti.abs_symmetricKernelLaw_sub_le` to
`q = 2` gives Koymans and Pagano's limit `∏_{j odd} (1 - 2⁻ʲ) / ∏_{i=1}^{n} (2ⁱ - 1)` of the binary
law, with error at most `2 ^ (n + 1 - r)`.

## References

* P. Koymans and C. Pagano, *On Stevenhagen's conjecture*, §7.3 and Theorem 7.13,
  arXiv:2201.13424v1.
-/

namespace TauCeti

open Filter Finset Topology

example : symmetricKernelLaw (ZMod 2) 0 0 = 1 := by
  rw [symmetricKernelLaw_self]
  norm_num

example : symmetricKernelLaw (ZMod 2) 2 0 = 1 / 2 := by
  rw [symmetricKernelLaw_eq_prod _ (by norm_num)]
  norm_num [prod_range_succ]

example : symmetricKernelLaw (ZMod 2) 2 1 = 3 / 8 := by
  rw [symmetricKernelLaw_eq_prod _ (by norm_num)]
  norm_num [prod_range_succ]

example : symmetricKernelLaw (ZMod 2) 2 2 = 1 / 8 := by
  rw [symmetricKernelLaw_self]
  norm_num [Nat.choose]

example (n : ℕ) :
    Tendsto (fun r : ℕ ↦ (symmetricKernelLaw (ZMod 2) r n : ℝ)) atTop
      (𝓝 ((∏' j : ℕ, (1 - (2 : ℝ)⁻¹ ^ (2 * j + 1))) /
        ∏ i ∈ range n, ((2 : ℝ) ^ (i + 1) - 1))) := by
  simpa using tendsto_symmetricKernelLaw (ZMod 2) n

example (n r : ℕ) :
    |(symmetricKernelLaw (ZMod 2) r n : ℝ) - (∏' j : ℕ, (1 - (2 : ℝ)⁻¹ ^ (2 * j + 1))) /
      ∏ i ∈ range n, ((2 : ℝ) ^ (i + 1) - 1)| ≤ (2 : ℝ) ^ ((n : ℤ) + 1 - r) := by
  simpa using abs_symmetricKernelLaw_sub_le (ZMod 2) r n

end TauCeti
