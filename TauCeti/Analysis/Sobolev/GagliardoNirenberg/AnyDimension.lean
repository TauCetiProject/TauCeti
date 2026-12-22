/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.L2
public import TauCeti.Analysis.Sobolev.GagliardoNirenberg.Planar
import TauCeti.Data.ENNReal.Holder

/-!
# The Gagliardo–Nirenberg inequality at the exponent `2p / (p - 2)` in every dimension

Let `E` be a real inner product space of dimension `d ≥ 2` with its volume measure, `F` a real
inner product space, and `d < p < ∞`. A field `u ∈ L²(E, F)` with a weak derivative `∇u ∈ L²`
satisfies

`‖u‖_{2p / (p - 2)} ≤ C(d, p) ‖u‖₂ ^ (1 - d / p) ‖∇u‖₂ ^ (d / p)`.

The exponent `2p / (p - 2)` is the one conjugate to `p` with respect to `2`, so this is the
inequality that bounds `∫ ⟪(u · ∇) u, v⟫` for a field `v ∈ Lᵖ` (Prodi–Serrin). The constant
`C(d, p) = TauCeti.gagliardoNirenbergConst d p` depends only on `d` and `p`. In dimension two it is
the planar constant of `TauCeti/Analysis/Sobolev/GagliardoNirenberg/Planar.lean`, and in dimension
`d ≥ 3` it is the power `d / p` of the constant of the Sobolev inequality, as in
`TauCeti/Analysis/Sobolev/GagliardoNirenberg/L2.lean`. The norm `‖∇u‖₂` is the `L²` norm of the
pointwise operator norm. For `p = 4` this is Ladyzhenskaya's inequality
(`TauCeti/Analysis/Sobolev/Ladyzhenskaya/Embedding.lean`), with a different constant in dimension
two.

## Main declarations

* `TauCeti.gagliardoNirenbergConst`: the constant `C(d, p)`.
* `TauCeti.HasWeakFDerivOn.eLpNorm_two_mul_div_sub_two_le`: the inequality.
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The constant `C(d, p)` in the Gagliardo–Nirenberg inequality
`‖u‖_{2p / (p - 2)} ≤ C(d, p) ‖u‖₂ ^ (1 - d / p) ‖∇u‖₂ ^ (d / p)` for `2 ≤ d < p`. In dimension two
it is the planar constant `TauCeti.planarGagliardoNirenbergConst (2p / (p - 2))`; otherwise it is
the power `d / p` of the constant of the Sobolev inequality `‖u‖_{2⋆} ≤ C ‖∇u‖₂`. -/
def gagliardoNirenbergConst (d : ℕ) (p : ℝ≥0) : ℝ≥0 :=
  if d = 2 then planarGagliardoNirenbergConst (2 * p / (p - 2)) else sobolevConst d 2 ^ (d / p : ℝ)

/-- In dimension two the constant is the planar Gagliardo–Nirenberg constant. -/
@[simp]
theorem gagliardoNirenbergConst_two (p : ℝ≥0) :
    gagliardoNirenbergConst 2 p = planarGagliardoNirenbergConst (2 * p / (p - 2)) := by
  simp [gagliardoNirenbergConst]

/-- Away from dimension two the constant is a power of the constant of the Sobolev inequality. -/
theorem gagliardoNirenbergConst_of_ne_two {d : ℕ} (hd : d ≠ 2) (p : ℝ≥0) :
    gagliardoNirenbergConst d p = sobolevConst d 2 ^ (d / p : ℝ) := by
  simp [gagliardoNirenbergConst, hd]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {p : ℝ≥0}

/-- **The Gagliardo–Nirenberg inequality at the exponent `2p / (p - 2)`** in dimension `d ≥ 2`,
for `d < p`: a field `u ∈ L²` with values in a real inner product space and with a weak derivative
`U ∈ L²` satisfies `‖u‖_{2p / (p - 2)} ≤ C(d, p) ‖u‖₂ ^ (1 - d / p) ‖U‖₂ ^ (d / p)` with
`C(d, p) = TauCeti.gagliardoNirenbergConst d p`, where `‖U‖₂` is the `L²` norm of the pointwise
operator norm. -/
theorem HasWeakFDerivOn.eLpNorm_two_mul_div_sub_two_le (hd : 2 ≤ finrank ℝ E)
    (hp : (finrank ℝ E : ℝ) < p) {u : E → F} {U : E → E →L[ℝ] F}
    (hu : HasWeakFDerivOn volume ⊤ u U) (hu2 : MemLp u 2) (hU : MemLp U 2) :
    eLpNorm u (2 * p / (p - 2) : ℝ≥0) volume ≤ gagliardoNirenbergConst (finrank ℝ E) p *
      eLpNorm u 2 volume ^ (1 - finrank ℝ E / p : ℝ) *
      eLpNorm U 2 volume ^ (finrank ℝ E / p : ℝ) := by
  have hd' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hd
  have hp2 : 2 < p := by exact_mod_cast hd'.trans_lt hp
  have hp0 : (0 : ℝ) < p := by positivity
  rcases hd.eq_or_lt with h2 | h3
  · -- In dimension two this is the planar inequality at the exponent `q = 2p / (p - 2)`.
    have hp2' : (2 : ℝ) < p := by exact_mod_cast hp2
    have hq : (2 : ℝ≥0) ≤ 2 * p / (p - 2) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_two_mul_div_sub_two hp2, NNReal.coe_ofNat,
        le_div_iff₀ (by linarith)]
      linarith
    have h2q : (2 / (2 * p / (p - 2) : ℝ≥0) : ℝ) = 1 - 2 / p := by
      rw [NNReal.coe_two_mul_div_sub_two hp2]
      field_simp
    have h2q' : (1 - 2 / (2 * p / (p - 2) : ℝ≥0) : ℝ) = 2 / p := by
      rw [h2q, sub_sub_cancel]
    rw [← h2, gagliardoNirenbergConst_two, Nat.cast_ofNat, ← h2q, ← h2q']
    exact hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow_of_finrank_eq_two h2.symm hq hu2 hU
  · -- In dimension `d ≥ 3` this is the `L²`-based inequality with `θ = d / p`.
    have hθ : (finrank ℝ E / p : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hp0).2 hp.le⟩
    have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by positivity
    rw [gagliardoNirenbergConst_of_ne_two h3.ne', ENNReal.coe_rpow_of_nonneg _ hθ.1]
    refine hu.eLpNorm_le_mul_eLpNorm_rpow_mul_eLpNorm_rpow h3 hθ ?_ hu2 hU
    rw [NNReal.inv_coe_two_mul_div_sub_two hp2]
    field_simp

end TauCeti
