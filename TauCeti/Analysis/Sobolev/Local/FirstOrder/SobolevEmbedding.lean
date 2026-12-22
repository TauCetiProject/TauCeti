/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.FirstOrder
import TauCeti.Analysis.Sobolev.Local.W1p
import TauCeti.Analysis.Sobolev.W1p.SobolevEmbedding

/-!
# The Sobolev embedding for the local class `W^{1,p}_loc` in every dimension

Let `E` be a real inner product space of finite dimension `d`, let `Ω ⊆ E` be open and let `F` be a
finite-dimensional real normed space. For exponents `1 ≤ p ≤ q < ∞` with `1/p - 1/q ≤ 1/d`, a map
`u ∈ W^{1,p}_loc(Ω; F)` (`TauCeti.MemW1pLoc`) is locally `L^q` on `Ω`. The critical exponent
`1/q = 1/p - 1/d` is allowed; in particular `W^{1,d/2}_loc ⊆ L^d_loc`, which makes the
curvature of a critical connection locally `L^{d/2}`.

The real-valued case is the interior Sobolev inequality for `TauCeti.W1p`
(`TauCeti.W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le`), and the vector-valued one follows in a
basis of `F`. In dimension two, `TauCeti.Analysis.Sobolev.Local.SobolevEmbedding` has estimates for
these embeddings and the classes of higher order.

## Main results

* `TauCeti.MemW1pLoc.memLpLoc_of_inv_sub_inv_le`: the embedding `W^{1,p}_loc ⊆ L^q_loc`.
* `TauCeti.MemW1pLoc.memLpLoc_finrank`: the case `W^{1,d/2}_loc ⊆ L^d_loc`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.6.1, Theorem 2.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

private theorem MemW1pLoc.memLpLoc_real_of_inv_sub_inv_le {u : E → ℝ} {p q : ℝ≥0}
    (hu : MemW1pLoc p Ω u μ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹) : MemLpLoc q Ω u μ := by
  have : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  obtain ⟨D, hD, -⟩ := hu.exists_hasWeakFDerivOn
  refine memLpLoc_iff.2 fun K hKΩ hK => ?_
  obtain ⟨W, hKW, hWΩ, hWc⟩ := Opens.exists_between_and_isCompact_closure hK hKΩ
  obtain ⟨v, hv, -⟩ := hu.exists_w1p hD hWc hWΩ
  rw [← hK.isClosed.closure_eq] at hKW
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le (μ := μ) (Ω := W) hpq hgap
    (by rwa [hK.isClosed.closure_eq]) hKW
  rw [hK.isClosed.closure_eq] at hKW
  have hvK := ae_restrict_of_ae_restrict_of_subset hKW hv
  exact (memLp_congr_ae hvK).1 ((memLp_iff_eLpNorm_of_ne_zero
    (by exact_mod_cast (zero_lt_one.trans_le (hp.trans hpq)).ne')).2
      ((hC v).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top eNorm_lt_top)))

/-- **The Sobolev embedding `W^{1,p}_loc ⊆ L^q_loc`** in dimension `d`, for `1 ≤ p ≤ q < ∞` and
`1/p - 1/q ≤ 1/d`. This includes the critical exponent `1/q = 1/p - 1/d`. -/
theorem MemW1pLoc.memLpLoc_of_inv_sub_inv_le [FiniteDimensional ℝ F] {u : E → F} {p q : ℝ≥0}
    (hu : MemW1pLoc p Ω u μ) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hgap : (p : ℝ)⁻¹ - (q : ℝ)⁻¹ ≤ (finrank ℝ E : ℝ)⁻¹) : MemLpLoc q Ω u μ := by
  let b := Module.finBasis ℝ F
  refine b.equivFunL.comp_memLpLoc_iff.1 (memLpLoc_iff.2 fun K hKΩ hK => ?_)
  exact MemLp.of_eval fun i =>
    memLpLoc_iff.1 ((b.memW1pLoc_iff.1 hu i).memLpLoc_real_of_inv_sub_inv_le hp hpq hgap) K hKΩ hK

/-- **The critical embedding `W^{1,d/2}_loc ⊆ L^d_loc`** in dimension `d`. For `d ≤ 1` it only says
that a map with a weak derivative is locally integrable. -/
theorem MemW1pLoc.memLpLoc_finrank [FiniteDimensional ℝ F] {u : E → F}
    (hu : MemW1pLoc (finrank ℝ E / 2) Ω u μ) : MemLpLoc (finrank ℝ E) Ω u μ := by
  rcases lt_or_ge (finrank ℝ E) 2 with hd | hd
  · have h1 : MemLpLoc 1 Ω u μ :=
      let ⟨_, hD, _⟩ := hu.exists_hasWeakFDerivOn
      (memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2 hD.locallyIntegrableOn
    exact h1.mono_exponent (by exact_mod_cast Nat.lt_succ_iff.1 hd)
  have hp : ((finrank ℝ E : ℝ≥0∞) / 2) = ((finrank ℝ E / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div two_ne_zero]; norm_num
  have hd' : (2 : ℝ≥0) ≤ finrank ℝ E := by exact_mod_cast hd
  have hd0 : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  rw [hp] at hu
  have h := hu.memLpLoc_of_inv_sub_inv_le (q := finrank ℝ E)
    ((one_le_div₀ two_pos).2 hd') (half_le_self zero_le) (by push_cast; field_simp; norm_num)
  exact_mod_cast h

end TauCeti
