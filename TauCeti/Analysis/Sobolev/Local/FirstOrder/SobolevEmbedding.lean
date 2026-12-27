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
* `TauCeti.MemW1pLoc.memLpLoc_finrank_div_sub_one`: the critical cases
  `W^{1,d/k}_loc ⊆ L^{d/(k-1)}_loc`, `1 < k ≤ d`.
* `TauCeti.MemW1pLoc.memLpLoc_finrank`: the case `W^{1,d/2}_loc ⊆ L^d_loc`.
* `TauCeti.MemW1pLoc.exists_holderTriple_memLpLoc`: for `p > 1` and `d ≥ 2`, a map in `W^{1,p}_loc`
  can be multiplied with functions in `L^d_loc`, with product in `L^r_loc` for some `r > 1`.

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
  obtain ⟨C, hC⟩ := W1p.exists_eLpNorm_value_le_of_inv_sub_inv_le (μ := μ) (Ω := W) hpq hgap
    (hK.isClosed.closure_eq.symm ▸ hK) (hK.isClosed.closure_eq.symm ▸ hKW)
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

/-- **The critical embeddings `W^{1,d/k}_loc ⊆ L^{d/(k-1)}_loc`** in dimension `d`, for
`1 < k ≤ d`. -/
theorem MemW1pLoc.memLpLoc_finrank_div_sub_one [FiniteDimensional ℝ F] {u : E → F} {k : ℕ}
    (hk : 1 < k) (hkd : k ≤ finrank ℝ E) (hu : MemW1pLoc (finrank ℝ E / k) Ω u μ) :
    MemLpLoc (finrank ℝ E / (k - 1 : ℕ)) Ω u μ := by
  have hd : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (by omega : 0 < finrank ℝ E)
  have hcoe {i : ℕ} (hi : i ≠ 0) :
      (finrank ℝ E : ℝ≥0∞) / i = ((finrank ℝ E / i : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by exact_mod_cast hi), ENNReal.coe_natCast, ENNReal.coe_natCast]
  have hk0 : (0 : ℝ≥0) < k := by exact_mod_cast (by omega : 0 < k)
  rw [hcoe (by omega)] at hu ⊢
  refine hu.memLpLoc_of_inv_sub_inv_le ((one_le_div₀ hk0).2 (by exact_mod_cast hkd)) ?_
    (le_of_eq ?_)
  · gcongr
    · exact_mod_cast (by omega : 0 < k - 1)
    · omega
  · simp only [NNReal.coe_div, NNReal.coe_natCast, Nat.cast_sub hk.le, Nat.cast_one]
    field_simp
    ring

/-- **The critical embedding `W^{1,d/2}_loc ⊆ L^d_loc`** in dimension `d`. For `d ≤ 1` it only says
that a map with a weak derivative is locally integrable. -/
theorem MemW1pLoc.memLpLoc_finrank [FiniteDimensional ℝ F] {u : E → F}
    (hu : MemW1pLoc (finrank ℝ E / 2) Ω u μ) : MemLpLoc (finrank ℝ E) Ω u μ := by
  rcases lt_or_ge (finrank ℝ E) 2 with hd | hd
  · have h1 : MemLpLoc 1 Ω u μ :=
      let ⟨_, hD, _⟩ := hu.exists_hasWeakFDerivOn
      (memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed).2 hD.locallyIntegrableOn
    exact h1.mono_exponent (by exact_mod_cast Nat.lt_succ_iff.1 hd)
  simpa using MemW1pLoc.memLpLoc_finrank_div_sub_one one_lt_two hd (by simpa using hu)

/-- **Hölder exponents for products of `L^d_loc` and `W^{1,p}_loc`** in dimension `d ≥ 2`, for
`p > 1`. If `u ∈ W^{1,p}_loc`, there are `r` with `1 < r ≤ p` and `q` with `1/d + 1/q = 1/r` and
`u ∈ L^q_loc`, so that products of `u` with functions in `L^d_loc` are in `L^r_loc`. -/
theorem MemW1pLoc.exists_holderTriple_memLpLoc [FiniteDimensional ℝ F] {u : E → F} {p : ℝ≥0∞}
    (hu : MemW1pLoc p Ω u μ) (hp : 1 < p) (hd : 2 ≤ finrank ℝ E) :
    ∃ r q : ℝ≥0∞, 1 < r ∧ r ≤ p ∧ ENNReal.HolderTriple (finrank ℝ E) q r ∧ MemLpLoc q Ω u μ := by
  -- Any finite exponent `r < d` with `1 < r ≤ p` works.
  obtain ⟨r, hr1, hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (lt_min hp (by exact_mod_cast hd : (1 : ℝ≥0∞) < finrank ℝ E))
  have hr1' : 1 < r := by exact_mod_cast hr1
  have hrd : r < finrank ℝ E := by exact_mod_cast hr.trans_le (min_le_right _ _)
  have hr0 : 0 < r := one_pos.trans hr1'
  have hlt : (finrank ℝ E : ℝ≥0)⁻¹ < r⁻¹ := inv_strictAnti₀ hr0 hrd
  have hinv : 0 < r⁻¹ - (finrank ℝ E : ℝ≥0)⁻¹ := tsub_pos_of_lt hlt
  let q : ℝ≥0 := (r⁻¹ - (finrank ℝ E : ℝ≥0)⁻¹)⁻¹
  have hsum : (finrank ℝ E : ℝ≥0)⁻¹ + q⁻¹ = r⁻¹ := by
    rw [inv_inv, add_tsub_cancel_of_le hlt.le]
  refine ⟨r, q, hr1, (hr.trans_le (min_le_left _ _)).le, ⟨?_⟩,
    (hu.mono_exponent (hr.trans_le (min_le_left _ _)).le).memLpLoc_of_inv_sub_inv_le hr1'.le
      ((le_inv_comm₀ hr0 hinv).2 tsub_le_self) (le_of_eq ?_)⟩
  · rw [← ENNReal.coe_natCast, ← ENNReal.coe_inv (by positivity), ← ENNReal.coe_inv
      (inv_pos.2 hinv).ne', ← ENNReal.coe_inv hr0.ne', ← ENNReal.coe_add, hsum]
  · have := congrArg ((↑) : ℝ≥0 → ℝ) hsum
    push_cast at this
    linarith

end TauCeti
