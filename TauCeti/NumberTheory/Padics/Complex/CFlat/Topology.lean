/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.CFlat.Integers
public import TauCeti.RingTheory.WittVector.Ideal.Topology
public import Mathlib.Topology.Algebra.Valued.ValuationTopology

import TauCeti.NumberTheory.Padics.Complex.PreTilt.Continuity
import Mathlib.RingTheory.Valuation.Integers

/-!
# The valuation topology on `C♭` and the Galois action

We give `C♭`, the fraction field of the tilt of `𝓞_ℂ_[p]`, the topology of the valuation of its
valuation ring, and show that `σ ↦ σ • y` is continuous on `Gal(PadicAlgCl p / ℚ_p)` for each
`y ∈ C♭`. On Witt vectors this gives: for `σ` near `1`,
`(σ a - a) d ∈ W(𝔪♭) + p^m W(C♭)`, `𝔪♭` the maximal ideal of the tilt.

## Main definitions

* `TauCeti.PadicComplexInt.valuedCFlat`: the valuation topology on `C♭` (a scoped instance).

## Main results

* `TauCeti.PadicComplexInt.continuous_smul_cFlat`: `σ ↦ σ • y` is continuous on the Galois group
  of `ℚ_p` for the valuation topology on `C♭`.
* `TauCeti.PadicComplexInt.setOf_tiltMaximalIdeal_mem_nhds`: the image of `𝔪♭` is a
  neighbourhood of `0`.
* `TauCeti.PadicComplexInt.eventually_smul_sub_mul_mem_idealModPow`: for `σ` near `1`,
  `(σ a - a) d ∈ W(𝔪♭) + p^m W(C♭)`.

## Provenance

Adapted from `src/Lib/PadicHodge/ArtinSchreierSequence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; `New.Lift.continuous_smul_cFlat`,
`New.Lift.WittCFlat.eventually_smul_sub_mem`), descending from `grh-lean`,
https://github.com/lsernau/grh-lean.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- The topology on `C♭` of the valuation of its valuation ring, the tilt of `𝓞_ℂ_[p]`. -/
scoped instance valuedCFlat :
    Valued (CFlat p) (ValuationRing.ValueGroup (PreTilt 𝓞_ℂ_[p] p) (CFlat p)) :=
  Valued.mk' (ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) (CFlat p))

theorem valuedCFlat_v_eq :
    (Valued.v : Valuation (CFlat p) (ValuationRing.ValueGroup (PreTilt 𝓞_ℂ_[p] p) (CFlat p))) =
      ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) (CFlat p) :=
  -- `valuedCFlat` is built on this valuation
  (rfl)

/-- For the valuation topology on `C♭`, the orbit map of an element of the tilt is continuous. -/
theorem continuous_algebraMap_smul (x : PreTilt 𝓞_ℂ_[p] p) :
    Continuous fun g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
      algebraMap (PreTilt 𝓞_ℂ_[p] p) (CFlat p) (g • x) := by
  have hv := ValuationRing.integers (PreTilt 𝓞_ℂ_[p] p) (CFlat p)
  refine continuous_iff_continuousAt.mpr fun g s hs ↦ ?_
  obtain ⟨γ, hball⟩ := Valued.mem_nhds.mp hs
  obtain ⟨r, t, hr, ht, hγ⟩ := (Valued.v : Valuation (CFlat p) _).exists_div_eq_of_unit γ
  obtain ⟨c, e, he, hce⟩ := IsFractionRing.div_surjective (A := PreTilt 𝓞_ℂ_[p] p) (r / t)
  have he0 : algebraMap (PreTilt 𝓞_ℂ_[p] p) (CFlat p) e ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors he
  have hc : c ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div, eq_comm, div_eq_zero_iff] at hce
    rcases hce with h | h <;> simp [h] at hr ht
  obtain ⟨n, hn⟩ : ∃ n, PreTilt.coeff n c ≠ 0 := by
    by_contra! h
    exact hc (PreTilt.ext fun n ↦ by rw [h n, map_zero])
  refine Filter.mem_map.mpr ?_
  filter_upwards [eventually_coeff_smul_eq x g n] with h hh
  refine hball ?_
  rw [Set.mem_ofPred_eq, ← hγ, ← map_div₀, Valuation.restrict_lt_iff, ← hce, ← map_sub,
    valuedCFlat_v_eq, map_div₀]
  refine lt_of_lt_of_le
    (b := ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) _ (algebraMap _ (CFlat p) c)) ?_ ?_
  · refine lt_of_not_ge fun hle ↦ hn ?_
    obtain ⟨u, hu⟩ := hv.dvd_of_le hle
    rw [hu, map_mul, map_sub, hh, sub_self, zero_mul]
  · have hpos :
        0 < ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) _ (algebraMap _ (CFlat p) e) :=
      (ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) (CFlat p)).pos_iff.mpr he0
    rw [le_div_iff₀ hpos]
    exact mul_le_of_le_one_right' (hv.map_le_one e)

/-- For the valuation topology on `C♭`, the orbit map `g ↦ g • y` of each `y` is continuous. -/
theorem continuous_smul_cFlat (y : CFlat p) :
    Continuous fun g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦ g • y := by
  obtain ⟨c, e, he, rfl⟩ := IsFractionRing.div_surjective (A := PreTilt 𝓞_ℂ_[p] p) y
  have hcont (z : PreTilt 𝓞_ℂ_[p] p) :
      Continuous fun g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p ↦
        g • algebraMap (PreTilt 𝓞_ℂ_[p] p) (CFlat p) z := by
    simpa only [algebraMap.coe_smul'] using continuous_algebraMap_smul z
  simp only [smul_div₀']
  refine (hcont c).div (hcont e) fun g ↦ ?_
  rw [smul_ne_zero_iff_ne]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors he

/-- The image in `C♭` of the maximal ideal of the tilt is a neighbourhood of `0`. -/
theorem setOf_tiltMaximalIdeal_mem_nhds :
    {x : CFlat p | ∃ c ∈ tiltMaximalIdeal p, (c : CFlat p) = x} ∈ 𝓝 (0 : CFlat p) := by
  have hv := ValuationRing.integers (PreTilt 𝓞_ℂ_[p] p) (CFlat p)
  refine Valued.mem_nhds_zero.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq, Units.val_one, Valuation.restrict_lt_one_iff, valuedCFlat_v_eq] at hx
  obtain ⟨a, rfl⟩ := (ValuationRing.mem_integer_iff _ _ x).mp hx.le
  refine ⟨ValuationRing.equivInteger _ _ a, (equivInteger_mem_tiltMaximalIdeal_iff a).mpr ?_,
    ValuationRing.coe_equivInteger_apply _ _ a⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu ↦ hx.ne (hv.one_of_isUnit hu)

/-- Continuity of the Galois action on `W(C♭)`: for `σ` near `1`,
`(σ a - a) d ∈ W(𝔪♭) + p^m W(C♭)`. -/
theorem eventually_smul_sub_mul_mem_idealModPow (a d : WittVector p (CFlat p)) (m : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      (σ • a - a) * d ∈ TauCeti.WittVector.idealModPow p (tiltMaximalIdeal p) m := by
  simpa only [← WittVector.smul_def] using
    TauCeti.WittVector.eventually_map_sub_mul_mem_idealModPow continuous_smul_cFlat
      setOf_tiltMaximalIdeal_mem_nhds a d m

end TauCeti.PadicComplexInt
