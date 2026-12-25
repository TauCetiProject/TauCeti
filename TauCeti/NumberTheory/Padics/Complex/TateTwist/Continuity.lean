/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Complex.TateTwist.Basic
public import TauCeti.RingTheory.WittVector.Ideal.Topology
public import Mathlib.Topology.Algebra.Valued.ValuationTopology

import TauCeti.NumberTheory.Padics.Complex.FixedPoints
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.Perfection
import Mathlib.RingTheory.Valuation.Integers

/-!
# Continuity of the Galois action on `W(C♭) ⊗ ℤ/p^m(1)`

We give `C♭`, the fraction field of the tilt of `𝓞_ℂ_[p]`, the topology of the valuation of its
valuation ring, show that `σ ↦ σ • y` is continuous on `Gal(PadicAlgCl p / ℚ_p)` for each `y`, and
deduce that every element of the Tate twist `W(C♭) ⊗ ℤ/p^m(1)` is fixed modulo its small part by
all `σ` near `1` (CrystallineRepresentationsAndKisinModules §4.3).

## Main results

* `TauCeti.PadicComplexInt.continuous_smul_cFlat`: `σ ↦ σ • y` is continuous on the Galois group
  of `ℚ_p` for the valuation topology on `C♭`.
* `TauCeti.PadicComplexInt.eventually_smul_sub_mul_mem_idealModPow`: for `σ` near `1`,
  `(σ a - a) d ∈ W(𝔪♭) + p^m W(C♭)`.
* `TauCeti.PadicComplexInt.TwistAmbient.eventually_gal_sub_mem_smallPart`: elements near `1` fix
  each element of `W(C♭) ⊗ ℤ/p^m(1)` up to the small part.

## Provenance

Adapted from `src/Lib/PadicHodge/ArtinSchreierSequence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC; `New.Lift.eventually_coeff_smul_eq`,
`New.Lift.continuous_smul_cFlat`, `New.Lift.WittCFlat.eventually_smul_sub_mem`).
-/

@[expose] public section

noncomputable section

open Filter Topology TensorProduct

namespace TauCeti.PadicComplexInt

variable {p : ℕ} [Fact p.Prime]

/-- Each element of `𝓞_ℂ_[p]` is fixed modulo `p` by all `σ` near `1`. -/
theorem eventually_smul_sub_mem_span (a : 𝓞_ℂ_[p]) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      σ • a - a ∈ Ideal.span {(p : 𝓞_ℂ_[p])} := by
  have hp : 0 < ‖(p : ℂ_[p])‖ := by
    rw [PadicComplex.norm_p]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)
  obtain ⟨b, hb⟩ :=
    (UniformSpace.Completion.denseRange_coe (X := PadicAlgCl p)).exists_dist_lt (a : ℂ_[p]) hp
  filter_upwards [PadicComplex.mem_range_coe_iff_eventually_smul_eq.mp ⟨b, rfl⟩] with σ hσ
  have hnorm : ‖σ • (a : ℂ_[p]) - a‖ < ‖(p : ℂ_[p])‖ := by
    have heq : σ • (a : ℂ_[p]) - a = σ • ((a : ℂ_[p]) - b) + ((b : ℂ_[p]) - a) := by
      rw [PadicComplex.algEquiv_smul_sub, hσ, sub_add_sub_cancel]
    rw [heq]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [dist_eq_norm] at hb
      exact (IsIsometricSMul.norm_smul σ ((a : ℂ_[p]) - b)).trans_lt hb
    · rwa [← dist_eq_norm, dist_comm]
  have hp0 : (p : ℂ_[p]) ≠ 0 := norm_pos_iff.mp hp
  have hmem : (σ • (a : ℂ_[p]) - a) / p ∈ 𝓞_ℂ_[p] := by
    rw [PadicComplexInt.mem_iff_norm_le_one, norm_div, div_le_one hp]
    exact hnorm.le
  refine Ideal.mem_span_singleton'.mpr ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  rw [MulMemClass.coe_mul, SubringClass.coe_natCast, div_mul_cancel₀ _ hp0,
    AddSubgroupClass.coe_sub, smul_eq_galoisEquiv, galoisEquiv_apply_coe]

/-- For `h` near `g`, the elements `h • x` and `g • x` of the tilt have the same `n`-th
coordinate. -/
theorem eventually_coeff_smul_eq (x : PreTilt 𝓞_ℂ_[p] p)
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (n : ℕ) :
    ∀ᶠ h in 𝓝 g, PreTilt.coeff n (h • x) = PreTilt.coeff n (g • x) := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (PreTilt.coeff n x)
  have hlim : Tendsto (fun h ↦ g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    simpa only [id, inv_mul_cancel] using (tendsto_id : Tendsto id (𝓝 g) (𝓝 g)).const_mul g⁻¹
  filter_upwards [hlim.eventually (eventually_smul_sub_mem_span a)] with h hh
  rw [← mul_inv_cancel_left g h, mul_smul, PreTilt.coeff_smul, PreTilt.coeff_smul,
    PreTilt.coeff_smul, ← ha, ModP.map_mk, MulSemiringAction.toRingHom_apply,
    Ideal.Quotient.eq.mpr hh]

/-- The topology on `C♭` of the valuation of its valuation ring, the tilt of `𝓞_ℂ_[p]`. -/
scoped instance valuedCFlat :
    Valued (CFlat p) (ValuationRing.ValueGroup (PreTilt 𝓞_ℂ_[p] p) (CFlat p)) :=
  Valued.mk' (ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) (CFlat p))

theorem valued_v_eq :
    (Valued.v : Valuation (CFlat p) (ValuationRing.ValueGroup (PreTilt 𝓞_ℂ_[p] p) (CFlat p))) =
      ValuationRing.valuation (PreTilt 𝓞_ℂ_[p] p) (CFlat p) :=
  -- `valuedCFlat` is built on this valuation
  rfl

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
    valued_v_eq, map_div₀]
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
theorem setOf_tiltIdeal_mem_nhds :
    {x : CFlat p | ∃ c ∈ tiltIdeal p, (c : CFlat p) = x} ∈ 𝓝 (0 : CFlat p) := by
  have hv := ValuationRing.integers (PreTilt 𝓞_ℂ_[p] p) (CFlat p)
  refine Valued.mem_nhds_zero.mpr ⟨1, fun x hx ↦ ?_⟩
  rw [Set.mem_ofPred_eq, Units.val_one, Valuation.restrict_lt_one_iff, valued_v_eq] at hx
  obtain ⟨a, rfl⟩ := (ValuationRing.mem_integer_iff _ _ x).mp hx.le
  refine ⟨ValuationRing.equivInteger _ _ a, (mem_tiltIdeal a).mpr ?_,
    ValuationRing.coe_equivInteger_apply _ _ a⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu ↦ hx.ne (hv.one_of_isUnit hu)

/-- Continuity of the Galois action on `W(C♭)`: for `σ` near `1`,
`(σ a - a) d ∈ W(𝔪♭) + p^m W(C♭)`. -/
theorem eventually_smul_sub_mul_mem_idealModPow (a d : WittVector p (CFlat p)) (m : ℕ) :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      (σ • a - a) * d ∈ TauCeti.WittVector.idealModPow p (tiltIdeal p) m := by
  simpa only [← WittVector.smul_def] using
    TauCeti.WittVector.eventually_map_sub_mul_mem_idealModPow continuous_smul_cFlat
      setOf_tiltIdeal_mem_nhds a d m

namespace TwistAmbient

variable {Γ : Type*} [Group Γ] {j : Γ →* (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)} {m : ℕ}

/-- The cyclotomic character modulo `p ^ m` is `1` near `1`. -/
theorem eventually_cycloMod_eq_one :
    ∀ᶠ σ in 𝓝 (1 : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), cycloMod p m σ = 1 := by
  have hcont : Continuous (cycloMod p m) :=
    (PadicInt.continuous_toZModPow m).comp
      (Units.continuous_val.comp (padicAlgClContinuousCyclotomicCharacter p ℚ_[p]).continuous)
  filter_upwards [(hcont.tendsto 1).eventually_mem
    ((isOpen_discrete {cycloMod p m 1}).mem_nhds rfl)] with σ hσ
  rw [Set.mem_singleton_iff.mp hσ, map_one]

/-- Elements near `1` fix each element of `W(C♭) ⊗ ℤ/p^m(1)` up to the small part. -/
theorem eventually_gal_sub_mem_smallPart (x : TwistAmbient p m) :
    ∀ᶠ g in (𝓝 1).comap j, gal p j m g x - x ∈ smallPart p m := by
  obtain ⟨w, rfl⟩ := exists_eq_tmul_one x
  have h := (eventually_smul_sub_mul_mem_idealModPow w 1 m).and
    (eventually_cycloMod_eq_one (m := m))
  filter_upwards [h.comap j] with g ⟨hw, hχ⟩
  rw [mul_one] at hw
  rw [gal_apply, galMap_tmul, hχ, one_mul, ← sub_tmul, tmul_one_mem_smallPart_iff]
  exact hw

end TwistAmbient

end TauCeti.PadicComplexInt
