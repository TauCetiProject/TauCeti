/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.ModularCharacter
import Mathlib.Probability.BorelCantelli

/-!
# The Haar factor of an expanding automorphism

If backward iterates tend to the identity, the automorphism has Haar factor
at least one. Otherwise its forward images of a compact neighborhood have
summable volumes. This contradicts the first Borel–Cantelli lemma.
The group is unimodular because its modular character is continuous
and invariant under automorphisms.
-/

public section

open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsHaarMeasure] [m.Regular] {D : V ≃ₜ* V}

/-- The preimages under the inverse have the opposite scaling. -/
theorem measure_preimage_iterate_symm (D : V ≃ₜ* V) (A : Set V) (n : ℕ) :
    m (D.symm^[n] ⁻¹' A) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ, preimage_comp]
    have h := mulEquivHaarChar_smul_preimage m (X := D.symm^[n] ⁻¹' A) D.symm
    rw [mulEquivHaarChar_symm, ENNReal.smul_def, smul_eq_mul,
      ENNReal.coe_inv (mulEquivHaarChar_pos D).ne', ih] at h
    rw [pow_succ', mul_assoc, ← h, ENNReal.mul_inv_cancel_left
      (by exact_mod_cast (mulEquivHaarChar_pos D).ne') ENNReal.coe_ne_top]

/-- An expanding automorphism cannot decrease Haar volume. -/
theorem one_le_haarChar_of_contracting (hD : ∀ v, Tendsto (fun n ↦ D.symm^[n] v)
    atTop (𝓝 1)) : 1 ≤ (mulEquivHaarChar D : ℝ≥0∞) := by
  let m : Measure V := haar
  by_contra! hlt
  obtain ⟨K, hK, hU⟩ := exists_compact_mem_nhds (1 : V)
  have hsum : (∑' n : ℕ, m (D.symm^[n] ⁻¹' K)) ≠ ∞ := by
    simp_rw [measure_preimage_iterate_symm m D]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hlt).ne')
      hK.measure_lt_top.ne
  obtain ⟨v, hv⟩ := (ae_eventually_notMem hsum).exists
  obtain ⟨n, hn, hn'⟩ := (hv.and ((hD v).eventually (eventually_mem_set.mpr hU))).exists
  exact hn hn'

omit [MeasurableSpace V] [BorelSpace V] in
/-- The modular character is trivial on each element contracted by an automorphism. -/
theorem modularCharacter_eq_one_of_tendsto_iterate {g : V}
    (hg : Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1)) : modularCharacter g = 1 := by
  borelize V
  let ν : Measure V := haar
  have he (n : ℕ) : modularCharacter (D^[n] g) = modularCharacter g := by
    induction n with
    | zero => rfl
    | succ n ih =>
      refine Eq.trans ?_ ih
      rw [Function.iterate_succ_apply', TauCeti.modularCharacter_apply,
        TauCeti.modularCharacter_apply, modularCharacterFun_eq_haarScalarFactor (ν.map D),
        modularCharacterFun_eq_haarScalarFactor ν,
        ← haarScalarFactor_map (ν.map (fun x ↦ x * D^[n] g)) ν D]
      congr 1
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) (by fun_prop)]
      simp [Function.comp_def]
  have ht := (TauCeti.continuous_modularCharacter.tendsto _).comp hg
  simp only [Function.comp_def, he, map_one] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- A locally compact group with a contracting automorphism is unimodular. -/
theorem isMulRightInvariant_of_contracting
    (hD : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)) : m.IsMulRightInvariant := by
  constructor
  intro g
  rw [map_right_mul_eq_modularCharacter_smul_of_regular,
    modularCharacter_eq_one_of_tendsto_iterate (D := D.symm) (hD g), one_smul]

end MeasureTheory.Measure
