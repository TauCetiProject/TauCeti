/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Group.ModularCharacter
import TauCeti.MeasureTheory.Group.ModularCharacter
import TauCeti.Algebra.Group.Basic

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

variable {V : Type*} [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
  [LocallyCompactSpace V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsHaarMeasure] [m.Regular] {D : V ≃ₜ* V}

/-- The preimages under the inverse have the opposite scaling. -/
theorem MeasureTheory.Measure.measure_preimage_iterate_symm (D : V ≃ₜ* V) (A : Set V) (n : ℕ) :
    m (D.symm^[n] ⁻¹' A) = (mulEquivHaarChar D : ℝ≥0∞) ^ n * m A := by
  rw [Set.preimage_iterate_eq]
  refine TauCeti.apply_iterate_eq_pow_mul (h := fun s ↦ m s) ?_ n A
  intro s
  have h := mulEquivHaarChar_smul_preimage m (X := D.symm ⁻¹' s) D
  rw [← preimage_comp, D.symm_comp_self, preimage_id, ENNReal.smul_def, smul_eq_mul] at h
  exact h.symm

namespace TauCeti

/-- An expanding automorphism cannot decrease Haar volume. -/
theorem one_le_mulEquivHaarChar_of_tendsto_iterate_symm
    (hD : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)) : 1 ≤ (mulEquivHaarChar D : ℝ≥0∞) := by
  let m : Measure V := haar
  by_contra! hlt
  obtain ⟨K, hK, hU⟩ := exists_compact_mem_nhds (1 : V)
  have hsum : (∑' n : ℕ, m (D.symm^[n] ⁻¹' K)) ≠ ∞ := by
    simp_rw [measure_preimage_iterate_symm m D]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (tsum_geometric_lt_top.mpr hlt).ne hK.measure_lt_top.ne
  obtain ⟨v, hv⟩ := (ae_eventually_notMem hsum).exists
  obtain ⟨n, hn, hn'⟩ := (hv.and ((hD v).eventually (eventually_mem_set.mpr hU))).exists
  exact hn hn'

omit [MeasurableSpace V] [BorelSpace V] in
/-- The modular character is trivial on each element contracted by an automorphism. -/
theorem modularCharacter_eq_one_of_tendsto_iterate {g : V}
    (hg : Tendsto (fun n : ℕ ↦ D^[n] g) atTop (𝓝 1)) : modularCharacter g = 1 := by
  borelize V
  let ν : Measure V := haar
  have h : (modularCharacter : V → ℝ≥0) ∘ D = modularCharacter := by
    funext x
    rw [Function.comp_apply, modularCharacter_apply, modularCharacter_apply,
      modularCharacterFun_eq_haarScalarFactor (ν.map D),
      modularCharacterFun_eq_haarScalarFactor ν,
      ← haarScalarFactor_map (ν.map (fun y ↦ y * x)) ν D]
    congr 1
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]
  have he (n : ℕ) : modularCharacter (D^[n] g) = modularCharacter g :=
    congrFun (Function.iterate_invariant h n) g
  have ht := (TauCeti.continuous_modularCharacter.tendsto _).comp hg
  simp only [Function.comp_def, he, map_one] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

end TauCeti

namespace MeasureTheory.Measure

omit [m.Regular] in
/-- A locally compact group with a contracting automorphism is unimodular. -/
theorem isMulRightInvariant_of_contracting
    (hD : ∀ v, Tendsto (fun n ↦ D.symm^[n] v) atTop (𝓝 1)) : m.IsMulRightInvariant := by
  constructor
  intro g
  obtain ⟨K, hK, hU⟩ := exists_compact_mem_nhds (1 : V)
  have hcover : ⋃ n : ℕ, D^[n] '' K = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := ((hD x).eventually (eventually_mem_set.mpr hU)).exists
    have hi : Function.LeftInverse D D.symm := D.apply_symm_apply
    exact mem_iUnion.mpr ⟨n, _, hn, hi.iterate n x⟩
  have hchar := TauCeti.modularCharacter_eq_one_of_tendsto_iterate (D := D.symm) (hD g)
  rw [TauCeti.modularCharacter_apply, modularCharacterFun_eq_haarScalarFactor m] at hchar
  apply ext_of_iUnion_eq_univ hcover
  intro n
  ext s hs
  rw [restrict_apply hs, restrict_apply hs]
  have hc : IsCompact (D^[n] '' K) := hK.image (D.continuous.iterate n)
  rw [measure_isMulInvariant_eq_smul_of_isCompact_closure _ m
    (hc.closure_of_subset inter_subset_right), hchar, one_smul]

end MeasureTheory.Measure
