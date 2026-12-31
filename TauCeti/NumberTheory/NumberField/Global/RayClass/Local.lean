/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.RayClass.Modulus
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

/-!
# Ray congruences at a single finite place

Powers of a prime give congruence conditions forcing membership in any neighbourhood
of one in the multiplicative group of the completion.
-/

public section

open IsDedekindDomain TauCeti.GlobalNumberFields Topology
open scoped NumberField

variable {K : Type*} [Field K] [NumberField K]

namespace IsDedekindDomain.HeightOneSpectrum

/-- A neighbourhood of one in the local multiplicative group contains all global elements
congruent to one modulo a suitable power of this prime. -/
theorem exists_modulus_forall_mem_of_mem_nhds (v : HeightOneSpectrum (𝓞 K))
    {U : Set (v.adicCompletion K)ˣ} (hU : U ∈ 𝓝 1) :
    ∃ m : Modulus K, m.infinitePart = ∅ ∧ m.support = {v} ∧
      ∀ x : Kˣ, IsCongrOne m x →
        Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈ U := by
  obtain ⟨n, -, hn⟩ := TauCeti.hasBasis_nhds_one_unitFiltration.mem_iff.mp hU
  obtain ⟨m, hm, he, he'⟩ := (Modulus.one K).exists_exponent_eq_and_forall_ne v n.succ
  have hs : m.support = {v} := by
    ext w
    rw [Modulus.mem_support_iff_exponent_ne_zero, Finset.mem_singleton]
    by_cases hw : w = v
    · simp [hw, he]
    · rw [he' w hw, ← Modulus.mem_support_iff_exponent_ne_zero]
      simp [hw]
  refine ⟨m, hm.trans Modulus.one_infinitePart, hs, fun x hx ↦
    hn (TauCeti.unitFiltration_antitone n.le_succ ?_)⟩
  have hv := (m.mem_support_iff v).mp (by simp [hs])
  rw [v.mem_unitFiltration_adicCompletion_iff, ← he]
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  rw [valuedAdicCompletion_algebraMap, ← map_one (algebraMap K (v.adicCompletion K)),
    ← map_sub, valuedAdicCompletion_algebraMap]
  exact ⟨hx.valuation_eq_one hv, hx.valuation_sub_one_le hv⟩

end IsDedekindDomain.HeightOneSpectrum
