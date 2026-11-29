/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Local
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence.Basic
import TauCeti.Analysis.Sobolev.Wkp.Restriction

/-!
# Recognizing local Sobolev representatives of distributions

If a scalar distribution is locally `H^{k,p}` around the closure of a relatively compact open
set, each of its real components on that open set is the distribution of a unique
`W^{k,p}` function. The input can be any distribution with the stated local regularity.
A cutoff equal to one around the closed patch gives a whole-space `H^{k,p}` distribution.
Its `Lᵖ` representative has
`W^{k,p}` real components, which can be restricted to the prescribed open set.

## Main declarations

* `Distribution.existsUnique_wkp_mapCLM_restrictCLM_of_isLocallyMemSobolevAt` gives
  the real component of a local `H^{k,p}` distribution on a relatively compact open set.
* `Distribution.existsUnique_wkp_restrictCLM_of_isLocallySobolevAt_ofReal` gives
  the `W^{k,2}` representative of a real distribution from the local Fourier criterion
  on its complexification.
* `Distribution.exists_open_wkp_restrictCLM_of_forall_isLocallySobolevAt_ofReal` chooses
  a relatively compact open neighbourhood when regularity is known on a compact set.
-/

public noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Topology

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω U : Opens E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Restricting a distribution to an open set where a cutoff is one recovers the restriction of
the cut-off tempered distribution. -/
private theorem restrictCLM_eq_toDistribution_cutoffTempered (T : 𝓓'(Ω, ℂ))
    (hU : U ≤ Ω) {χ : 𝓓(Ω, ℂ)} (hχ : ∀ x ∈ U, χ x = 1) :
    (restrictCLM T : 𝓓'(U, ℂ)) = TemperedDistribution.toDistribution U (T.cutoffTempered χ) := by
  rw [← TemperedDistribution.restrictCLM_toDistribution hU]
  ext φ
  let ψ : 𝓓(Ω, ℝ) := TestFunction.monoCLM ℝ φ
  have hψ : tsupport ψ ⊆ U := by
    simpa only [ψ, TestFunction.coe_monoCLM_of_le le_rfl hU φ] using φ.tsupport_subset
  have hagree := T.isVanishingOn_sub_toDistribution_cutoffTempered hχ ψ hψ
  rw [sub_apply, sub_eq_zero] at hagree
  simpa only [restrictCLM_apply, ψ] using hagree

/-- Applying a real linear functional to a locally integrable complex function commutes with
viewing that function as a distribution. -/
private theorem mapCLM_ofFun_eq (L : ℂ →L[ℝ] ℝ) {g : E → ℂ}
    (hg : LocallyIntegrableOn g U volume) :
    mapCLM L (ofFun U g volume ⊤) = ofFun U (fun x ↦ L (g x)) volume ⊤ := by
  ext φ
  have hLg : LocallyIntegrableOn (fun x ↦ L (g x)) U volume := L.locallyIntegrableOn_comp hg
  rw [mapCLM_apply, ofFun_apply hg, ofFun_apply hLg,
    ← L.integral_comp_comm (φ.integrable_smul hg)]
  simp only [map_smul]

/-- If a distribution is locally `H^{k,p}` throughout the compact closure of `U`, its component
under any real linear functional, restricted to `U`, is represented by a unique element
of `W^{k,p}(U)`. The order `k` is any nonnegative integer. -/
theorem existsUnique_wkp_mapCLM_restrictCLM_of_isLocallyMemSobolevAt
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞) (k : ℕ)
    (T : 𝓓'(Ω, ℂ)) (L : ℂ →L[ℝ] ℝ) (hU : IsCompact (closure (U : Set E)))
    (hreg : ∀ x ∈ closure (U : Set E), T.IsLocallyMemSobolevAt k p x) :
    ∃! w : TauCeti.Wkp (volume : Measure E) U p k,
      mapCLM L (restrictCLM T : 𝓓'(U, ℂ)) = ofFun U (TauCeti.Wkp.value k w) volume ⊤ := by
  let W := {x | T.IsLocallyMemSobolevAt k p x}
  have hWΩ : W ⊆ Ω := fun _ hx ↦ hx.mem
  have hUΩ : U ≤ Ω := fun _ hx ↦ (hreg _ (subset_closure hx)).mem
  obtain ⟨χ, hχ₁, hχW⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤)
    hU (T.isOpen_setOf_isLocallyMemSobolevAt k p) hreg hWΩ
  have hχ : ∀ x ∈ U, χ x = 1 := fun x hx ↦ hχ₁.self_of_nhdsSet x (subset_closure hx)
  have hS : TemperedDistribution.MemSobolev k p (T.cutoffTempered χ) :=
    memSobolev_cutoffTempered_of_forall_isLocallyMemSobolevAt hχW
  obtain ⟨g, hg⟩ := TemperedDistribution.memSobolev_zero_iff.1
    (hS.mono_of_one_lt hp hp_top (Nat.cast_nonneg k))
  have hgS : TemperedDistribution.MemSobolev k p (g : 𝓢'(E, ℂ)) := hg ▸ hS
  obtain ⟨w, hw⟩ := hgS.exists_wkp_value_ae_eq_comp hp hp_top L
  let wU := TauCeti.Wkp.restrictL (le_top : U ≤ ⊤) k w
  have hwU := (TauCeti.Wkp.value_restrictL_ae (le_top : U ≤ ⊤) k w).trans (ae_restrict_of_ae hw)
  have hloc : LocallyIntegrableOn (g : E → ℂ) U volume :=
    ((Lp.memLp g).locallyIntegrable hp.le).locallyIntegrableOn _
  have hval : mapCLM L (restrictCLM T : 𝓓'(U, ℂ)) =
      ofFun U (TauCeti.Wkp.value k wU) volume ⊤ := by
    rw [restrictCLM_eq_toDistribution_cutoffTempered T hUΩ hχ, hg,
      TemperedDistribution.toDistribution_toTemperedDistribution, mapCLM_ofFun_eq L hloc]
    exact ofFun_congr_ae hwU.symm
  refine ⟨wU, hval, fun v hv ↦ TauCeti.Wkp.ext k (Lp.ext ?_)⟩
  exact ofFun_injective (TauCeti.Wkp.locallyIntegrableOn_value k v)
    (TauCeti.Wkp.locallyIntegrableOn_value k wU) (hv.symm.trans hval)

/-- Local Fourier `H^k` regularity of the complexification of a real distribution recognizes its
native `W^{k,2}` representative on a relatively compact open set. -/
theorem existsUnique_wkp_restrictCLM_of_isLocallySobolevAt_ofReal (k : ℕ) (T : 𝓓'(Ω, ℝ))
    (hU : IsCompact (closure (U : Set E)))
    (hreg : ∀ x ∈ closure (U : Set E), (mapCLM ofRealCLM T).IsLocallySobolevAt k x) :
    ∃! w : TauCeti.Wkp (volume : Measure E) U 2 k,
      (restrictCLM T : 𝓓'(U, ℝ)) = ofFun U (TauCeti.Wkp.value k w) volume ⊤ := by
  have hmap : mapCLM reCLM (restrictCLM (mapCLM ofRealCLM T) : 𝓓'(U, ℂ)) = restrictCLM T := by
    ext φ
    simp [mapCLM_apply]
  simpa only [hmap] using existsUnique_wkp_mapCLM_restrictCLM_of_isLocallyMemSobolevAt
    ENNReal.one_lt_two ENNReal.ofNat_ne_top k (mapCLM ofRealCLM T) reCLM hU
      (fun x hx ↦ isLocallyMemSobolevAt_two_iff.2 (hreg x hx))

/-- A real distribution whose complexification is `H^k) near every point of a compact set has a
unique `W^{k,2}` representative on a relatively compact open neighbourhood of that set. -/
theorem exists_open_wkp_restrictCLM_of_forall_isLocallySobolevAt_ofReal (k : ℕ)
    (T : 𝓓'(Ω, ℝ)) {K : Set E} (hK : IsCompact K)
    (hreg : ∀ x ∈ K, (mapCLM ofRealCLM T).IsLocallySobolevAt k x) :
    ∃ U : Opens E, K ⊆ U ∧ U ≤ Ω ∧ IsCompact (closure (U : Set E)) ∧
      ∃! w : TauCeti.Wkp (volume : Measure E) U 2 k,
        (restrictCLM T : 𝓓'(U, ℝ)) = ofFun U (TauCeti.Wkp.value k w) volume ⊤ := by
  obtain ⟨V, hVo, hKV, hV, hc⟩ := exists_open_between_and_isCompact_closure hK
    ((mapCLM ofRealCLM T).isOpen_setOf_isLocallySobolevAt k) hreg
  exact ⟨⟨V, hVo⟩, hKV, fun _ hx ↦ (hV (subset_closure hx)).mem, hc,
    existsUnique_wkp_restrictCLM_of_isLocallySobolevAt_ofReal k T hc hV⟩

end Distribution
