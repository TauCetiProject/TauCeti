/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.SpectralIntegral
public import TauCeti.LinearAlgebra.LinearPMap.DomainPow

/-!
# Natural iterated domains of a spectral integral

Every bounded-symbol spectral cutoff lies in every natural iterated domain.
The finite domains and their intersection are dense, and the intersection is
a graph core of the original closed spectral integral. The original partial
map, `LinearPMap.domainPow` and `LinearPMap.HasCore` are retained.

## References

* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Chapter 4.
-/

public noncomputable section

open Filter Topology

namespace TauCeti.ProjValMeasure

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every bounded-symbol cutoff belongs to every natural iterated domain. -/
theorem proj_norm_le_mem_spectralIntegral_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (M : ℝ) (n : ℕ) (x : H) :
    P.proj {t | ‖f t‖ ≤ M} (measurableSet_le hf.norm measurable_const) x ∈
      (P.spectralIntegral f hf).domainPow n := by
  induction n generalizing x with
  | zero => rw [LinearPMap.domainPow_zero]; exact Submodule.mem_top
  | succ n ih =>
    let B : Set X := {t | ‖f t‖ ≤ M}
    have hB : MeasurableSet B := measurableSet_le hf.norm measurable_const
    have hx : P.proj B hB x ∈ (P.spectralIntegral f hf).domain :=
      P.proj_norm_le_mem_spectralIntegral_domain hf M x
    refine LinearPMap.mem_domainPow_succ.mpr ⟨hx, ?_⟩
    have hfix : P.proj B hB (P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩) =
        P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩ := by
      simpa only [P.proj_apply_proj] using
        (P.spectralIntegral_proj_apply hf B hB ⟨P.proj B hB x, hx⟩).symm
    have h : P.proj B hB (P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩) ∈
        (P.spectralIntegral f hf).domainPow n :=
      ih (P.spectralIntegral f hf ⟨P.proj B hB x, hx⟩)
    rw [hfix] at h
    exact h

/-- Every finite natural iterated domain of a spectral integral is dense. -/
theorem dense_spectralIntegral_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) (n : ℕ) :
    Dense ((P.spectralIntegral f hf).domainPow n : Set H) := fun x =>
  mem_closure_of_tendsto (P.tendsto_proj_norm_le_apply hf x)
    (Eventually.of_forall fun M : ℝ =>
      P.proj_norm_le_mem_spectralIntegral_domainPow hf M n x)

/-- The intersection of all natural iterated domains is dense. -/
theorem dense_iInf_spectralIntegral_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    Dense (((⨅ n : ℕ, (P.spectralIntegral f hf).domainPow n) : Submodule ℂ H) : Set H) := fun x =>
  mem_closure_of_tendsto (P.tendsto_proj_norm_le_apply hf x)
    (Eventually.of_forall fun M : ℝ => (Submodule.mem_iInf _).mpr fun n =>
      P.proj_norm_le_mem_spectralIntegral_domainPow hf M n x)

/-- The intersection of all natural iterated domains is a graph core. -/
theorem spectralIntegral_hasCore_iInf_domainPow (P : ProjValMeasure X H)
    {f : X → ℂ} (hf : Measurable f) :
    (P.spectralIntegral f hf).HasCore (⨅ n : ℕ, (P.spectralIntegral f hf).domainPow n) := by
  let S : Submodule ℂ H := ⨅ n : ℕ, (P.spectralIntegral f hf).domainPow n
  have hS : S ≤ (P.spectralIntegral f hf).domain := by
    calc
      S ≤ (P.spectralIntegral f hf).domainPow 1 := iInf_le _ 1
      _ = (P.spectralIntegral f hf).domain := LinearPMap.domainPow_one _
  rw [(P.isClosed_spectralIntegral hf).hasCore_iff_graph_subset_closure hS]
  rintro ⟨x, y⟩ hxy
  have hx : x ∈ (P.spectralIntegral f hf).domain := LinearPMap.mem_domain_of_mem_graph hxy
  have hy : y = P.spectralIntegral f hf ⟨x, hx⟩ := (LinearPMap.image_iff hx).2 hxy
  rw [hy]
  let B (M : ℝ) : Set X := {t | ‖f t‖ ≤ M}
  have hB (M : ℝ) : MeasurableSet (B M) := measurableSet_le hf.norm measurable_const
  have hmem (M : ℝ) : P.proj (B M) (hB M) x ∈ S :=
    (Submodule.mem_iInf _).mpr fun n => P.proj_norm_le_mem_spectralIntegral_domainPow hf M n x
  have hdom (M : ℝ) : P.proj (B M) (hB M) x ∈
      ((P.spectralIntegral f hf).domRestrict S).domain := ⟨hmem M, hS (hmem M)⟩
  have hact (M : ℝ) : (P.spectralIntegral f hf).domRestrict S ⟨_, hdom M⟩ =
      P.proj (B M) (hB M) (P.spectralIntegral f hf ⟨x, hx⟩) := by
    have hr : (P.spectralIntegral f hf).domRestrict S ⟨_, hdom M⟩ =
        P.spectralIntegral f hf ⟨_, hS (hmem M)⟩ := LinearPMap.domRestrict_apply rfl
    exact hr.trans (P.spectralIntegral_proj_apply hf (B M) (hB M) ⟨x, hx⟩)
  have htend : Tendsto
      (fun M : ℝ => (P.spectralIntegral f hf).domRestrict S ⟨_, hdom M⟩)
      atTop (𝓝 (P.spectralIntegral f hf ⟨x, hx⟩)) :=
    (P.tendsto_proj_norm_le_apply hf (P.spectralIntegral f hf ⟨x, hx⟩)).congr
      (fun M => (hact M).symm)
  exact mem_closure_of_tendsto ((P.tendsto_proj_norm_le_apply hf x).prodMk_nhds htend)
    (Eventually.of_forall fun M => ((P.spectralIntegral f hf).domRestrict S).mem_graph
      ⟨_, hdom M⟩)

end TauCeti.ProjValMeasure
