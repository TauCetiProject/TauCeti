/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.MeasureTheory.Function.Gluing

/-!
# Integer rectifiability is a local property

The multiplicity and the orientation of a frame current `ω ↦ ∫ θ(x) ω_x(τ(x)) dμHE[k](x)` are
determined by the current: two frame currents on `Ω` are equal only if the fields of `k`-vectors
`θ τ₁ ∧ ⋯ ∧ τₖ` agree almost everywhere on `Ω`
(`Distribution.ae_frameDensity_eq_of_frameCurrent_eq`).

Hence integer rectifiability is local: a current on `Ω` is integer-rectifiable as soon as every
point of `Ω` has an open neighbourhood on which its restriction is
(`Distribution.IsIntegerRectifiable.of_forall_exists_comp_monoCLM`). The multiplicities and frames
of countably many of these restrictions are glued along a measurable choice of the neighbourhood;
by uniqueness, near a point of one neighbourhood the glued data agree almost everywhere with the
data given there, which gives local integrability and the approximate tangent planes.

## Main results

* `Distribution.ae_frameDensity_eq_of_frameCurrent_eq`: a frame current determines its field of
  `k`-vectors almost everywhere.
* `Distribution.IsIntegerRectifiable.of_forall_exists_comp_monoCLM`,
  `Distribution.isIntegerRectifiable_iff_forall_exists_comp_monoCLM`: integer rectifiability is
  local.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 (representation of rectifiable currents).
-/

public section

noncomputable section

open Set Filter Metric TopologicalSpace TestFunction MeasureTheory Module exteriorPower
open scoped Distributions ENNReal Topology

namespace Distribution

open TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {Ω : Opens V} {n : ℕ∞} {k : ℕ}

/-- **The data of a frame current are determined by the current.** If the frame currents of two
locally integrable multiplicities with measurable orthonormal frames agree on `Ω`, the fields of
`k`-vectors `θ τ₁ ∧ ⋯ ∧ τₖ` agree almost everywhere on `Ω`. -/
theorem ae_frameDensity_eq_of_frameCurrent_eq {θ θ' : V → ℝ} {τ τ' : V → Fin k → V}
    (hθ : LocallyIntegrableOn θ Ω μHE[k]) (hτ : Measurable τ)
    (hτo : ∀ x, θ x ≠ 0 → Orthonormal ℝ (τ x)) (hθ' : LocallyIntegrableOn θ' Ω μHE[k])
    (hτ' : Measurable τ') (hτo' : ∀ x, θ' x ≠ 0 → Orthonormal ℝ (τ' x))
    (h : (frameCurrent θ τ : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) = frameCurrent θ' τ') :
    ∀ᵐ x ∂μHE[k], x ∈ Ω → frameDensity θ τ x = frameDensity θ' τ' x := by
  have hd := locallyIntegrableOn_frameDensity hθ hτ hτo
  have hd' := locallyIntegrableOn_frameDensity hθ' hτ' hτo'
  have hz := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hd.sub hd')
    fun g hg hgc hgΩ ↦ ?_
  · exact hz.mono fun x hx hxΩ ↦ sub_eq_zero.1 (hx hxΩ)
  have hint {f : V → ⋀[ℝ]^k V} (hf : LocallyIntegrableOn f Ω μHE[k]) :
      Integrable (fun x ↦ g x • f x) μHE[k] :=
    (integrableOn_iff_integrable_of_support_subset
      ((Function.support_smul_subset_left g f).trans (subset_tsupport g))).1
      ((hf.integrableOn_compact_subset hgΩ hgc).continuousOn_smul hg.continuous.continuousOn hgc)
  -- A `k`-vector vanishes when all forms do on it, so test with `g ω₀` for constant forms `ω₀`.
  refine (formDualEquiv ℝ V k).injective ((ContinuousLinearMap.ext fun ω₀ ↦ ?_).trans
    (map_zero _).symm)
  let ω : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) :=
    ⟨fun x ↦ g x • ω₀, (hg.smul contDiff_const).of_le (by exact_mod_cast le_top), hgc.smul_right,
      (tsupport_smul_subset_left _ _).trans hgΩ⟩
  have hω (x : V) : ω x = g x • ω₀ := rfl
  have hval {ϑ : V → ℝ} {σ : V → Fin k → V} (hϑ : LocallyIntegrableOn ϑ Ω μHE[k])
      (hσ : Measurable σ) (hσo : ∀ x, ϑ x ≠ 0 → Orthonormal ℝ (σ x)) :
      formVectorPairing ω₀ (∫ x, g x • frameDensity ϑ σ x ∂μHE[k]) = frameCurrent ϑ σ ω := by
    rw [frameCurrent_apply hϑ hσ hσo, ← ContinuousLinearMap.integral_comp_comm _
      (hint (locallyIntegrableOn_frameDensity hϑ hσ hσo))]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [map_smul, formVectorPairing_frameDensity, hω, smul_eq_mul]
    rw [_root_.smul_apply, smul_eq_mul]
    ring
  rw [← formVectorPairing_apply, zero_apply]
  simp only [Pi.sub_apply, smul_sub]
  rw [integral_sub (hint hd) (hint hd'), map_sub, hval hθ hτ hτo, hval hθ' hτ' hτo', h, sub_self]

omit [MeasurableSpace V] [BorelSpace V] in
/-- At an orthonormal frame the field of `k`-vectors of a frame current has norm `|θ|`. -/
theorem norm_frameDensity {θ : V → ℝ} {τ : V → Fin k → V} {x : V}
    (hx : θ x ≠ 0 → Orthonormal ℝ (τ x)) : ‖frameDensity θ τ x‖ = ‖θ x‖ := by
  by_cases hθ : θ x = 0
  · simp [frameDensity_apply, hθ]
  · simp [frameDensity_apply, norm_smul, (hx hθ).norm_ιMulti]

/-- **Integer rectifiability is local.** A current on `Ω` is integer-rectifiable if every point of
`Ω` has an open neighbourhood in `Ω` on which its restriction is integer-rectifiable. -/
theorem IsIntegerRectifiable.of_forall_exists_comp_monoCLM
    {T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ Ω, ∃ W : Opens V, x ∈ W ∧ W ≤ Ω ∧
      IsIntegerRectifiable (T ∘L (monoCLM ℝ : 𝓓^{n}(W, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _))) :
    IsIntegerRectifiable T := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · have hT : T = 0 := by
      ext φ
      have : φ = 0 := by
        ext x : 1
        exact image_eq_zero_of_notMem_tsupport fun hx ↦ hΩ.false ⟨x, φ.tsupport_subset hx⟩
      simp [this]
    exact hT ▸ isIntegerRectifiable_zero
  -- Countably many of the neighbourhoods cover `Ω`.
  choose! W hxW hWΩ hW using h
  obtain ⟨s, hs, hsU⟩ := isOpen_iUnion_countable (fun x : Ω ↦ (W x : Set V)) fun x ↦ (W x).isOpen
  have hcov : ⋃ x ∈ s, (W x : Set V) = Ω := by
    rw [hsU]
    exact Subset.antisymm (iUnion_subset fun x ↦ hWΩ x x.property)
      fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩
  have : Countable s := hs.to_subtype
  have hcov' (x : V) (hx : x ∈ Ω) : ∃ i : s, x ∈ W i := by
    rw [← SetLike.mem_coe, ← hcov] at hx
    simpa using hx
  have hWs (i : s) : W i ≤ Ω := hWΩ i i.val.property
  have : Nonempty s := by
    obtain ⟨x⟩ := hΩ
    obtain ⟨i, -⟩ := hcov' x x.property
    exact ⟨i⟩
  choose θ τ hθm hτm hS hθi hτo hc hT using fun i : s ↦
    isIntegerRectifiable_iff.1 (hW i i.val.property)
  have hτo' (i : s) (x : V) (hx : (θ i x : ℝ) ≠ 0) : Orthonormal ℝ (τ i x) :=
    hτo i x (by exact_mod_cast hx)
  -- The multiplicity and the frame of a measurable choice of a neighbourhood containing the point.
  obtain ⟨g, hgm, hg⟩ := exists_measurable_eq_of_mem_iUnion
    (S := fun i : s ↦ (W i : Set V)) (f := fun i x ↦ (θ i x, τ i x))
    (fun i ↦ (W i).isOpen.measurableSet) fun i ↦ (hθm i).prodMk (hτm i)
  let ϑ : V → ℤ := (Ω : Set V).indicator fun x ↦ (g x).1
  let σ : V → Fin k → V := fun x ↦ (g x).2
  have hϑσ (x : V) (hx : x ∈ Ω) : ∃ i : s, x ∈ W i ∧ ϑ x = θ i x ∧ σ x = τ i x := by
    obtain ⟨i, hi, hgi⟩ := hg x (mem_iUnion.2 (hcov' x hx))
    exact ⟨i, hi, by simp [ϑ, hx, hgi], by simp [σ, hgi]⟩
  have hϑΩ {x : V} (hx : ϑ x ≠ 0) : x ∈ Ω := mem_of_indicator_ne_zero hx
  have hϑm : Measurable ϑ := hgm.fst.indicator Ω.isOpen.measurableSet
  have hσm : Measurable σ := hgm.snd
  have hσo (x : V) (hx : ϑ x ≠ 0) : Orthonormal ℝ (σ x) := by
    obtain ⟨i, -, h1, h2⟩ := hϑσ x (hϑΩ hx)
    exact h2 ▸ hτo i x (h1 ▸ hx)
  have hσo' (x : V) (hx : (ϑ x : ℝ) ≠ 0) : Orthonormal ℝ (σ x) := hσo x (by exact_mod_cast hx)
  -- The data of two of the restrictions agree almost everywhere on the overlap.
  have hpair (i j : s) : ∀ᵐ x ∂μHE[k], x ∈ W i → x ∈ W j →
      frameDensity (fun x ↦ (θ i x : ℝ)) (τ i) x = frameDensity (fun x ↦ (θ j x : ℝ)) (τ j) x := by
    have hle (l : s) (hl : W i ⊓ W j ≤ W l) :
        (frameCurrent (fun x ↦ (θ l x : ℝ)) (τ l) :
          𝓓^{n}(W i ⊓ W j, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ) = T ∘L monoCLM ℝ := by
      rw [← frameCurrent_comp_monoCLM hl (hθi l) (hτm l) (hτo' l), ← hT l]
      ext φ
      simp only [ContinuousLinearMap.comp_apply]
      congr 1
      ext x : 1
      simp [monoCLM_apply, hl, hWs l, hl.trans (hWs l)]
    filter_upwards [ae_frameDensity_eq_of_frameCurrent_eq (n := n) (Ω := W i ⊓ W j)
      ((hθi i).mono_set inter_subset_left) (hτm i) (hτo' i)
      ((hθi j).mono_set inter_subset_right) (hτm j) (hτo' j)
      ((hle i inf_le_left).trans (hle j inf_le_right).symm)] with x hx hi hj
    exact hx ⟨hi, hj⟩
  -- Hence the glued data agree almost everywhere on `W i` with the data given there.
  have hagree (i : s) : ∀ᵐ x ∂μHE[k], x ∈ W i →
      frameDensity (fun x ↦ (ϑ x : ℝ)) σ x = frameDensity (fun x ↦ (θ i x : ℝ)) (τ i) x := by
    filter_upwards [ae_all_iff.2 fun j ↦ hpair j i] with x hx hxi
    obtain ⟨j, hj, h1, h2⟩ := hϑσ x (hWs i hxi)
    rw [← hx j hj hxi, frameDensity_apply, frameDensity_apply, h1, h2]
  have hnorm (i : s) : ∀ᵐ x ∂μHE[k], x ∈ W i → ‖(ϑ x : ℝ)‖ = ‖(θ i x : ℝ)‖ :=
    (hagree i).mono fun x hx hxi ↦ by
      rw [← norm_frameDensity (θ := fun x ↦ (ϑ x : ℝ)) (hσo' x), hx hxi,
        norm_frameDensity (θ := fun x ↦ (θ i x : ℝ)) (hτo' i x)]
  have hϑi (i : s) : LocallyIntegrableOn (fun x ↦ (ϑ x : ℝ)) (W i) μHE[k] := fun x hx ↦ by
    obtain ⟨t, ht, hint⟩ := hθi i x hx
    refine ⟨t ∩ W i, inter_mem ht self_mem_nhdsWithin,
      Integrable.mono (hint.mono_set inter_subset_left)
        (measurable_from_top.comp hϑm).aestronglyMeasurable ?_⟩
    filter_upwards [ae_restrict_of_ae (hnorm i),
      ae_restrict_of_ae_restrict_of_subset inter_subset_right
        (ae_restrict_mem (W i).isOpen.measurableSet)] with y hy hyi
    exact (hy hyi).le
  have hϑi' : LocallyIntegrableOn (fun x ↦ (ϑ x : ℝ)) Ω μHE[k] := fun x hx ↦ by
    obtain ⟨i, hi⟩ := hcov' x hx
    obtain ⟨t, ht, hint⟩ := hϑi i x hi
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ((W i).isOpen.nhdsWithin_eq hi ▸ ht), hint⟩
  refine isIntegerRectifiable_iff.2 ⟨ϑ, σ, hϑm, hσm, ?_, hϑi', hσo, ?_, ?_⟩
  · refine (CountablyRectifiable.iUnion hS).mono fun x hx ↦ ?_
    obtain ⟨i, -, h1, -⟩ := hϑσ x (hϑΩ hx)
    exact mem_iUnion.2 ⟨i, fun h0 ↦ hx (h1.trans h0)⟩
  · filter_upwards [ae_all_iff.2 hc] with x hx hxΩ hϑx
    obtain ⟨i, hi, h1, h2⟩ := hϑσ x hxΩ
    rw [h2]
    -- In `W i` the supports of the two multiplicities differ by a null set.
    refine (hx i hi (h1 ▸ hϑx)).mono_ae ((W i).isOpen.mem_nhds hi) ?_
    filter_upwards [hnorm i] with y hy hyi h0 h0'
    exact h0 (by simpa [h0'] using hy hyi)
  · refine eq_of_forall_comp_monoCLM_eq (U := fun i : s ↦ W i) ?_ fun i ↦ ?_
    · ext x
      simp only [Opens.coe_iSup, mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ ↦ hWs i hi, hcov' x⟩
    · rw [hT i, frameCurrent_comp_monoCLM (hWs i) hϑi' hσm hσo']
      refine frameCurrent_eq_of_ae (hθi i) (hτm i) (hτo' i) (hϑi i) hσm hσo' ?_
      filter_upwards [hagree i] with x hx hxi ω
      simpa only [formVectorPairing_frameDensity] using
        congrArg (formVectorPairing ω) (hx hxi).symm

/-- **Integer rectifiability is local.** A current on `Ω` is integer-rectifiable exactly when every
point of `Ω` has an open neighbourhood in `Ω` on which its restriction is integer-rectifiable. -/
theorem isIntegerRectifiable_iff_forall_exists_comp_monoCLM
    {T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} :
    IsIntegerRectifiable T ↔ ∀ x ∈ Ω, ∃ W : Opens V, x ∈ W ∧ W ≤ Ω ∧
      IsIntegerRectifiable (T ∘L (monoCLM ℝ : 𝓓^{n}(W, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) :=
  ⟨fun hT _ hx ↦ ⟨Ω, hx, le_rfl, hT.comp_monoCLM le_rfl⟩, .of_forall_exists_comp_monoCLM⟩

end Distribution
