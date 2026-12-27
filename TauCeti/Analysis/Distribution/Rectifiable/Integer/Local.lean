/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LocallyIntegrable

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

* `Distribution.IsIntegerRectifiable.of_iSup_eq`: a current is integer-rectifiable if its
  restrictions to the members of a countable open cover are.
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

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
/-- Multiplicities and frames given on the members of a countable open cover of `Ω` are glued along
a measurable choice of a member containing the point. -/
private theorem exists_measurable_multiplicity_frame {ι : Type*} [Countable ι] [Nonempty ι]
    {W : ι → Opens V} (hW : ⨆ i, W i = Ω) {θ : ι → V → ℤ} {τ : ι → V → Fin k → V}
    (hθ : ∀ i, Measurable (θ i)) (hτ : ∀ i, Measurable (τ i)) :
    ∃ (ϑ : V → ℤ) (σ : V → Fin k → V), Measurable ϑ ∧ Measurable σ ∧ (∀ x, ϑ x ≠ 0 → x ∈ Ω) ∧
      ∀ x ∈ Ω, ∃ i, x ∈ W i ∧ ϑ x = θ i x ∧ σ x = τ i x := by
  obtain ⟨g, hgm, hg⟩ := exists_measurable_eq_of_mem_iUnion
    (S := fun i ↦ (W i : Set V)) (f := fun i x ↦ (θ i x, τ i x))
    (fun i ↦ (W i).isOpen.measurableSet) fun i ↦ (hθ i).prodMk (hτ i)
  refine ⟨(Ω : Set V).indicator fun x ↦ (g x).1, fun x ↦ (g x).2,
    hgm.fst.indicator Ω.isOpen.measurableSet, hgm.snd, fun x hx ↦ mem_of_indicator_ne_zero hx,
    fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hgi⟩ := hg x (by rwa [← Opens.coe_iSup, hW])
  exact ⟨i, hi, by simp [hx, hgi], by simp [hgi]⟩

/-- **Integer rectifiability is local.** A current on `Ω` is integer-rectifiable if its restrictions
to the members of a countable open cover of `Ω` are. -/
theorem IsIntegerRectifiable.of_iSup_eq {T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} {ι : Type*}
    [Countable ι] {W : ι → Opens V} (hW : ⨆ i, W i = Ω)
    (h : ∀ i, IsIntegerRectifiable
      (T ∘L (monoCLM ℝ : 𝓓^{n}(W i, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _))) :
    IsIntegerRectifiable T := by
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [eq_of_forall_comp_monoCLM_eq (S := T) (S' := 0) hW isEmptyElim]
    exact isIntegerRectifiable_zero
  have hWΩ (i : ι) : W i ≤ Ω := hW ▸ le_iSup W i
  choose θ τ hθm hτm hS hθi hτo hc hT using fun i ↦ isIntegerRectifiable_iff.1 (h i)
  have hτo' (i : ι) (x : V) (hx : (θ i x : ℝ) ≠ 0) : Orthonormal ℝ (τ i x) :=
    hτo i x (by exact_mod_cast hx)
  obtain ⟨ϑ, σ, hϑm, hσm, hϑΩ, hϑσ⟩ := exists_measurable_multiplicity_frame hW hθm hτm
  have hσo (x : V) (hx : ϑ x ≠ 0) : Orthonormal ℝ (σ x) := by
    obtain ⟨i, -, h1, h2⟩ := hϑσ x (hϑΩ x hx)
    exact h2 ▸ hτo i x (h1 ▸ hx)
  have hσo' (x : V) (hx : (ϑ x : ℝ) ≠ 0) : Orthonormal ℝ (σ x) := hσo x (by exact_mod_cast hx)
  -- The data agree almost everywhere on overlaps, so the glued data agree with those on `W i`.
  have hagree (i : ι) : ∀ᵐ x ∂μHE[k], x ∈ W i →
      frameDensity (fun x ↦ (ϑ x : ℝ)) σ x = frameDensity (fun x ↦ (θ i x : ℝ)) (τ i) x := by
    filter_upwards [ae_all_iff.2 fun j ↦ ae_frameDensity_eq_of_comp_monoCLM_eq (hWΩ j) (hWΩ i)
      (hθi j) (hτm j) (hτo' j) (hθi i) (hτm i) (hτo' i) (hT j) (hT i)] with x hx hxi
    obtain ⟨j, hj, h1, h2⟩ := hϑσ x (hWΩ i hxi)
    rw [← hx j hj hxi, frameDensity_apply, frameDensity_apply, h1, h2]
  have hnorm (i : ι) : ∀ᵐ x ∂μHE[k], x ∈ W i → ‖(ϑ x : ℝ)‖ = ‖(θ i x : ℝ)‖ :=
    (hagree i).mono fun x hx hxi ↦ by
      rw [← norm_frameDensity (θ := fun x ↦ (ϑ x : ℝ)) (hσo' x), hx hxi,
        norm_frameDensity (θ := fun x ↦ (θ i x : ℝ)) (hτo' i x)]
  have hϑi (i : ι) : LocallyIntegrableOn (fun x ↦ (ϑ x : ℝ)) (W i) μHE[k] :=
    (hθi i).mono_ae_restrict (measurable_from_top.comp hϑm).aestronglyMeasurable
      ((ae_restrict_iff' (W i).isOpen.measurableSet).2
        ((hnorm i).mono fun _ hx hxi ↦ (hx hxi).le))
  have hϑi' : LocallyIntegrableOn (fun x ↦ (ϑ x : ℝ)) Ω μHE[k] :=
    locallyIntegrableOn_of_forall_exists_mem_nhdsWithin fun x hx ↦
      let ⟨i, hi, _⟩ := hϑσ x hx
      ⟨W i, mem_nhdsWithin_of_mem_nhds ((W i).isOpen.mem_nhds hi), hϑi i⟩
  refine isIntegerRectifiable_iff.2 ⟨ϑ, σ, hϑm, hσm, ?_, hϑi', hσo, ?_, ?_⟩
  · refine (CountablyRectifiable.iUnion hS).mono fun x hx ↦ ?_
    obtain ⟨i, -, h1, -⟩ := hϑσ x (hϑΩ x hx)
    exact mem_iUnion.2 ⟨i, fun h0 ↦ hx (h1.trans h0)⟩
  · filter_upwards [ae_all_iff.2 hc] with x hx hxΩ hϑx
    obtain ⟨i, hi, h1, h2⟩ := hϑσ x hxΩ
    rw [h2]
    -- In `W i` the supports of the two multiplicities differ by a null set.
    refine (hx i hi (h1 ▸ hϑx)).mono_ae ((W i).isOpen.mem_nhds hi) ?_
    filter_upwards [hnorm i] with y hy hyi h0 h0'
    exact h0 (by simpa [h0'] using hy hyi)
  · refine eq_of_forall_comp_monoCLM_eq hW fun i ↦ ?_
    rw [hT i, frameCurrent_comp_monoCLM (hWΩ i) hϑi' hσm hσo']
    refine frameCurrent_eq_of_ae (hθi i) (hτm i) (hτo' i) (hϑi i) hσm hσo' ?_
    filter_upwards [hagree i] with x hx hxi ω
    simpa only [formVectorPairing_frameDensity] using
      congrArg (formVectorPairing ω) (hx hxi).symm

/-- **Integer rectifiability is local.** A current on `Ω` is integer-rectifiable if every point of
`Ω` has an open neighbourhood in `Ω` on which its restriction is integer-rectifiable. -/
theorem IsIntegerRectifiable.of_forall_exists_comp_monoCLM
    {T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (h : ∀ x ∈ Ω, ∃ W : Opens V, x ∈ W ∧ W ≤ Ω ∧
      IsIntegerRectifiable (T ∘L (monoCLM ℝ : 𝓓^{n}(W, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _))) :
    IsIntegerRectifiable T := by
  choose! W hxW hWΩ hW using h
  -- Countably many of the neighbourhoods cover `Ω`.
  obtain ⟨s, hs, hsU⟩ := isOpen_iUnion_countable (fun x : Ω ↦ (W x : Set V)) fun x ↦ (W x).isOpen
  have : Countable s := hs.to_subtype
  refine .of_iSup_eq (W := fun x : s ↦ W x) (Opens.ext ?_) fun x ↦ hW x x.val.property
  rw [Opens.coe_iSup, iUnion_subtype, hsU]
  exact Subset.antisymm (iUnion_subset fun x ↦ hWΩ x x.property)
    fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩

/-- **Integer rectifiability is local.** A current on `Ω` is integer-rectifiable exactly when every
point of `Ω` has an open neighbourhood in `Ω` on which its restriction is integer-rectifiable. -/
theorem isIntegerRectifiable_iff_forall_exists_comp_monoCLM
    {T : 𝓓^{n}(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} :
    IsIntegerRectifiable T ↔ ∀ x ∈ Ω, ∃ W : Opens V, x ∈ W ∧ W ≤ Ω ∧
      IsIntegerRectifiable (T ∘L (monoCLM ℝ : 𝓓^{n}(W, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) :=
  ⟨fun hT _ hx ↦ ⟨Ω, hx, le_rfl, hT.comp_monoCLM le_rfl⟩, .of_forall_exists_comp_monoCLM⟩

end Distribution
