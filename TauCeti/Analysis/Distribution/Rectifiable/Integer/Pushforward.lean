/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.TestFunction.Pullback
import Mathlib.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Local
import TauCeti.Analysis.Distribution.Rectifiable.Integer.Parametrized
import TauCeti.Analysis.Distribution.Rectifiable.OrientedPatch
import TauCeti.Analysis.InnerProductSpace.NormDet.Basic

/-!
# Pushforward of integer-rectifiable currents along smooth proper maps

Let `Φ` be smooth on the open set `Ω ⊆ V` and proper from `Ω` to the open set `Ω' ⊆ W`, where `V`
and `W` are finite-dimensional inner product spaces of any dimensions. If `T` is an
integer-rectifiable current on `Ω`, its pushforward `Φ_# T = T ∘ Φ^*` is an integer-rectifiable
current on `Ω'` (`Distribution.IsIntegerRectifiable.comp_pullbackCLM`). The map `Φ` need not be
injective or an immersion: where several sheets of `T` are mapped to the same place their
multiplicities add up with signs, and where `Φ` drops the rank of the tangent plane the pushforward
vanishes.

When `T` has finite mass and `DΦ` is bounded, `T` is a countable sum of bi-Lipschitz patches with
integer multiplicities, whose compositions with `Φ` parametrize `Φ_# T` with finite total Jacobian
mass. The general case follows because integer rectifiability is local on `Ω'`.

In particular integer rectifiability does not depend on the smooth coordinates used.

## Main results

* `Distribution.IsIntegerRectifiable.comp_pullbackCLM`: the pushforward of an integer-rectifiable
  current along a smooth proper map is integer-rectifiable.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.28 and §4.1.30 (images of rectifiable currents).
* L. Simon, *Introduction to Geometric Measure Theory*, Chapter 6, §3.
-/

public section

open Filter Function Metric MeasureTheory Set TauCeti TopologicalSpace TestFunction
open scoped Distributions ENNReal NNReal Topology

namespace Distribution

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] {Ω : Opens V} {Ω' : Opens W} {k : ℕ}
  {Φ : V → W} {hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω}
  {hΦp : ∀ K : Set W, IsCompact K → K ⊆ Ω' → IsCompact ((Ω : Set V) ∩ Φ ⁻¹' K)}

/-- The pushforward of an integer-rectifiable current of finite mass along a smooth proper map with
bounded derivative is integer-rectifiable. -/
private theorem IsIntegerRectifiable.comp_pullbackCLM_of_mass_ne_top
    {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ} (hT : IsIntegerRectifiable T) (hTm : mass T ≠ ∞)
    {C : ℝ} (hC : ∀ x ∈ Ω, ‖fderiv ℝ Φ x‖ ≤ C) :
    IsIntegerRectifiable
      (T ∘L (pullbackCLM Φ hΦ hΦp : 𝓓(Ω', W [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) := by
  obtain ⟨B, f, m, hB, hm, hf, -, hmaps, hmass, hsum⟩ :=
    hT.exists_hasSum_bilipschitz_patch_integrals
  have hΦd {x : V} (hx : x ∈ Ω) : DifferentiableAt ℝ Φ x :=
    (hΦ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hfd (i : ℕ) : ∀ᵐ u ∂volume.restrict (B i), f i u ∈ Ω ∧ DifferentiableAt ℝ (f i) u := by
    obtain ⟨K, L, hK, -⟩ := hf i
    filter_upwards [ae_restrict_mem (hB i), ae_restrict_of_ae hK.ae_differentiableAt] with u hu hd
    exact ⟨(hmaps i hu).1, hd⟩
  refine .of_hasSum_integral (B := B) (m := m) (g := fun i ↦ Φ ∘ f i) hB hm
    (fun i ↦ (hfd i).mono fun u hu ↦ (hΦd hu.1).comp u hu.2) ?_ fun ω ↦ ?_
  · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C ^ k)) hTm) ?_
    rw [hmass, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ((hfd i).mono fun u hu ↦ ?_)
    have h : (fderiv ℝ (Φ ∘ f i) u).normDet ≤ C ^ k * (fderiv ℝ (f i) u).normDet := by
      rw [fderiv_comp u (hΦd hu.1) hu.2]
      simpa using LinearMap.normDet_comp_le_of_norm_le (fderiv ℝ (f i) u).toLinearMap
        (fderiv ℝ Φ (f i u)) (hC _ hu.1)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC _ hu.1)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hC0 k)]
    gcongr
  · refine (hsum (pullbackCLM Φ hΦ hΦp ω)).congr_fun fun i ↦ ?_
    refine integral_congr_ae ((hfd i).mono fun u hu ↦ ?_)
    dsimp only
    rw [pullbackCLM_apply_of_mem _ hu.1, fderiv_comp u (hΦd hu.1) hu.2]
    simp [Function.comp_def]

/-- **The pushforward of an integer-rectifiable current is integer-rectifiable.** For `Φ` smooth on
`Ω` and proper from `Ω` to `Ω'`, and `T` integer-rectifiable on `Ω`, the current `Φ_# T = T ∘ Φ^*`
is integer-rectifiable on `Ω'`. -/
theorem IsIntegerRectifiable.comp_pullbackCLM {T : 𝓓(Ω, V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ}
    (hT : IsIntegerRectifiable T) :
    IsIntegerRectifiable
      (T ∘L (pullbackCLM Φ hΦ hΦp : 𝓓(Ω', W [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) := by
  refine .of_forall_exists_comp_monoCLM fun y hy ↦ ?_
  -- Over a relatively compact neighbourhood `N` of `y` only a relatively compact part `U` of `Ω`
  -- is seen, on which the mass is finite and the derivative of `Φ` bounded.
  obtain ⟨N, hN, hyN, hNΩ, hNc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := y)) Ω'.isOpen (singleton_subset_iff.2 hy)
  obtain ⟨U, hU, hCU, hUΩ, hUc⟩ := exists_open_between_and_isCompact_closure
    (hΦp _ hNc hNΩ) Ω.isOpen inter_subset_left
  let N' : Opens W := ⟨N, hN⟩
  let U' : Opens V := ⟨U, hU⟩
  have hNΩ' : N' ≤ Ω' := subset_closure.trans hNΩ
  have hUΩ' : U' ≤ Ω := subset_closure.trans hUΩ
  have hcap {K : Set W} (hK : K ⊆ N') : (U : Set V) ∩ Φ ⁻¹' K = (Ω : Set V) ∩ Φ ⁻¹' K :=
    Subset.antisymm (inter_subset_inter_left _ hUΩ') fun x hx ↦
      ⟨hCU ⟨hx.1, subset_closure (hK hx.2)⟩, hx.2⟩
  have hp (K : Set W) (hK : IsCompact K) (hKN : K ⊆ N') : IsCompact ((U' : Set V) ∩ Φ ⁻¹' K) := by
    have := hΦp K hK (hKN.trans hNΩ')
    rwa [← hcap hKN] at this
  obtain ⟨C, hC⟩ := hUc.exists_bound_of_continuousOn
    ((hΦ.continuousOn_fderiv_of_isOpen Ω.isOpen (by simp)).mono hUΩ)
  refine ⟨N', singleton_subset_iff.1 hyN, hNΩ', ?_⟩
  have heq : (T ∘L (pullbackCLM Φ hΦ hΦp : 𝓓(Ω', W [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ∘L
      (monoCLM ℝ : 𝓓(N', W [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _) =
      (T ∘L (monoCLM ℝ : 𝓓(U', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) ∘L
        pullbackCLM Φ (hΦ.mono hUΩ') hp := by
    ext ω
    simp only [ContinuousLinearMap.comp_apply]
    congr 1
    ext x : 1
    by_cases hx : x ∈ U'
    · simp [hx, hUΩ' hx, hUΩ', hNΩ']
    · -- Off `U` the point is not in `Ω` or is mapped outside `N`.
      have h0 : (monoCLM ℝ ω : 𝓓(Ω', W [⋀^Fin k]→L[ℝ] ℝ)) (Φ x) = 0 ∨ x ∉ Ω := by
        by_contra! h
        refine hx (hCU ⟨h.2, subset_closure (ω.tsupport_subset (subset_tsupport _ ?_))⟩)
        simpa [hNΩ'] using h.1
      rcases h0 with h0 | h0
      · by_cases hxΩ : x ∈ Ω
        · rw [pullbackCLM_apply_of_mem _ hxΩ, h0]
          ext v
          simp [hx, hUΩ']
        · simp [hx, hxΩ, hUΩ']
      · simp [hx, h0, hUΩ']
  rw [heq]
  refine (hT.comp_monoCLM hUΩ').comp_pullbackCLM_of_mass_ne_top ?_ fun x hx ↦
    hC x (subset_closure hx)
  have hmass : mass (T ∘L (monoCLM ℝ : 𝓓(U', V [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] _)) = localMass T U :=
    mass_comp_monoCLM hUΩ'
  rw [hmass]
  exact ne_top_of_le_ne_top ((hasLocallyFiniteMass_iff_localMass_ne_top T).1
    hT.hasLocallyFiniteMass _ hUc hUΩ) (localMass_mono subset_closure)

end Distribution
