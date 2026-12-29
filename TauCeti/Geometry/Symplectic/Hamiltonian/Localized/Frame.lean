/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Manifold
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Normed.Operator.FiniteDimensional
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Topology.VectorBundle.Tendsto

/-!
# Localized Hamiltonian variations along a map into a manifold, read in a frame

Let `u : P → M` be a map from a finite-dimensional parameter space into a manifold with a
nondegenerate two-form `σ`, and let `Φ z : F → T_{u z} M`, `z ∈ Ω`, be a continuous frame along `u`
over an open set `Ω`. A Hamiltonian `K : P → M → ℝ` depending on the parameter gives the field
`z ↦ X_{K z}(u z)` along `u`, which the frame reads as a map from `Ω` to the fixed vector space `F`.
This is how a variation of the Hamiltonian perturbation enters a linearized Floer operator read in a
frame.

* The Hamiltonian field of a jointly `C¹` family is continuous when read in the frame
  (`TauCeti.SmoothTwoForm.IsNondegenerate.continuousOn_inverse_apply_hamiltonianVectorField`).
* It is in every `Lᵖ` when the family has compact support over `Ω`
  (`TauCeti.SmoothTwoForm.IsNondegenerate.memLp_inverse_apply_hamiltonianVectorField`).
* The frame recovers the field from its reading at every point, also where it is not invertible,
  when the family is supported over `Ω`
  (`TauCeti.SmoothTwoForm.apply_inverse_hamiltonianVectorField_of_tsupport_subset`).
* These fields detect every locally integrable field `η` of covectors on `F`: if
  `∫ η z ((Φ z)⁻¹ X_{K z}(u z)) dμ = 0` for all smooth compactly supported `K` localized in a
  prescribed neighbourhood of the graph of `u` over `Ω`, then `η = 0` almost everywhere on `Ω`
  (`ae_eq_zero_of_forall_integral_apply_inverse_hamiltonianVectorField_eq_zero`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`).

The last statement is the counterpart in a manifold of
`TauCeti.SymplecticForm.ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero`. The
covector field is only locally integrable and the map and frame are only defined over `Ω`; for
covector fields that are continuous on the whole parameter space there is the pointwise statement
`TauCeti.SmoothTwoForm.IsNondegenerate.eq_zero_of_integral_apply_hamiltonianVectorField_eq_zero`.
No hypothesis is placed on `u` beyond the continuity implied by that of the frame; in particular
`u` may be constant.

**Proof.** In a vector space, every field along `u` is the Hamiltonian field of a localized family.
In a manifold one realizes the vectors `Φ z₀ (b i)` of a basis at one point `z₀`
(`TauCeti.SmoothTwoForm.exists_contMDiff_hamiltonianVectorField_eq`). The fields so obtained still
form a basis at the points near `z₀`, and multiplying the Hamiltonians by functions of the parameter
gives enough test fields for the fundamental lemma of the calculus of variations.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on
  localized Hamiltonian variations in the universal inhomogeneous Cauchy–Riemann operator.
-/

public section

open Set Topology Manifold MeasureTheory Bundle Filter
open scoped ContDiff ENNReal

namespace TauCeti.SmoothTwoForm

variable {E H M P F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **A frame recovers a localized Hamiltonian field from its reading.** Let the frame `Φ` along `u`
be invertible over `Ω`, and let the family `K` of Hamiltonians be supported over `Ω`. Then
`Φ z ((Φ z)⁻¹ X_{K z}(u z)) = X_{K z}(u z)` for every `z`: over `Ω` since `Φ z` is invertible, and
off `Ω` since both sides vanish there. -/
theorem apply_inverse_hamiltonianVectorField_of_tsupport_subset [TopologicalSpace P]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : SmoothTwoForm I M) {u : P → M} {Ω : Set P}
    {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)} (hΦi : ∀ z ∈ Ω, (Φ z).IsInvertible) {K : P → M → ℝ}
    (hKΩ : tsupport (Function.uncurry K) ⊆ Ω ×ˢ univ) (z : P) :
    Φ z ((Φ z).inverse (σ.hamiltonianVectorField (K z) (u z))) =
      σ.hamiltonianVectorField (K z) (u z) := by
  by_cases hz : z ∈ Ω
  · rw [(hΦi z hz).self_apply_inverse]
  · rw [σ.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hz (hKΩ h).1,
      map_zero, map_zero]

namespace IsNondegenerate

variable [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {σ : SmoothTwoForm I M} (hσ : σ.IsNondegenerate) {u : P → M} {Ω : Set P}
  {Φ : ∀ z, F →L[ℝ] TangentSpace I (u z)}
  (hΦ : ∀ v, ContinuousOn (fun z ↦ (⟨u z, Φ z v⟩ : TangentBundle I M)) Ω)
  (hΦi : ∀ z ∈ Ω, (Φ z).IsInvertible)

include hσ hΦ hΦi

/-- **Hamiltonian fields along a map are continuous in a frame.** Let `Φ` be a frame along `u` which
is continuous on `Ω` as a family of maps into the tangent bundle. For a jointly `C¹` family `K` of
Hamiltonians, the Hamiltonian vectors `X_{K z}(u z)`, read in the frame, depend continuously on
`z ∈ Ω`. -/
theorem continuousOn_inverse_apply_hamiltonianVectorField {K : P → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) 1 (Function.uncurry K)) :
    ContinuousOn (fun z ↦ (Φ z).inverse (σ.hamiltonianVectorField (K z) (u z))) Ω := by
  intro z hz
  have hu : ContinuousWithinAt u Ω z :=
    ((FiberBundle.continuous_proj E (TangentSpace I : M → Type _)).tendsto _).comp (hΦ 0 z hz)
  have hX := (hσ.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp)
    (hK.of_le (by simp))).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk hu)
  refine tendsto_of_tendsto_mk_apply (F := E) (hΦi z hz) (fun v ↦ hΦ v z hz) ?_
  rw [(hΦi z hz).self_apply_inverse]
  refine hX.tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact congrArg (TotalSpace.mk' E (u w)) ((hΦi w hw).self_apply_inverse _).symm

variable [MeasurableSpace P] [BorelSpace P] {μ : Measure P}

/-- **Localized Hamiltonian fields in a frame are in `Lᵖ`.** Let `Φ` be a frame along `u`,
continuous on a set `Ω` as a family of maps into the tangent bundle. For a jointly `C¹` family `K`
of Hamiltonians with compact support over `Ω`, the field `z ↦ X_{K z}(u z)`, read in the frame, is
in `Lᵖ` for every `p`: it is continuous on `Ω` and vanishes off a compact subset of `Ω`. -/
theorem memLp_inverse_apply_hamiltonianVectorField [IsFiniteMeasureOnCompacts μ]
    {K : P → M → ℝ} (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) 1 (Function.uncurry K))
    (hKc : HasCompactSupport (Function.uncurry K))
    (hKΩ : tsupport (Function.uncurry K) ⊆ Ω ×ˢ univ) (p : ℝ≥0∞) :
    MemLp (fun z ↦ (Φ z).inverse (σ.hamiltonianVectorField (K z) (u z))) p μ := by
  have hc := hσ.continuousOn_inverse_apply_hamiltonianVectorField hΦ hΦi hK
  refine hc.memLpLoc.memLp_of_forall_notMem_eq_zero
    (hKc.isCompact.image continuous_fst) (image_subset_iff.2 fun q hq ↦ (hKΩ hq).1) fun z hz ↦ ?_
  rw [σ.hamiltonianVectorField_eq_zero_of_notMem_tsupport_uncurry fun h ↦ hz ⟨_, h, rfl⟩, map_zero]

variable [FiniteDimensional ℝ P]

/-- A covector field which annihilates in integral the Hamiltonian fields of all families supported
in `W` annihilates each of them almost everywhere, since a family can be multiplied by functions of
the parameter. -/
private theorem ae_apply_inverse_hamiltonianVectorField_eq_zero (hΩ : IsOpen Ω)
    {W : Set (P × M)} {η : P → F →L[ℝ] ℝ} (hη : LocallyIntegrableOn η Ω μ)
    (h : ∀ K : P → M → ℝ, ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Function.uncurry K) →
      HasCompactSupport (Function.uncurry K) → tsupport (Function.uncurry K) ⊆ W →
        ∫ z, η z ((Φ z).inverse (σ.hamiltonianVectorField (K z) (u z))) ∂μ = 0)
    {K : P → M → ℝ} (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Function.uncurry K))
    (hKc : HasCompactSupport (Function.uncurry K)) (hKW : tsupport (Function.uncurry K) ⊆ W) :
    ∀ᵐ z ∂μ, z ∈ Ω → η z ((Φ z).inverse (σ.hamiltonianVectorField (K z) (u z))) = 0 := by
  have hc := hσ.continuousOn_inverse_apply_hamiltonianVectorField hΦ hΦi (hK.of_le (by simp))
  refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hη.clm_apply_continuousOn hΩ.isLocallyClosed hc) fun g hg _ _ ↦ ?_
  have hgK := h (fun z ↦ g z • K z) ((hg.contMDiff.comp contMDiff_fst).smul hK)
    hKc.smul_left ((tsupport_smul_subset_right (fun p : P × M ↦ g p.1) _).trans hKW)
  simpa only [hamiltonianVectorField_const_smul, map_smul] using hgK

variable [T2Space M]

/-- **Localized Hamiltonian variations detect covector fields in a frame along a map.** Let `Φ` be a
frame along `u`, continuous on an open set `Ω` as a family of maps into the tangent bundle, let `W`
be a neighbourhood of each point `(z, u z)` with `z ∈ Ω`, and let `η` be a locally integrable field
of covectors on `F` over `Ω`. If `∫ η z ((Φ z)⁻¹ X_{K z}(u z)) dμ = 0` for all smooth compactly
supported Hamiltonians `K` supported in `W`, then `η` vanishes almost everywhere on `Ω`. -/
theorem ae_eq_zero_of_forall_integral_apply_inverse_hamiltonianVectorField_eq_zero (hΩ : IsOpen Ω)
    {W : Set (P × M)} (hW : ∀ z ∈ Ω, W ∈ 𝓝 (z, u z)) {η : P → F →L[ℝ] ℝ}
    (hη : LocallyIntegrableOn η Ω μ)
    (h : ∀ K : P → M → ℝ, ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞ (Function.uncurry K) →
      HasCompactSupport (Function.uncurry K) → tsupport (Function.uncurry K) ⊆ W →
        ∫ z, η z ((Φ z).inverse (σ.hamiltonianVectorField (K z) (u z))) ∂μ = 0) :
    ∀ᵐ z ∂μ, z ∈ Ω → η z = 0 := by
  -- It suffices to show the vanishing near each point `z₀ ∈ Ω`.
  suffices hloc : ∀ z₀ ∈ Ω, ∃ N ∈ 𝓝 z₀, ∀ᵐ z ∂μ, z ∈ Ω → z ∈ N → η z = 0 by
    have hnull : μ {z | ¬(z ∈ Ω → η z = 0)} = 0 := measure_null_of_locally_null _ fun z₀ hz₀ ↦ by
      obtain ⟨N, hN, hNη⟩ := hloc z₀ (Classical.not_imp.1 hz₀).1
      refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN),
        measure_mono_null (fun z hz ↦ ?_) (ae_iff.1 hNη)⟩
      exact fun h' ↦ hz.1 fun hzΩ ↦ h' hzΩ hz.2
    exact ae_iff.2 hnull
  intro z₀ hz₀
  -- Hamiltonians realizing at `z₀` the vectors of the frame at a basis `b` of `F`.
  let b := Module.finBasis ℝ F
  choose K hK hKc hKW _ hKb using fun i ↦ exists_contMDiff_hamiltonianVectorField_eq
    (J := 𝓘(ℝ, P)) z₀ (u z₀) (hσ.isInvertible_flat _) (Φ z₀ (b i)) (hW z₀ hz₀)
  -- `L z` maps the basis to the fields of these Hamiltonians at `z`; it is invertible near `z₀`.
  let L (z : P) : F →L[ℝ] F := ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
    ((Φ z).inverse (σ.hamiltonianVectorField (K i z) (u z)))
  have hLb (z : P) (i) : L z (b i) = (Φ z).inverse (σ.hamiltonianVectorField (K i z) (u z)) := by
    simp [L, Finsupp.single_apply]
  have hL₀ : L z₀ = ContinuousLinearMap.id ℝ F := by
    refine ContinuousLinearMap.coe_injective (b.ext fun i ↦ ?_)
    simpa [hKb i] using (hLb z₀ i).trans (by rw [hKb i, (hΦi z₀ hz₀).inverse_apply_self])
  have hLc : ContinuousAt L z₀ := by
    refine ContinuousLinearMap.tendsto_pointwise_iff_tendsto_of_finiteDimensional.1 fun v ↦ ?_
    simp only [L, sum_apply, ContinuousLinearMap.smulRight_apply]
    exact tendsto_finsetSum _ fun i _ ↦ ((hσ.continuousOn_inverse_apply_hamiltonianVectorField hΦ
      hΦi ((hK i).of_le (by simp))).continuousAt (hΩ.mem_nhds hz₀)).const_smul _
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  have hLi : (L z₀).IsInvertible := hL₀ ▸ ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  refine ⟨{z | (L z).IsInvertible}, hLc.eventually hLi.eventually_nhds, ?_⟩
  filter_upwards [ae_all_iff.2 fun i ↦
    hσ.ae_apply_inverse_hamiltonianVectorField_eq_zero hΦ hΦi hΩ hη h (hK i) (hKc i) (hKW i)]
    with z hz hzΩ hzL
  have hηL : (η z).comp (L z) = 0 := ContinuousLinearMap.coe_injective (b.ext fun i ↦ by
    simpa [hLb] using hz i hzΩ)
  ext v
  obtain ⟨w, rfl⟩ := hzL.surjective v
  simpa using congrArg (· w) hηL

end IsNondegenerate

end TauCeti.SmoothTwoForm
