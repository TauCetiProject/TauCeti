/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Positive
import TauCeti.Geometry.Symplectic.Floer.Compactness.Manifold
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pullback

/-!
# Floer cylinders breaking off along the input end of the left capping family

The pair-of-pants product is unital on the left because gluing the negative PSS plane of `H_0`
into the input end at `0` of the pair of pants `S = ℂ ∖ {0, 1}` gives a cylinder whose counts
compare with continuation maps. The comparison runs along the input-exchange family capped at `0`:
the data `K_{L,c} = TauCeti.Floer.cappedExchangePerturbation H L c`, `0 ≤ c ≤ 1`, with neck length
`L > 2`, on the capped domain `S₁ = ℂ ∖ {1}`. This domain has two ends, the input end at `1` and
the output end recentred at `c`. Beyond the height `L` of the input end at `1`, every member of the
family is the cylindrical datum `H_1(t) dt`, whatever `L` and `c`
(`TauCeti.Floer.cappedExchangePerturbation_eq_smul_endAngularForm`). Solutions of the family with
bounded energy converge off finitely many bubbling points to a solution with an asymptotic orbit at
each end (`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Compactness.LeftCapping.LimitOrbit`).
Energy may also escape along an end, where a Floer cylinder breaks off. This file finds it along
the input end at `1`.

Read the input end at `1` in its end chart `φ_1(s, t)` (`TauCeti.Floer.endChart`), in which
`s → ∞` along the end. Its whole image lies in `S₁`, since the chart never takes the value `1` of
the centre of the end (`TauCeti.Floer.equivRealProdCLM_symm_endChart_ne_endCenter`). So the reading
`wₖ = uₖ ∘ φ_1` of a smooth solution `uₖ` on `S₁` is smooth on the whole cylinder, of period one
in `t`. Beyond the height `max T₀ Λ`, where `Lₖ ≤ Λ` and the structures are end structures `J_1(t)`
beyond `T₀`, the reading solves the Floer equation of the cylindrical datum `H_1(t) dt` for the
structures `J_1(t)`, and its energy over the half-strip beyond that height is at most the energy
of `uₖ`. On this end of sign `+1` the positive end chart `φ'_1` is `φ_1`, so these are, in the
namespace `TauCeti.SmoothTwoForm`, `isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart`
and `setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen`. These are the
hypotheses of the breaking of Floer half-cylinders,
`TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Breaking`, which then applies to the readings, with
a threshold `δ` that depends only on the end data, not on the neck lengths or the parameters.

## Main results

Both in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange`:
  for smooth solutions of the left capping family with neck lengths `2 < Lₖ ≤ Λ`, parameters
  `0 ≤ cₖ ≤ 1` and energy at most `E₀`, and heights `Rₖ → ∞`, a subsequence of the translated
  readings `uₖ(φ_1(z + (Rₖ, 0)))` converges in `C¹`, off the translates `Z + (0, n)` of a finite set
  `Z` of the strip with `#Z * δ ≤ E₀`, to a `C¹` Floer cylinder of `H_1(t) dt` and `J_1(t)` of
  energy at most `E₀`.
* `exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange`:
  when moreover the one-periodic orbits of `H_1` are nondegenerate, the limit cylinder runs from an
  orbit `x₋` at `s → -∞` to an orbit `x₊` at `s → ∞`.

The output end recentred at `c` is not treated here: its reading in the end chart meets the
puncture `1` for small `s`, so it is smooth only on a half-cylinder.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on Floer breaking at the ends.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6
  (bubbling off finitely many points).
-/

public section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {ω : SmoothTwoForm I M} {H : Puncture → ℝ → M → ℝ} {e : M → F}
  {Jq : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}

omit [TopologicalSpace M] [CompactSpace M] in
/-- Beyond the height `max T₀ Λ ≥ L` of the input end at `1`, every member `K_{L,c}`, `L > 2`,
`0 ≤ c ≤ 1`, of the left capping family is the cylindrical datum `H_1(t) dt`. -/
private theorem cappedExchangePerturbation_eq_smul_endAngularForm_one {Λ T₀ L c : ℝ} (hL : 2 < L)
    (hLΛ : L ≤ Λ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (w : ℂ) (x : M)
    (hw : max T₀ Λ ≤ one.endSign * (one.endCoord w).re) :
    cappedExchangePerturbation H L c w x = H one (one.endCoord w).im x • one.endAngularForm w := by
  rw [cappedExchangePerturbation_eq_smul_endAngularForm hL hc₀ hc₁ (by decide)
    ((hLΛ.trans (le_max_right T₀ Λ)).trans hw) x, update_of_ne (by decide)]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] in
/-- **The input end of a solution of the left capping family solves the Floer equation of a
half-cylinder.** Let `u` be a `C¹` solution on the capped domain `S₁ = ℂ ∖ {1}` of the Floer
equation of the datum `K_{L,c}`, `2 < L ≤ Λ`, `0 ≤ c ≤ 1`, for structures `J` which on the input end
at `1` beyond `T₀` are end structures `J_1(t)`. Then its reading `u ∘ φ_1` in the end chart solves
the Floer equation of the cylindrical datum `H_1(t) dt` and the structures `J_1(t)` beyond the
height `max T₀ Λ`. -/
private theorem floer_comp_endChart_one_cappedExchange (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H one))) {Λ T₀ L c : ℝ} (hL : 2 < L)
    (hLΛ : L ≤ Λ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart one (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    (z : ℝ × ℝ) (hz : max T₀ Λ ≤ z.1) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq z.2 (u (endChart one z)))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) (u ∘ endChart one) z).toLinearMap := by
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H one t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  -- The end chart of the end at `1` never takes the value `1`, so it maps into `S₁`.
  have hS : equivRealProdCLM.symm (endChart one z) ≠ 1 := by
    simpa only [endCenter_one] using equivRealProdCLM_symm_endChart_ne_endCenter one z
  -- The end at `1` has sign `+1`: its positive end chart and Hamiltonian are `φ_1` and `H_1`.
  have hφ : positiveEndChart one = endChart one :=
    funext fun z ↦ by rw [positiveEndChart_apply, endSign_one, one_smul]
  have hJz : J (endChart one z) = Jq z.2 := funext fun x ↦
    hJe z.1 z.2 x ((le_max_left T₀ Λ).trans hz)
  have hU : IsOpen {z : ℝ × ℝ | equivRealProdCLM.symm z ≠ 1} :=
    isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const
  have h := isComplexLinearMap_perturbedMFDeriv_comp_positiveEndChart
    (cappedExchangePerturbation_eq_smul_endAngularForm_one hL hLΛ hc₀ hc₁) hH hHd hz
    ((hu.contMDiffAt (hU.mem_nhds (hφ ▸ hS))).mdifferentiableAt one_ne_zero) (hfl _ (hφ ▸ hS))
  rwa [hφ, hJz, positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at h

omit [I.Boundaryless] [CompactSpace M] in
/-- **The energy of the input end of a solution of the left capping family.** Let `u` be a `C¹`
solution on the capped domain `S₁ = ℂ ∖ {1}` of the Floer equation of the datum `K_{L,c}`,
`2 < L ≤ Λ`, `0 ≤ c ≤ 1`, for structures `J` which on the input end at `1` beyond `T₀` are end
structures `J_1(t)` tamed by `ω`, with energy at most `E₀ ≥ 0`. Then the energy density of its
reading `u ∘ φ_1` in the end chart, for the datum `H_1(t) dt`, is integrable over the half-strip
`[max T₀ Λ + 1, ∞) × [0, 1)`, with integral at most `E₀`. -/
private theorem integrableOn_and_setIntegral_le_comp_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H one)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {Λ T₀ L c : ℝ} (hL : 2 < L)
    (hLΛ : L ≤ Λ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ s t x, T₀ ≤ s → J (endChart one (s, t)) x = Jq t x) {u : ℝ × ℝ → M}
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I)
          u z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (equivRealProdCLM.symm z) x Complex.I) u z) ≤
        ENNReal.ofReal E₀) :
    IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) (u ∘ endChart one))
        (Ici (max T₀ Λ + 1) ×ˢ Ico 0 1) ∧
      ∫ z in Ici (max T₀ Λ + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ H one w.2) (u ∘ endChart one) z ≤ E₀ := by
  set a := max T₀ Λ
  have hHd (t : ℝ) : MDifferentiable I 𝓘(ℝ) (H one t) :=
    (hHs.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable one_ne_zero
  have hne (z : ℝ × ℝ) : equivRealProdCLM.symm (endChart one z) ≠ 1 := by
    simpa only [endCenter_one] using equivRealProdCLM_symm_endChart_ne_endCenter one z
  have hφ : positiveEndChart one = endChart one :=
    funext fun z ↦ by rw [positiveEndChart_apply, endSign_one, one_smul]
  -- The energy over the open half-band `(a, ∞) × (0, 1)` is at most that of `u`.
  have hΩ : IsOpen (Ioi a ×ˢ Ioo (0 : ℝ) 1) := isOpen_Ioi.prod isOpen_Ioo
  have hlin := (setLIntegral_floerEnergyDensity_comp_positiveEndChart_le_of_subset_of_isOpen one
    (cappedExchangePerturbation_eq_smul_endAngularForm_one hL hLΛ hc₀ hc₁) hH hHd
    (isOpen_ne_fun equivRealProdCLM.symm.continuous continuous_const)
    (hu.mdifferentiableOn one_ne_zero) le_rfl (fun ζ _ ↦ hφ ▸ hne ζ) hΩ.measurableSet (t₀ := 0)
    (by rw [zero_add])).trans hE
  rw [hφ, positiveEndHamiltonian_of_endSign_eq_one H endSign_one] at hlin
  have hnn (z : ℝ × ℝ) (hz : z ∈ Ioi a ×ˢ Ioo (0 : ℝ) 1) := floerEnergyDensity_nonneg hω
    (hJqt _ _) (floer_comp_endChart_one_cappedExchange hH hHs hL hLΛ hc₀ hc₁ hJe hu hfl z hz.1.le)
  -- The vector fields of the data `0` and `H_1(t) dt` are continuous.
  have hX₀ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun (_ : ℝ × ℝ) (_ : M) ↦ (0 : ℝ)) := contMDiff_const
  have hX₁ : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (0 + 1)
      (uncurry fun w : ℝ × ℝ ↦ H one w.2) := by
    rw [zero_add]
    exact hHs.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨hint, hle⟩ := ω.integrableOn_and_setIntegral_floerEnergyDensity_le hΩ subset_rfl
    (hu.comp_contMDiff (contDiff_endChart one 1).contMDiff hne).contMDiffOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₀).continuous.continuousOn
    (hω.contMDiff_hamiltonianVectorField_uncurry (n := 0) (by simp) hX₁).continuous.continuousOn
    hnn hE0 hlin
  -- The half-strip `[a + 1, ∞) × [0, 1)` lies in the half-band up to a null set.
  have hsub : Ici (a + 1) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ioi a ×ˢ Ioo (0 : ℝ) 1 := by
    have h : Ici (a + 1) ×ˢ Ico (0 : ℝ) 1 ≤ᵐ[volume] Ioi a ×ˢ Ico (0 : ℝ) 1 :=
      Eventually.of_forall fun y (hy : y ∈ Ici (a + 1) ×ˢ Ico (0 : ℝ) 1) ↦
        ⟨mem_Ioi.2 (by linarith [mem_Ici.1 hy.1]), hy.2⟩
    exact h.trans (Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ico.symm).subset
  exact ⟨hint.mono_set_ae hsub,
    (setIntegral_mono_set hint ((ae_restrict_iff' hΩ.measurableSet).2 (ae_of_all _ hnn))
      hsub).trans hle⟩

omit [I.Boundaryless] [CompactSpace M] in
/-- **The input ends of a family of solutions of the left capping family are Floer
half-cylinders.** For smooth solutions `uₖ` on `S₁ = ℂ ∖ {1}` of the Floer equations of the data
`K_{Lₖ,cₖ}`, `2 < Lₖ ≤ Λ`, `0 ≤ cₖ ≤ 1`, for structures `Jₖ` which on the input end at `1` beyond
`T₀` are end structures `J_1(t)` tamed by `ω`, with energy at most `E₀ ≥ 0`, the readings
`uₖ ∘ φ_1` in the end chart are smooth, of period one in `t`, solve the Floer equation of
`H_1(t) dt` and `J_1(t)` beyond the height `max T₀ Λ + 1`, and have integrable energy density over
the half-strip beyond that height, with integral at most `E₀`. These are the hypotheses of the
breaking of Floer half-cylinders. -/
private theorem halfCylinder_comp_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H one)))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) {Λ T₀ : ℝ} {L c : ℕ → ℝ}
    (hL2 : ∀ k, 2 < L k) (hLΛ : ∀ k, L k ≤ Λ) (hc₀ : ∀ k, 0 ≤ c k) (hc₁ : ∀ k, c k ≤ 1)
    {J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)}
    (hJe : ∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x)
    {u : ℕ → ℝ × ℝ → M}
    (hu : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1})
    (hfl : ∀ k z, equivRealProdCLM.symm z ≠ 1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
        (ω.perturbedMFDeriv
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
            Complex.I) (u k) z).toLinearMap)
    {E₀ : ℝ} (hE0 : 0 ≤ E₀)
    (hE : ∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x Complex.I)
      (u k) z) ≤ ENNReal.ofReal E₀) :
    (∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k ∘ endChart one)) ∧
      (∀ k s t, (u k ∘ endChart one) (s, t + 1) = (u k ∘ endChart one) (s, t)) ∧
      (∀ k z, max T₀ Λ + 1 ≤ z.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (Jq z.2 ((u k ∘ endChart one) z))
        (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2)
          (u k ∘ endChart one) z).toLinearMap) ∧
      (∀ k, IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2)
        (u k ∘ endChart one)) (Ici (max T₀ Λ + 1) ×ˢ Ico 0 1)) ∧
      ∀ k, ∫ z in Ici (max T₀ Λ + 1) ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w ↦ H one w.2) (u k ∘ endChart one) z ≤ E₀ := by
  have hend (k : ℕ) := integrableOn_and_setIntegral_le_comp_endChart_one_cappedExchange
    hω hH hHs hJqt (hL2 k) (hLΛ k) (hc₀ k) (hc₁ k) (hJe k) ((hu k).of_le (by norm_num)) (hfl k)
    hE0 (hE k)
  -- The end chart of the end at `1` never takes the value `1`, so it maps into `S₁`.
  have hne (z : ℝ × ℝ) : equivRealProdCLM.symm (endChart one z) ≠ 1 := by
    simpa only [endCenter_one] using equivRealProdCLM_symm_endChart_ne_endCenter one z
  exact ⟨fun k ↦ (hu k).comp_contMDiff (contDiff_endChart one _).contMDiff hne,
    fun k s t ↦ by simp only [comp_apply, endChart_add_one],
    fun k z hz ↦ floer_comp_endChart_one_cappedExchange hH hHs (hL2 k) (hLΛ k) (hc₀ k) (hc₁ k)
      (hJe k) ((hu k).of_le (by norm_num)) (hfl k) z (by linarith),
    fun k ↦ (hend k).1, fun k ↦ (hend k).2⟩

/-- **The translated input ends of solutions of the left capping family in a closed manifold
converge in `C¹` to a Floer cylinder of finite energy.** Let `ω` be a nondegenerate two-form on a
closed manifold `M`, let `H` be Hamiltonians with `H_1` of period one and `C³`, and let `K_{L,c}`
be the member `c` of the input-exchange family capped at `0`, with neck length `L`, on the capped
domain `S₁ = ℂ ∖ {1}`. Let `J_1(t)` be end structures on the tangent spaces of `M`, of period one,
tamed by `ω` and `C²` in the charts of `M`, and let `e : M → F` be an injective `C¹` map into a
normed space, such as the Whitney embedding. There is a threshold `δ > 0` with the following
property. Let `uₖ` be smooth maps on `S₁` solving the Floer equation of `K_{Lₖ,cₖ}` there for
structures `Jₖ`, with `2 < Lₖ ≤ Λ` and `0 ≤ cₖ ≤ 1`, where beyond the height `T₀` of the input end
at `1` the structures `Jₖ` are the end structures `J_1(t)`, and with energy over `S₁` at most
`E₀ ≥ 0`. Let `Rₖ → ∞` be heights. Then there are a subsequence `φ`, a finite set `Z` in the strip
`ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map `v` of period one in `t` such that, along `φ`, for the
translated ends `vₖ(z) = uₖ(φ_1(z + (Rₖ, 0)))` in the end chart and writing `G` for the complement
of the translates `Z + (0, n)` of `Z`,

* every disc about a point of `Z` eventually carries energy at least `δ` for the datum
  `H_1(t) dt`;
* `v` is `C¹` on `G`, and the translated ends converge to `v` on `G`, locally uniformly after
  applying `e` and pointwise in `M`;
* the convergence holds in `C¹`: for every `α ∈ M`, the derivatives of the coordinate expressions
  `extChartAt I α ∘ v_{φ n}` converge to the derivative of `extChartAt I α ∘ v` locally uniformly
  on the open set of points of `G` at which `v` lies in the source of the chart at `α`;
* `v` solves the Floer equation `∂ₛv + J_1(t, v) (∂ₜv - X_{H_1(t)}(v)) = 0` on `G`;
* the energy density of `v` is integrable over the strip, with integral at most `E₀`. -/
theorem
    exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange
    (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 3 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 2 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ > 0, ∀ ⦃Λ T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 < L k) → (∀ k, L k ≤ Λ) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, δ ≤ ∫ y in ball z ε, ω.floerEnergyDensity
          (fun _ _ ↦ 0) (fun w ↦ H one w.2)
          (fun w ↦ u (φ n) (endChart one (w + (R (φ n), 0)))) y) ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart one (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ z ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          Tendsto (fun n ↦ u (φ n) (endChart one (z + (R (φ n), 0)))) atTop (𝓝 (v z))) ∧
        (∀ α, TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (extChartAt I α ∘
            fun w ↦ u (φ n) (endChart one (w + (R (φ n), 0)))))
          (fderiv ℝ (extChartAt I α ∘ v)) atTop
          ({y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∩ v ⁻¹' (extChartAt I α).source)) ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y ≤
          E₀ := by
  -- Breaking of Floer half-cylinders for the data `H_1(t) dt` and `J_1(t)` of the end at `1`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_add_Ici
    hω hHs hH hJq hJqt hJqp he he_inj
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ Λ + 1`.
  obtain ⟨hs, hp, hfl', hint, hle⟩ := halfCylinder_comp_endChart_one_cappedExchange hω hH
    (hHs.of_le (by norm_num)) hJqt hL2 hLΛ hc₀ hc₁ hJe hu hfl hE0 hE
  exact h1 hR hs hp hfl' hint hle

/-- **The translated input ends of solutions of the left capping family in a closed manifold
converge to a Floer cylinder between two orbits.** Under the hypotheses of
`exists_pos_forall_tendstoLocallyUniformlyOn_fderiv_off_translates_endChart_one_cappedExchange`,
let moreover `H_1` be `C⁴`, the end structures `J_1(t)` be `C³` in the charts of `M`, `e` have
injective differential into a finite-dimensional space, and let every one-periodic orbit of `H_1`
be nondegenerate. There is a threshold `δ > 0` with the following property. Let `uₖ` be smooth
solutions on the capped domain `S₁ = ℂ ∖ {1}` of the Floer equation of `K_{Lₖ,cₖ}` for structures
`Jₖ`, with `2 < Lₖ ≤ Λ` and `0 ≤ cₖ ≤ 1`, equal to `J_1(t)` beyond the height `T₀` of the input
end at `1`, and with energy over `S₁` at most `E₀ ≥ 0`, and let `Rₖ → ∞` be heights. Then there
are a subsequence `φ`, a finite set `Z` in the strip `ℝ × [0, 1)` with `#Z * δ ≤ E₀`, and a map
`v` of period one in `t`, `C¹` off the translates `Z + (0, n)` of `Z` and solving there the Floer
equation of `H_1(t) dt` and `J_1(t)`, whose energy density is integrable over the strip with
integral at most `E₀`, such that the translated ends `u_{φ n}(φ_1(z + (R_{φ n}, 0)))` converge to
`v` off the translates of `Z`, locally uniformly after applying `e`, and the loops of `v` converge
uniformly after applying `e`, and pointwise in `M`, to a one-periodic orbit `x₋` of `H_1` as
`s → -∞` and to a one-periodic orbit `x₊` of `H_1` as `s → ∞`. -/
theorem exists_pos_forall_exists_mem_periodicSolutions_off_translates_endChart_one_cappedExchange
    [FiniteDimensional ℝ F] (hω : ω.IsNondegenerate) (hH : Periodic (H one) 1)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 4 (uncurry (H one)))
    (hJq : ∀ α, ContDiffOn ℝ 3 (almostComplexInChartAt I α Jq) (univ ×ˢ (extChartAt I α).target))
    (hJqt : ∀ t x, (hω.symplecticFormAt x).Tames (Jq t x)) (hJqp : Periodic Jq 1)
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) (hde : ∀ x, Injective (mvfderiv I e x))
    (hnd : ∀ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
      IsNondegenerateFixedPt I
        (timeDependentFlowOf (fun t ↦ ω.hamiltonianVectorField (H one t)) 0 1) (x 0)) :
    ∃ δ > 0, ∀ ⦃Λ T₀ : ℝ⦄ ⦃L c : ℕ → ℝ⦄ ⦃u : ℕ → ℝ × ℝ → M⦄
      ⦃J : ℕ → ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)⦄ ⦃R : ℕ → ℝ⦄
      ⦃E₀ : ℝ⦄, (∀ k, 2 < L k) → (∀ k, L k ≤ Λ) → (∀ k, 0 ≤ c k) → (∀ k, c k ≤ 1) →
      (∀ k s t x, T₀ ≤ s → J k (endChart one (s, t)) x = Jq t x) →
      Tendsto R atTop atTop →
      (∀ k, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) (u k) {z | equivRealProdCLM.symm z ≠ 1}) →
      (∀ k z, equivRealProdCLM.symm z ≠ 1 →
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J k z (u k z))
          (ω.perturbedMFDeriv
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
            (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
              Complex.I) (u k) z).toLinearMap) →
      0 ≤ E₀ →
      (∀ k, ∫⁻ z in {z | equivRealProdCLM.symm z ≠ 1}, ENNReal.ofReal (ω.floerEnergyDensity
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H (L k) (c k) (equivRealProdCLM.symm z) x
          Complex.I) (u k) z) ≤ ENNReal.ofReal E₀) →
      ∃ (φ : ℕ → ℕ) (Z : Finset (ℝ × ℝ)) (v : ℝ × ℝ → M), StrictMono φ ∧
        (Z : Set (ℝ × ℝ)) ⊆ univ ×ˢ Ico 0 1 ∧ Z.card * δ ≤ E₀ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 v {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ s t, v (s, t + 1) = v (s, t)) ∧
        TendstoLocallyUniformlyOn
          (fun n w ↦ e (u (φ n) (endChart one (w + (R (φ n), 0))))) (e ∘ v) atTop
          {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z} ∧
        (∀ y ∈ {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z},
          IsComplexLinearMap (AlmostComplexStructure.product ℝ) (Jq y.2 (v y))
            (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y).toLinearMap) ∧
        IntegrableOn (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v)
          (univ ×ˢ Ico 0 1) ∧
        ∫ y in univ ×ˢ Ico 0 1, ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H one w.2) v y ≤
          E₀ ∧
        (∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atBot ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atBot (𝓝 (x t))) ∧
        ∃ x ∈ periodicSolutions (fun t ↦ ω.hamiltonianVectorField (H one t)) 1,
          TendstoUniformly (fun s t ↦ e (v (s, t))) (e ∘ x) atTop ∧
            ∀ t, Tendsto (fun s ↦ v (s, t)) atTop (𝓝 (x t)) := by
  -- Breaking of Floer half-cylinders for the data `H_1(t) dt` and `J_1(t)` of the end at `1`.
  obtain ⟨δ, hδ, h1⟩ := exists_pos_forall_exists_mem_periodicSolutions_off_translates_add_Ici
    hω hHs hH hJq hJqt hJqp he he_inj hde hnd
  refine ⟨δ, hδ, fun Λ T₀ L c u J R E₀ hL2 hLΛ hc₀ hc₁ hJe hR hu hfl hE0 hE ↦ ?_⟩
  -- The readings are half-cylinders of these data beyond `max T₀ Λ + 1`.
  obtain ⟨hs, hp, hfl', hint, hle⟩ := halfCylinder_comp_endChart_one_cappedExchange hω hH
    (hHs.of_le (by norm_num)) hJqt hL2 hLΛ hc₀ hc₁ hJe hu hfl hE0 hE
  exact h1 hR hs hp hfl' hint hle

end TauCeti.SmoothTwoForm.IsNondegenerate
