/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Compactness.Limit
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Compactness of Floer solutions in a symplectic vector space

Let `u_n` be solutions of the Floer equation `(du - X_K)^{0,1} = 0` on an open set `U ⊆ ℝ × ℝ`, for
domain-dependent data on a symplectic vector space `V`, with values in a compact set. If their
derivatives are bounded on every compact subset of `U`, uniformly in `n`, then by the Arzelà–Ascoli
theorem and elliptic regularity a subsequence converges in `C¹`, locally uniformly on `U`, to a
smooth solution, and the energy of the limit over every measurable `S ⊆ U` is at most the `liminf`
of the energies of the `u_n` over `S`.

A symplectic vector space contains no nonconstant pseudoholomorphic sphere of finite energy, so the
derivative bounds hold as soon as the energies of the `u_n` are bounded over every compact subset of
`U` (`TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling`): there are no bubbling points.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le`: solutions with values in a
  compact set and derivatives bounded on compact sets have a subsequence converging in `C¹`.
* In the same namespace,
  `exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le`: the same
  for solutions with locally bounded energy.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 4.6, on the absence of bubbling, and
  Appendix B.4, on elliptic bootstrapping.
-/

public section

open Filter Function MeasureTheory Set Topology

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Ks Kt : ℝ × ℝ → V → ℝ} {J : ℝ × ℝ → V → AlmostComplexStructure V} {U : Set (ℝ × ℝ)}

/-- **Floer solutions with bounded derivatives have a `C¹`-convergent subsequence.** Let the
perturbation `K_s ds + K_t dt` and `J(z, x)` be smooth on `U × V` for an open set `U ⊆ ℝ × ℝ`, and
let `K ⊆ V` be compact. Let `u_n` be `C¹` solutions of the Floer equation `(du - X_K)^{0,1} = 0` for
`J(z, u)` on `U`, with values in `K`, whose derivatives are bounded on every compact subset of `U`,
uniformly in `n`. Then a subsequence converges in `C¹`, locally uniformly on `U`, to a smooth
solution `v` with values in `K`. The energy of `v` over every measurable `S ⊆ U` is at most the
`liminf` of the energies of the subsequence over `S`. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le (ω : SymplecticForm V)
    {K : Set V} (hU : IsOpen U) (hK : IsCompact K)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) (U ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    {u : ℕ → ℝ × ℝ → V} (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hbd : ∀ C, IsCompact C → C ⊆ U → ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ MapsTo v U K ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ S ⊆ U, MeasurableSet S →
        ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤
          liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) z))
            atTop) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  have hle {n : ℕ} : ((n : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hW : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  -- By elliptic regularity `C¹` solutions are smooth.
  have hsm {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U)
      (hffl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (f z))
        (ω.perturbedFDeriv Ks Kt f z : ℝ × ℝ →ₗ[ℝ] V)) : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hU hW hJ (hKs.of_le (by simp))
      (hKt.of_le (by simp)) (fun _ hz ↦ ⟨hz, mem_univ _⟩) hf hffl
  -- By Arzelà–Ascoli a subsequence converges to a map `v` with values in `K`.
  obtain ⟨φ, hφ, v, -, hconv⟩ := exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    hU (equicontinuousOn_of_forall_isCompact_norm_fderiv_le hU
      (fun n ↦ (hu n).differentiableOn one_ne_zero) hbd) fun z hz ↦ ⟨K, hK, fun n ↦ huK n hz⟩
  have hvK : MapsTo v U K := fun z hz ↦
    hK.isClosed.mem_of_tendsto (hconv.tendsto_at hz) (.of_forall fun n ↦ huK (φ n) hz)
  -- The derivatives converge too, and the limit is a solution, smooth by elliptic regularity.
  obtain ⟨hv, hdconv, hvfl⟩ := ω.tendstoLocallyUniformlyOn_fderiv_of_floer hW
    (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2))) (hJ.of_le (hle (n := 1))) hU
    (fun z hz ↦ ⟨hz, mem_univ _⟩) (fun n ↦ hsm (hu (φ n)) (hfl (φ n))) (fun n ↦ hfl (φ n))
    (fun C hC hCU ↦ (hbd C hC hCU).imp fun M hM n ↦ hM (φ n)) fun z hz ↦ hconv.tendsto_at hz
  have hX := (ω.contDiffOn_uncurry_hamiltonianOneForm (n := 0) hW (hKs.of_le (hle (n := 1)))
    (hKt.of_le (hle (n := 1)))).continuousOn
  refine ⟨φ, v, hφ, hsm hv hvfl, hvK, hvfl, fun S hSU hS ↦ ?_, hconv, hdconv⟩
  -- The energy is lower semicontinuous.
  refine ω.setLIntegral_floerEnergyDensity_le_liminf hS (fun z hz ↦ ?_) (fun n ↦ ?_)
    (fun z hz ↦ hconv.tendsto_at (hSU hz)) fun z hz ↦ hdconv.tendsto_at (hSU hz)
  · exact (hX.continuousAt (hW.mem_nhds ⟨hSU hz, mem_univ _⟩)).comp
      (continuousAt_const.prodMk continuousAt_id)
  · exact (((ω.continuousOn_floerEnergyDensity hU (hu (φ n)) (hKs.of_le (hle (n := 1)))
      (hKt.of_le (hle (n := 1)))).aemeasurable hU.measurableSet).ennreal_ofReal).mono_set hSU

/-- **Compactness of Floer solutions in a symplectic vector space.** Let the perturbation
`K_s ds + K_t dt` and `J(z, x)` be smooth on `U × V` for an open set `U ⊆ ℝ × ℝ`, and let `K ⊆ V` be
compact, with `J(z, x)` tamed by `ω` for `z ∈ U` and `x ∈ K`. Let `u_n` be `C¹` solutions of the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on `U`, with values in `K`, whose energies over
every compact subset of `U` are bounded uniformly in `n`. Then a subsequence converges in `C¹`,
locally uniformly on `U`, to a smooth solution with values in `K`, whose energy over every
measurable `S ⊆ U` is at most the `liminf` of the energies of the subsequence over `S`: there are no
bubbling points. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le
    (ω : SymplecticForm V) {K : Set V} (hU : IsOpen U) (hK : IsCompact K)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) (U ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (htame : ∀ z ∈ U, ∀ x ∈ K, ω.Tames (J z x)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V))
    (hE : ∀ C ⊆ U, IsCompact C → ∃ E : ℝ, ∀ n,
      ∫⁻ z in C, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) z) ≤ ENNReal.ofReal E) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ MapsTo v U K ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      (∀ S ⊆ U, MeasurableSet S →
        ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤
          liminf (fun n ↦ ∫⁻ z in S, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u (φ n)) z))
            atTop) ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  have hle {n : ℕ} : ((n : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  refine ω.exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_norm_fderiv_le hU hK hKs hKt hJ hu huK
    hfl fun C hC hCU ↦ ?_
  -- The derivatives are bounded on `C`, as the energies are bounded on a compact neighbourhood `L`
  -- of `C` in `U`, and so on its interior.
  obtain ⟨L, hL, -, hCL, hLU⟩ := exists_compact_closed_between hC hU hCU
  obtain ⟨E, hE⟩ := hE L hLU hL
  have hLU' : interior L ×ˢ (univ : Set V) ⊆ U ×ˢ univ :=
    prod_mono (interior_subset.trans hLU) subset_rfl
  obtain ⟨M, hM⟩ :=
    ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le
      isOpen_interior hC hCL hK ((hKs.of_le (hle (n := 2))).mono hLU')
      ((hKt.of_le (hle (n := 2))).mono hLU') ((hJ.of_le (hle (n := 2))).mono hLU')
      (fun z hz ↦ htame z (hCU hz)) E
  refine ⟨M, fun n ↦ hM ?_ ((huK n).mono_left (interior_subset.trans hLU))
    (fun z hz ↦ hfl n z (hLU (interior_subset hz)))
    ((lintegral_mono_set interior_subset).trans (hE n))⟩
  exact (ω.contDiffOn_of_isComplexLinearMap_perturbedFDeriv hU (hU.prod isOpen_univ) hJ
    (hKs.of_le (by simp)) (hKt.of_le (by simp)) (fun _ hz ↦ ⟨hz, mem_univ _⟩) (hu n)
    (hfl n)).mono (interior_subset.trans hLU)

end TauCeti.SymplecticForm
