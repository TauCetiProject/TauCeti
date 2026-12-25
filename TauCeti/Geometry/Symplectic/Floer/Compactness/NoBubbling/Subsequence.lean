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
domain-dependent data on a symplectic vector space `V`, with values in a compact set and with
bounded energy. A symplectic vector space contains no nonconstant pseudoholomorphic sphere of finite
energy, so the derivatives of the `u_n` are bounded on every compact subset of `U`, uniformly in `n`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling`). By the Arzelà–Ascoli theorem and
elliptic regularity a subsequence converges in `C¹`, locally uniformly on `U`, to a smooth solution,
and its energy is at most the same bound.

## Main results

* In the namespace `TauCeti.SymplecticForm`,
  `exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le`: solutions
  with bounded energy and values in a compact set have a subsequence converging in `C¹`.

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

/-- **Compactness of Floer solutions in a symplectic vector space.** Let the perturbation
`K_s ds + K_t dt` and `J(z, x)` be smooth on `U × V` for an open set `U ⊆ ℝ × ℝ`, and let `K ⊆ V` be
compact, with `J(z, x)` tamed by `ω` for `z ∈ U` and `x ∈ K`. Let `u_n` be `C¹` solutions of the
Floer equation `(du - X_K)^{0,1} = 0` for `J(z, u)` on `U`, with values in `K` and Floer energy over
`U` at most `E`. Then a subsequence converges in `C¹`, locally uniformly on `U`, to a smooth
solution with values in `K` and energy at most `E`: there are no bubbling points. -/
theorem exists_subseq_tendstoLocallyUniformlyOn_fderiv_of_setLIntegral_floerEnergyDensity_le
    (ω : SymplecticForm V) {K : Set V} (hU : IsOpen U) (hK : IsCompact K)
    (hKs : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Ks) (U ×ˢ univ))
    (hKt : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry Kt) (U ×ˢ univ))
    (hJ : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (U ×ˢ univ))
    (htame : ∀ z ∈ U, ∀ x ∈ K, ω.Tames (J z x)) {u : ℕ → ℝ × ℝ → V}
    (hu : ∀ n, ContDiffOn ℝ 1 (u n) U) (huK : ∀ n, MapsTo (u n) U K)
    (hfl : ∀ n, ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u n z))
      (ω.perturbedFDeriv Ks Kt (u n) z : ℝ × ℝ →ₗ[ℝ] V)) {E : ℝ}
    (hE : ∀ n, ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt (u n) z) ≤
      ENNReal.ofReal E) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × ℝ → V), StrictMono φ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v U ∧ MapsTo v U K ∧
      (∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
        (ω.perturbedFDeriv Ks Kt v z : ℝ × ℝ →ₗ[ℝ] V)) ∧
      ∫⁻ z in U, ENNReal.ofReal (ω.floerEnergyDensity Ks Kt v z) ≤ ENNReal.ofReal E ∧
      TendstoLocallyUniformlyOn (fun n ↦ u (φ n)) v atTop U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u (φ n))) (fderiv ℝ v) atTop U := by
  have hle {n : ℕ} : ((n : WithTop ℕ∞)) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := mod_cast le_top
  have hW : IsOpen (U ×ˢ (univ : Set V)) := hU.prod isOpen_univ
  -- By elliptic regularity `C¹` solutions are smooth.
  have hsm {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U)
      (hffl : ∀ z ∈ U, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (f z))
        (ω.perturbedFDeriv Ks Kt f z : ℝ × ℝ →ₗ[ℝ] V)) : ContDiffOn ℝ (⊤ : ℕ∞) f U :=
    Floer.contDiffOn_of_fderiv_stdComplexLineImag_sub (X := uncurry (ω.hamiltonianOneForm Ks Kt))
      hU hW hJ (ω.contDiffOn_uncurry_hamiltonianOneForm hW hKs hKt)
      (fun _ hz ↦ ⟨hz, mem_univ _⟩) (fun _ _ w ↦ AlmostComplexStructure.apply_apply _ w) hf
      fun z hz ↦ ω.isComplexLinearMap_perturbedFDeriv_iff_fderiv_stdComplexLineImag_sub.1
        (hffl z hz)
  have hus (n : ℕ) := hsm (hu n) (hfl n)
  -- The derivatives are bounded on compact sets, uniformly in `n`, so Arzelà–Ascoli applies.
  have hbd (C : Set (ℝ × ℝ)) (hC : IsCompact C) (hCU : C ⊆ U) :
      ∃ M, ∀ n, ∀ z ∈ C, ‖fderiv ℝ (u n) z‖ ≤ M := by
    obtain ⟨M, hM⟩ :=
      ω.exists_forall_norm_fderiv_le_of_isCompact_of_setLIntegral_floerEnergyDensity_le hU hC hCU
        hK (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2))) (hJ.of_le (hle (n := 2)))
        (fun z hz ↦ htame z (hCU hz)) E
    exact ⟨M, fun n ↦ hM (hus n) (huK n) (hfl n) (hE n)⟩
  obtain ⟨φ, hφ, v, -, hconv⟩ := exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn
    hU (equicontinuousOn_of_forall_isCompact_norm_fderiv_le hU
      (fun n ↦ (hu n).differentiableOn one_ne_zero) hbd) fun z hz ↦ ⟨K, hK, fun n ↦ huK n hz⟩
  have hvK : MapsTo v U K := fun z hz ↦
    hK.isClosed.mem_of_tendsto (hconv.tendsto_at hz) (.of_forall fun n ↦ huK (φ n) hz)
  -- The derivatives converge too, and the limit is a solution, smooth by elliptic regularity.
  obtain ⟨hv, hdconv, hvfl⟩ := ω.tendstoLocallyUniformlyOn_fderiv_of_floer hW
    (hKs.of_le (hle (n := 2))) (hKt.of_le (hle (n := 2))) (hJ.of_le (hle (n := 1))) hU
    (fun z hz ↦ ⟨hz, mem_univ _⟩) (fun n ↦ hus (φ n)) (fun n ↦ hfl (φ n))
    (fun C hC hCU ↦ (hbd C hC hCU).imp fun M hM n ↦ hM (φ n)) fun z hz ↦ hconv.tendsto_at hz
  have hX := (ω.contDiffOn_uncurry_hamiltonianOneForm (n := 0) hW (hKs.of_le (hle (n := 1)))
    (hKt.of_le (hle (n := 1)))).continuousOn
  have hmeas {f : ℝ × ℝ → V} (hf : ContDiffOn ℝ 1 f U) :
      AEMeasurable (fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity Ks Kt f z)) (volume.restrict U) :=
    ((ω.continuousOn_floerEnergyDensity hU hf (hKs.of_le (hle (n := 1)))
      (hKt.of_le (hle (n := 1)))).aemeasurable hU.measurableSet).ennreal_ofReal
  refine ⟨φ, v, hφ, hsm hv hvfl, hvK,
    hvfl, ?_, hconv, hdconv⟩
  refine (ω.setLIntegral_floerEnergyDensity_le_liminf hU.measurableSet
    (fun z hz ↦ ?_) (fun n ↦ hmeas (hu (φ n)))
    (fun z hz ↦ hconv.tendsto_at hz) fun z hz ↦ hdconv.tendsto_at hz).trans
      (liminf_le_of_frequently_le' (.of_forall fun n ↦ hE (φ n)))
  exact (hX.continuousAt (hW.mem_nhds ⟨hz, mem_univ _⟩)).comp
    (continuousAt_const.prodMk continuousAt_id)

end TauCeti.SymplecticForm
