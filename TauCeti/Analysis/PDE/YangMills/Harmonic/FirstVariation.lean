/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Analysis.PDE.YangMills.Harmonic.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.Energy
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Function.LpSeminorm.HilbertSchmidt
import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Topology.Sets.Opens

/-!
# Harmonic Yang–Mills connections as critical points of the energy

Let `A` be a potential with curvature `F` and finite energy on an open set `V`, and let `φ` be a
smooth `𝔤`-valued one-form with compact support in `V`. The energy of `A + t φ` on `V` is a
polynomial in `t`, and its derivative at `t = 0` is

`d/dt ∫_V |F[A + t φ]|² = 2 ∫_V ∑_{l,k} ⟪F_{lk}, D_l φ_k⟫`,

where `|F|² = ½ ∑_{l,k} |F_{lk}|²`. So the weak Yang–Mills equation says that the energy has
vanishing first variation: on relatively compact open subsets of `Ω`, in dimension `d ≥ 4`, where a
rough potential has finite energy, and on `Ω` itself if the energy is finite. In particular, local
minimizers of the energy under compactly supported variations are harmonic.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `HasCurvatureOn.hasDerivAt_toReal_energy`: the first variation of the energy.
* `IsFiniteEnergyPotential.isHarmonicYangMills_iff_forall_hasDerivAt_energy`: harmonic potentials
  of finite energy are the critical points of the energy.
* `isHarmonicYangMills_iff_forall_hasDerivAt_energy`: the same on relatively compact open subsets,
  for every rough potential in dimension `d ≥ 4`.
* `IsRoughPotential.isHarmonicYangMills_of_eventually_energy_le`: local minimizers are harmonic.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal Topology

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω V : Opens E}
  {A : E → E →L[ℝ] S.NormedLieAlgebra} {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The energy density of `F + t T + t² Q` as a polynomial in `t`. -/
private theorem half_bilinearHilbertSchmidtEnergy_add_smul_add_sq_smul
    (F T Q : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra) (t : ℝ) :
    2⁻¹ * (F + t • T + t ^ 2 • Q).bilinearHilbertSchmidtEnergy =
      2⁻¹ * F.bilinearHilbertSchmidtEnergy + t * F.bilinearHilbertSchmidtInner T +
        t ^ 2 * (2⁻¹ * T.bilinearHilbertSchmidtInner T + F.bilinearHilbertSchmidtInner Q) +
        t ^ 3 * T.bilinearHilbertSchmidtInner Q +
        t ^ 4 * (2⁻¹ * Q.bilinearHilbertSchmidtInner Q) := by
  simp only [← ContinuousLinearMap.bilinearHilbertSchmidtInner_self,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_add_left,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_add_right,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_smul_left,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_smul_right,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_comm T F,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_comm Q F,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_comm Q T]
  ring

omit [BorelSpace E] in
/-- The integral of the energy density of `F + t T + t² Q` is a polynomial of degree four in `t`,
with derivative `∫ ⟪F, T⟫` at `t = 0`. -/
private theorem hasDerivAt_integral_half_bilinearHilbertSchmidtEnergy {ν : Measure E}
    {F T Q : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hF : MemLp F 2 ν) (hT : MemLp T 2 ν)
    (hQ : MemLp Q 2 ν) :
    HasDerivAt
      (fun t : ℝ => ∫ x, 2⁻¹ * (F x + t • T x + t ^ 2 • Q x).bilinearHilbertSchmidtEnergy ∂ν)
      (∫ x, (F x).bilinearHilbertSchmidtInner (T x) ∂ν) 0 := by
  have hFF := (hF.integrable_bilinearHilbertSchmidtInner hF).const_mul 2⁻¹
  simp only [ContinuousLinearMap.bilinearHilbertSchmidtInner_self] at hFF
  have hTT := (hT.integrable_bilinearHilbertSchmidtInner hT).const_mul 2⁻¹
  have hQQ := (hQ.integrable_bilinearHilbertSchmidtInner hQ).const_mul 2⁻¹
  have hpoly (t : ℝ) :
      ∫ x, 2⁻¹ * (F x + t • T x + t ^ 2 • Q x).bilinearHilbertSchmidtEnergy ∂ν =
        ∫ x, 2⁻¹ * (F x).bilinearHilbertSchmidtEnergy ∂ν +
          t * ∫ x, (F x).bilinearHilbertSchmidtInner (T x) ∂ν +
          t ^ 2 * ∫ x, (2⁻¹ * (T x).bilinearHilbertSchmidtInner (T x) +
            (F x).bilinearHilbertSchmidtInner (Q x)) ∂ν +
          t ^ 3 * ∫ x, (T x).bilinearHilbertSchmidtInner (Q x) ∂ν +
          t ^ 4 * ∫ x, 2⁻¹ * (Q x).bilinearHilbertSchmidtInner (Q x) ∂ν := by
    simp only [half_bilinearHilbertSchmidtEnergy_add_smul_add_sq_smul, ← integral_const_mul]
    have h₁ : Integrable (fun x => 2⁻¹ * (F x).bilinearHilbertSchmidtEnergy +
        t * (F x).bilinearHilbertSchmidtInner (T x)) ν :=
      hFF.add ((hF.integrable_bilinearHilbertSchmidtInner hT).const_mul t)
    have h₂ : Integrable (fun x => t ^ 2 * (2⁻¹ * (T x).bilinearHilbertSchmidtInner (T x) +
        (F x).bilinearHilbertSchmidtInner (Q x))) ν :=
      (hTT.add (hF.integrable_bilinearHilbertSchmidtInner hQ)).const_mul (t ^ 2)
    have h₃ := (hT.integrable_bilinearHilbertSchmidtInner hQ).const_mul (t ^ 3)
    have h₁₂ : Integrable (fun x => 2⁻¹ * (F x).bilinearHilbertSchmidtEnergy +
        t * (F x).bilinearHilbertSchmidtInner (T x) +
        t ^ 2 * (2⁻¹ * (T x).bilinearHilbertSchmidtInner (T x) +
          (F x).bilinearHilbertSchmidtInner (Q x))) ν := h₁.add h₂
    have h₁₃ : Integrable (fun x => 2⁻¹ * (F x).bilinearHilbertSchmidtEnergy +
        t * (F x).bilinearHilbertSchmidtInner (T x) +
        t ^ 2 * (2⁻¹ * (T x).bilinearHilbertSchmidtInner (T x) +
          (F x).bilinearHilbertSchmidtInner (Q x)) +
        t ^ 3 * (T x).bilinearHilbertSchmidtInner (Q x)) ν := h₁₂.add h₃
    rw [integral_add h₁₃ (hQQ.const_mul (t ^ 4)), integral_add h₁₂ h₃, integral_add h₁ h₂,
      integral_add hFF ((hF.integrable_bilinearHilbertSchmidtInner hT).const_mul t)]
  have h (a b c d e : ℝ) :
      HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c + t ^ 3 * d + t ^ 4 * e) b 0 :=
    ((((((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add a).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const c)).fun_add
        ((hasDerivAt_pow 3 (0 : ℝ)).mul_const d)).fun_add
          ((hasDerivAt_pow 4 (0 : ℝ)).mul_const e)).congr_deriv (by simp)
  simp only [hpoly]
  exact h _ _ _ _ _

/-- The curvature of `A + t φ` as a polynomial in `t`. -/
private theorem HasCurvatureOn.add_smul_testFunction (hF : S.HasCurvatureOn V A F μ)
    (φ : 𝓓(V, E →L[ℝ] S.NormedLieAlgebra)) (t : ℝ) :
    S.HasCurvatureOn V (fun x => A x + t • φ x) (fun x => F x +
      t • (S.covariantDerivOfFDeriv (A x) (φ x)
          (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
        (S.covariantDerivOfFDeriv (A x) (φ x)
          (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) +
      t ^ 2 • (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra).bilinearComp (φ x) (φ x)) μ := by
  have h := hF.add_testFunction (t • φ)
  have hfd (x : E) : fderiv ℝ (t • (φ : E → E →L[ℝ] S.NormedLieAlgebra)) x =
      t • fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x :=
    fderiv_const_smul (φ.contDiff.differentiable (by simp) x) t
  simp only [FunLike.coe_smul, Pi.smul_apply, hfd, covariantDerivOfFDeriv_smul] at h
  refine h.congr_ae_curvature (.of_forall fun x => ?_)
  ext1 v; ext1 w
  simp [smul_sub, smul_smul, sq]

namespace HasCurvatureOn

/-- A potential of finite energy that is locally square integrable still has finite energy after a
test one-form is added to it. -/
theorem energy_add_testFunction_lt_top (hF : S.HasCurvatureOn V A F μ) (hA : MemLpLoc 2 V A μ)
    (hE : S.energy V A μ < ∞) (φ : 𝓓(V, E →L[ℝ] S.NormedLieAlgebra)) :
    S.energy V (fun x => A x + φ x) μ < ∞ :=
  (hF.add_testFunction φ).energy_lt_top_iff.2
    (memLp_curvature_add_testFunction hA (hF.energy_lt_top_iff.1 hE) φ)

/-- **The first variation of the energy.** For a potential `A ∈ L²_loc(V)` with curvature `F` and
finite energy on `V`, and a test one-form `φ` on `V`,
`d/dt|_{t = 0} ∫_V |F[A + t φ]|² = 2 ∫_V ∑_{l,k} ⟪F_{lk}, D_l φ_k⟫`. -/
theorem hasDerivAt_toReal_energy (hF : S.HasCurvatureOn V A F μ) (hA : MemLpLoc 2 V A μ)
    (hE : S.energy V A μ < ∞) (φ : 𝓓(V, E →L[ℝ] S.NormedLieAlgebra)) :
    HasDerivAt (fun t : ℝ => (S.energy V (fun x => A x + t • φ x) μ).toReal)
      (2 * ∫ x in V, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
        (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ) 0 := by
  -- As `F` is antisymmetric, its pairing with `d_A φ` is twice that with `D_A φ`.
  have hlin : ∫ x in V, (F x).bilinearHilbertSchmidtInner
        (S.covariantDerivOfFDeriv (A x) (φ x) (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) -
          (S.covariantDerivOfFDeriv (A x) (φ x)
            (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)).flip) ∂μ =
      2 * ∫ x in V, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
        (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hF.ae_apply_swap.mono fun x hx =>
      ContinuousLinearMap.bilinearHilbertSchmidtInner_sub_flip_right_of_skew hx _)
  rw [← hlin]
  simp only [fun t => (hF.add_smul_testFunction φ t).toReal_energy_eq_integral]
  exact hasDerivAt_integral_half_bilinearHilbertSchmidtEnergy (hF.energy_lt_top_iff.1 hE)
    ((memLp_covariantDerivOfFDeriv_sub_flip hA φ).restrict V)
    ((memLp_lie_testFunction (μ := μ) 2 φ).restrict V)

end HasCurvatureOn

/-- **Finite-energy harmonic connections are the critical points of the energy** under
compactly supported variations. -/
theorem IsFiniteEnergyPotential.isHarmonicYangMills_iff_forall_hasDerivAt_energy
    (hA : S.IsFiniteEnergyPotential Ω A μ) :
    S.IsHarmonicYangMills Ω A μ ↔ ∀ φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra),
      HasDerivAt (fun t : ℝ => (S.energy Ω (fun x => A x + t • φ x) μ).toReal) 0 0 := by
  obtain ⟨F, hF⟩ := hA.isRoughPotential.exists_hasCurvatureOn
  rcases le_or_gt (finrank ℝ E) 1 with hd | hd
  · -- In dimension at most one all curvatures vanish, so the energy is constant.
    refine iff_of_true ((hF.congr_ae_curvature
      (hF.ae_eq_zero_of_finrank_le_one hd)).isHarmonicYangMills hA.isRoughPotential) fun φ => ?_
    have h0 (t : ℝ) : (S.energy Ω (fun x => A x + t • φ x) μ).toReal = 0 := by
      have h := hF.add_smul_testFunction φ t
      rw [h.toReal_energy_eq_integral]
      refine integral_eq_zero_of_ae ((h.ae_eq_zero_of_finrank_le_one hd).mono fun x hx => ?_)
      simp only [hx, Pi.zero_apply, ContinuousLinearMap.bilinearHilbertSchmidtEnergy_zero, mul_zero]
    simpa only [h0] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
  rw [isHarmonicYangMills_iff hF, and_iff_right hA.isRoughPotential]
  refine forall_congr' fun φ => ?_
  have h := hF.hasDerivAt_toReal_energy (hA.isRoughPotential.memLpLoc_two hd) hA.energy_lt_top φ
  refine ⟨fun h0 => by simpa only [h0, mul_zero] using h, fun h0 => ?_⟩
  simpa using h.unique h0

/-- In dimension `d ≥ 4`, a rough potential has finite energy on relatively compact open subsets. -/
theorem IsRoughPotential.isFiniteEnergyPotential (hA : S.IsRoughPotential Ω A μ)
    (hd : 4 ≤ finrank ℝ E) (hV : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ Ω) :
    S.IsFiniteEnergyPotential V A μ := by
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  have hle : V ≤ Ω := subset_closure.trans hVΩ
  exact isFiniteEnergyPotential_iff.2 ⟨hA.mono hle, F, hF.mono hle,
    (memLpLoc_iff.1 (hF.memLpLoc_two hA hd) _ hVΩ hV).mono_measure
      (Measure.restrict_mono subset_closure le_rfl)⟩

/-- **The weak Yang–Mills equation is the vanishing of the first variation of the energy.** In
dimension `d ≥ 4`, a rough potential `A` on `Ω` is harmonic exactly when, for every relatively
compact open subset `V` of `Ω` and every smooth one-form `φ` with compact support in `V`, the energy
`t ↦ ∫_V |F[A + t φ]|²` has derivative zero at `t = 0`. -/
theorem isHarmonicYangMills_iff_forall_hasDerivAt_energy (hd : 4 ≤ finrank ℝ E) :
    S.IsHarmonicYangMills Ω A μ ↔ S.IsRoughPotential Ω A μ ∧
      ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
        ∀ φ : 𝓓(V, E →L[ℝ] S.NormedLieAlgebra),
          HasDerivAt (fun t : ℝ => (S.energy V (fun x => A x + t • φ x) μ).toReal) 0 0 := by
  constructor
  · refine fun h => ⟨h.isRoughPotential, fun V hV hVΩ => ?_⟩
    exact ((h.isRoughPotential.isFiniteEnergyPotential hd hV
      hVΩ).isHarmonicYangMills_iff_forall_hasDerivAt_energy).1
        (h.mono (subset_closure.trans hVΩ))
  · rintro ⟨hA, h⟩
    obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
    refine (isHarmonicYangMills_iff hF).2 ⟨hA, fun φ => ?_⟩
    obtain ⟨V, hKV, hVΩ, hV⟩ :=
      Opens.exists_between_and_isCompact_closure φ.hasCompactSupport φ.tsupport_subset
    have hle : V ≤ Ω := subset_closure.trans hVΩ
    have h0 := (((hA.isFiniteEnergyPotential hd hV
      hVΩ).isHarmonicYangMills_iff_forall_hasDerivAt_energy).2 (h V hV hVΩ)
        ).setIntegral_eq_zero (hF.mono hle) ⟨φ, φ.contDiff, φ.hasCompactSupport, hKV⟩
    rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv] at h0 ⊢
    exact h0

/-- **Local minimizers of the energy are harmonic.** In dimension `d ≥ 4`, let `A` be a rough
potential on `Ω` such that, for every relatively compact open subset `V` of `Ω` and every smooth
one-form `φ` with compact support in `V`, the energy of `A + t φ` on `V` is at least that of `A` for
small `t`. Then `A` is harmonic Yang–Mills. -/
theorem IsRoughPotential.isHarmonicYangMills_of_eventually_energy_le
    (hA : S.IsRoughPotential Ω A μ) (hd : 4 ≤ finrank ℝ E)
    (h : ∀ V : Opens E, IsCompact (closure (V : Set E)) → closure (V : Set E) ⊆ Ω →
      ∀ φ : 𝓓(V, E →L[ℝ] S.NormedLieAlgebra),
        ∀ᶠ t : ℝ in 𝓝 0, S.energy V A μ ≤ S.energy V (fun x => A x + t • φ x) μ) :
    S.IsHarmonicYangMills Ω A μ := by
  refine (isHarmonicYangMills_iff_forall_hasDerivAt_energy hd).2 ⟨hA, fun V hV hVΩ φ => ?_⟩
  have hfin := hA.isFiniteEnergyPotential hd hV hVΩ
  obtain ⟨F, hF⟩ := hfin.isRoughPotential.exists_hasCurvatureOn
  have hA2 := hfin.isRoughPotential.memLpLoc_two (by omega)
  have hder := hF.hasDerivAt_toReal_energy hA2 hfin.energy_lt_top φ
  have hmin : IsLocalMin (fun t : ℝ => (S.energy V (fun x => A x + t • φ x) μ).toReal) 0 := by
    filter_upwards [h V hV hVΩ φ] with t ht
    simp only [zero_smul, add_zero]
    exact ENNReal.toReal_mono (hF.energy_add_testFunction_lt_top hA2 hfin.energy_lt_top (t • φ)).ne
      ht
  rwa [hmin.hasDerivAt_eq_zero hder] at hder

end TauCeti.CompactMatrixStructureGroup
