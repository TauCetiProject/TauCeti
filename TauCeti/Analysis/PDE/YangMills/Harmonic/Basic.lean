/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Harmonic.CovariantDeriv
import TauCeti.Analysis.Distribution.TestFunction.Dilation
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Distribution.TestFunction.Translation
import TauCeti.Analysis.Sobolev.Mollification.DivergenceForm
import TauCeti.MeasureTheory.Function.MemLpLoc

/-!
# Harmonic Yang–Mills connections: the weak equation for potentials

Let `S` be a compact matrix structure group with Lie algebra `𝔤`, let `Ω` be an open subset of a
real inner product space `E` of dimension `d`, and let `A` be a rough potential on `Ω`, a
`𝔤`-valued one-form of class `W^{1,d/2}_loc(Ω)`, with weak curvature `F`. The potential is
**harmonic Yang–Mills** if

`∫_Ω ∑_{l,k} ⟪F_{lk}, D_l φ_k⟫ dx = 0`, `D_l φ_k = ∂_l φ_k + [A_l, φ_k]`,

for every smooth compactly supported `𝔤`-valued one-form `φ` on `Ω`
(`TauCeti.CompactMatrixStructureGroup.IsHarmonicYangMills`). This is the weak form of the
Yang–Mills equation `∑_l D_l F_{lk} = 0`. The case `d = 4`, with `A ∈ W^{1,2}_loc` and
`F ∈ L²_loc`, is that of the finite-energy connections on `ℝ⁴`. The integral converges for every
`d ≥ 3`, as `A ∈ L^d_loc` and `F ∈ L^{d/2}_loc`.

The equation is local, only depends on the almost-everywhere class of `A`, holds for flat
potentials, and is invariant under translations and under the dilations `A ↦ c A(c ·)`.

## Main declarations

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `IsHarmonicYangMills`: the weak equation, with
  `isHarmonicYangMills_iff` for a given version of the curvature and
  `isHarmonicYangMills_iff_of_finrank_eq_four` for the formulation in dimension four.
* `isHarmonicYangMills_iff_forall_sum_setIntegral`: the equation in components,
  `-∑_l ∂_l F_{lk} = ∑_l [A_l, F_{lk}]` in the sense of distributions.
* `HasCurvatureOn.isHarmonicYangMills`: flat rough potentials are harmonic.
* `isHarmonicYangMills_iSup_iff`: the equation is local.
* `IsHarmonicYangMills.comp_add_right`, `IsHarmonicYangMills.dilate`: translations and dilations.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace LineDeriv

namespace TauCeti.CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- `S.IsHarmonicYangMills Ω A μ` says that `A` is the potential on `Ω` of a **harmonic Yang–Mills
connection** on the trivial bundle: `A` is a rough potential, that is, of class `W^{1,d/2}_loc(Ω)`
with `d = dim E`, and its curvature `F` satisfies

`∫_Ω ∑_{l,k} ⟪F_{lk}, ∂_l φ_k + [A_l, φ_k]⟫ = 0`

for every smooth compactly supported `𝔤`-valued one-form `φ` on `Ω`, the weak form of
`∑_l D_l F_{lk} = 0`. It is enough to check this for one version of the curvature
(`TauCeti.CompactMatrixStructureGroup.isHarmonicYangMills_iff`). -/
structure IsHarmonicYangMills (Ω : Opens E) (A : E → E →L[ℝ] S.NormedLieAlgebra)
    (μ : Measure E := by volume_tac) : Prop where
  /-- The potential is of class `W^{1,d/2}_loc`. -/
  isRoughPotential : S.IsRoughPotential Ω A μ
  /-- The weak Yang–Mills equation. -/
  setIntegral_eq_zero {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hF : S.HasCurvatureOn Ω A F μ)
    (φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra)) :
    ∫ x in Ω, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
      (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ = 0

variable {S} [BorelSpace E] {μ : Measure E} {Ω Ω' : Opens E} {A A' : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

/-- The weak Yang–Mills equation may be checked with one version `F` of the curvature. -/
theorem isHarmonicYangMills_iff (hF : S.HasCurvatureOn Ω A F μ) :
    S.IsHarmonicYangMills Ω A μ ↔ S.IsRoughPotential Ω A μ ∧
      ∀ φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra),
        ∫ x in Ω, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
          (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ = 0 := by
  refine ⟨fun h => ⟨h.isRoughPotential, h.setIntegral_eq_zero hF⟩, fun h => ⟨h.1, fun hF' φ => ?_⟩⟩
  rw [← h.2 φ]
  exact integral_congr_ae ((hF'.ae_eq hF).mono fun x hx => by simp only [hx])

/-- **Harmonic Yang–Mills potentials in dimension four** are the potentials of class `W^{1,2}_loc`
whose curvature satisfies the weak equation. -/
theorem isHarmonicYangMills_iff_of_finrank_eq_four (hE : finrank ℝ E = 4)
    (hF : S.HasCurvatureOn Ω A F μ) :
    S.IsHarmonicYangMills Ω A μ ↔ MemW1pLoc 2 Ω A μ ∧
      ∀ φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra),
        ∫ x in Ω, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x) (φ x)
          (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ = 0 := by
  have h2 : ((finrank ℝ E : ℕ) / 2 : ℝ≥0∞) = 2 := by
    rw [hE, eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  rw [isHarmonicYangMills_iff hF, isRoughPotential_iff, h2]

/-- **Flat potentials are harmonic**: a rough potential with zero curvature is harmonic
Yang–Mills. -/
theorem HasCurvatureOn.isHarmonicYangMills (h : S.HasCurvatureOn Ω A 0 μ)
    (hA : S.IsRoughPotential Ω A μ) : S.IsHarmonicYangMills Ω A μ :=
  (isHarmonicYangMills_iff h).2 ⟨hA, fun φ => by simp⟩

omit [BorelSpace E] in
/-- In dimension at most one every curvature vanishes. -/
theorem HasCurvatureOn.ae_eq_zero_of_finrank_le_one (h : S.HasCurvatureOn Ω A F μ)
    (hd : finrank ℝ E ≤ 1) : F =ᵐ[μ.restrict Ω] 0 := by
  obtain ⟨u, hu⟩ := finrank_le_one_iff.1 hd
  filter_upwards [h.ae_apply_swap] with x hx
  have hF : F x u u = 0 := by
    have h2 := hx u u
    rwa [eq_neg_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at h2
  ext1 v; ext1 w
  obtain ⟨a, rfl⟩ := hu v
  obtain ⟨b, rfl⟩ := hu w
  simp [hF]

/-- The zero potential is harmonic Yang–Mills. -/
@[simp]
theorem isHarmonicYangMills_zero : S.IsHarmonicYangMills Ω 0 μ :=
  hasCurvatureOn_zero.isHarmonicYangMills isRoughPotential_zero

namespace IsHarmonicYangMills

/-- Harmonic potentials restrict to smaller open sets. -/
theorem mono (h : S.IsHarmonicYangMills Ω A μ) (hΩ : Ω' ≤ Ω) : S.IsHarmonicYangMills Ω' A μ := by
  obtain ⟨F, hF⟩ := h.isRoughPotential.exists_hasCurvatureOn
  refine (isHarmonicYangMills_iff (hF.mono hΩ)).2 ⟨h.isRoughPotential.mono hΩ, fun φ => ?_⟩
  have h0 := h.setIntegral_eq_zero hF
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hΩ⟩
  rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv] at h0 ⊢
  exact h0

/-- A harmonic potential may be changed on a null set. -/
theorem congr_ae (h : S.IsHarmonicYangMills Ω A μ) (hA : A =ᵐ[μ.restrict Ω] A') :
    S.IsHarmonicYangMills Ω A' μ := by
  obtain ⟨F, hF⟩ := h.isRoughPotential.exists_hasCurvatureOn
  refine (isHarmonicYangMills_iff (hF.congr_ae hA)).2
    ⟨h.isRoughPotential.congr_ae hA, fun φ => ?_⟩
  rw [← h.setIntegral_eq_zero hF φ]
  exact integral_congr_ae (hA.mono fun x hx => by simp only [hx])

end IsHarmonicYangMills

variable [μ.IsAddHaarMeasure]

/-! ### Translations and dilations -/

/-- **Translations.** The translate `x ↦ A (x + b)` of a harmonic potential is harmonic. -/
theorem IsHarmonicYangMills.comp_add_right {b : E} (h : S.IsHarmonicYangMills Ω A μ)
    (hΩ : MapsTo (· + b) (Ω' : Set E) Ω) :
    S.IsHarmonicYangMills Ω' (fun x => A (x + b)) μ := by
  obtain ⟨F, hF⟩ := h.isRoughPotential.exists_hasCurvatureOn
  refine (isHarmonicYangMills_iff (hF.comp_add_right hΩ)).2
    ⟨h.isRoughPotential.comp_add_right hΩ, fun φ => ?_⟩
  have h0 := h.setIntegral_eq_zero hF (translateTestFunction hΩ φ)
  rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv] at h0 ⊢
  rw [← integral_add_right_eq_self _ b] at h0
  simpa only [translateTestFunction_apply, fderiv_translateTestFunction, add_sub_cancel_right]
    using h0

/-- **Dilations.** The dilate `A_c(x) = c A(c x)` of a harmonic potential is harmonic. -/
theorem IsHarmonicYangMills.dilate {c : ℝ} (h : S.IsHarmonicYangMills Ω A μ)
    (hΩ : MapsTo (c • ·) (Ω' : Set E) Ω) :
    S.IsHarmonicYangMills Ω' (fun x => c • A (c • x)) μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    exact isHarmonicYangMills_zero
  obtain ⟨F, hF⟩ := h.isRoughPotential.exists_hasCurvatureOn
  refine (isHarmonicYangMills_iff (hF.dilate hΩ)).2 ⟨h.isRoughPotential.dilate hΩ, fun φ => ?_⟩
  have h0 := h.setIntegral_eq_zero hF (dilateTestFunction hc hΩ φ)
  rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv] at h0 ⊢
  -- At `c x` the covariant derivative of the dilated test one-form is `c⁻¹ D_{A_c} φ`.
  have hcov (x : E) : S.covariantDerivOfFDeriv (c • A (c • x)) (φ x)
      (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x) =
      c • S.covariantDerivOfFDeriv (A (c • x)) (dilateTestFunction hc hΩ φ (c • x))
        (fderiv ℝ (dilateTestFunction hc hΩ φ : E → E →L[ℝ] S.NormedLieAlgebra) (c • x)) := by
    rw [dilateTestFunction_apply, fderiv_dilateTestFunction, inv_smul_smul₀ hc]
    ext1 v; ext1 w
    simp [smul_smul, hc]
  simp only [hcov, ContinuousLinearMap.bilinearHilbertSchmidtInner_smul_left,
    ContinuousLinearMap.bilinearHilbertSchmidtInner_smul_right, integral_const_mul]
  rw [Measure.integral_comp_smul μ (fun y => (F y).bilinearHilbertSchmidtInner
    (S.covariantDerivOfFDeriv (A y) (dilateTestFunction hc hΩ φ y)
      (fderiv ℝ (dilateTestFunction hc hΩ φ : E → E →L[ℝ] S.NormedLieAlgebra) y))) c, h0,
    smul_zero, mul_zero, mul_zero]

/-! ### Integrability of the terms of the equation -/

/-- A rough potential is locally square integrable in dimension `d ≥ 2`. -/
theorem IsRoughPotential.memLpLoc_two (hA : S.IsRoughPotential Ω A μ) (hd : 2 ≤ finrank ℝ E) :
    MemLpLoc 2 Ω A μ :=
  hA.memLpLoc_finrank.mono_exponent (by exact_mod_cast hd)

/-- The curvature of a rough potential is locally square integrable in dimension `d ≥ 4`. -/
theorem HasCurvatureOn.memLpLoc_two (h : S.HasCurvatureOn Ω A F μ)
    (hA : S.IsRoughPotential Ω A μ) (hd : 4 ≤ finrank ℝ E) : MemLpLoc 2 Ω F μ := by
  refine (h.memLpLoc hA).mono_exponent ?_
  rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
  exact_mod_cast (by omega : 2 * 2 ≤ finrank ℝ E)

private theorem holderConjugate_three : ENNReal.HolderConjugate 3 (3 / 2) := by
  refine ENNReal.holderConjugate_iff.2 ?_
  rw [ENNReal.inv_div (.inl ENNReal.ofNat_ne_top) (.inl two_ne_zero), ← one_div,
    ENNReal.div_add_div_same]
  norm_num
  exact ENNReal.div_self three_ne_zero ENNReal.ofNat_ne_top

private theorem IsRoughPotential.memLpLoc_three (hA : S.IsRoughPotential Ω A μ)
    (hd : 3 ≤ finrank ℝ E) : MemLpLoc 3 Ω A μ :=
  hA.memLpLoc_finrank.mono_exponent (by exact_mod_cast hd)

private theorem HasCurvatureOn.memLpLoc_three_div_two (h : S.HasCurvatureOn Ω A F μ)
    (hA : S.IsRoughPotential Ω A μ) (hd : 3 ≤ finrank ℝ E) : MemLpLoc (3 / 2) Ω F μ :=
  (h.memLpLoc hA).mono_exponent (ENNReal.div_le_div_right (by exact_mod_cast hd) 2)

/-! ### Locality -/

/-- **The Yang–Mills equation is local**: in dimension `d ≥ 3`, a potential is harmonic on the union
of a family of open sets exactly when it is harmonic on each of them. -/
theorem isHarmonicYangMills_iSup_iff (hd : 3 ≤ finrank ℝ E) {ι : Type*} (V : ι → Opens E) :
    S.IsHarmonicYangMills (⨆ i, V i) A μ ↔ ∀ i, S.IsHarmonicYangMills (V i) A μ := by
  refine ⟨fun h i => h.mono (le_iSup V i), fun h => ?_⟩
  have hA : S.IsRoughPotential (⨆ i, V i) A μ :=
    isRoughPotential_iff.2 ((memW1pLoc_iSup_iff V).2 fun i =>
      isRoughPotential_iff.1 (h i).isRoughPotential)
  obtain ⟨F, hF⟩ := hA.exists_hasCurvatureOn
  refine (isHarmonicYangMills_iff hF).2 ⟨hA, fun φ => ?_⟩
  have := holderConjugate_three
  have hint := integrable_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv
    (hA.memLpLoc_three hd) (hF.memLpLoc_three_div_two hA hd)
  -- The left-hand side of the equation, as an additive map on test one-forms.
  let T : 𝓓(⨆ i, V i, E →L[ℝ] S.NormedLieAlgebra) →+ ℝ :=
    { toFun := fun φ => ∫ x, (F x).bilinearHilbertSchmidtInner (S.covariantDerivOfFDeriv (A x)
        (φ x) (fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x)) ∂μ
      map_zero' := by simp
      map_add' := fun φ ψ => by
        rw [← integral_add (hint φ) (hint ψ)]
        refine integral_congr_ae (.of_forall fun x => ?_)
        have hφ := (φ.contDiff.differentiable (by simp)) x
        have hψ := (ψ.contDiff.differentiable (by simp)) x
        simp only [FunLike.coe_add, fderiv_add hφ hψ, Pi.add_apply, covariantDerivOfFDeriv_add,
          ContinuousLinearMap.bilinearHilbertSchmidtInner_add_right] }
  have hT : T = 0 := T.eq_zero_of_locally_vanishing fun x hx => by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    refine ⟨V i, (V i).isOpen, hi, fun φ hφ => ?_⟩
    have h0 := (h i).setIntegral_eq_zero (hF.mono (le_iSup V i))
      ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
    rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv] at h0
    exact h0
  rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv]
  exact DFunLike.congr_fun hT φ

/-! ### The equation in components -/

variable {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E)

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- The nonlinear term `∑_l [A_l, F_{lk}]` of the Yang–Mills equation is locally integrable for `A`
in `Lᵖ_loc` and `F` in `L^q_loc` with `1/p + 1/q ≤ 1`. -/
theorem locallyIntegrableOn_sum_lie [LocallyCompactSpace E] [IsFiniteMeasureOnCompacts μ]
    {p q : ℝ≥0∞} (hA : MemLpLoc p Ω A μ) (hF : MemLpLoc q Ω F μ) (hpq : p⁻¹ + q⁻¹ ≤ 1) (w : E) :
    LocallyIntegrableOn (fun x => ∑ l, ⁅A x (e l), F x (e l) w⁆) Ω μ := by
  rw [← memLpLoc_one_iff_locallyIntegrableOn Ω.isOpen.isLocallyClosed]
  refine memLpLoc_iff.2 fun K hKΩ hK => memLp_finsetSum _ fun l _ => ?_
  simpa using memLpLoc_iff.1 (((hA.clm_comp (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra
    (e l))).clm_comp (lieL ℝ S.NormedLieAlgebra S.NormedLieAlgebra)).memLpLoc_one_clm_apply
      ((hF.clm_comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] S.NormedLieAlgebra) (e l))).clm_comp
        (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra w)) hpq) K hKΩ hK

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- **The integrated pairing of `F` with `D_A B` in an orthonormal basis.** -/
theorem setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_eq_sum
    [FiniteDimensional ℝ E] {B : E → E →L[ℝ] S.NormedLieAlgebra}
    {D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (h₁ : ∀ k l, IntegrableOn (fun x => ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ) Ω μ)
    (h₂ : ∀ k, IntegrableOn (fun x => ⟪B x (e k), ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ) Ω μ) :
    ∫ x in Ω, (F x).bilinearHilbertSchmidtInner
        (S.covariantDerivOfFDeriv (A x) (B x) (D x)) ∂μ =
      ∑ k, (∑ l, ∫ x in Ω, ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ ∂μ -
        ∫ x in Ω, ⟪B x (e k), ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ ∂μ) := by
  simp only [S.bilinearHilbertSchmidtInner_covariantDerivOfFDeriv e]
  have h₃ (k : ι) : IntegrableOn (fun x => ∑ l, ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ) Ω μ :=
    integrable_finsetSum _ fun l _ => h₁ k l
  have h₄ (k : ι) : IntegrableOn (fun x => ∑ l, ⟪D x (e l) (e k), F x (e l) (e k)⟫_ℝ -
      ⟪B x (e k), ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ) Ω μ := (h₃ k).sub (h₂ k)
  rw [integral_finsetSum _ fun k _ => h₄ k]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sub (h₃ k) (h₂ k),
    integral_finsetSum _ fun l _ => h₁ k l]

/-- The terms of the Yang–Mills equation in components converge. -/
private theorem integrableOn_inner_component (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ) (η : 𝓓(Ω, S.NormedLieAlgebra))
    (k : ι) :
    (∀ l, IntegrableOn (fun x =>
      ⟪fderiv ℝ (η : E → S.NormedLieAlgebra) x (e l), F x (e l) (e k)⟫_ℝ) Ω μ) ∧
      IntegrableOn (fun x => ⟪η x, ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ) Ω μ := by
  have hF' := hF.memLpLoc_three_div_two hA hd
  have hpq : (3 : ℝ≥0∞)⁻¹ + (3 / 2)⁻¹ ≤ 1 := (ENNReal.holderConjugate_iff.1
    holderConjugate_three).le
  have hp : (1 : ℝ≥0∞) ≤ 3 / 2 := by
    rw [ENNReal.le_div_iff_mul_le (.inl two_ne_zero) (.inl ENNReal.ofNat_ne_top)]
    norm_num
  refine ⟨fun l => ?_, integrableOn_inner_of_memLp_top η.hasCompactSupport η.tsupport_subset
    (η.continuous.memLp_of_hasCompactSupport η.hasCompactSupport)
      (locallyIntegrableOn_sum_lie e (hA.memLpLoc_three hd) hF' hpq (e k))⟩
  have hG : LocallyIntegrableOn (fun x => F x (e l) (e k)) Ω μ :=
    ((hF'.clm_comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] S.NormedLieAlgebra) (e l))).clm_comp
      (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra (e k))).locallyIntegrableOn hp
        Ω.isOpen.isLocallyClosed
  simpa only [TestFunction.lineDerivOp_apply_eq_fderiv] using
    integrableOn_inner_of_memLp_top (∂_{e l} η).hasCompactSupport (∂_{e l} η).tsupport_subset
      ((∂_{e l} η).continuous.memLp_of_hasCompactSupport (∂_{e l} η).hasCompactSupport) hG

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The derivative of a test function composed with a continuous linear map. -/
private theorem fderiv_postcompCLM_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (φ : 𝓓(Ω, V)) (x v : E) :
    fderiv ℝ (TestFunction.postcompCLM (𝕜 := ℝ) L φ : E → W) x v =
      L (fderiv ℝ (φ : E → V) x v) := by
  rw [← TestFunction.lineDerivOp_apply_eq_fderiv, TestFunction.lineDerivOp_eq_lineDerivCLM ℝ,
    TestFunction.lineDerivCLM_postcompCLM, TestFunction.postcompCLM_apply, Function.comp_apply,
    ← TestFunction.lineDerivOp_eq_lineDerivCLM ℝ, TestFunction.lineDerivOp_apply_eq_fderiv]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The test one-form `η ⊗ e k`, whose only component in the basis `e` is the `k`-th, `η`. -/
private theorem exists_testFunction_component [DecidableEq ι] (k : ι)
    (η : 𝓓(Ω, S.NormedLieAlgebra)) :
    ∃ φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra), (∀ x j, φ x (e j) = if k = j then η x else 0) ∧
      ∀ x v j, fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x v (e j) =
        if k = j then fderiv ℝ (η : E → S.NormedLieAlgebra) x v else 0 := by
  let L : S.NormedLieAlgebra →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
    ContinuousLinearMap.smulRightL ℝ ℝ ℝ E S.NormedLieAlgebra (innerSL ℝ (e k))
  have hL (X : S.NormedLieAlgebra) (j : ι) : L X (e j) = if k = j then X else 0 := by
    simp [L, e.inner_eq_ite]
  refine ⟨TestFunction.postcompCLM (𝕜 := ℝ) L η, fun x j => ?_, fun x v j => ?_⟩
  · rw [TestFunction.postcompCLM_apply, Function.comp_apply, hL]
  · rw [fderiv_postcompCLM_apply, hL]

/-- **The Yang–Mills equation in components.** In dimension `d ≥ 3` and in an orthonormal basis `e`,
a rough potential `A` with curvature `F` is harmonic exactly when, for every `k`,

`-∑_l ∂_l F_{lk} = ∑_l [A_l, F_{lk}]`

in the sense of distributions, tested with `𝔤`-valued functions. -/
theorem isHarmonicYangMills_iff_forall_sum_setIntegral (hd : 3 ≤ finrank ℝ E)
    (hA : S.IsRoughPotential Ω A μ) (hF : S.HasCurvatureOn Ω A F μ) :
    S.IsHarmonicYangMills Ω A μ ↔ ∀ k, ∀ η : 𝓓(Ω, S.NormedLieAlgebra),
      ∑ l, ∫ x in Ω, ⟪fderiv ℝ (η : E → S.NormedLieAlgebra) x (e l), F x (e l) (e k)⟫_ℝ ∂μ =
        ∫ x in Ω, ⟪η x, ∑ l, ⁅A x (e l), F x (e l) (e k)⁆⟫_ℝ ∂μ := by
  have hint := integrableOn_inner_component e hd hA hF
  rw [isHarmonicYangMills_iff hF]
  constructor
  · -- Test the equation with the one-form `η ⊗ e k`.
    rintro ⟨-, h⟩ k η
    classical
    obtain ⟨φ, hφ, hdφ⟩ := exists_testFunction_component e k η
    have h0 := h φ
    rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_eq_sum e,
      Finset.sum_eq_single k] at h0
    · simpa only [hφ, hdφ, ite_true, sub_eq_zero] using h0
    · intro j _ hj
      simp only [hφ, hdφ, ite_eq_right hj.symm, inner_zero_left, integral_zero,
        Finset.sum_const_zero, sub_zero]
    · exact fun hk => (hk (Finset.mem_univ k)).elim
    · intro j l
      by_cases hj : k = j
      · subst hj
        simpa only [hdφ, ite_true] using (hint η k).1 l
      · simp only [hdφ, ite_eq_right hj, inner_zero_left]
        exact integrableOn_zero
    · intro j
      by_cases hj : k = j
      · subst hj
        simpa only [hφ, ite_true] using (hint η k).2
      · simp only [hφ, ite_eq_right hj, inner_zero_left]
        exact integrableOn_zero
  · -- Test the `k`-th component with the `k`-th component of the one-form.
    refine fun h => ⟨hA, fun φ => ?_⟩
    let η (k : ι) : 𝓓(Ω, S.NormedLieAlgebra) :=
      TestFunction.postcompCLM (𝕜 := ℝ) (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra (e k)) φ
    have hη (k : ι) (x : E) : η k x = φ x (e k) := by
      simp only [η, TestFunction.postcompCLM_apply, Function.comp_apply,
        ContinuousLinearMap.apply_apply]
    have hdη (k : ι) (x v : E) : fderiv ℝ (η k : E → S.NormedLieAlgebra) x v =
        fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x v (e k) := by
      simp only [η, fderiv_postcompCLM_apply, ContinuousLinearMap.apply_apply]
    rw [setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_eq_sum e
      (fun k l => by simpa only [hdη] using (hint (η k) k).1 l)
      (fun k => by simpa only [hη] using (hint (η k) k).2)]
    refine Finset.sum_eq_zero fun k _ => ?_
    simpa only [hdη, hη, sub_eq_zero] using h k (η k)

end TauCeti.CompactMatrixStructureGroup
