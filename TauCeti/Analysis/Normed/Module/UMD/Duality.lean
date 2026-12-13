/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.Probability.Martingale.Transform.Duality
import TauCeti.Probability.Martingale.PaleyWalsh.Transform
import Mathlib.Probability.HasLawExists

/-!
# Duality of the optimal UMD cube constant

At conjugate exponents, a Banach space and its continuous dual have exactly the same
admissible finite Paley–Walsh phase bounds, and hence the same optimal constant.
Reflexivity is unnecessary, and the endpoints are included.

The operator characterization tests finite conditional-expectation transforms on any
realization of independent fair bits. It includes a phase on the initial expectation.
Transposition then uses `MeasureTheory.Filtration.norm_scalarTransformLpCLM_dual`, whose
norming argument does not identify the full dual of a Bochner space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 292–294.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E Ω : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {r : ℕ → Ω → Bool} {p q : ℝ≥0∞} {C : ℝ≥0}

section Operators

variable [Fact (1 ≤ p)]

/-- A cube bound controls the operator norm of every finite deterministic phase transform
on the binary filtration, including its initial conditional expectation. -/
theorem CubeBound.norm_scalarTransformLpCLM_le (h : CubeBound 𝕜 E p C)
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹)
    (c : ℕ → 𝕜) (hc : ∀ k, ‖c k‖ = 1) (n : ℕ) :
    ‖(((binaryFiltration hr).comp Nat.mono_cast).scalarTransformLpCLM
      μ p c n : Lp E p μ →L[𝕜] Lp E p μ)‖ ≤ C := by
  let F := (binaryFiltration hr).comp Nat.mono_cast
  apply ContinuousLinearMap.opNorm_le_bound _ C.coe_nonneg
  intro f
  have hF := isPaleyWalshFiltration_binaryFiltration hr hind hfair
  obtain ⟨x, v, hv⟩ := hF.exists_ae_eq_paleyWalshProcess
    (martingale_condExp (f : Ω → E) (binaryFiltration hr) μ)
  have hrepr : ∀ j, μ[f | F j] =ᵐ[μ] paleyWalshProcess r x v (j : ℕ) :=
    fun j ↦ by simpa only [F, Filtration.comp_apply] using hv j
  have hT := (F.coeFn_scalarTransformLpCLM c n f).trans
    (scalarTransform_congr_ae (fun k _ ↦ c k) (fun j _ ↦ hrepr j))
  rw [scalarTransform_paleyWalshProcess] at hT
  have hbound := (cubeBound_iff_paleyWalshProcess_transform_bound_with_initial_value_of_independent
    hr hind hfair).mp h n x v c hc
  rw [← eLpNorm_congr_ae hT, ← eLpNorm_congr_ae (hrepr n)] at hbound
  have hnorm := hbound.trans (mul_le_mul' le_rfl
    (eLpNorm_condExp_le_eLpNorm (m := F n) (f : Ω → E) Fact.out))
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono (by finiteness) hnorm

/-- The phase transforms of the conditional expectations on any independent fair-bit
realization characterize the cube bound, with exactly the same constant. -/
theorem cubeBound_iff_norm_scalarTransformLpCLM_le
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹) :
    CubeBound 𝕜 E p C ↔ ∀ (c : ℕ → 𝕜), (∀ k, ‖c k‖ = 1) → ∀ n : ℕ,
      ‖(((binaryFiltration hr).comp Nat.mono_cast).scalarTransformLpCLM
        μ p c n : Lp E p μ →L[𝕜] Lp E p μ)‖ ≤ C := by
  refine ⟨fun h c hc n ↦ h.norm_scalarTransformLpCLM_le hr hind hfair c hc n, ?_⟩
  intro h
  apply (cubeBound_iff_paleyWalshProcess_transform_bound_zero_start_of_independent
    hr hind hfair).mpr
  intro n v c hc
  let F := (binaryFiltration hr).comp Nat.mono_cast
  let g (j : ℕ) := paleyWalshProcess r (0 : E) v j
  have hg : Martingale g F μ := (martingale_paleyWalshProcess hr hind hfair 0 v).comp
    Nat.mono_cast
  have hmem : MemLp (g n) p μ := memLp_paleyWalshProcess 0 v n p
    (measurable_bitPrefix (n := n) fun i ↦ hr i).aemeasurable
  let f := hmem.toLp (g n)
  let a (j : ℕ) : 𝕜 := if j = 0 then 1 else c (j - 1)
  have ha (j : ℕ) : ‖a j‖ = 1 := by
    dsimp only [a]
    split_ifs <;> simp [hc]
  have hT : F.scalarTransformLpCLM μ p a n f =ᵐ[μ]
      paleyWalshProcess r 0 (fun k e ↦ c k • v k e) n := by
    refine (F.coeFn_scalarTransformLpCLM a n f).trans ?_
    have hcond (j : ℕ) : μ[f | F j] =ᵐ[μ] μ[g n | F j] :=
      condExp_congr_ae hmem.coeFn_toLp
    refine (scalarTransform_congr_ae (fun k _ ↦ a k) (fun j _ ↦ hcond j)).trans ?_
    refine (hg.ae_scalarTransform_condExp_eq (fun k _ ↦ a k) le_rfl).trans ?_
    rw [scalarTransform_paleyWalshProcess]
    simp [a]
  have hbound := (F.scalarTransformLpCLM μ p a n).le_opNorm f
  have hnorm : ‖F.scalarTransformLpCLM μ p a n f‖ ≤ (C : ℝ) * ‖f‖ :=
    hbound.trans (mul_le_mul_of_nonneg_right (h a ha n) (norm_nonneg f))
  have he : ‖F.scalarTransformLpCLM μ p a n f‖ₑ ≤ C * ‖f‖ₑ := by
    simpa only [← ofReal_norm, ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hnorm
  simpa only [Lp.eNorm_def, eLpNorm_congr_ae hT, eLpNorm_congr_ae hmem.coeFn_toLp, f, g] using he

end Operators

variable [IsScalarTower ℝ 𝕜 E]

/-- At conjugate exponents, a Banach space and its continuous dual admit exactly the same
finite cube constants. This includes the endpoints and requires no reflexivity. -/
theorem cubeBound_dual_iff [q.HolderConjugate p] :
    CubeBound 𝕜 (StrongDual 𝕜 E) q C ↔ CubeBound 𝕜 E p C := by
  have : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  obtain ⟨Ω, mΩ, μ, r, hr, hlaw, hind, hμ⟩ :=
    exists_iid ℕ (uniformOn (Set.univ : Set Bool))
  let := mΩ
  let := hμ
  have hfair (i : ℕ) (b : Bool) : μ (r i ⁻¹' {b}) = 2⁻¹ := by
    calc
      _ = (uniformOn (Set.univ : Set Bool)) {b} :=
        (hlaw i).measure_eq (p := fun x ↦ x = b) (by simp)
      _ = _ := by rw [uniformOn_univ]; simp
  rw [cubeBound_iff_norm_scalarTransformLpCLM_le hr hind hfair,
    cubeBound_iff_norm_scalarTransformLpCLM_le hr hind hfair]
  simp_rw [Filtration.norm_scalarTransformLpCLM_dual (p := p) (q := q)]

/-- The optimal UMD cube constants of a Banach space and its continuous dual are equal
at conjugate exponents, even when the constant is infinite. -/
theorem beta_dual [q.HolderConjugate p] :
    beta 𝕜 (StrongDual 𝕜 E) q = beta 𝕜 E p := by
  apply le_antisymm
  · exact le_beta_iff.mpr fun C h ↦ (cubeBound_dual_iff.mpr h).beta_le
  · exact le_beta_iff.mpr fun C h ↦ (cubeBound_dual_iff.mp h).beta_le

end TauCeti.UMD
