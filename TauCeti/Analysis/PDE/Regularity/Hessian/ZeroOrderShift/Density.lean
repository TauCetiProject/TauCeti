/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Zero
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Matrix.Contraction
public import TauCeti.Analysis.InnerProductSpace.HyperplaneReflection
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Analysis.Matrix.Contraction.LpNorm
import TauCeti.Analysis.Sobolev.Wkp.Density
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Sobolev.Trace.OddReflection

/-!
# Density for the shifted operator

Let `a` be a bounded measurable coefficient matrix on `ℝ^m` and `μ` real. The shifted operator
`w ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` maps `W^{2,p}(Ω)` into `Lᵖ(Ω)`, and the `Lᵖ` norm of its value is
Lipschitz in `w`. So, for `p < ∞`, a bound `μ ‖φ‖ ≤ K ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖` proved for `C²`
functions with compact support extends to all of `W^{2,p}(ℝ^m)`
(`TauCeti.PDE.mul_norm_value_le_of_forall_contDiff`), in which the test functions are dense.

On a half-space `H = {x | c₀ < ⟪x, ν⟫}`, a bound proved for the `C²` functions with compact
support that are odd with respect to the reflection `ρ` in `∂H` extends to every
`u ∈ W^{2,p}(H)` vanishing on `∂H`
(`TauCeti.PDE.mul_norm_value_le_of_forall_contDiff_of_inner_lt`): `T w = (w - w ∘ ρ)|_H`
(`TauCeti.Wkp.restrictSubCompHyperplaneReflectionL`) is continuous from `W^{2,p}(ℝ^m)` to
`W^{2,p}(H)` and maps test functions to odd smooth functions, and every such `u` is some `T w`
(`TauCeti.Wkp.exists_restrictSubCompHyperplaneReflectionL_eq`).

These are the density steps of the `W^{2,p}` estimate with a zero-order shift in
`TauCeti.Analysis.PDE.Regularity.Hessian.ZeroOrderShift`.
-/
public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal NNReal InnerProductSpace

namespace TauCeti

namespace PDE

open EuclideanSpace Matrix

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Density

variable {m : ℕ}

/-- The shifted operator `w ↦ ∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` with bounded measurable coefficients maps
`W^{2,p}(Ω)` into `Lᵖ(Ω)`, with norm at most `m² Λ + |μ|`. -/
private theorem memLp_contraction_sub_mul_and_lpNorm_le
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) (μ : ℝ)
    (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2) :
    MemLp (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) ∧
      lpNorm (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) ≤ (m ^ 2 * Λ + |μ|) * ‖w‖ := by
  obtain ⟨hc, hcn⟩ := Matrix.memLp_contraction_and_lpNorm_le ha.restrict
    (.of_forall fun x => hΛ x) (Lp.memLp (Wkp.iteratedGradient 1 w))
  have hv := (Lp.memLp (Wkp.value 2 w)).const_mul μ
  refine ⟨hc.sub hv, (lpNorm_sub_le hc Fact.out).trans ?_⟩
  have h1 : lpNorm (Wkp.iteratedGradient 1 w) p (volume.restrict Ω) ≤ ‖w‖ := by
    rw [← Lp.norm_eq_lpNorm_of_ae_eq .rfl]; exact Wkp.norm_iteratedGradient_le 1 w
  have h2 : lpNorm (fun x => μ * Wkp.value 2 w x) p (volume.restrict Ω) ≤ |μ| * ‖w‖ := by
    simp only [← smul_eq_mul μ, ← Pi.smul_def, lpNorm_const_smul]
    rw [← Lp.norm_eq_lpNorm_of_ae_eq .rfl]
    simpa using mul_le_mul_of_nonneg_left (Wkp.norm_value_le 2 w) (abs_nonneg μ)
  calc _ ≤ m ^ 2 * Λ * ‖w‖ + |μ| * ‖w‖ :=
        add_le_add (hcn.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) h2
    _ = _ := by ring

/-- The `Lᵖ(Ω)` norm of `∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼw - μ w` is continuous, indeed Lipschitz, in
`w ∈ W^{2,p}(Ω)`, since the shifted operator is linear up to null sets. -/
private theorem continuous_lpNorm_contraction_sub_mul
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))}
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x i j, |a x i j| ≤ Λ) (μ : ℝ) :
    Continuous fun w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2 =>
      lpNorm (fun x => Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) -
        μ * Wkp.value 2 w x) p (volume.restrict Ω) := by
  set F := fun (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) Ω p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) - μ * Wkp.value 2 w x
  have hF := memLp_contraction_sub_mul_and_lpNorm_le (p := p) (Ω := Ω) ha hΛ0 hΛ μ
  have hlip : ∀ w w', lpNorm (F w) p (volume.restrict Ω) ≤
      lpNorm (F w') p (volume.restrict Ω) + (m ^ 2 * Λ + |μ|) * dist w w' := by
    intro w w'
    have hsub : F w - F w' =ᵐ[volume.restrict Ω] F (w - w') := by
      filter_upwards [Lp.coeFn_sub (Wkp.iteratedGradient 1 w) (Wkp.iteratedGradient 1 w'),
        Lp.coeFn_sub (Wkp.value 2 w) (Wkp.value 2 w')] with x hDx hvx
      simp only [F, Pi.sub_apply]
      rw [Wkp.iteratedGradient_sub, Wkp.value_sub, hDx, hvx, Pi.sub_apply, Pi.sub_apply, map_sub]
      ring
    rw [dist_eq_norm]
    exact (lpNorm_le_lpNorm_add_lpNorm_sub' (hF w').1 Fact.out).trans
      (add_le_add_right ((lpNorm_congr_ae hsub).trans_le (hF (w - w')).2) _)
  exact (LipschitzWith.of_le_add_mul' _ hlip).continuous

/-- **Density.** For `a` a.e. strongly measurable with `|aᵢⱼ| ≤ Λ` and `p < ∞`, a bound
`μ ‖φ‖ ≤ K ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖` for `C²` functions with compact support extends to all of
`W^{2,p}(ℝ^m)`. -/
theorem mul_norm_value_le_of_forall_contDiff (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ : ∀ x i j, |a x i j| ≤ Λ) {μ K : ℝ}
    (hsmooth : ∀ {φ : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℝ}, MemLp g p volume →
      (∀ x, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) →
      μ * lpNorm φ p volume ≤ K * lpNorm g p volume)
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) ⊤ p 2) :
    μ * ‖Wkp.value 2 u‖ ≤ K * lpNorm (fun x => Matrix.contraction (a x)
      (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) p volume := by
  have hΛ' : ∀ x i j, |a x i j| ≤ max Λ 0 := fun x i j => (hΛ x i j).trans (le_max_left _ _)
  set F := fun (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) ⊤ p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 w x) - μ * Wkp.value 2 w x
  have hcont : Continuous fun w => lpNorm (F w) p volume := by
    simpa only [Measure.restrict_coe_opens_top] using
      continuous_lpNorm_contraction_sub_mul (p := p) (Ω := ⊤) ha (le_max_right Λ 0) hΛ' μ
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on u (isClosed_le ?_
    (continuous_const.mul hcont)) fun ψ => ?_
  · simp only [← Wkp.valueL_apply]
    exact continuous_const.mul (Wkp.valueL 2).continuous.norm
  have hψ : ContDiff ℝ 2 (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := ψ.contDiff.of_le (by simp)
  have hval := Wkp.value_ofTestFunctionₗ_top_ae (mu := volume) (p := p) 2 ψ
  have hH := (Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn _ hψ.contDiffOn
    (hval.filter_mono (Measure.ae_restrict_coe_opens_top _).le)).filter_mono
      Measure.ae_le_ae_restrict_coe_opens_top
  have hFg : F (Wkp.ofTestFunctionₗ 2 ψ) =ᵐ[volume] fun x => ∑ i, ∑ j, a x i j *
      fderiv ℝ (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin m) → ℝ)) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) - μ * ψ x := by
    filter_upwards [hH, hval] with x hx hv
    simp only [F, Matrix.contraction_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, hx, hv]
  have hnorm : ‖Wkp.value 2 (Wkp.ofTestFunctionₗ (mu := volume) (p := p) 2 ψ)‖ =
      lpNorm ψ p volume := by
    rw [Lp.norm_eq_lpNorm_of_restrict_coe_opens_top]
    exact lpNorm_congr_ae hval
  have hFm : MemLp (F (Wkp.ofTestFunctionₗ 2 ψ)) p volume := by
    simpa only [Measure.restrict_coe_opens_top] using
      (memLp_contraction_sub_mul_and_lpNorm_le (p := p) ha (le_max_right Λ 0) hΛ' μ
        (Wkp.ofTestFunctionₗ 2 ψ)).1
  rw [hnorm, lpNorm_congr_ae hFg]
  exact hsmooth hψ ψ.hasCompactSupport (hFm.ae_eq hFg) fun x => rfl

/-- **Density on a half-space.** Let `H = {x | c₀ < ⟪x, ν⟫}` with `ν ≠ 0`, `p < ∞`, and let `a`
be a.e. strongly measurable with `|aᵢⱼ| ≤ Λ`. A bound `μ ‖φ‖ ≤ K ‖∑ᵢⱼ aᵢⱼ ∂ᵢ∂ⱼφ - μ φ‖` on `H`
for the `C²` functions `φ` with compact support that are odd with respect to the reflection `ρ`
in `∂H` extends to every `u ∈ W^{2,p}(H)` vanishing on `∂H`. -/
theorem mul_norm_value_le_of_forall_contDiff_of_inner_lt (hp_top : p ≠ ⊤)
    {a : EuclideanSpace ℝ (Fin m) → Matrix (Fin m) (Fin m) ℝ} (ha : AEStronglyMeasurable a volume)
    {Λ : ℝ} (hΛ : ∀ x i j, |a x i j| ≤ Λ) {μ K : ℝ}
    {H : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin m))} {ν : EuclideanSpace ℝ (Fin m)}
    {c₀ : ℝ} (hν : ν ≠ 0) (hH : ∀ x, x ∈ H ↔ c₀ < ⟪x, ν⟫_ℝ)
    (hsmooth : ∀ {φ : EuclideanSpace ℝ (Fin m) → ℝ}, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∀ x, φ (hyperplaneReflection ν c₀ x) = -φ x) →
      ∀ {g : EuclideanSpace ℝ (Fin m) → ℝ}, MemLp g p (volume.restrict H) →
      (∀ x ∈ H, g x = ∑ i, ∑ j, a x i j * fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) - μ * φ x) →
      μ * lpNorm φ p (volume.restrict H) ≤ K * lpNorm g p (volume.restrict H))
    (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) H p 2)
    (hu : Wkp.firstOrder 1 u ∈ w1p0Submodule volume H p) :
    μ * ‖Wkp.value 2 u‖ ≤ K * lpNorm (fun x => Matrix.contraction (a x)
      (Wkp.iteratedGradient 1 u x) - μ * Wkp.value 2 u x) p (volume.restrict H) := by
  have hΛ' : ∀ x i j, |a x i j| ≤ max Λ 0 := fun x i j => (hΛ x i j).trans (le_max_left _ _)
  set ρ := hyperplaneReflection ν c₀
  set T := Wkp.restrictSubCompHyperplaneReflectionL (p := p) 2 ν c₀ H
  set F := fun (v : Wkp (volume : Measure (EuclideanSpace ℝ (Fin m))) H p 2) x =>
    Matrix.contraction (a x) (Wkp.iteratedGradient 1 v x) - μ * Wkp.value 2 v x
  obtain ⟨w, rfl⟩ := Wkp.exists_restrictSubCompHyperplaneReflectionL_eq hν hH u hu
  refine (Wkp.denseRange_ofTestFunctionₗ_top hp_top 2).induction_on w (isClosed_le ?_
    (continuous_const.mul ((continuous_lpNorm_contraction_sub_mul ha (le_max_right Λ 0) hΛ' μ).comp
      T.continuous))) fun ψ => ?_
  · simp only [← Wkp.valueL_apply]
    exact continuous_const.mul ((Wkp.valueL 2).continuous.comp T.continuous).norm
  -- On a test function `ψ`, `T ψ` is the odd smooth function `φ = ψ - ψ ∘ ρ` on `H`.
  set φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => ψ x - ψ (ρ x)
  have hψ : ContDiff ℝ 2 (ψ : EuclideanSpace ℝ (Fin m) → ℝ) := ψ.contDiff.of_le (by simp)
  have hφ : ContDiff ℝ 2 φ := hψ.sub (hψ.comp ρ.toAffineIsometry.toContinuousAffineMap.contDiff)
  have hφc : HasCompactSupport φ :=
    ψ.hasCompactSupport.sub (ψ.hasCompactSupport.comp_homeomorph ρ.toHomeomorph)
  have hodd : ∀ x, φ (ρ x) = -φ x := fun x => by
    simp only [φ, ρ, hyperplaneReflection_hyperplaneReflection]
    ring
  have hψv := Wkp.value_ofTestFunctionₗ_top_ae (mu := volume) (p := p) 2 ψ
  have hval : (Wkp.value 2 (T (Wkp.ofTestFunctionₗ 2 ψ)) : EuclideanSpace ℝ (Fin m) → ℝ)
      =ᵐ[volume.restrict H] φ := by
    filter_upwards [Wkp.value_restrictSubCompHyperplaneReflectionL_ae 2 ν c₀ H
      (Wkp.ofTestFunctionₗ (p := p) 2 ψ),
      ae_restrict_of_ae hψv, ae_restrict_of_ae ((measurePreserving_hyperplaneReflection volume ν
        c₀).quasiMeasurePreserving.ae_eq_comp hψv)] with x h1 h2 h3
    simp only [Function.comp_apply] at h3
    rw [h1, h2, h3]
  have hFg : F (T (Wkp.ofTestFunctionₗ 2 ψ)) =ᵐ[volume.restrict H] fun x => ∑ i, ∑ j,
      a x i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) - μ * φ x := by
    filter_upwards [Wkp.iteratedGradient_one_single_apply_ae_eq_of_contDiffOn _ hφ.contDiffOn hval,
      hval] with x hx hv
    simp only [F, Matrix.contraction_apply, EuclideanSpace.inner_single_right, one_mul,
      conj_trivial, hx, hv]
  rw [Lp.norm_eq_lpNorm_of_ae_eq hval, lpNorm_congr_ae hFg]
  exact hsmooth hφ hφc hodd ((memLp_contraction_sub_mul_and_lpNorm_le ha (le_max_right Λ 0) hΛ' μ
    (T (Wkp.ofTestFunctionₗ 2 ψ))).1.ae_eq hFg) fun x _ => rfl


end Density

end PDE

end TauCeti
