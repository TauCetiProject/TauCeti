/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# The equation of a cutoff of a weak solution

Let `a` be measurable and uniformly elliptic on an open set `Ω`, and let `w ∈ H¹(Ω)` solve
`-∂ᵢ(aⁱʲ ∂ⱼw) = 0` weakly against `H¹₀(Ω)`. For a smooth `η` with `η` and `∇η` bounded on `Ω`, the
product `η w` solves

`-∂ᵢ(aⁱʲ ∂ⱼ(η w)) = f - ∂ᵢGⁱ` against `H¹₀(Ω)`, with `f = -⟪∇η, a ∇w⟫` and `G = w a ∇η`.

No regularity of `a` beyond measurability is needed, and `η` need not be compactly supported in
`Ω`.

## Main declarations

* `TauCeti.PDE.energyFormH1_contDiffSMul_eq_setIntegral`: the equation of `η w`, as one integral.
* `TauCeti.PDE.aestronglyMeasurable_cutoffData`: the data `f` and `G` are measurable.
* `TauCeti.PDE.energyFormH1_contDiffSMul_eq_add`: the equation of `η w` in the form `f - div G`.
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ENNReal InnerProductSpace Gradient Matrix

namespace TauCeti

namespace PDE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure]

/-- **A cutoff of a weak solution.** If `w ∈ H¹(Ω)` solves `-∂ᵢ(aⁱʲ ∂ⱼw) = 0` weakly and `η` is
smooth with `η` and `∇η` bounded on `Ω`, then `η w` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(η w)) = -⟪∇η, a ∇w⟫ - ∂ᵢ(w aⁱʲ ∂ⱼη)` against `H¹₀(Ω)`. -/
theorem energyFormH1_contDiffSMul_eq_setIntegral {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {w : W1p mu Omega 2}
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) = 0)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x ∈ Omega, |η x| ≤ N) (hgradN : ∀ x ∈ Omega, ‖∇ η x‖ ≤ N)
    (φ : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 (W1p.contDiffSMul η hη hN hηN hgradN w) (φ : W1p mu Omega 2) =
      ∫ x in Omega, (-matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x) *
          W1p.value (φ : W1p mu Omega 2) x +
        W1p.value w x *
          matrixBilinearForm (a x) (W1p.gradient (φ : W1p mu Omega 2) x) (∇ η x)) ∂mu := by
  -- Test the equation of `w` with `η φ ∈ H¹₀(Ω)` and subtract.
  have hψ := W1p.contDiffSMul_mem_w1p0Submodule hη hN hηN hgradN φ.property
  have h0 := hw ⟨_, hψ⟩
  rw [energyFormH1_zero_zero_eq_setIntegral] at h0 ⊢
  rw [← sub_zero (∫ x in Omega, _ ∂mu), ← h0, ← integral_sub
    (h.integrable_matrixBilinearForm_gradient ha _ _)
    (h.integrable_matrixBilinearForm_gradient ha _ _)]
  refine integral_congr_ae ?_
  filter_upwards [W1p.gradient_contDiffSMul_ae hη hN hηN hgradN w,
    W1p.gradient_contDiffSMul_ae hη hN hηN hgradN (φ : W1p mu Omega 2)] with x h1 h2
  rw [h1, h2]
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

omit [DecidableEq ι] in
/-- The data `f = -⟪∇η, a ∇w⟫` and `G = w a ∇η` of the equation of a cutoff `η w` of a weak
solution (`TauCeti.PDE.energyFormH1_contDiffSMul_eq_add`) are measurable. The field `G` is written
as the vector representing the functional `ξ ↦ w ⟪∇η, aᵀ ξ⟫`. -/
theorem aestronglyMeasurable_cutoffData {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (w : W1p mu Omega 2) {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) :
    AEStronglyMeasurable (fun x => matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x))
        (mu.restrict Omega) ∧
      AEStronglyMeasurable (fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
        (W1p.value w x • matrixBilinearForm (a x)ᵀ (∇ η x))) (mu.restrict Omega) := by
  have hgradη := (hη.continuous_gradient (by simp)).aestronglyMeasurable (μ := mu.restrict Omega)
  have hcomp : Continuous fun q : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) ×
      EuclideanSpace ℝ ι => q.1 q.2 := by fun_prop
  have hflux : AEStronglyMeasurable (fun x => matrixBilinearForm (a x)ᵀ (∇ η x))
      (mu.restrict Omega) :=
    hcomp.comp_aestronglyMeasurable ((continuous_matrixBilinearForm.comp_aestronglyMeasurable
      (continuous_id.matrix_transpose.comp_aestronglyMeasurable ha)).prodMk hgradη)
  exact ⟨aestronglyMeasurable_matrixBilinearForm_apply
      (continuous_matrixBilinearForm.comp_aestronglyMeasurable ha) hgradη
      (Lp.aestronglyMeasurable _),
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.value w)).smul hflux)⟩

/-- **A cutoff of a weak solution, as `f - div G`.** In the setting of
`TauCeti.PDE.energyFormH1_contDiffSMul_eq_setIntegral`, `η w` solves
`-∂ᵢ(aⁱʲ ∂ⱼ(η w)) = f - div G` against `H¹₀(Ω)` with `f = -⟪∇η, a ∇w⟫` and `G = w a ∇η`, both
pairings with a test function being integrable. -/
theorem energyFormH1_contDiffSMul_eq_add {Omega : Opens (EuclideanSpace ℝ ι)}
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (h : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega)) {w : W1p mu Omega 2}
    (hw : ∀ v : W1p0 mu Omega 2, energyFormH1 a 0 0 w (v : W1p mu Omega 2) = 0)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) {N : ℝ} (hN : 0 ≤ N)
    (hηN : ∀ x ∈ Omega, |η x| ≤ N) (hgradN : ∀ x ∈ Omega, ‖∇ η x‖ ≤ N)
    (φ : W1p0 mu Omega 2) :
    energyFormH1 a 0 0 (W1p.contDiffSMul η hη hN hηN hgradN w) (φ : W1p mu Omega 2) =
      ∫ x in Omega, -matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x) *
          W1p.value (φ : W1p mu Omega 2) x ∂mu +
        ∫ x in Omega, ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
          (W1p.value w x • matrixBilinearForm (a x)ᵀ (∇ η x)),
            W1p.gradient (φ : W1p mu Omega 2) x⟫_ℝ ∂mu := by
  obtain ⟨hfm, hGm⟩ := aestronglyMeasurable_cutoffData ha w hη
  -- Both data are bounded by `Λ N` times an `L²` function, so their pairings are integrable.
  have hB : ∀ x ∈ Omega, ‖matrixBilinearForm (a x)‖ * ‖∇ η x‖ ≤ Lam * N ∧
      ‖matrixBilinearForm (a x)ᵀ‖ * ‖∇ η x‖ ≤ Lam * N := fun x hx =>
    ⟨mul_le_mul (h.opNorm_matrixBilinearForm_le hx) (hgradN x hx) (norm_nonneg _) h.upper_nonneg,
      mul_le_mul (h.transpose.opNorm_matrixBilinearForm_le hx) (hgradN x hx) (norm_nonneg _)
        h.upper_nonneg⟩
  have hf : Integrable (fun x => -matrixBilinearForm (a x) (∇ η x) (W1p.gradient w x) *
      W1p.value (φ : W1p mu Omega 2) x) (mu.restrict Omega) := by
    refine (((Lp.memLp (W1p.gradient w)).norm.integrable_mul
      (Lp.memLp (W1p.value (φ : W1p mu Omega 2))).norm).const_mul (Lam * N)).mono'
      (hfm.neg.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    rw [Pi.mul_apply, norm_mul, norm_neg, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (((matrixBilinearForm (a x)).le_opNorm₂ _ _).trans
      (mul_le_mul_of_nonneg_right (hB x hx).1 (norm_nonneg _))) (norm_nonneg _)
  have hG : Integrable (fun x => ⟪(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm
      (W1p.value w x • matrixBilinearForm (a x)ᵀ (∇ η x)),
        W1p.gradient (φ : W1p mu Omega 2) x⟫_ℝ) (mu.restrict Omega) := by
    refine (((Lp.memLp (W1p.value w)).norm.integrable_mul
      (Lp.memLp (W1p.gradient (φ : W1p mu Omega 2))).norm).const_mul (Lam * N)).mono'
      (hGm.inner (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet] with x hx
    refine (norm_inner_le_norm _ _).trans ?_
    have hGx : ‖matrixBilinearForm (a x)ᵀ (∇ η x)‖ ≤ Lam * N :=
      ((matrixBilinearForm (a x)ᵀ).le_opNorm (∇ η x)).trans (hB x hx).2
    rw [Pi.mul_apply, LinearIsometryEquiv.norm_map, norm_smul]
    nlinarith [mul_nonneg (norm_nonneg (W1p.value w x))
      (norm_nonneg (W1p.gradient (φ : W1p mu Omega 2) x))]
  rw [energyFormH1_contDiffSMul_eq_setIntegral h ha hw hη hN hηN hgradN φ, ← integral_add hf hG]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [InnerProductSpace.toDual_symm_apply, smul_apply, smul_eq_mul,
    matrixBilinearForm_transpose_apply]

end PDE

end TauCeti
