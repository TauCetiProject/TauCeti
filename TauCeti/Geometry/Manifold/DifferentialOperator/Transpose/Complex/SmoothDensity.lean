/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Complexification
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.SmoothDensity
import TauCeti.Geometry.Manifold.ContMDiffMap.Integrable

/-!
# Integrals of complex differential operators for a smooth positive density

Let `M` be a σ-compact Hausdorff manifold without boundary, modelled on a finite-dimensional real
normed space, and let `μ` be a measure on `M` with a smooth positive density
(`TauCeti.HasSmoothPositiveDensity`) that is finite on compact sets. For a complex differential
operator `D` of order at most `m` on the complex-valued smooth functions, in Grothendieck's sense
for commutators with multiplication by complex-valued smooth functions, there is a smooth
complex-valued function `h` with

`∫ D g dμ = ∫ g h dμ`

for every compactly supported smooth complex-valued `g`
(`LinearMap.exists_forall_integral_apply_eq_integral_mul_of_hasSmoothPositiveDensity`). This is
the first step towards transposes of operators between complex vector bundles.

On real-valued functions, `D` is `A + i B` for the real differential operators
`A = Re ∘ D ∘ ofReal` and `B = Im ∘ D ∘ ofReal`
(`TauCeti.re_comp_restrictScalars_comp_ofReal_mem_differentialOperators`), which have formal
transposes `Aᵗ` and `Bᵗ` for `μ`
(`LinearMap.isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity`), and
`h = Aᵗ 1 + i Bᵗ 1`. A complex-valued `g` is `Re g + i Im g`, and `D` is complex-linear.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §6.1 (transposes of differential operators).
-/

public section

noncomputable section

open MeasureTheory TauCeti
open scoped ContDiff Manifold

namespace LinearMap

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasureOnCompacts μ]

omit [FiniteDimensional ℝ EM] [MeasureSpace EM] [BorelSpace EM]
  [(volume : Measure EM).IsAddHaarMeasure] [IsManifold 𝓘(ℝ, EM) ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- If `∫ D u dμ = ∫ u h dμ` for the compactly supported real-valued `u`, then
`∫ D g dμ = ∫ g h dμ` for the compactly supported complex-valued `g`, since `D` is complex-linear
and `g = Re g + i Im g`. -/
private theorem forall_integral_apply_eq_of_forall_ofReal
    {D : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hreal : ∀ u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯, HasCompactSupport u →
      ∫ x, D (ContMDiffMap.ofReal u) x ∂μ = ∫ x, (u x : ℂ) * h x ∂μ)
    (hDint : ∀ u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯, HasCompactSupport u →
      Integrable (fun x ↦ D (ContMDiffMap.ofReal u) x) μ)
    {g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯} (hg : HasCompactSupport g) :
    ∫ x, D g x ∂μ = ∫ x, g x * h x ∂μ := by
  have hre : HasCompactSupport g.re :=
    hg.mono' fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have him : HasCompactSupport g.im :=
    hg.mono' fun x hx ↦ subset_tsupport _ fun h0 ↦ hx (by simp [h0])
  have huh {u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯} (hu : HasCompactSupport u) :
      Integrable (fun x ↦ (u x : ℂ) * h x) μ := by
    simpa using ContMDiffMap.integrable_mul_of_hasCompactSupport (μ := μ)
      (f := ContMDiffMap.ofReal u) (g := h) (.inl (by simpa [HasCompactSupport] using hu))
  have hsplit : D g = D (ContMDiffMap.ofReal g.re) + Complex.I • D (ContMDiffMap.ofReal g.im) := by
    conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im g]
    rw [map_add, map_smul]
  have hg' (x : M) : g x * h x = (g.re x : ℂ) * h x + Complex.I * ((g.im x : ℂ) * h x) := by
    conv_lhs => rw [← ContMDiffMap.ofReal_re_add_I_smul_im g]
    simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
      ContMDiffMap.ofReal_apply]
    ring
  rw [hsplit]
  simp only [ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply, hg']
  rw [integral_add (hDint _ hre) ((hDint _ him).const_mul _), integral_add (huh hre)
    ((huh him).const_mul _), integral_const_mul, integral_const_mul, hreal _ hre, hreal _ him]

omit [MeasureSpace EM] [BorelSpace EM] [(volume : Measure EM).IsAddHaarMeasure]
  [SigmaCompactSpace M] in
/-- On real-valued functions, let `D u = A u + i B u` for real differential operators `A` and `B`
with formal transposes `A'` and `B'`. Then `∫ D u dμ = ∫ u (A' 1 + i B' 1) dμ` for compactly
supported `u`, and `D u` is integrable. -/
private theorem integral_apply_ofReal_eq {m : ℕ}
    {D : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    {A B A' B' : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ →ₗ[ℝ] C^∞⟮𝓘(ℝ, EM), M; ℝ⟯}
    (hDu : ∀ u x, D (ContMDiffMap.ofReal u) x = (A u x : ℂ) + (B u x : ℂ) * Complex.I)
    (hA : A ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯
      C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ m)
    (hB : B ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ C^∞⟮𝓘(ℝ, EM), M; ℝ⟯
      C^∞⟮𝓘(ℝ, EM), M; ℝ⟯ m)
    (hA' : A.IsFormalTranspose A' μ) (hB' : B.IsFormalTranspose B' μ)
    {u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯} (hu : HasCompactSupport u) :
    ∫ x, D (ContMDiffMap.ofReal u) x ∂μ =
        ∫ x, (u x : ℂ) * ((A' 1 x : ℂ) + (B' 1 x : ℂ) * Complex.I) ∂μ ∧
      Integrable (fun x ↦ D (ContMDiffMap.ofReal u) x) μ := by
  have hAu : Integrable (A u) μ := (A u).contMDiff.continuous.integrable_of_hasCompactSupport
    (hu.mono' ((subset_tsupport _).trans (tsupport_differentialOperators_apply_subset hA u)))
  have hBu : Integrable (B u) μ := (B u).contMDiff.continuous.integrable_of_hasCompactSupport
    (hu.mono' ((subset_tsupport _).trans (tsupport_differentialOperators_apply_subset hB u)))
  have hint (a : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯) : Integrable (fun x ↦ u x * a x) μ :=
    ContMDiffMap.integrable_mul_of_hasCompactSupport (.inl hu)
  have e₁ : ∫ x, A u x ∂μ = ∫ x, u x * A' 1 x ∂μ := by
    simpa using hA'.integral_mul_eq (f := u) (g := 1) (.inl hu)
  have e₂ : ∫ x, B u x ∂μ = ∫ x, u x * B' 1 x ∂μ := by
    simpa using hB'.integral_mul_eq (f := u) (g := 1) (.inl hu)
  simp_rw [hDu]
  refine ⟨?_, hAu.ofReal.add (hBu.ofReal.mul_const _)⟩
  calc ∫ x, ((A u x : ℂ) + (B u x : ℂ) * Complex.I) ∂μ
      = ((∫ x, A u x ∂μ : ℝ) : ℂ) + ((∫ x, B u x ∂μ : ℝ) : ℂ) * Complex.I := by
        rw [integral_add hAu.ofReal (hBu.ofReal.mul_const _), integral_mul_const,
          integral_complex_ofReal, integral_complex_ofReal]
    _ = ((∫ x, u x * A' 1 x ∂μ : ℝ) : ℂ) + ((∫ x, u x * B' 1 x ∂μ : ℝ) : ℂ) * Complex.I := by
        rw [e₁, e₂]
    _ = _ := by
        rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
          ← integral_add (hint _).ofReal ((hint _).ofReal.mul_const _)]
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        push_cast
        ring

/-- **Integrals of complex differential operators.** With respect to a measure with a smooth
positive density, for a complex differential operator `D` of order at most `m` on the
complex-valued smooth functions there is a smooth function `h` with `∫ D g dμ = ∫ g h dμ` for every
compactly supported `g`: if `A` and `B` are the real and imaginary parts of `D` on real-valued
functions, `h = Aᵗ 1 + i Bᵗ 1` for their formal transposes. -/
theorem exists_forall_integral_apply_eq_integral_mul_of_hasSmoothPositiveDensity {m : ℕ}
    (hμ : HasSmoothPositiveDensity EM μ)
    {D : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hD : D ∈ differentialOperators ℂ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯
      C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯ m) :
    ∃ h : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯, ∀ g : C^∞⟮𝓘(ℝ, EM), M; 𝓘(ℝ, ℂ), ℂ⟯,
      HasCompactSupport g → ∫ x, D g x ∂μ = ∫ x, g x * h x ∂μ := by
  have hA := re_comp_restrictScalars_comp_ofReal_mem_differentialOperators hD
  have hB := im_comp_restrictScalars_comp_ofReal_mem_differentialOperators hD
  have hA' := isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hA
  have hB' := isFormalTranspose_formalTranspose_of_hasSmoothPositiveDensity hμ hB
  set A' :=
    (ContMDiffMap.re ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap).formalTranspose μ
  set B' :=
    (ContMDiffMap.im ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap).formalTranspose μ
  have hDu (u : C^∞⟮𝓘(ℝ, EM), M; ℝ⟯) (x : M) : D (ContMDiffMap.ofReal u) x =
      ((ContMDiffMap.re ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap) u x : ℂ) +
        ((ContMDiffMap.im ∘ₗ D.restrictScalars ℝ ∘ₗ ContMDiffMap.ofReal.toLinearMap) u x : ℂ) *
          Complex.I := by
    simp [Complex.re_add_im]
  have hh (x : M) : (ContMDiffMap.ofReal (A' 1) + Complex.I • ContMDiffMap.ofReal (B' 1)) x =
      (A' 1 x : ℂ) + (B' 1 x : ℂ) * Complex.I := by
    simp [mul_comm]
  refine ⟨ContMDiffMap.ofReal (A' 1) + Complex.I • ContMDiffMap.ofReal (B' 1), fun g hg ↦
    forall_integral_apply_eq_of_forall_ofReal (fun u hu ↦ ?_)
      (fun u hu ↦ (integral_apply_ofReal_eq hDu hA hB hA' hB' hu).2) hg⟩
  simp_rw [hh]
  exact (integral_apply_ofReal_eq hDu hA hB hA' hB' hu).1

end LinearMap
