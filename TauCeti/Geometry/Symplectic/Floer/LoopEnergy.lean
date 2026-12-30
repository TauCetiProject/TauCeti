/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve
public import TauCeti.Geometry.Symplectic.Floer.Tameness
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
import TauCeti.Geometry.Manifold.MFDeriv.LoopIntegral

/-!
# Integrals of one-forms along loops and the energy of the loop

Let `ω` be a two-form on a compact manifold taming an almost complex structure `J₀`. The energy of
a `C¹` loop `γ` on `[a, b]` is `∫ ω(γ', J₀ γ')`. For a `C¹` vector field `Y`, the integral of the
one-form `ω(Y, ·)` along `γ` is at most `C (b - a)` times that energy, with `C` independent of `γ`
(`TauCeti.SmoothTwoForm.Tames.exists_nonneg_forall_abs_integral_eval₂_curveVelocity_le`). The bound
is quadratic in the speed, and the loop need not be short.

It combines the bound
`TauCeti.Manifold.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le` for line integrals
along loops with the uniform tameness of `J₀` on the compact manifold.

## Main results

* `TauCeti.SmoothTwoForm.continuous_eval₂_curveVelocity_apply`: the energy density
  `ω(γ', J₀ γ')` of a `C¹` curve is continuous.
* `TauCeti.SmoothTwoForm.Tames.exists_nonneg_forall_abs_integral_eval₂_curveVelocity_le`: the
  integral of a one-form along a loop is bounded by the energy of the loop.

## References

* A. Floer, *Witten's complex and infinite dimensional Morse theory*, J. Differential Geom.
  **30** (1989), 207–221.
* D. Salamon and E. Zehnder, *Morse theory for periodic solutions of Hamiltonian systems and the
  Maslov index*, Comm. Pure Appl. Math. **45** (1992), 1303–1360, Section 7.
-/

public section

open Bundle Function MeasureTheory Set
open scoped Manifold

namespace TauCeti.SmoothTwoForm

variable {E G M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- The velocity of a `C¹` curve is a continuous curve in the tangent bundle. -/
private theorem continuous_curveVelocity_mk {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    Continuous fun t ↦ TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t)
      (Manifold.curveVelocity I γ t) :=
  (hγ.contMDiff_curveVelocityLift (m := 0) (by simp)).continuous.congr fun t ↦
    Manifold.curveVelocityLift_apply ..

/-- The energy density `ω(γ', J₀ γ')` of a `C¹` curve is continuous. -/
theorem continuous_eval₂_curveVelocity_apply {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    Continuous fun t ↦ ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
      (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
  have hv : ContMDiff 𝓘(ℝ) I.tangent 0 fun t ↦
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) (γ t) (Manifold.curveVelocity I γ t) :=
    contMDiff_zero_iff.2 (continuous_curveVelocity_mk hγ)
  exact (SmoothForm.contMDiff_apply (n := 0) ω hv (J₀.contMDiff_apply hv)).continuous

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]

/-- **The integral of a one-form along a loop is bounded by its energy.** Let `ω` be a two-form on a
compact manifold taming `J₀`, and `Y` a `C¹` vector field. There is a constant `C`
such that `|∫ ω(Y(γ), γ')| ≤ C (b - a) ∫ ω(γ', J₀ γ')` for every `C¹` curve `γ` on `[a, b]` with
`γ a = γ b`. The bound is quadratic in the speed, and the loop need not be short. -/
theorem Tames.exists_nonneg_forall_abs_integral_eval₂_curveVelocity_le
    (hJ : ω.Tames J₀) {Y : ∀ x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent 1 fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : ℝ → M} {a b : ℝ}, ContMDiff 𝓘(ℝ) I 1 γ → a ≤ b → γ a = γ b →
      |∫ t in a..b, ω.eval₂ (γ t) (Y (γ t)) (Manifold.curveVelocity I γ t)| ≤
        C * (b - a) * ∫ t in a..b, ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
  have hω := hJ.isNondegenerate
  obtain ⟨n, e, he, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  have hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 fun x ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x
        (ω.flat x (Y x)) := (ω.contMDiff_flat.of_le (by simp)).clm_bundle_apply hY
  obtain ⟨B, hB, hle⟩ := Manifold.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le
    (he.of_le (by simp)) (fun x ↦ injective_mvfderiv_iff.2 (hinj x)) hβ
  obtain ⟨c, hc, htame⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (P := ℝ)
    (J := fun _ ↦ J₀.almostComplexStructureAt) (isCompact_singleton (x := 0)) isCompact_univ
    (fun α _ ↦ ((Floer.contDiffOn_almostComplexInChartAt_const J₀ α (n := 0)).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl)))
    (fun _ _ x _ ↦ hω.tames_iff.1 hJ x)
    ((he.of_le (by simp)).prodMk_space hB)
  refine ⟨c⁻¹, inv_nonneg.2 hc.le, fun {γ a b} hγ hab h ↦ ?_⟩
  have hQ := continuous_eval₂_curveVelocity_apply (ω := ω) (J₀ := J₀) hγ
  set p : M → EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x ↦ (e x, B x)
  have hp : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) 1 p :=
    (he.of_le (by simp)).prodMk_space hB
  have hw : Continuous fun t ↦
      ‖mvfderiv I p (γ t) (Manifold.curveVelocity I γ t)‖ ^ 2 := by
    have h := ((hp.comp hγ).contDiff.continuous_deriv le_rfl).norm.pow 2
    refine h.congr fun t ↦ ?_
    rw [Pi.pow_apply, Manifold.deriv_comp_curve (hp.mdifferentiable one_ne_zero _)
      (hγ.mdifferentiable one_ne_zero t)]
  calc |∫ t in a..b, ω.eval₂ (γ t) (Y (γ t)) (Manifold.curveVelocity I γ t)|
      ≤ (b - a) * ∫ t in a..b, ‖mvfderiv I p (γ t) (Manifold.curveVelocity I γ t)‖ ^ 2 := by
        simpa only [flat_apply, Real.norm_eq_abs] using hle hγ hab h
    _ ≤ (b - a) * ∫ t in a..b, c⁻¹ * ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
        refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono hab
          (hw.intervalIntegrable _ _) ((continuous_const.mul hQ).intervalIntegrable _ _)
          fun t ↦ ?_) (sub_nonneg.2 hab)
        have h := htame 0 rfl (γ t) (mem_univ _) (Manifold.curveVelocity I γ t)
        rw [hω.symplecticFormAt_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          at h
        exact (le_inv_mul_iff₀ hc).2 h
    _ = c⁻¹ * (b - a) * ∫ t in a..b, ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
        rw [intervalIntegral.integral_const_mul]; ring

end TauCeti.SmoothTwoForm
