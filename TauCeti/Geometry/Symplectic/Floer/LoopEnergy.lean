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
import TauCeti.Geometry.Manifold.MFDeriv.Curve.LoopIntegral

/-!
# Integrals of one-forms along loops and the energy of the loop

Let `ω` be a two-form on a compact manifold taming an almost complex structure `J₀`. The energy of
a `C¹` loop `γ` on `[a, b]` is `∫ ω(γ', J₀ γ')`. The integral of a `C¹` one-form `β` along `γ` is at
most `C (b - a)` times that energy, with `C` independent of `γ`
(`TauCeti.SmoothTwoForm.Tames.exists_nonneg_forall_abs_integral_apply_curveVelocity_le`). The bound
is quadratic in the speed, and the loop need not be short.

It combines the bound
`ContMDiff.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le` for line integrals
along loops with the uniform tameness of `J₀` on the compact manifold.

## Main results

* `TauCeti.SmoothTwoForm.continuousOn_eval₂_curveVelocityWithin_apply` and
  `TauCeti.SmoothTwoForm.continuous_eval₂_curveVelocity_apply`: the energy density `ω(γ', J₀ γ')`
  of a `C¹` curve is continuous.
* `TauCeti.SmoothTwoForm.Tames.exists_nonneg_forall_abs_integral_apply_curveVelocity_le`: the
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

/-- The energy density `ω(γ', J₀ γ')` of a curve that is `C¹` on a set `s` with unique derivatives,
with the velocity taken within `s`, is continuous on `s`. -/
theorem continuousOn_eval₂_curveVelocityWithin_apply (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) {γ : ℝ → M} {s : Set ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ) I 1 γ s) (hs : UniqueDiffOn ℝ s) :
    ContinuousOn (fun t ↦ ω.eval₂ (γ t) (Manifold.curveVelocityWithin I γ s t)
      (J₀ (γ t) (Manifold.curveVelocityWithin I γ s t))) s := by
  -- The density is the function `v ↦ ω(v, J₀ v)` on the tangent bundle along the velocity lift.
  have hv : ContMDiff I.tangent I.tangent 0 fun v : TangentBundle I M ↦
      TotalSpace.mk' E (E := (TangentSpace I : M → Type _)) v.proj v.snd := contMDiff_id
  refine ((SmoothForm.contMDiff_apply (n := 0) ω hv
    (J₀.contMDiff_apply hv)).continuous.comp_continuousOn
      (hγ.continuousOn_curveVelocityLiftWithin hs.uniqueMDiffOn)).congr fun t _ ↦ ?_
  rw [Function.comp_apply, Manifold.curveVelocityLiftWithin_apply]

/-- The energy density `ω(γ', J₀ γ')` of a `C¹` curve is continuous. -/
theorem continuous_eval₂_curveVelocity_apply (ω : SmoothTwoForm I M)
    (J₀ : SmoothAlmostComplexStructure I M) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) :
    Continuous fun t ↦ ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
      (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
  simpa only [Manifold.curveVelocityWithin_univ, continuousOn_univ] using
    ω.continuousOn_eval₂_curveVelocityWithin_apply J₀ hγ.contMDiffOn uniqueDiffOn_univ

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- **The integral of a one-form along a loop is bounded by its energy.** Let `ω` be a two-form on a
compact manifold taming `J₀`, and `β` a `C¹` one-form. There is a constant `C` such that
`|∫ β(γ')| ≤ C (b - a) ∫ ω(γ', J₀ γ')` for every `C¹` curve `γ` on `[a, b]` with `γ a = γ b`. The
bound is quadratic in the speed, and the loop need not be short. -/
theorem Tames.exists_nonneg_forall_abs_integral_apply_curveVelocity_le
    (hJ : ω.Tames J₀) {β : ∀ x : M, TangentSpace I x →L[ℝ] ℝ}
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 fun x ↦
      TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun x : M ↦ TangentSpace I x →L[ℝ] ℝ) x (β x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {γ : ℝ → M} {a b : ℝ},
      ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b) → a ≤ b → γ a = γ b →
      |∫ t in a..b, β (γ t) (Manifold.curveVelocity I γ t)| ≤
        C * (b - a) * ∫ t in a..b, ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
  have hω := hJ.isNondegenerate
  obtain ⟨n, e, he, -, hinj⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  obtain ⟨B, hB, hle⟩ :=
    (he.of_le (by simp)).exists_contMDiff_forall_norm_integral_apply_curveVelocity_le
    (fun x ↦ injective_mvfderiv_iff.2 (hinj x)) hβ
  obtain ⟨c, hc, htame⟩ := hω.exists_pos_forall_mul_norm_mvfderiv_sq_le (P := ℝ)
    (J := fun _ ↦ J₀.almostComplexStructureAt) (isCompact_singleton (x := 0)) isCompact_univ
    (fun α _ ↦ ((Floer.contDiffOn_almostComplexInChartAt_const J₀ α (n := 0)).continuousOn.mono
      (prod_mono (subset_univ _) subset_rfl)))
    (fun _ _ x _ ↦ hω.tames_iff.1 hJ x)
    ((he.of_le (by simp)).prodMk_space hB)
  refine ⟨c⁻¹, inv_nonneg.2 hc.le, fun {γ a b} hγ hab h ↦ ?_⟩
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  -- On `(a, b)` the energy density is that of the velocity within `[a, b]`.
  have hQ : IntervalIntegrable (fun t ↦ ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
      (J₀ (γ t) (Manifold.curveVelocity I γ t))) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    refine ((ω.continuousOn_eval₂_curveVelocityWithin_apply J₀ hγ
      (uniqueDiffOn_Icc hlt)).integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun t ht ↦ ?_) measurableSet_Ioo
    simp only [Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  set p : M → EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun x ↦ (e x, B x)
  calc |∫ t in a..b, β (γ t) (Manifold.curveVelocity I γ t)|
      ≤ (b - a) * ∫ t in a..b, ‖mvfderiv I p (γ t) (Manifold.curveVelocity I γ t)‖ ^ 2 := by
        simpa only [Real.norm_eq_abs] using hle hγ hab h
    _ ≤ (b - a) * ∫ t in a..b, c⁻¹ * ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (hQ.const_mul _).1 (ae_of_all _ fun t ↦ ?_)) (sub_nonneg.2 hab)
        have h := htame 0 rfl (γ t) (mem_univ _) (Manifold.curveVelocity I γ t)
        rw [hω.symplecticFormAt_apply, SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
          at h
        exact (le_inv_mul_iff₀ hc).2 h
    _ = c⁻¹ * (b - a) * ∫ t in a..b, ω.eval₂ (γ t) (Manifold.curveVelocity I γ t)
          (J₀ (γ t) (Manifold.curveVelocity I γ t)) := by
        rw [intervalIntegral.integral_const_mul]; ring

end TauCeti.SmoothTwoForm
