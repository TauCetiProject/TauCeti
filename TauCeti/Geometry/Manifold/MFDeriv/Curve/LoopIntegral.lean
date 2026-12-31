/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Line integrals of one-forms along loops

Let `β` be a one-form on a manifold `M`, with values in a normed space `G`, and `γ` a `C¹` curve
with `γ a = γ b`. The line integral `∫ t in a..b, β (γ' t)` along the loop is of first order in the
speed of `γ` by its definition, but it is in fact bounded by the integral of the squared speed: if
`β` were constant in a chart containing `γ` then the integral would vanish, and `β` varies at most
in proportion to the length of `γ`. Neither closedness of `β` nor smallness of `γ` is needed.

To state this with a single squared speed for all loops, let `e : M → F` be an immersion into a
normed space. Since the differentials of `e` have smooth left inverses, `β` factors through them:
`β x = B x ∘ de x` for a `C^n` map `B : M → (F →L[ℝ] G)`
(`TauCeti.Manifold.exists_contMDiff_comp_mvfderiv_eq`). Along a loop, `∫ B(γ) (e ∘ γ)'` does not
change when `B(γ t)` is replaced by `B(γ t) - B(γ a)`, and is therefore at most
`(∫ ‖(B ∘ γ)'‖) (∫ ‖(e ∘ γ)'‖)`. Hence, for the map `p = (e, B)` into the normed space
`F × (F →L[ℝ] G)`,
`‖∫ t in a..b, β (γ' t)‖ ≤ (b - a) * ∫ t in a..b, ‖dp (γ' t)‖ ^ 2`
(`TauCeti.Manifold.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le`). On a compact
manifold the right-hand side is bounded by the energy of `γ` for any Riemannian metric, or for any
almost complex structure tamed by a symplectic form.

## Main results

* `TauCeti.Manifold.exists_contMDiff_comp_mvfderiv_eq`: a one-form factors through the differential
  of an immersion into a normed space.
* `TauCeti.Manifold.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le`: the line integral
  of a one-form along a loop is bounded by the integral of its squared speed.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 4.4
  (the isoperimetric inequality for the symplectic action of a loop, of the same nature).
-/

public section

noncomputable section

open Bundle ContinuousLinearMap Function MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **One-forms factor through immersions.** Let `e : M → F` be a `C^(n+1)` map to a normed space
with injective differentials, on a finite-dimensional manifold. Every `C^n` one-form `β` on `M` with
values in `G` is `β x = B x ∘ de x` for a `C^n` map `B` into the continuous linear maps from `F` to
`G`. -/
theorem exists_contMDiff_comp_mvfderiv_eq {n : ℕ∞} {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) (n + 1) e) (hinj : ∀ x, Injective (mvfderiv I e x))
    {β : ∀ x : M, TangentSpace I x →L[ℝ] G}
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G)) n fun x ↦
      TotalSpace.mk' (E →L[ℝ] G) (E := fun x : M ↦ TangentSpace I x →L[ℝ] G) x (β x)) :
    ∃ B : M → F →L[ℝ] G, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) n B ∧
      ∀ x, (B x).comp (mvfderiv I e x) = β x := by
  obtain ⟨r, hr, hre⟩ :=
    he.contMDiff_totalSpaceMk_mvfderiv.exists_contMDiff_clm_bundle_leftInverse
    (W := Bundle.Trivial M F)
    fun x ↦ HasLeftInverse.of_injective_of_finiteDimensional_domain (hinj x)
  have hB := hβ.clm_bundle_comp (V₃ := Bundle.Trivial M G) hr
  refine ⟨fun x ↦ (β x).comp (r x), ?_, fun x ↦ ?_⟩
  · -- In the trivializations of the trivial bundles, `β x ∘ r x` is its own coordinate expression.
    refine fun x₀ ↦ ((contMDiffAt_hom_bundle _).1 (hB x₀)).2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ ?_)
    ext v
    simp [inCoordinates, Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      Bundle.Trivial.symmL_trivialization]
  · exact (ContinuousLinearMap.comp_assoc _ _ _).trans
      ((congrArg (β x).comp (hre x)).trans (comp_id _))

/-- **Line integrals of one-forms along loops are quadratically small.** Let `e : M → F` be a `C²`
map to a normed space with injective differentials, on a finite-dimensional manifold, and `β` a
`C¹` one-form on `M` with values in `G`. There is a `C¹` map `B` into the continuous linear maps
from `F` to `G` such that, for `p = (e, B)`, every `C¹` curve `γ` with `γ a = γ b` satisfies
`‖∫ t in a..b, β (γ' t)‖ ≤ (b - a) * ∫ t in a..b, ‖dp (γ' t)‖ ^ 2`. -/
theorem exists_contMDiff_forall_norm_integral_apply_curveVelocity_le {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 2 e) (hinj : ∀ x, Injective (mvfderiv I e x))
    {β : ∀ x : M, TangentSpace I x →L[ℝ] G}
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G)) 1 fun x ↦
      TotalSpace.mk' (E →L[ℝ] G) (E := fun x : M ↦ TangentSpace I x →L[ℝ] G) x (β x)) :
    ∃ B : M → F →L[ℝ] G, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) 1 B ∧
      ∀ {γ : ℝ → M} {a b : ℝ}, ContMDiff 𝓘(ℝ) I 1 γ → a ≤ b → γ a = γ b →
        ‖∫ t in a..b, β (γ t) (curveVelocity I γ t)‖ ≤ (b - a) * ∫ t in a..b,
          ‖mvfderiv I (fun x ↦ (e x, B x)) (γ t) (curveVelocity I γ t)‖ ^ 2 := by
  obtain ⟨B, hB, hBe⟩ := exists_contMDiff_comp_mvfderiv_eq (n := 1) (he.of_le (by norm_num)) hinj hβ
  refine ⟨B, hB, fun {γ a b} hγ hab h ↦ ?_⟩
  have he₁ : ContMDiff I 𝓘(ℝ, F) 1 e := he.of_le one_le_two
  have hp : ContMDiff I 𝓘(ℝ, F × (F →L[ℝ] G)) 1 fun x ↦ (e x, B x) := he₁.prodMk_space hB
  have hγd (t : ℝ) : MDifferentiableAt 𝓘(ℝ) I γ t := hγ.mdifferentiable one_ne_zero t
  -- The curve `p ∘ γ` and its two components.
  have hpc : ContDiff ℝ 1 fun t ↦ (e (γ t), B (γ t)) := (hp.comp hγ).contDiff
  have hec : ContDiff ℝ 1 (e ∘ γ) := (he₁.comp hγ).contDiff
  have hBc : ContDiff ℝ 1 (B ∘ γ) := (hB.comp hγ).contDiff
  set g : ℝ → ℝ := fun t ↦ ‖deriv (fun t ↦ (e (γ t), B (γ t))) t‖
  have hg : Continuous g := (hpc.continuous_deriv le_rfl).norm
  have hd (t : ℝ) : deriv (fun t ↦ (e (γ t), B (γ t))) t = (deriv (e ∘ γ) t, deriv (B ∘ γ) t) :=
    HasDerivAt.deriv ((hec.differentiable one_ne_zero t).hasDerivAt.prodMk
      (hBc.differentiable one_ne_zero t).hasDerivAt)
  have hle₁ (t : ℝ) : ‖deriv (e ∘ γ) t‖ ≤ g t := by
    simpa only [g, hd] using norm_fst_le (deriv (e ∘ γ) t, deriv (B ∘ γ) t)
  have hle₂ (t : ℝ) : ‖deriv (B ∘ γ) t‖ ≤ g t := by
    simpa only [g, hd] using norm_snd_le (deriv (e ∘ γ) t, deriv (B ∘ γ) t)
  have hβγ (t : ℝ) : β (γ t) (curveVelocity I γ t) = (B ∘ γ) t (deriv (e ∘ γ) t) := by
    rw [deriv_comp_curve (he₁.mdifferentiable one_ne_zero _) (hγd t), ← hBe,
      ContinuousLinearMap.comp_apply, Function.comp_apply]
  have hpγ (t : ℝ) :
      ‖mvfderiv I (fun x ↦ (e x, B x)) (γ t) (curveVelocity I γ t)‖ ^ 2 = g t ^ 2 := by
    rw [← deriv_comp_curve (hp.mdifferentiable one_ne_zero _) (hγd t)]
    rfl
  simp_rw [hβγ, hpγ]
  have hg₀ : 0 ≤ ∫ t in a..b, g t := intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  have hmono {f : ℝ → ℝ} (hf : Continuous f) (hfg : ∀ t, f t ≤ g t) :
      ∫ t in a..b, f t ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_mono hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) hfg
  calc ‖∫ t in a..b, (B ∘ γ) t (deriv (e ∘ γ) t)‖
      ≤ (∫ t in a..b, ‖deriv (B ∘ γ) t‖) * ∫ t in a..b, ‖deriv (e ∘ γ) t‖ :=
        hBc.contDiffOn.norm_integral_clm_apply_deriv_le_of_eq hec.contDiffOn hab (congrArg e h)
    _ ≤ (∫ t in a..b, g t) * ∫ t in a..b, g t :=
        mul_le_mul (hmono (hBc.continuous_deriv le_rfl).norm hle₂)
          (hmono (hec.continuous_deriv le_rfl).norm hle₁)
          (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _) hg₀
    _ = (∫ t in a..b, g t) ^ 2 := (sq _).symm
    _ ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
        have h := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume) g (Ioc a b)
          measure_Ioc_lt_top.ne ((hg.pow 2).intervalIntegrable a b).1
        rwa [Real.volume_real_Ioc_of_le hab, ← intervalIntegral.integral_of_le hab,
          ← intervalIntegral.integral_of_le hab] at h

end TauCeti.Manifold
