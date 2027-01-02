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
import TauCeti.Geometry.Manifold.Immersion.OneForm
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# Line integrals of one-forms along loops

Let `β` be a one-form on a manifold `M`, with values in a normed space `G`, and `γ` a `C¹` curve on
`[a, b]` with `γ a = γ b`. The line integral `∫ t in a..b, β (γ' t)` along the loop is of first
order in the speed of `γ` by its definition, but it is in fact bounded by the integral of the
squared speed: if `β` were constant in a chart containing `γ` then the integral would vanish, and
`β` varies at most in proportion to the length of `γ`. Neither closedness of `β` nor smallness of
`γ` is needed.

To state this with a single squared speed for all loops, let `e : M → F` be an immersion into a
normed space. Since the differentials of `e` have smooth left inverses, `β` factors through them:
`β x = B x ∘ de x` for a `C^n` map `B : M → (F →L[ℝ] G)`
(`ContMDiff.exists_contMDiff_comp_mvfderiv_eq`). Along a loop, `∫ B(γ) (e ∘ γ)'` does not
change when `B(γ t)` is replaced by `B(γ t) - B(γ a)`, and is therefore at most
`(∫ ‖(B ∘ γ)'‖) (∫ ‖(e ∘ γ)'‖)`. Hence, for the map `p = (e, B)` into the normed space
`F × (F →L[ℝ] G)`,
`‖∫ t in a..b, β (γ' t)‖ ≤ (b - a) * ∫ t in a..b, ‖dp (γ' t)‖ ^ 2`
(`ContMDiff.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le`). On a compact
manifold the right-hand side is bounded by the energy of `γ` for any Riemannian metric, or for any
almost complex structure tamed by a symplectic form.

## Main results

* `ContMDiff.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le`: the line integral
  of a one-form along a loop is bounded by the integral of its squared speed.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 4.4
  (the isoperimetric inequality for the symplectic action of a loop, of the same nature).
-/

public section

noncomputable section

open Bundle Function MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti.Manifold

variable {E H M F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Line integrals of one-forms along loops are quadratically small.** Let `e : M → F` be a `C²`
map to a normed space with injective differentials, on a finite-dimensional manifold, and `β` a
`C¹` one-form on `M` with values in `G`. There is a `C¹` map `B` into the continuous linear maps
from `F` to `G` such that, for `p = (e, B)`, every `C¹` curve `γ` on `[a, b]` with `γ a = γ b`
satisfies
`‖∫ t in a..b, β (γ' t)‖ ≤ (b - a) * ∫ t in a..b, ‖dp (γ' t)‖ ^ 2`. -/
theorem _root_.ContMDiff.exists_contMDiff_forall_norm_integral_apply_curveVelocity_le {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 2 e) (hinj : ∀ x, Injective (mvfderiv I e x))
    {β : ∀ x : M, TangentSpace I x →L[ℝ] G}
    (hβ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] G)) 1 fun x ↦
      TotalSpace.mk' (E →L[ℝ] G) (E := fun x : M ↦ TangentSpace I x →L[ℝ] G) x (β x)) :
    ∃ B : M → F →L[ℝ] G, ContMDiff I 𝓘(ℝ, F →L[ℝ] G) 1 B ∧
      ∀ {γ : ℝ → M} {a b : ℝ}, ContMDiffOn 𝓘(ℝ) I 1 γ (Icc a b) → a ≤ b → γ a = γ b →
        ‖∫ t in a..b, β (γ t) (curveVelocity I γ t)‖ ≤ (b - a) * ∫ t in a..b,
          ‖mvfderiv I (fun x ↦ (e x, B x)) (γ t) (curveVelocity I γ t)‖ ^ 2 := by
  obtain ⟨B, hB, hBe⟩ :=
    (he.of_le (by norm_num)).exists_contMDiff_comp_mvfderiv_eq (n := 1) hinj hβ
  refine ⟨B, hB, fun {γ a b} hγ hab h ↦ ?_⟩
  have he₁ : ContMDiff I 𝓘(ℝ, F) 1 e := he.of_le one_le_two
  have hp : ContMDiff I 𝓘(ℝ, F × (F →L[ℝ] G)) 1 fun x ↦ (e x, B x) := he₁.prodMk_space hB
  have hγd (t : ℝ) (ht : t ∈ Ioo a b) : MDifferentiableAt 𝓘(ℝ) I γ t :=
    (hγ.contMDiffAt (Icc_mem_nhds ht.1 ht.2)).mdifferentiableAt one_ne_zero
  -- The curve `p ∘ γ` and its two components.
  have hpc : ContDiffOn ℝ 1 (fun t ↦ (e (γ t), B (γ t))) (Icc a b) :=
    (hp.comp_contMDiffOn hγ).contDiffOn
  have hec : ContDiffOn ℝ 1 (e ∘ γ) (Icc a b) := (he₁.comp_contMDiffOn hγ).contDiffOn
  have hBc : ContDiffOn ℝ 1 (B ∘ γ) (Icc a b) := (hB.comp_contMDiffOn hγ).contDiffOn
  set g : ℝ → ℝ := fun t ↦ ‖deriv (fun t ↦ (e (γ t), B (γ t))) t‖
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      deriv (fun t ↦ (e (γ t), B (γ t))) t = (deriv (e ∘ γ) t, deriv (B ∘ γ) t) :=
    HasDerivAt.deriv <|
      ((he₁.mdifferentiableAt one_ne_zero).comp t (hγd t ht)).differentiableAt.hasDerivAt.prodMk
        ((hB.mdifferentiableAt one_ne_zero).comp t (hγd t ht)).differentiableAt.hasDerivAt
  rw [← uIcc_of_le hab] at hpc hec hBc
  have hg := hpc.intervalIntegrable_comp_deriv le_rfl continuous_norm (μ := volume)
  rw [intervalIntegral.integral_congr_Ioo_of_le hab (g := fun t ↦ (B ∘ γ) t (deriv (e ∘ γ) t))
      fun t ht ↦ by
        simp only [deriv_comp_curve (he₁.mdifferentiable one_ne_zero _) (hγd t ht), ← hBe,
          ContinuousLinearMap.comp_apply, Function.comp_apply],
    intervalIntegral.integral_congr_Ioo_of_le hab (g := fun t ↦ g t ^ 2) fun t ht ↦ by
      simp only [← deriv_comp_curve (hp.mdifferentiable one_ne_zero _) (hγd t ht)]
      rfl]
  calc ‖∫ t in a..b, (B ∘ γ) t (deriv (e ∘ γ) t)‖
      ≤ (∫ t in a..b, ‖deriv (B ∘ γ) t‖) * ∫ t in a..b, ‖deriv (e ∘ γ) t‖ :=
        (uIcc_of_le hab ▸ hBc).norm_integral_clm_apply_deriv_le_of_eq (uIcc_of_le hab ▸ hec) hab
          (congrArg e h)
    _ ≤ (∫ t in a..b, g t) * ∫ t in a..b, g t :=
        mul_le_mul
          (intervalIntegral.integral_mono_on_of_le_Ioo hab
            (hBc.intervalIntegrable_comp_deriv le_rfl continuous_norm) hg fun t ht ↦
              (norm_snd_le _).trans_eq (congrArg norm (hd t ht).symm))
          (intervalIntegral.integral_mono_on_of_le_Ioo hab
            (hec.intervalIntegrable_comp_deriv le_rfl continuous_norm) hg fun t ht ↦
              (norm_fst_le _).trans_eq (congrArg norm (hd t ht).symm))
          (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
          (intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _)
    _ = (∫ t in a..b, g t) ^ 2 := (sq _).symm
    _ ≤ (b - a) * ∫ t in a..b, g t ^ 2 := by
        have h := TauCeti.sq_setIntegral_le_measureReal_mul_setIntegral_sq (μ := volume) g (Ioc a b)
          measure_Ioc_lt_top.ne
          (hpc.intervalIntegrable_comp_deriv le_rfl (continuous_norm.pow 2)).1
        rwa [Real.volume_real_Ioc_of_le hab, ← intervalIntegral.integral_of_le hab,
          ← intervalIntegral.integral_of_le hab] at h

end TauCeti.Manifold
