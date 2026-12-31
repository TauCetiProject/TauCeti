/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Periodic
import TauCeti.Analysis.Fourier.Torus.UnitCube

/-!
# Periodic entire functions on `ℂᵈ` integrated over the unit cube

An entire function `f : ℂᵈ → E` with `f (z + n) = f z` for all integer vectors `n` is determined by
its values on `ℝᵈ`, which form a periodic function on the torus `ℝᵈ / ℤᵈ`. This file records the
facts about its integrals over the unit cube `[0, 1]ᵈ ⊆ ℝᵈ` that are used to expand such a function
in a Fourier series in `d` complex variables, as for the theta functions in genus `d`:

* the integral of `x ↦ f (x + w)` over the cube is an entire function of `w ∈ ℂᵈ`
  (`Differentiable.differentiable_setIntegral_unitCube_comp_add`), and when `f` is periodic it does
  not depend on `w` (`Differentiable.setIntegral_unitCube_comp_add_eq`). This is the `d`-variable
  form of `Function.Periodic.intervalIntegral_comp_add_eq_of_differentiable`: the integral is
  constant along the real directions by periodicity, hence constant by the identity theorem on the
  real points (`AnalyticAt.eventuallyEq_of_eventually_real`);
* in particular its Fourier coefficients `∫ exp (-2πi ⟨n, x⟩) • f (x) dx` may be computed on any
  translate of the cube (`Differentiable.setIntegral_unitCube_cexp_smul_comp_add_eq`);
* for a complete space `E`, an entire function, periodic or not, all of whose Fourier coefficients
  over the cube vanish is zero
  (`Differentiable.eq_zero_of_forall_setIntegral_unitCube_cexp_smul_eq_zero`): composed with a
  continuous linear functional it vanishes almost everywhere on the cube by uniqueness of Fourier
  coefficients on the cube
  (`TauCeti.UnitAddTorus.ae_eq_zero_of_forall_setIntegral_mFourier_mul_eq_zero`), and then
  everywhere by the identity theorem.
-/

public section

open Complex Filter MeasureTheory Set Topology
open _root_.UnitAddTorus
open scoped Real

namespace Differentiable

variable {d : Type*} [Fintype d] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral of `x ↦ f (x + w)` over the unit cube is an entire function of `w ∈ ℂᵈ` when `f` is
entire: clamping the coordinates to the cube keeps the parameters in a compact set. -/
theorem differentiable_setIntegral_unitCube_comp_add {f : (d → ℂ) → E}
    (hf : Differentiable ℂ f) :
    Differentiable ℂ fun w : d → ℂ ↦
      ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f ((fun i ↦ (x i : ℂ)) + w) := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE]
    exact differentiable_const 0
  set Q : Set (d → ℝ) := univ.pi fun _ ↦ Icc (0 : ℝ) 1
  set r : (d → ℝ) → d → ℂ := fun x i ↦ (x i : ℂ)
  have hr : Continuous r := continuous_pi fun i ↦ continuous_ofReal.comp (continuous_apply i)
  set clamp : (d → ℝ) → d → ℝ := fun x i ↦ projIcc (0 : ℝ) 1 zero_le_one (x i)
  have hclamp : Continuous clamp := continuous_pi fun i ↦
    continuous_subtypeVal.comp (continuous_projIcc.comp (continuous_apply i))
  have hclampQ (x : d → ℝ) : clamp x ∈ Q := fun i _ ↦
    (projIcc (0 : ℝ) 1 zero_le_one (x i)).property
  have hclamp_eq {x : d → ℝ} (hx : x ∈ Q) : clamp x = x :=
    funext fun i ↦ by simp [clamp, projIcc_of_mem _ (hx i (mem_univ i))]
  have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have : IsFiniteMeasure ((volume : Measure (d → ℝ)).restrict Q) :=
    isFiniteMeasure_restrict.2 hQ.measure_lt_top.ne
  have hF : Differentiable ℂ fun p : (d → ℂ) × (d → ℂ) ↦ f (p.2 + p.1) :=
    hf.comp (differentiable_snd.add differentiable_fst)
  have h_eq (w : d → ℂ) : ∫ x in Q, f (r x + w) = ∫ x in Q, (1 : ℂ) • f (r (clamp x) + w) :=
    setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun x hx ↦ by
      simp only [one_smul, hclamp_eq hx]
  intro w
  rw [show (fun w ↦ ∫ x in Q, f (r x + w)) = fun w ↦ ∫ x in Q, (1 : ℂ) • f (r (clamp x) + w)
    from funext h_eq]
  exact (TauCeti.analyticAt_integral_smul (f := fun p : (d → ℂ) × (d → ℂ) ↦ f (p.2 + p.1))
    (hQ.image hr) (hr.comp hclamp) (fun x ↦ mem_image_of_mem r (hclampQ x))
    (fun _ _ ↦ hF.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem)
    (integrable_const 1)).differentiableAt

/-- **Translating the unit cube by a complex vector.** If `f : ℂᵈ → E` is entire and
`f (z + n) = f z` for all integer vectors `n`, then the integral of `x ↦ f (x + w)` over the unit
cube `[0, 1]ᵈ ⊆ ℝᵈ` is the integral of `f`, for every `w ∈ ℂᵈ`. -/
theorem setIntegral_unitCube_comp_add_eq {f : (d → ℂ) → E} (hf : Differentiable ℂ f)
    (hper : ∀ (z : d → ℂ) (n : d → ℤ), f (z + fun i ↦ (n i : ℂ)) = f z) (w : d → ℂ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f ((fun i ↦ (x i : ℂ)) + w) =
      ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f fun i ↦ (x i : ℂ) := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE]
  set r : (d → ℝ) → d → ℂ := fun x i ↦ (x i : ℂ)
  set C : (d → ℂ) → E := fun w ↦ ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f (r x + w)
  -- `C` is invariant under real translations, by periodicity.
  have hC_real (u : d → ℝ) : C (r u) = C 0 := by
    have hg (x : d → ℝ) (n : d → ℤ) : f (r (x + fun i ↦ (n i : ℝ))) = f (r x) := by
      rw [← hper (r x) n]
      congr 1
      ext i
      simp [r]
    simp only [C, add_zero]
    rw [← TauCeti.UnitAddTorus.setIntegral_unitCube_comp_add_right (g := fun x ↦ f (r x)) hg u]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [r]
    congr 1
    ext i
    simp
  -- Hence `C` is constant, by the identity theorem on the real points.
  have hC : AnalyticOnNhd ℂ C univ :=
    hf.differentiable_setIntegral_unitCube_comp_add.differentiableOn
      |>.analyticOnNhd_of_finiteDimensional isOpen_univ
  have h := AnalyticOnNhd.eq_of_eventuallyEq hC analyticOnNhd_const
    ((hC (r 0) (mem_univ _)).eventuallyEq_of_eventually_real (a := 0) analyticAt_const
      (Eventually.of_forall hC_real))
  simpa [C] using congrFun h w

/-- **Fourier coefficients on a translated cube.** If `f : ℂᵈ → E` is entire and `f (z + n) = f z`
for all integer vectors `n`, then its Fourier coefficient `∫ exp (-2πi ⟨n, x⟩) • f (x) dx` over the
unit cube `[0, 1]ᵈ ⊆ ℝᵈ` may be computed on the translate `[0, 1]ᵈ + w` of the cube, for every
`w ∈ ℂᵈ`. -/
theorem setIntegral_unitCube_cexp_smul_comp_add_eq {f : (d → ℂ) → E} (hf : Differentiable ℂ f)
    (hper : ∀ (z : d → ℂ) (n : d → ℤ), f (z + fun i ↦ (n i : ℂ)) = f z)
    (n : d → ℤ) (w : d → ℂ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, (n i : ℂ) * (x i + w i))) • f ((fun i ↦ (x i : ℂ)) + w) =
      ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, (n i : ℂ) * x i)) • f (fun i ↦ (x i : ℂ)) := by
  -- Apply `Differentiable.setIntegral_unitCube_comp_add_eq` to `z ↦ exp (-2πi ⟨n, z⟩) • f z`.
  refine setIntegral_unitCube_comp_add_eq
    (f := fun z ↦ cexp (-(2 * π * I * ∑ i, (n i : ℂ) * z i)) • f z) ?_ (fun z m ↦ ?_) w
  · refine Differentiable.smul (Differentiable.cexp (Differentiable.neg ?_)) hf
    exact (differentiable_const _).mul (Differentiable.fun_sum fun i _ ↦
      (differentiable_const _).mul (differentiable_apply i))
  · have harg : -(2 * π * I * ∑ i, (n i : ℂ) * (z + fun i ↦ (m i : ℂ)) i) =
        -(2 * π * I * ∑ i, (n i : ℂ) * z i) + ((-∑ i, n i * m i : ℤ) : ℂ) * (2 * π * I) := by
      push_cast
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    simp only [harg, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hper]

/-- **Fourier uniqueness for entire functions.** If `f : ℂᵈ → E` is entire, `E` is complete, and
the Fourier coefficients `∫ exp (-2πi ⟨n, x⟩) • f (x) dx` of `f` over the unit cube
`[0, 1]ᵈ ⊆ ℝᵈ` vanish for every `n ∈ ℤᵈ`, then `f = 0`. No periodicity is needed: composed with any
continuous linear functional, `f` vanishes almost everywhere on the cube by uniqueness of Fourier
coefficients on the cube, hence on the open cube by continuity, hence everywhere by the identity
theorem on the real points. -/
theorem eq_zero_of_forall_setIntegral_unitCube_cexp_smul_eq_zero [CompleteSpace E]
    {f : (d → ℂ) → E} (hf : Differentiable ℂ f)
    (h : ∀ n : d → ℤ, ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
      cexp (-(2 * π * I * ∑ i, (n i : ℂ) * x i)) • f (fun i ↦ (x i : ℂ)) = 0) :
    f = 0 := by
  set Q : Set (d → ℝ) := univ.pi fun _ ↦ Icc (0 : ℝ) 1
  set U : Set (d → ℝ) := univ.pi fun _ ↦ Ioo (0 : ℝ) 1
  set r : (d → ℝ) → d → ℂ := fun x i ↦ (x i : ℂ)
  have hr : Continuous r := continuous_pi fun i ↦ continuous_ofReal.comp (continuous_apply i)
  have hQ : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine funext fun z ↦ SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ) fun φ ↦ ?_
  set g : (d → ℝ) → ℂ := fun x ↦ φ (f (r x))
  have hφf : Differentiable ℂ (φ ∘ f) := φ.differentiable.comp hf
  have hg : Continuous g := hφf.continuous.comp hr
  -- `g` vanishes almost everywhere on the cube, by uniqueness of Fourier coefficients.
  have hgQ : g =ᵐ[volume.restrict Q] 0 := by
    refine TauCeti.UnitAddTorus.ae_eq_zero_of_forall_setIntegral_mFourier_mul_eq_zero
      ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
        ((hg.norm.pow 2).continuousOn.integrableOn_compact hQ)) fun n ↦ ?_
    have hint : Integrable (fun x ↦ cexp (-(2 * π * I * ∑ i, (n i : ℂ) * x i)) • f (r x))
        (volume.restrict Q) :=
      ((by fun_prop : Continuous fun x : d → ℝ ↦ cexp (-(2 * π * I * ∑ i, (n i : ℂ) * x i))).smul
        (hf.continuous.comp hr)).continuousOn.integrableOn_compact hQ
    rw [← φ.map_zero, ← h n, ← φ.integral_comp_comm hint]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [g, map_smul, smul_eq_mul, TauCeti.UnitAddTorus.mFourier_coe_apply, Pi.neg_apply,
      Int.cast_neg, neg_mul, Finset.sum_neg_distrib, mul_neg, r]
  -- Hence `g` vanishes on the open cube by continuity, and `φ ∘ f` vanishes near a real point.
  have hU : EqOn g 0 U :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
      (pi_mono fun _ _ ↦ Ioo_subset_Icc_self) hgQ)
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo) hg.continuousOn continuousOn_const
  set a : d → ℝ := fun _ ↦ 1 / 2
  have ha : U ∈ 𝓝 a := (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).mem_nhds
    fun i _ ↦ ⟨by norm_num [a], by norm_num [a]⟩
  have hφfa : AnalyticOnNhd ℂ (φ ∘ f) univ :=
    hφf.differentiableOn.analyticOnNhd_of_finiteDimensional isOpen_univ
  have h0 := AnalyticOnNhd.eq_of_eventuallyEq hφfa analyticOnNhd_const
    ((hφfa (r a) (mem_univ _)).eventuallyEq_of_eventually_real (a := a) analyticAt_const
      (eventually_of_mem ha hU))
  exact congrFun h0 z

end Differentiable
