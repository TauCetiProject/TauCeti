/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Periodic
import TauCeti.Analysis.Fourier.Torus.UnitCube
import TauCeti.Analysis.Fourier.Torus.Uniqueness
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic entire functions on `ℂᵈ` integrated over the unit cube

An entire function `f : ℂᵈ → E` with `f (z + n) = f z` for all integer vectors `n` is determined by
its values on `ℝᵈ`, which form a periodic function on the torus `ℝᵈ / ℤᵈ`. This file records the
facts about its integrals over the unit cube `[0, 1]ᵈ ⊆ ℝᵈ` that are used to expand such a function
in a Fourier series in `d` complex variables, as for the theta functions in genus `d`:

* the integral of `x ↦ f (x + w)` over the cube does not depend on `w ∈ ℂᵈ`
  (`TauCeti.UnitAddTorus.setIntegral_unitCube_comp_add_eq_of_differentiable`). It is the
  `d`-variable form of `Function.Periodic.intervalIntegral_comp_add_eq_of_differentiable`: the
  integral is an entire function of `w`, it is constant along the real directions by periodicity,
  and its complex derivative, which vanishes on the real vectors, therefore vanishes;
* in particular its Fourier coefficients `∫ exp (-2πi ⟨n, x⟩) f (x) dx` may be computed on any
  translate of the cube
  (`TauCeti.UnitAddTorus.setIntegral_unitCube_cexp_mul_comp_add_eq_of_differentiable`);
* an entire function, periodic or not, all of whose Fourier coefficients over the cube vanish is
  zero (`TauCeti.UnitAddTorus.eq_zero_of_differentiable_of_forall_setIntegral_eq_zero`): it
  vanishes almost everywhere on the cube by uniqueness of Fourier coefficients on the torus, and
  then everywhere by the identity theorem.

The exponentials `exp (2πi ⟨k, x⟩)`, `k ∈ ℤᵈ`, are orthonormal on the cube
(`TauCeti.UnitAddTorus.setIntegral_unitCube_cexp`), which is the orthonormality of the Fourier
monomials on the torus read in the coordinates of the cube.
-/

public section

open Complex MeasureTheory Set
open _root_.UnitAddTorus
open scoped Real

namespace TauCeti.UnitAddTorus

variable {d : Type*} [Fintype d]

/-- **The exponentials are orthonormal on the unit cube**: the integral of `exp (2πi ⟨k, x⟩)` over
`[0, 1]ᵈ` is `1` for `k = 0` and `0` for every other `k ∈ ℤᵈ`. This is
`TauCeti.UnitAddTorus.integral_mFourier`, read on the cube. -/
theorem setIntegral_unitCube_cexp (k : d → ℤ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), cexp (2 * π * I * ∑ i, (k i : ℂ) * x i) =
      if k = 0 then 1 else 0 := by
  have h := measurePreserving_coe_pi_Icc (d := d)
  simp_rw [← mFourier_coe_apply]
  rw [← integral_mFourier k, ← h.map_eq,
    integral_map h.aemeasurable (mFourier k).continuous.aestronglyMeasurable]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The integral of `x ↦ f (x + w)` over the unit cube is an entire function of `w ∈ ℂᵈ` when `f` is
entire: clamping the coordinates to the cube keeps the parameters in a compact set. -/
private theorem differentiable_setIntegral_unitCube_comp_add [CompleteSpace E] {f : (d → ℂ) → E}
    (hf : Differentiable ℂ f) :
    Differentiable ℂ fun w : d → ℂ ↦
      ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f ((fun i ↦ (x i : ℂ)) + w) := by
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
  exact (analyticAt_integral_smul (f := fun p : (d → ℂ) × (d → ℂ) ↦ f (p.2 + p.1))
    (hQ.image hr) (hr.comp hclamp) (fun x ↦ mem_image_of_mem r (hclampQ x))
    (fun _ _ ↦ hF.differentiableOn.analyticAt_of_finiteDimensional Filter.univ_mem)
    (integrable_const 1)).differentiableAt

omit [Fintype d] in
/-- An entire function on `ℂᵈ` that is invariant under all real translations is constant: its
complex derivative vanishes on the real vectors, hence, being complex linear, everywhere. -/
private theorem eq_of_differentiable_of_forall_add_ofReal_eq [Finite d] {C : (d → ℂ) → E}
    (hC : Differentiable ℂ C) (hC_real : ∀ (w : d → ℂ) (u : d → ℝ), C (w + fun i ↦ (u i : ℂ)) = C w)
    (w : d → ℂ) : C w = C 0 := by
  have := Fintype.ofFinite d
  set r : (d → ℝ) → d → ℂ := fun x i ↦ (x i : ℂ)
  have hC_deriv (w : d → ℂ) : fderiv ℂ C w = 0 := by
    have hreal (u : d → ℝ) : fderiv ℂ C w (r u) = 0 := by
      have hpath : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ) • r u) (r u) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.smul_const (r u)).const_add w
      have h1 : HasDerivAt (fun t : ℝ ↦ C (w + (t : ℂ) • r u)) (fderiv ℂ C w (r u)) 0 := by
        have hl : HasFDerivAt C ((fderiv ℂ C w).restrictScalars ℝ) (w + ((0 : ℝ) : ℂ) • r u) := by
          simpa using (hC w).hasFDerivAt.restrictScalars ℝ
        exact hl.comp_hasDerivAt (0 : ℝ) hpath
      have h2 : HasDerivAt (fun t : ℝ ↦ C (w + (t : ℂ) • r u)) 0 0 := by
        refine (hasDerivAt_const (0 : ℝ) (C w)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ ?_)
        have : (t : ℂ) • r u = r (t • u) := by
          ext i
          simp [r]
        simp only [this, r, hC_real]
      exact h1.unique h2
    ext1 z
    have hz : z = r (fun i ↦ (z i).re) + I • r (fun i ↦ (z i).im) := by
      ext i
      simp [r, mul_comm I, re_add_im]
    rw [hz, map_add, map_smul, hreal, hreal, smul_zero, add_zero]
    rfl
  exact is_const_of_fderiv_eq_zero hC hC_deriv w 0

/-- **Translating the unit cube by a complex vector.** If `f : ℂᵈ → E` is entire and
`f (z + n) = f z` for all integer vectors `n`, then the integral of `x ↦ f (x + w)` over the unit
cube `[0, 1]ᵈ ⊆ ℝᵈ` is the integral of `f`, for every `w ∈ ℂᵈ`. -/
theorem setIntegral_unitCube_comp_add_eq_of_differentiable {f : (d → ℂ) → E}
    (hf : Differentiable ℂ f) (hper : ∀ (z : d → ℂ) (n : d → ℤ), f (z + fun i ↦ (n i : ℂ)) = f z)
    (w : d → ℂ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f ((fun i ↦ (x i : ℂ)) + w) =
      ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f fun i ↦ (x i : ℂ) := by
  by_cases hE : CompleteSpace E; swap
  · simp only [integral_of_not_completeSpace hE]
  set r : (d → ℝ) → d → ℂ := fun x i ↦ (x i : ℂ)
  -- The integral is invariant under real translations of `w`, by periodicity.
  have hC_real (w : d → ℂ) (u : d → ℝ) :
      ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f (r x + (w + r u)) =
        ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1), f (r x + w) := by
    have hg (x : d → ℝ) (n : d → ℤ) :
        f (r (x + fun i ↦ (n i : ℝ)) + w) = f (r x + w) := by
      rw [← hper (r x + w) n]
      congr 1
      ext i
      simp only [r, Pi.add_apply, ofReal_add, ofReal_intCast]
      ring
    rw [← setIntegral_unitCube_comp_add_right (g := fun x ↦ f (r x + w)) hg u]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [r, Pi.add_apply, ofReal_add]
    congr 1
    ext i
    simp only [Pi.add_apply]
    ring
  simpa using eq_of_differentiable_of_forall_add_ofReal_eq
    (differentiable_setIntegral_unitCube_comp_add hf) hC_real w

/-- **Fourier coefficients on a translated cube.** If `f : ℂᵈ → ℂ` is entire and `f (z + n) = f z`
for all integer vectors `n`, then its Fourier coefficient `∫ exp (-2πi ⟨n, x⟩) f (x) dx` over the
unit cube `[0, 1]ᵈ ⊆ ℝᵈ` may be computed on the translate `[0, 1]ᵈ + w` of the cube, for every
`w ∈ ℂᵈ`. -/
theorem setIntegral_unitCube_cexp_mul_comp_add_eq_of_differentiable {f : (d → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hper : ∀ (z : d → ℂ) (n : d → ℤ), f (z + fun i ↦ (n i : ℂ)) = f z)
    (n : d → ℤ) (w : d → ℂ) :
    ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, (n i : ℂ) * (x i + w i))) * f ((fun i ↦ (x i : ℂ)) + w) =
      ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
        cexp (-(2 * π * I * ∑ i, (n i : ℂ) * x i)) * f (fun i ↦ (x i : ℂ)) := by
  -- Apply `setIntegral_unitCube_comp_add_eq_of_differentiable` to `z ↦ exp (-2πi ⟨n, z⟩) f z`.
  refine setIntegral_unitCube_comp_add_eq_of_differentiable
    (f := fun z ↦ cexp (-(2 * π * I * ∑ i, (n i : ℂ) * z i)) * f z) ?_ (fun z m ↦ ?_) w
  · refine Differentiable.mul (Differentiable.cexp (Differentiable.neg ?_)) hf
    exact (differentiable_const _).mul (Differentiable.fun_sum fun i _ ↦
      (differentiable_const _).mul (differentiable_apply i))
  · have harg : -(2 * π * I * ∑ i, (n i : ℂ) * (z + fun i ↦ (m i : ℂ)) i) =
        -(2 * π * I * ∑ i, (n i : ℂ) * z i) + ((-∑ i, n i * m i : ℤ) : ℂ) * (2 * π * I) := by
      push_cast
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      ring
    simp only [harg, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hper]

omit [Fintype d] in
/-- **Identity theorem along the real cube.** An entire function on `ℂᵈ` vanishing on the open unit
cube `(0, 1)ᵈ ⊆ ℝᵈ` is zero: freeing one coordinate at a time, each step is the identity theorem in
one complex variable for a function vanishing on the real interval `(0, 1)`. -/
private theorem eq_zero_of_differentiable_of_forall_mem_Ioo_eq_zero [Finite d] {f : (d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (h : ∀ x : d → ℝ, (∀ i, x i ∈ Ioo (0 : ℝ) 1) → f (fun i ↦ (x i : ℂ)) = 0) :
    f = 0 := by
  classical
  have := Fintype.ofFinite d
  -- By induction on `s`: `f z = 0` whenever the coordinates of `z` outside `s` lie in `(0, 1)`.
  suffices H : ∀ s : Finset d, ∀ z : d → ℂ, (∀ i ∉ s, ∃ t ∈ Ioo (0 : ℝ) 1, z i = t) → f z = 0 by
    exact funext fun z ↦ H Finset.univ z fun i hi ↦ (hi (Finset.mem_univ i)).elim
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro z hz
    choose t ht hzt using fun i ↦ hz i (Finset.notMem_empty i)
    rw [show z = fun i ↦ (t i : ℂ) from funext hzt]
    exact h t ht
  | insert j s hj ih =>
    intro z hz
    set φ : ℂ → ℂ := fun t ↦ f (Function.update z j t)
    have hφ : Differentiable ℂ φ := hf.comp <| differentiable_pi.2 fun i ↦ by
      by_cases hi : i = j
      · subst hi
        simp
      · simp [Function.update_of_ne hi]
    have hφ0 (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : φ t = 0 := by
      refine ih _ fun i hi ↦ ?_
      by_cases hij : i = j
      · subst hij
        exact ⟨t, ht, by simp⟩
      · rw [Function.update_of_ne hij]
        exact hz i (by simp [hij, hi])
    -- The real points near `1 / 2` accumulate at `1 / 2` in `ℂ`.
    have hfreq : ∃ᶠ t in nhdsWithin (((1 / 2 : ℝ)) : ℂ) {((1 / 2 : ℝ) : ℂ)}ᶜ, φ t = 0 := by
      have hmap : Filter.Tendsto (fun x : ℝ ↦ (x : ℂ)) (nhdsWithin (1 / 2) {1 / 2}ᶜ)
          (nhdsWithin ((1 / 2 : ℝ) : ℂ) {((1 / 2 : ℝ) : ℂ)}ᶜ) :=
        continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx h' ↦
          hx (ofReal_injective h')
      refine hmap.frequently (Filter.Eventually.frequently ?_)
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1))] with x hx
      exact hφ0 x hx
    have h0 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (fun t _ ↦ hφ.analyticAt t) isPreconnected_univ (mem_univ _) hfreq (mem_univ (z j))
    simpa [φ] using h0

/-- **Fourier uniqueness for entire functions.** If `f : ℂᵈ → ℂ` is entire and its Fourier
coefficients `∫ exp (-2πi ⟨n, x⟩) f (x) dx` over the unit cube `[0, 1]ᵈ ⊆ ℝᵈ` vanish for every
`n ∈ ℤᵈ`, then `f = 0`. No periodicity is needed: `f` vanishes almost everywhere on the cube by
uniqueness of Fourier coefficients on the torus, hence on the open cube by continuity, hence
everywhere by the identity theorem. -/
theorem eq_zero_of_differentiable_of_forall_setIntegral_eq_zero {f : (d → ℂ) → ℂ}
    (hf : Differentiable ℂ f)
    (h : ∀ n : d → ℤ, ∫ x in univ.pi (fun _ ↦ Icc (0 : ℝ) 1),
      cexp (-(2 * π * I * ∑ i, (n i : ℂ) * x i)) * f (fun i ↦ (x i : ℂ)) = 0) :
    f = 0 := by
  set Q : Set (d → ℝ) := univ.pi fun _ ↦ Icc (0 : ℝ) 1
  set g : (d → ℝ) → ℂ := fun x ↦ f fun i ↦ (x i : ℂ)
  have hg : Continuous g :=
    hf.continuous.comp (continuous_pi fun i ↦ continuous_ofReal.comp (continuous_apply i))
  -- Transport `g` restricted to the cube to the torus.
  set T := fun y : UnitAddTorus d ↦ ((measurableEquivPiIoc 0 y : _) : d → ℝ)
  have hT : MeasurePreserving T volume (volume.restrict Q) := by
    rw [volume_eq_pi_haarAddCircle]
    exact measurePreserving_coe_measurableEquivPiIoc
  have hTe : MeasurableEmbedding T := measurableEmbedding_coe_measurableEquivPiIoc
  have hTx (y : UnitAddTorus d) : (fun i ↦ (T y i : UnitAddCircle)) = y := by
    ext i; simp [T]
  have hint : Integrable (g ∘ T) := (hT.integrable_comp_emb hTe).2
    (hg.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc))
  have hzero : g ∘ T =ᵐ[volume] 0 := hint.ae_eq_zero_of_forall_mFourierCoeff_eq_zero fun n ↦ by
    rw [mFourierCoeff_eq_integral_volume, ← h n, ← hT.integral_comp hTe]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul, g]
    rw [← hTx y, mFourier_coe_apply, hTx y]
    simp
  -- Hence `g` vanishes almost everywhere on the cube, and so on the open cube by continuity.
  have hQ : ∀ᵐ x ∂(volume.restrict Q), g x = 0 := by
    rw [← hT.map_eq, hTe.ae_map_iff]
    exact hzero
  have hU : EqOn g 0 (univ.pi fun _ ↦ Ioo (0 : ℝ) 1) :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset
      (pi_mono fun _ _ ↦ Ioo_subset_Icc_self) hQ)
      (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo) hg.continuousOn continuousOn_const
  exact eq_zero_of_differentiable_of_forall_mem_Ioo_eq_zero hf fun x hx ↦
    hU fun i _ ↦ hx i

end TauCeti.UnitAddTorus
