/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.NumericalAnalysis.ConservationLaws.RankineHugoniot

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.GraphTrace
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.PDE.ConservationLaws.PiecewiseDivergence
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.LocallyIntegrable.Piecewise

/-!
# Weak solutions of a conservation law on an open set

A function `u : ℝ → ℝ → E`, time first, with values in a real Banach space `E`, satisfies the
conservation law `∂ₜu + ∂ₓf(u) = 0` weakly on a set `W` of space-time when `u` and `f ∘ u` are
locally integrable on `W` and

`∫∫ (∂ₜφ u + ∂ₓφ f(u)) dx dt = 0`

for every `C¹` test function `φ` with compact support in `W`. For `W ⊆ (0, ∞) × ℝ` this is the
interior part of the integral identity of `TauCeti.IsWeakConservationLaw`, which also carries
the initial datum.

For a scalar law with a `C¹` flux, a function that is `C¹` on `W` is a weak solution there exactly
when it is a classical solution, `∂ₜu + f'(u) ∂ₓu = 0`. A function that is `C¹` on each open side
of a `C¹` curve `x = s(t)`, agreeing there with `uL` and `uR` which extend continuously to the
curve from each side, is a weak solution exactly when it is a classical solution on each open side
and its two traces satisfy the **Rankine–Hugoniot condition** `f(uL) - f(uR) = s' (uL - uR)` at
every point of the curve in `W`. The two traces are the one-sided limits of the solution at the
curve.

## Main definitions

* `TauCeti.IsWeakConservationLawOn f W u`: `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` on `W`.

## Main statements

* `TauCeti.isWeakConservationLawOn_const`: constant states are weak solutions on every set.
* `TauCeti.IsWeakConservationLaw.isWeakConservationLawOn`: a weak solution with an initial datum
  is a weak solution on `(0, ∞) × ℝ` when `f ∘ u` is locally integrable there.
* `TauCeti.isWeakConservationLawOn_iff_of_contDiffOn`: on an open set where `u` is `C¹`, weak and
  classical solutions agree.
* `TauCeti.isWeakConservationLawOn_piecewise_iff`: the Rankine–Hugoniot condition across a
  curved shock.

## Provenance

Adapted from `satisfiesResidualTestIdentity_iff_isWeakSolution_of_contDiff`,
`isWeakSolution_of_pointwise_of_contDiff` and `Shock.isWeakSolution_profile_iff_rankineHugoniot`
(in the namespace `PDE.Hyperbolic.ConservationLaw.Scalar`) of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Hyperbolic/ConservationLaw/Scalar/Weak.lean` and `Scalar/Shock/Weak.lean`, Apache-2.0.
The weak formulation is stated on an arbitrary set `W` of `ℝ × ℝ` with curried solutions,
following `TauCeti.IsWeakConservationLaw`, while the main theorems take `W` open; the classical
equation is recovered pointwise from the weak one by the fundamental lemma of the calculus of
variations, it is required only on the open sides of the curve, and the Rankine–Hugoniot condition
only at the points of the curve in `W`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010,
  §3.4.1(a).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open Function (uncurry)

namespace TauCeti

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `u` is a **weak solution of the conservation law** `∂ₜu + ∂ₓf(u) = 0` on the set `W` of
space-time `ℝ × ℝ` (time first): `E` is complete, `u` and `f ∘ u` are locally integrable on `W`,
and `∫∫ (∂ₜφ u + ∂ₓφ f(u)) dx dt = 0` for every `C¹` function `φ` with compact support in `W`. -/
def IsWeakConservationLawOn (f : E → E) (W : Set (ℝ × ℝ)) (u : ℝ → ℝ → E) : Prop :=
  CompleteSpace E ∧
  LocallyIntegrableOn (uncurry u) W ∧
  LocallyIntegrableOn (f ∘ uncurry u) W ∧
  ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)) = 0

variable {f : E → E} {W V : Set (ℝ × ℝ)} {u v : ℝ → ℝ → E}

/-- Unfolds `TauCeti.IsWeakConservationLawOn`. -/
theorem isWeakConservationLawOn_iff :
    IsWeakConservationLawOn f W u ↔
      CompleteSpace E ∧
      LocallyIntegrableOn (uncurry u) W ∧
      LocallyIntegrableOn (f ∘ uncurry u) W ∧
      ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
        ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)) = 0 :=
  Iff.rfl

/-- The state space of a weak solution on `W` is complete. -/
theorem IsWeakConservationLawOn.completeSpace (h : IsWeakConservationLawOn f W u) :
    CompleteSpace E :=
  h.1

/-- A weak solution on `W` is locally integrable on `W`. -/
theorem IsWeakConservationLawOn.locallyIntegrableOn (h : IsWeakConservationLawOn f W u) :
    LocallyIntegrableOn (uncurry u) W :=
  h.2.1

/-- For a weak solution `u` on `W`, the flux composition `f ∘ u` is locally integrable on `W`. -/
theorem IsWeakConservationLawOn.locallyIntegrableOn_comp (h : IsWeakConservationLawOn f W u) :
    LocallyIntegrableOn (f ∘ uncurry u) W :=
  h.2.2.1

/-- The integral identity of a weak solution on `W` against a `C¹` test function with compact
support in `W`. -/
theorem IsWeakConservationLawOn.integral_eq_zero (h : IsWeakConservationLawOn f W u)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)) = 0 :=
  h.2.2.2 φ hφ hφc hφW

/-- Constructor for `TauCeti.IsWeakConservationLawOn` from local integrability of `u` and `f ∘ u`
and the weak integral identity against test functions supported in `W`. -/
theorem IsWeakConservationLawOn.of_integral_eq_zero [CompleteSpace E]
    (hu : LocallyIntegrableOn (uncurry u) W) (hfu : LocallyIntegrableOn (f ∘ uncurry u) W)
    (h : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ W →
      ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)) = 0) :
    IsWeakConservationLawOn f W u :=
  ⟨inferInstance, hu, hfu, h⟩

/-- A weak solution on `W` is a weak solution on every subset of `W`. -/
theorem IsWeakConservationLawOn.mono (h : IsWeakConservationLawOn f W u) (hVW : V ⊆ W) :
    IsWeakConservationLawOn f V u :=
  have := h.completeSpace
  .of_integral_eq_zero (h.locallyIntegrableOn.mono_set hVW)
    (h.locallyIntegrableOn_comp.mono_set hVW)
    fun _ hφ hφc hφV ↦ h.integral_eq_zero hφ hφc (hφV.trans hVW)

/-- Being a weak solution on `W` is invariant under almost-everywhere equality on `W`. -/
theorem IsWeakConservationLawOn.congr_ae (h : IsWeakConservationLawOn f W u)
    (huv : (uncurry u) =ᵐ[volume.restrict W] (uncurry v)) : IsWeakConservationLawOn f W v := by
  have := h.completeSpace
  refine .of_integral_eq_zero (h.locallyIntegrableOn.congr huv)
    (h.locallyIntegrableOn_comp.congr (huv.fun_comp f)) fun φ hφ hφc hφW ↦ ?_
  rw [← h.integral_eq_zero hφ hφc hφW]
  have hK : (uncurry u) =ᵐ[volume.restrict (tsupport φ)] (uncurry v) :=
    ae_restrict_of_ae_restrict_of_subset hφW huv
  have hae : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod volume),
      fderiv ℝ φ p (1, 0) • v p.1 p.2 + fderiv ℝ φ p (0, 1) • f (v p.1 p.2) =
      fderiv ℝ φ p (1, 0) • u p.1 p.2 + fderiv ℝ φ p (0, 1) • f (u p.1 p.2) := by
    rw [← Measure.volume_eq_prod]
    filter_upwards [(ae_restrict_iff' (isClosed_tsupport φ).measurableSet).1 hK] with p hp
    by_cases hx : p ∈ tsupport φ
    · have hEq := hp hx
      simp only [Function.uncurry_def] at hEq
      simp [hEq]
    · simp [fderiv_of_notMem_tsupport ℝ hx]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with t ht
  exact integral_congr_ae ht

/-- Being a weak solution on a measurable set `W` depends only on the values on `W`. -/
theorem IsWeakConservationLawOn.congr (h : IsWeakConservationLawOn f W u)
    (hW : MeasurableSet W) (huv : ∀ t x, (t, x) ∈ W → u t x = v t x) :
    IsWeakConservationLawOn f W v :=
  h.congr_ae (ae_restrict_of_forall_mem hW fun p hp ↦ by
    simp only [Function.uncurry_def]
    exact huv p.1 p.2 hp)

/-- **A constant state is a weak solution** of every conservation law on every set. -/
@[simp]
theorem isWeakConservationLawOn_const [CompleteSpace E] (f : E → E) (W : Set (ℝ × ℝ)) (a : E) :
    IsWeakConservationLawOn f W (fun _ _ ↦ a) := by
  refine .of_integral_eq_zero ((locallyIntegrable_const a).locallyIntegrableOn W)
    ((locallyIntegrable_const (f a)).locallyIntegrableOn W) fun φ hφ hφc _ ↦ ?_
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hi (v : ℝ × ℝ) (c : E) : Integrable fun p ↦ fderiv ℝ φ p v • c :=
    (integrable_fderiv_apply_of_hasCompactSupport hφ hφc v).smul_const c
  calc ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • a + fderiv ℝ φ (t, x) (0, 1) • f a)
      = ∫ p, (fderiv ℝ φ p (1, 0) • a + fderiv ℝ φ p (0, 1) • f a) := by
        have hG := (hi (1, 0) a).add (hi (0, 1) (f a))
        rw [Measure.volume_eq_prod] at hG ⊢
        exact (integral_prod _ hG).symm
    _ = 0 := by
        rw [integral_add (hi _ _) (hi _ _), integral_smul_const, integral_smul_const,
          integral_fderiv_apply_eq_zero_of_hasCompactSupport hφ hφc,
          integral_fderiv_apply_eq_zero_of_hasCompactSupport hφ hφc, zero_smul, zero_smul,
          add_zero]

/-- A weak solution with an initial datum is a weak solution on the open half-plane `t > 0`,
provided `f ∘ u` is locally integrable there: test functions supported on `t > 0` do not see
the initial datum. -/
theorem IsWeakConservationLaw.isWeakConservationLawOn [CompleteSpace E] {u₀ : ℝ → E}
    (h : IsWeakConservationLaw f u₀ u) (hf : LocallyIntegrableOn (f ∘ uncurry u) (Ioi 0 ×ˢ univ)) :
    IsWeakConservationLawOn f (Ioi 0 ×ˢ univ) u := by
  obtain ⟨_, hmeas, ⟨M, hbdd⟩, hint⟩ := isWeakConservationLaw_iff.1 h
  have hprod : ((volume : Measure ℝ).restrict (Ioi 0)).prod (volume : Measure ℝ) =
      volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hprod] at hmeas hbdd
  refine .of_integral_eq_zero (locallyIntegrableOn_of_locallyIntegrable_restrict
    ((memLp_top_of_bound hmeas M hbdd).locallyIntegrable le_top)) hf fun φ hφ hφc hφW ↦ ?_
  have hnot {t : ℝ} (ht : t ≤ 0) (x : ℝ) : (t, x) ∉ tsupport φ := fun hx ↦
    (not_lt.2 ht) (hφW hx).1
  have h₀ : ∫ x, φ (0, x) • u₀ x = 0 := by
    simp [image_eq_zero_of_notMem_tsupport (hnot le_rfl _)]
  have hint' := hint φ hφ hφc
  rw [h₀, add_zero] at hint'
  rw [← hint', setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_]
  simp [fderiv_of_notMem_tsupport ℝ (hnot (not_lt.1 ht) _)]

end General

/-! ### Scalar conservation laws -/

variable {f : ℝ → ℝ} {W : Set (ℝ × ℝ)}

/-- For `u` differentiable at `(t, x)` and `f` differentiable at `u t x`, the residual of the
conservation law in terms of the total derivatives is `∂ₜu + f'(u) ∂ₓu`. -/
private theorem fderiv_add_fderiv_comp_eq {u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (uncurry u) (t, x)) (hf : DifferentiableAt ℝ f (u t x)) :
    fderiv ℝ (uncurry u) (t, x) (1, 0) + fderiv ℝ (fun q ↦ f (uncurry u q)) (t, x) (0, 1) =
      deriv (fun τ ↦ u τ x) t + deriv f (u t x) * deriv (u t) x := by
  have h₁ : HasDerivAt (u t) (fderiv ℝ (uncurry u) (t, x) (0, 1)) x := by
    simpa only [Function.uncurry_apply_pair] using hasDerivAt_slice_right hu
  have h₂ := (hf.hasDerivAt.comp x h₁).deriv
  rw [Function.comp_def, ← h₁.deriv] at h₂
  have hf' : DifferentiableAt ℝ f (uncurry u (t, x)) := by rwa [Function.uncurry_apply_pair]
  have hfst : fderiv ℝ (uncurry u) (t, x) (1, 0) = deriv (fun τ ↦ u τ x) t := by
    simpa only [Function.uncurry_apply_pair] using fderiv_apply_mk_one_zero hu
  have hsnd : fderiv ℝ (fun q ↦ f (uncurry u q)) (t, x) (0, 1) = deriv (fun y ↦ f (u t y)) x := by
    simpa only [Function.uncurry_apply_pair] using
      (hasDerivAt_slice_right (u := fun q ↦ f (uncurry u q)) (hf'.comp (t, x) hu)).deriv.symm
  rw [hfst, hsnd, h₂]

/-- The residual `∂ₜu + ∂ₓf(u)` in terms of total derivatives is continuous on an open set where
`u` is `C¹`. -/
private theorem continuousOn_residual (hf : ContDiff ℝ 1 f) (hW : IsOpen W) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) W) :
    ContinuousOn
      (fun p ↦ fderiv ℝ (uncurry u) p (1, 0) + fderiv ℝ (fun q ↦ f (uncurry u q)) p (0, 1)) W :=
  ((hu.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const).add
    (((hf.comp_contDiffOn hu).continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply
      continuousOn_const)

/-- On an open set where `u` is `C¹`, the residual in terms of total derivatives is the classical
residual `∂ₜu + f'(u) ∂ₓu`. -/
private theorem residual_eq (hf : ContDiff ℝ 1 f) (hW : IsOpen W) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) W) {t x : ℝ} (h : (t, x) ∈ W) :
    fderiv ℝ (uncurry u) (t, x) (1, 0) + fderiv ℝ (fun q ↦ f (uncurry u q)) (t, x) (0, 1) =
      deriv (fun τ ↦ u τ x) t + deriv f (u t x) * deriv (u t) x :=
  fderiv_add_fderiv_comp_eq ((hu.differentiableOn one_ne_zero _ h).differentiableAt
    (hW.mem_nhds h)) (hf.differentiable one_ne_zero _)

/-- For a classical solution `u` that is `C¹` on an open set `V`, the residual in terms of total
derivatives times a function `φ` vanishes at every point `p` that lies in `V` whenever it lies in
`tsupport φ`. -/
private theorem residual_mul_eq_zero (hf : ContDiff ℝ 1 f) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (uncurry u) V)
    (h : ∀ t x, (t, x) ∈ V → deriv (fun τ ↦ u τ x) t + deriv f (u t x) * deriv (u t) x = 0)
    {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ tsupport φ → p ∈ V) :
    (fderiv ℝ (uncurry u) p (1, 0) + fderiv ℝ (fun q ↦ f (uncurry u q)) p (0, 1)) * φ p = 0 := by
  obtain ⟨t, x⟩ := p
  by_cases hpV : (t, x) ∈ V
  · rw [residual_eq hf hV hu hpV, h t x hpV, zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport (mt hp hpV), mul_zero]

/-- For `u` that is `C¹` on `W`, the weak integral against a test function supported in `W` is
minus the integral of the residual times the test function. -/
private theorem integral_weak_eq_neg (hf : ContDiff ℝ 1 f) (hW : IsOpen W) {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 1 (uncurry u) W) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • u t x + fderiv ℝ φ (t, x) (0, 1) • f (u t x)) =
      -∫ p, (fderiv ℝ (uncurry u) p (1, 0) + fderiv ℝ (fun q ↦ f (uncurry u q)) p (0, 1)) *
        φ p := by
  have h := integral_integral_fderiv_mul_eq_neg hW hu (b := fun q ↦ f (uncurry u q))
    (hf.comp_contDiffOn hu) hφ hφc hφW
  conv_lhs at h => simp only [Function.uncurry_apply_pair]
  simpa only [smul_eq_mul] using h

/-- **Weak and classical solutions agree for `C¹` functions.** For a `C¹` flux `f` and `u` that
is `C¹` on an open set `W`, `u` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` on `W` exactly when
`∂ₜu + f'(u) ∂ₓu = 0` at every point of `W`. -/
theorem isWeakConservationLawOn_iff_of_contDiffOn (hf : ContDiff ℝ 1 f) (hW : IsOpen W)
    {u : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ 1 (uncurry u) W) :
    IsWeakConservationLawOn f W u ↔
      ∀ t x, (t, x) ∈ W → deriv (fun τ ↦ u τ x) t + deriv f (u t x) * deriv (u t) x = 0 := by
  have hcont := continuousOn_residual hf hW hu
  constructor
  · intro h t x htx
    rw [← residual_eq hf hW hu htx]
    refine hW.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hcont
      (fun g hg hgc hgW ↦ ?_) htx
    have hg₁ : ContDiff ℝ 1 g := hg.of_le (by exact_mod_cast le_top)
    have hi := integral_weak_eq_neg hf hW hu hg₁ hgc hgW
    rw [h.integral_eq_zero hg₁ hgc hgW, eq_comm, neg_eq_zero] at hi
    simpa [mul_comm] using hi
  · intro h
    refine .of_integral_eq_zero (hu.continuousOn.locallyIntegrableOn hW.measurableSet)
      ((hf.continuous.comp_continuousOn hu.continuousOn).locallyIntegrableOn hW.measurableSet)
      fun φ hφ hφc hφW ↦ ?_
    rw [integral_weak_eq_neg hf hW hu hφ hφc hφW, neg_eq_zero]
    exact integral_eq_zero_of_ae
      (.of_forall fun p ↦ residual_mul_eq_zero hf hW hu h fun h' ↦ hφW h')

/-! ### Curved shocks -/

variable {s : ℝ → ℝ}

/-- A function equal to `aL` on `x < s t` and to `aR` on `x ≥ s t`, where `s` is continuous and
`aL`, `aR` are continuous on the closed sides `W ∩ {x ≤ s t}` and `W ∩ {x ≥ s t}` of a measurable
set `W`, is locally integrable on `W`. -/
private theorem locallyIntegrableOn_piecewise_curve {F : Type*} [NormedAddCommGroup F]
    (hW : MeasurableSet W) (hs : Continuous s) {aL aR : ℝ × ℝ → F}
    (haL : ContinuousOn aL (W ∩ {p | p.2 ≤ s p.1}))
    (haR : ContinuousOn aR (W ∩ {p | s p.1 ≤ p.2})) :
    LocallyIntegrableOn (fun p ↦ if p.2 < s p.1 then aL p else aR p) W := by
  have hSle : IsClosed {p : ℝ × ℝ | p.2 ≤ s p.1} :=
    isClosed_le continuous_snd (hs.comp continuous_fst)
  have hSge : IsClosed {p : ℝ × ℝ | s p.1 ≤ p.2} :=
    isClosed_le (hs.comp continuous_fst) continuous_snd
  have hSc : {p : ℝ × ℝ | p.2 < s p.1}ᶜ = {p | s p.1 ≤ p.2} := by ext p; simp [not_lt]
  exact LocallyIntegrableOn.piecewise (t := {p : ℝ × ℝ | p.2 < s p.1})
    ((haL.locallyIntegrableOn (hW.inter hSle.measurableSet)).mono_set
      (inter_subset_inter_right W (closure_minimal (fun _ h ↦ show _ ≤ _ from le_of_lt h) hSle)))
    ((haR.locallyIntegrableOn (hW.inter hSge.measurableSet)).mono_set
      (by rw [hSc, hSge.closure_eq]))
    (isOpen_lt continuous_snd (hs.comp continuous_fst)).measurableSet.nullMeasurableSet

/-- For a piecewise `C¹` function equal to `uL` on `x < s t` and `uR` on `x ≥ s t`, with continuous
extensions to the curve and satisfying the classical equation on each open side, its weak integral
against a test function supported in `W` reduces to the curve integral of the Rankine–Hugoniot
defect times the test function. -/
private theorem integral_weak_piecewise_eq_curve (hf : ContDiff ℝ 1 f) (hW : IsOpen W)
    (hs : ContDiff ℝ 1 s) {uL uR : ℝ → ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 (uncurry uL) (W ∩ {p | p.2 < s p.1}))
    (hLc : ContinuousOn (uncurry uL) (W ∩ {p | p.2 ≤ s p.1}))
    (hR : ContDiffOn ℝ 1 (uncurry uR) (W ∩ {p | s p.1 < p.2}))
    (hRc : ContinuousOn (uncurry uR) (W ∩ {p | s p.1 ≤ p.2}))
    (hsL : ∀ t x, (t, x) ∈ W → x < s t →
      deriv (fun τ ↦ uL τ x) t + deriv f (uL t x) * deriv (uL t) x = 0)
    (hsR : ∀ t x, (t, x) ∈ W → s t < x →
      deriv (fun τ ↦ uR τ x) t + deriv f (uR t x) * deriv (uR t) x = 0)
    {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hφW : tsupport φ ⊆ W) :
    ∫ t, ∫ x, (fderiv ℝ φ (t, x) (1, 0) • (if x < s t then uL t x else uR t x) +
        fderiv ℝ φ (t, x) (0, 1) • f (if x < s t then uL t x else uR t x)) =
      ∫ t, (f (uL t (s t)) - f (uR t (s t)) - deriv s t * (uL t (s t) - uR t (s t))) *
        φ (t, s t) := by
  have hsc := hs.continuous
  have hWL : IsOpen (W ∩ {p | p.2 < s p.1}) :=
    hW.inter (isOpen_lt continuous_snd (hsc.comp continuous_fst))
  have hWR : IsOpen (W ∩ {p | s p.1 < p.2}) :=
    hW.inter (isOpen_lt (hsc.comp continuous_fst) continuous_snd)
  have hSlt : MeasurableSet {p : ℝ × ℝ | p.2 < s p.1} :=
    (isOpen_lt continuous_snd (hsc.comp continuous_fst)).measurableSet
  have hSgt : MeasurableSet {p : ℝ × ℝ | s p.1 < p.2} :=
    (isOpen_lt (hsc.comp continuous_fst) continuous_snd).measurableSet
  have hzeroL : ∀ p ∈ {p : ℝ × ℝ | p.2 < s p.1},
      (fderiv ℝ (uncurry uL) p (1, 0) + fderiv ℝ (fun q ↦ f (uncurry uL q)) p (0, 1)) * φ p = 0 :=
    fun _ hlt ↦ residual_mul_eq_zero hf hWL hL (fun t x h ↦ hsL t x h.1 h.2)
      fun h' ↦ ⟨hφW h', hlt⟩
  have hzeroR : ∀ p ∈ {p : ℝ × ℝ | s p.1 < p.2},
      (fderiv ℝ (uncurry uR) p (1, 0) + fderiv ℝ (fun q ↦ f (uncurry uR q)) p (0, 1)) * φ p = 0 :=
    fun _ hlt ↦ residual_mul_eq_zero hf hWR hR (fun t x h ↦ hsR t x h.1 h.2)
      fun h' ↦ ⟨hφW h', hlt⟩
  simp only [smul_eq_mul, apply_ite f]
  have hid := integral_integral_fderiv_mul_piecewise_eq (aL := (uncurry uL)) (aR := (uncurry uR))
    (bL := fun q ↦ f (uncurry uL q)) (bR := fun q ↦ f (uncurry uR q)) hs hW hL hLc hR hRc
    (hf.comp_contDiffOn hL) (hf.continuous.comp_continuousOn hLc)
    (hf.comp_contDiffOn hR) (hf.continuous.comp_continuousOn hRc) hφ hφc hφW
    ((integrableOn_zero (μ := volume)).congr_fun (fun p hp ↦ (hzeroL p hp).symm) hSlt)
    ((integrableOn_zero (μ := volume)).congr_fun (fun p hp ↦ (hzeroR p hp).symm) hSgt)
  rw [integral_eq_zero_of_ae (.of_forall fun t ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hzeroL (t, x) hx),
    integral_eq_zero_of_ae (.of_forall fun t ↦
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ hzeroR (t, x) hx),
    sub_zero, sub_zero] at hid
  simpa only [Function.uncurry_apply_pair] using hid

/-- **The Rankine–Hugoniot condition across a curved shock.** Let `f` be a `C¹` flux, `x = s t` a
`C¹` curve, and `uL`, `uR` functions that are `C¹` on the open sides `W ∩ {x < s t}` and
`W ∩ {x > s t}` of an open set `W`, with continuous extensions to the curve from each side
(`W ∩ {x ≤ s t}` and `W ∩ {x ≥ s t}`). The function equal to `uL` on `x < s t` and to `uR` on
`x ≥ s t` is a weak solution of `∂ₜu + ∂ₓf(u) = 0` on `W` exactly when `uL` is a classical
solution on the left open side, `uR` on the right open side, and at every point of the curve in
`W` the traces satisfy `f(uL) - f(uR) = s' (uL - uR)`. -/
theorem isWeakConservationLawOn_piecewise_iff (hf : ContDiff ℝ 1 f) (hW : IsOpen W)
    (hs : ContDiff ℝ 1 s) {uL uR : ℝ → ℝ → ℝ}
    (hL : ContDiffOn ℝ 1 (uncurry uL) (W ∩ {p | p.2 < s p.1}))
    (hLc : ContinuousOn (uncurry uL) (W ∩ {p | p.2 ≤ s p.1}))
    (hR : ContDiffOn ℝ 1 (uncurry uR) (W ∩ {p | s p.1 < p.2}))
    (hRc : ContinuousOn (uncurry uR) (W ∩ {p | s p.1 ≤ p.2})) :
    IsWeakConservationLawOn f W (fun t x ↦ if x < s t then uL t x else uR t x) ↔
      (∀ t x, (t, x) ∈ W → x < s t →
        deriv (fun τ ↦ uL τ x) t + deriv f (uL t x) * deriv (uL t) x = 0) ∧
      (∀ t x, (t, x) ∈ W → s t < x →
        deriv (fun τ ↦ uR τ x) t + deriv f (uR t x) * deriv (uR t) x = 0) ∧
      ∀ t, (t, s t) ∈ W →
        f (uL t (s t)) - f (uR t (s t)) = deriv s t * (uL t (s t) - uR t (s t)) := by
  have hsc := hs.continuous
  have hWL : IsOpen (W ∩ {p | p.2 < s p.1}) :=
    hW.inter (isOpen_lt continuous_snd (hsc.comp continuous_fst))
  have hWR : IsOpen (W ∩ {p | s p.1 < p.2}) :=
    hW.inter (isOpen_lt (hsc.comp continuous_fst) continuous_snd)
  constructor
  · intro h
    have hsL := (isWeakConservationLawOn_iff_of_contDiffOn hf hWL hL).1
      ((h.mono inter_subset_left).congr hWL.measurableSet fun t x hx ↦ ite_eq_left hx.2)
    have hsR := (isWeakConservationLawOn_iff_of_contDiffOn hf hWR hR).1
      ((h.mono inter_subset_left).congr hWR.measurableSet fun t x hx ↦ ite_eq_right hx.2.not_gt)
    have hsL' t x (hx : (t, x) ∈ W) (hlt : x < s t) := hsL t x ⟨hx, hlt⟩
    have hsR' t x (hx : (t, x) ∈ W) (hlt : s t < x) := hsR t x ⟨hx, hlt⟩
    have hγ : ContinuousOn (fun t ↦ (t, s t)) {t | (t, s t) ∈ W} :=
      (continuous_id.prodMk hsc).continuousOn
    have cL : ContinuousOn (fun t ↦ uL t (s t)) {t | (t, s t) ∈ W} := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hLc.comp hγ fun t ht ↦ ⟨ht, show (t, s t).2 ≤ s (t, s t).1 from le_rfl⟩
    have cR : ContinuousOn (fun t ↦ uR t (s t)) {t | (t, s t) ∈ W} := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using
        hRc.comp hγ fun t ht ↦ ⟨ht, show s (t, s t).1 ≤ (t, s t).2 from le_rfl⟩
    refine ⟨hsL', hsR', fun t ht ↦ sub_eq_zero.1 <|
      eq_zero_of_forall_integral_mul_graph_trace_eq_zero (n := 1) hW hsc
        (((hf.continuous.comp_continuousOn cL).sub (hf.continuous.comp_continuousOn cR)).sub
          ((hs.continuous_deriv le_rfl).continuousOn.mul (cL.sub cR)))
        (fun φ hφ hφc hφW ↦
          (integral_weak_piecewise_eq_curve hf hW hs hL hLc hR hRc hsL' hsR' hφ hφc hφW).symm.trans
            (h.integral_eq_zero hφ hφc hφW)) ht⟩
  · rintro ⟨hsL, hsR, hRH⟩
    refine .of_integral_eq_zero ?_ ?_ fun φ hφ hφc hφW ↦ ?_
    · simpa only [Function.uncurry_def] using
        locallyIntegrableOn_piecewise_curve hW.measurableSet hsc hLc hRc
    · simpa only [Function.comp_def, Function.uncurry_def, apply_ite f] using
        locallyIntegrableOn_piecewise_curve hW.measurableSet hsc
          (hf.continuous.comp_continuousOn hLc)
          (hf.continuous.comp_continuousOn hRc)
    · rw [integral_weak_piecewise_eq_curve hf hW hs hL hLc hR hRc hsL hsR hφ hφc hφW]
      refine integral_eq_zero_of_ae (.of_forall fun t ↦ ?_)
      by_cases ht : (t, s t) ∈ W
      · simp [hRH t ht]
      · simp [image_eq_zero_of_notMem_tsupport fun h' ↦ ht (hφW h')]

end TauCeti
