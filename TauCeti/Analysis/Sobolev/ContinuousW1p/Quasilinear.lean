/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.ContinuousW1p.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local

/-!
# Quasilinear first-order operators depending on a parameter

Let `Ω` be an open subset with compact closure of a real normed space `E`. Let `c (a, y)` be
coefficients in a normed space `W`, depending on a parameter `a` in a normed space `P` and on a
point `y` of the Banach space `F`, and let `B` be a continuous bilinear pairing of `W` with
`E →L[ℝ] F`, with values in `G`. This file studies the quasilinear first-order operator

`(a, u) ↦ (x ↦ B (c (a, u x)) (Du x))`

from `P × (W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F))` to `Lᵖ(Ω, G)`. If `c` is `Cⁿ` on an open set `O`, the
operator is `Cⁿ`, jointly in `a` and `u`, near every `(a, u)` such that `(a, u x) ∈ O` for all `x`,
and its derivative is

`(b, h) ↦ (x ↦ B (c (a, u x)) (Dh x) + B (Dc (a, u x) (b, h x)) (Du x))`.

The parameter space `P` may be infinite-dimensional. The case of interest is a Banach space of
coefficients `a`, with `c (a, y)` the value `a y`. The map `c` is then only as smooth as the
elements of `P`, and the operator is as smooth as `c`: no derivative is lost, because `c` is
evaluated along continuous functions and the derivative of `u` enters linearly. Compare
`TauCeti.ContinuousW1p.superposition`, with values in `W^{1,p}`, where one derivative is lost.

For a fixed coefficient on a noncompact domain such as a cylinder or a strip, around a reference map
and under uniform bounds, the corresponding operator is `TauCeti.quasilinearSection`. Here the
closure of `Ω` is compact, so no bounds are needed, and the coefficient varies with the function.

## Main definitions

* `TauCeti.ContinuousW1p.quasilinear`: the operator.

## Main results

* `TauCeti.ContinuousW1p.coeFn_quasilinear`: it is computed pointwise.
* `TauCeti.ContinuousW1p.contDiffAt_quasilinear`, `TauCeti.ContinuousW1p.contDiffOn_quasilinear`:
  it is as smooth as its coefficients.
* `TauCeti.ContinuousW1p.coeFn_fderiv_quasilinear`: its derivative.

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics 95, Cambridge University Press, 1990.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open ContinuousMap (closureToLp extendZero_of_mem)
open scoped ContDiff ENNReal

namespace TauCeti.ContinuousW1p

open WeakDerivStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
  [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
  {Ω : Opens E} [CompactSpace (closure (Ω : Set E))] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {P F W G : Type*} [NormedAddCommGroup P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The quasilinear first-order operator** `(a, u) ↦ (x ↦ B (c (a, u x)) (Du x))` with
coefficients `c` and pairing `B`, from `P × (W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F))` to `Lᵖ(Ω, G)`. When
`x ↦ c (a, u x)` is not continuous on the closure of `Ω`, the value is `0`. -/
def quasilinear (B : W →L[ℝ] (E →L[ℝ] F) →L[ℝ] G) (c : P × F → W)
    (q : P × ContinuousW1p μ Ω p F) : Lp G p (μ.restrict (Ω : Set E)) :=
  B.extendZeroHolderL measurableSet_closure.nullMeasurableSet p
    (ContinuousMap.mkD (fun x ↦ c (q.1, prev _ q.2 x)) 0) (weakFDeriv _ q.2)

variable (B : W →L[ℝ] (E →L[ℝ] F) →L[ℝ] G) {c : P × F → W} {O : Set (P × F)}
  {q : P × ContinuousW1p μ Ω p F}

/-- The quasilinear operator with coefficients `c` and pairing `B` sends `(a, u)` to
`x ↦ B (c (a, u x)) (Du x)`. -/
theorem coeFn_quasilinear (hc : ContinuousOn c O) (hq : ∀ x, (q.1, prev _ q.2 x) ∈ O) :
    quasilinear B c q =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      B (c (q.1, (prev _ q.2).extendZero x)) (weakFDeriv _ q.2 x) := by
  have hcont : Continuous fun x ↦ c (q.1, prev _ q.2 x) :=
    hc.comp_continuous (continuous_const.prodMk (prev _ q.2).continuous) hq
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet, B.coeFn_extendZeroHolderL
    measurableSet_closure.nullMeasurableSet p (ContinuousMap.mkD (fun x ↦ c (q.1, prev _ q.2 x)) 0)
    (weakFDeriv _ q.2)] with x hx h
  rw [quasilinear, h, extendZero_of_mem _ (subset_closure hx),
    extendZero_of_mem _ (subset_closure hx), ContinuousMap.mkD_apply_of_continuous hcont]

variable [NormedSpace ℝ P]

/-- The graph `x ↦ (a, u x)` of a parameter and the continuous function of an element of
`W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`, as a continuous linear map. -/
private def paramGraphL : P × ContinuousW1p μ Ω p F →L[ℝ] C(closure (Ω : Set E), P × F) :=
  ((ContinuousLinearMap.inl ℝ P F).compLeftContinuous ℝ _ ∘L
      ContinuousLinearMap.const ℝ (closure (Ω : Set E))).coprod
    ((ContinuousLinearMap.inr ℝ P F).compLeftContinuous ℝ _ ∘L
      prevL (closureToLp μ p ℝ (Ω := Ω) (F := F)))

private theorem paramGraphL_apply (q : P × ContinuousW1p μ Ω p F) (x : closure (Ω : Set E)) :
    paramGraphL q x = (q.1, prev _ q.2 x) := by
  simp [paramGraphL]

/-- The quasilinear operator is the pairing of a superposition operator on continuous functions
with the weak derivative. -/
private theorem quasilinear_eq (B : W →L[ℝ] (E →L[ℝ] F) →L[ℝ] G) (c : P × F → W) :
    quasilinear (μ := μ) (Ω := Ω) (p := p) B c = fun q ↦
      B.extendZeroHolderL measurableSet_closure.nullMeasurableSet p
        (ContinuousMap.mkD (fun x ↦ c (paramGraphL q x)) 0)
        (weakFDerivL (closureToLp μ p ℝ) q.2) := by
  funext q
  simp only [quasilinear, paramGraphL_apply, weakFDerivL_apply]

/-- The pairs `(a, u)` such that `(a, u x)` belongs to an open set for all `x` form an open set. -/
theorem isOpen_setOf_forall_prodMk_mem (hO : IsOpen O) :
    IsOpen {q : P × ContinuousW1p μ Ω p F | ∀ x, (q.1, prev _ q.2 x) ∈ O} := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := closure (Ω : Set E)) isCompact_univ
    hO).preimage (paramGraphL (P := P) (F := F) (μ := μ) (Ω := Ω) (p := p)).continuous
  simpa [MapsTo, preimage, paramGraphL_apply] using h

/-- **A quasilinear first-order operator is as smooth as its coefficients**, jointly in the
parameter and the function: if `c` is `Cⁿ` on an open set `O`, `n ≤ ∞`, then
`(a, u) ↦ (x ↦ B (c (a, u x)) (Du x))` is `Cⁿ` at every `(a, u)` with `(a, u x) ∈ O` for all
`x`. -/
theorem contDiffAt_quasilinear (n : ℕ∞) (hO : IsOpen O) (hc : ContDiffOn ℝ n c O)
    (hq : ∀ x, (q.1, prev _ q.2 x) ∈ O) :
    ContDiffAt ℝ n (quasilinear (μ := μ) (Ω := Ω) (p := p) B c) q := by
  simp only [← paramGraphL_apply] at hq
  have hcoeff := (ContinuousMap.contDiffAt_mkD_comp n hO hc hq 0).comp q
    (paramGraphL (P := P) (F := F) (μ := μ) (Ω := Ω) (p := p)).contDiff.contDiffAt
  rw [quasilinear_eq]
  exact (B.extendZeroHolderL (s := closure (Ω : Set E)) (μ := μ.restrict (Ω : Set E))
    measurableSet_closure.nullMeasurableSet p).isBoundedBilinearMap.contDiff.contDiffAt.comp q
    (hcoeff.prodMk
      ((weakFDerivL (closureToLp μ p ℝ (Ω := Ω) (F := F))).contDiff.contDiffAt.comp q
        contDiffAt_snd))

/-- **A quasilinear first-order operator is as smooth as its coefficients** on the open set of the
pairs `(a, u)` with `(a, u x) ∈ O` for all `x`. -/
theorem contDiffOn_quasilinear (n : ℕ∞) (hO : IsOpen O) (hc : ContDiffOn ℝ n c O) :
    ContDiffOn ℝ n (quasilinear (μ := μ) (Ω := Ω) (p := p) B c)
      {q | ∀ x, (q.1, prev _ q.2 x) ∈ O} :=
  fun _ hq ↦ (contDiffAt_quasilinear B n hO hc hq).contDiffWithinAt

/-- **The derivative of a quasilinear first-order operator** with `C¹` coefficients: at `(a, u)`
it sends `(b, h)` to `x ↦ B (c (a, u x)) (Dh x) + B (Dc (a, u x) (b, h x)) (Du x)`. -/
theorem coeFn_fderiv_quasilinear (hO : IsOpen O) (hc : ContDiffOn ℝ 1 c O)
    (hq : ∀ x, (q.1, prev _ q.2 x) ∈ O) (r : P × ContinuousW1p μ Ω p F) :
    fderiv ℝ (quasilinear (μ := μ) (Ω := Ω) (p := p) B c) q r =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      B (c (q.1, (prev _ q.2).extendZero x)) (weakFDeriv _ r.2 x) +
        B (fderiv ℝ c (q.1, (prev _ q.2).extendZero x) (r.1, (prev _ r.2).extendZero x))
          (weakFDeriv _ q.2 x) := by
  let T := B.extendZeroHolderL (s := closure (Ω : Set E)) (μ := μ.restrict (Ω : Set E))
    measurableSet_closure.nullMeasurableSet p
  let D := weakFDerivL (closureToLp μ p ℝ (Ω := Ω) (F := F))
  let Θ : C(closure (Ω : Set E), P × F) → C(closure (Ω : Set E), W) :=
    fun g ↦ ContinuousMap.mkD (fun x ↦ c (g x)) 0
  have hq' (x) : paramGraphL q x ∈ O := by simpa only [paramGraphL_apply] using hq x
  have hΘ : ∀ᶠ g in 𝓝 (paramGraphL q), ∀ x, Θ g x = c (g x) := by
    filter_upwards [ContinuousMap.eventually_mapsTo isCompact_univ hO fun x _ ↦ hq' x] with g hg x
    exact ContinuousMap.mkD_apply_of_continuous
      (hc.continuousOn.comp_continuous g.continuous fun x ↦ hg (mem_univ x))
  have hcoeff := (ContinuousMap.hasFDerivAt_of_eventually_apply_eq hO hc hq' hΘ).comp q
    (paramGraphL (P := P) (F := F) (μ := μ) (Ω := Ω) (p := p)).hasFDerivAt
  have h := T.hasFDerivAt_of_bilinear hcoeff (D.hasFDerivAt.comp q hasFDerivAt_snd)
  rw [show quasilinear (μ := μ) (Ω := Ω) (p := p) B c = fun q ↦
    T ((Θ ∘ paramGraphL) q) ((D ∘ Prod.snd) q) from quasilinear_eq B c, h.fderiv, add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    B.coeFn_extendZeroHolderL measurableSet_closure.nullMeasurableSet p (Θ (paramGraphL q)) (D r.2),
    B.coeFn_extendZeroHolderL measurableSet_closure.nullMeasurableSet p
      (ContinuousMap.applyContinuousLinearMap ⟨fun x ↦ fderiv ℝ c (paramGraphL q x),
        (hc.continuousOn_fderiv_of_isOpen hO le_rfl).comp_continuous (paramGraphL q).continuous
          hq'⟩ (paramGraphL r)) (D q.2)]
    with x hx h₁ h₂
  have hx' := subset_closure hx
  refine (congrArg₂ (· + ·) h₁ h₂).trans ?_
  simp only [extendZero_of_mem _ hx', hΘ.self_of_nhds, paramGraphL_apply, D, weakFDerivL_apply,
    ContinuousMap.applyContinuousLinearMap_apply, ContinuousMap.coe_mk]

end TauCeti.ContinuousW1p
