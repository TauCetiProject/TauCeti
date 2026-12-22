/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.ContinuousW1p.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Analysis.Sobolev.GraphStep.ContDiff
import TauCeti.Analysis.Sobolev.GraphStep.Map
import TauCeti.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Function.Holder

/-!
# Superposition operators on continuous `W^{1,p}` functions

Let `Ω` be an open subset with compact closure of a finite-dimensional real normed space. A map
`f : F → G` of Banach spaces acts by composition on the space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` of
`TauCeti.ContinuousW1p`, through the chain rule `D(f ∘ u) = f'(u) ∘ Du`. This file shows that this
superposition (or Nemytskii) operator is `C^n` at every `u` such that `f` is `C^{n+1}` at the values
of `u`. One derivative is lost, since the weak derivative of `f ∘ u` involves `f'`.

The proof is short because the two components separate: `u ↦ f ∘ u` and `u ↦ f' ∘ u` are
superposition operators on continuous functions over a compact space, which are `C^n`
(`ContinuousMap.contDiffAt_mkD_comp`), and `(A, D) ↦ (x ↦ A x ∘ D x)` is a bounded bilinear map from
continuous fields and `Lᵖ` fields to `Lᵖ` fields.

Consequences are the versions with a map `g(x, y)` depending on the point of `Ω`, and the action of
changes of coordinates in the target: a local `C^{n+1}` diffeomorphism `φ` of Banach spaces induces
a local `C^n` diffeomorphism `u ↦ φ ∘ u`. The transition maps between charts of spaces of
`W^{1,p}` maps from a domain to a manifold have these two forms.

## Main definitions

* `TauCeti.ContinuousW1p.mapsToSet`: the elements with values in a set.
* `TauCeti.ContinuousW1p.superposition`: the superposition operator.
* `TauCeti.ContinuousW1p.postcompL`: postcomposition with a continuous linear map.
* `TauCeti.ContinuousW1p.graph`: the graph `x ↦ (x, u x)`.
* `TauCeti.ContinuousW1p.postcompOpenPartialHomeomorph`: changes of coordinates in the target.

## Main results

* `TauCeti.ContinuousW1p.coeFn_weakFDeriv_superposition`: the chain rule.
* `TauCeti.ContinuousW1p.contDiffAt_superposition`,
  `TauCeti.ContinuousW1p.contDiffOn_superposition`: superposition with a `C^{n+1}` map is `C^n`.
* `TauCeti.ContinuousW1p.prev_fderiv_superposition_apply`: its derivative at `u` is
  `h ↦ (x ↦ f'(u x) (h x))`.
* `TauCeti.ContinuousW1p.contDiffAt_superposition_graph`,
  `TauCeti.ContinuousW1p.coeFn_weakFDeriv_superposition_graph`: smoothness and the chain rule for
  `u ↦ (x ↦ g (x, u x))`.
* `TauCeti.ContinuousW1p.postcompOpenPartialHomeomorph_apply`,
  `TauCeti.ContinuousW1p.postcompOpenPartialHomeomorph_symm_apply`: changes of coordinates act by
  superposition operators, so those of class `C^{n+1}` act by `C^n` maps.

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics 95, Cambridge University Press, 1990.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace Topology
open ContinuousMap (closureToLp coeFn_closureToLp zeroExtend_of_mem)
open scoped ContDiff ENNReal

namespace TauCeti.ContinuousW1p

open WeakDerivStep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  [CompactSpace (closure (Ω : Set E))] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Product

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Pointwise composition of a continuous field of linear maps with an `Lᵖ` field. -/
private def compFieldL : C(closure (Ω : Set E), F →L[ℝ] G) →L[ℝ]
    Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)) →L[ℝ]
      Lp (E →L[ℝ] G) p (μ.restrict (Ω : Set E)) :=
  (ContinuousLinearMap.compL ℝ E F G).holderL (μ.restrict (Ω : Set E)) ∞ p p ∘L closureToLp μ ∞

private theorem coeFn_compFieldL (A : C(closure (Ω : Set E), F →L[ℝ] G))
    (D : Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E))) :
    compFieldL A D =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ (A.zeroExtend x).comp (D x) := by
  filter_upwards [(ContinuousLinearMap.compL ℝ E F G).coeFn_holder (r := p)
    (closureToLp μ ∞ A) D, coeFn_closureToLp μ ∞ A] with x hx hA
  exact hx.trans (by rw [hA, ContinuousLinearMap.compL_apply])

private theorem contDiff_compFieldL {n : ℕ∞ω} :
    ContDiff ℝ n fun q : C(closure (Ω : Set E), F →L[ℝ] G) ×
      Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)) ↦ compFieldL q.1 q.2 :=
  (ContinuousLinearMap.isBoundedBilinearMap _).contDiff

end Product

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The elements of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` with values in `W` on the closure of `Ω`. -/
def mapsToSet (W : Set F) : Set (ContinuousW1p μ Ω p F) := {u | ∀ x, prev _ u x ∈ W}

/-- Membership in `TauCeti.ContinuousW1p.mapsToSet`. -/
@[simp]
theorem mem_mapsToSet {W : Set F} {u : ContinuousW1p μ Ω p F} :
    u ∈ mapsToSet W ↔ ∀ x, prev _ u x ∈ W := Iff.rfl

/-- The elements with values in an open set form an open set. -/
theorem isOpen_mapsToSet {W : Set F} (hW : IsOpen W) :
    IsOpen (mapsToSet W : Set (ContinuousW1p μ Ω p F)) := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := closure (Ω : Set E)) isCompact_univ
    hW).preimage (prevL (closureToLp μ p (Ω := Ω) (F := F))).continuous
  simpa [mapsToSet, MapsTo, preimage] using h

omit [CompleteSpace F] [CompleteSpace G] in
private theorem isOpen_setOf_contDiffAt {n : ℕ∞ω} (hn : n ≠ (∞ : ℕ∞ω)) (f : F → G) :
    IsOpen {y | ContDiffAt ℝ n f y} :=
  isOpen_iff_mem_nhds.2 fun _ hy ↦ hy.eventually hn

omit [CompleteSpace G] in
private theorem eventually_contDiffAt {n : ℕ∞ω} (hn : n ≠ (∞ : ℕ∞ω)) {f : F → G}
    {u : ContinuousW1p μ Ω p F} (hf : ∀ x, ContDiffAt ℝ n f (prev _ u x)) :
    ∀ᶠ v : ContinuousW1p μ Ω p F in 𝓝 u, ∀ x, ContDiffAt ℝ n f (prev _ v x) :=
  (isOpen_mapsToSet (isOpen_setOf_contDiffAt hn f)).mem_nhds hf

/-- The values of `f` along `u`, as a continuous function. -/
private def compAlong (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) : C(closure (Ω : Set E), G) :=
  ⟨fun x ↦ f (prev _ u x), continuous_iff_continuousAt.2 fun x ↦
    (hf x).continuousAt.comp (prev _ u).continuous.continuousAt⟩

omit [CompleteSpace G] in
private theorem compAlong_apply (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) (x : closure (Ω : Set E)) :
    compAlong f u hf x = f (prev _ u x) := rfl

/-- The values of the derivatives of `f` along `u`, as a continuous field of linear maps. -/
private def fderivAlong (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) : C(closure (Ω : Set E), F →L[ℝ] G) :=
  ⟨fun x ↦ fderiv ℝ f (prev _ u x), continuous_iff_continuousAt.2 fun x ↦
    ((hf x).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (prev _ u).continuous.continuousAt⟩

omit [CompleteSpace G] in
private theorem fderivAlong_apply (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) (x : closure (Ω : Set E)) :
    fderivAlong f u hf x = fderiv ℝ f (prev _ u x) := rfl

omit [CompleteSpace G] in
private theorem coeFn_compFieldL_fderivAlong (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) :
    compFieldL (fderivAlong f u hf) (weakFDeriv _ u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (fderiv ℝ f ((prev _ u).zeroExtend x)).comp (weakFDeriv _ u x) := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    coeFn_compFieldL (fderivAlong f u hf) (weakFDeriv _ u)] with x hx h
  rw [h, zeroExtend_of_mem _ (subset_closure hx), zeroExtend_of_mem _ (subset_closure hx),
    fderivAlong_apply]

private theorem hasWeakFDerivOn_compAlong (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) :
    HasWeakFDerivOn μ Ω (closureToLp μ p (compAlong f u hf))
      (compFieldL (fderivAlong f u hf) (weakFDeriv _ u)) := by
  have huc := (prev _ u).continuousOn_zeroExtend.mono subset_closure
  refine (((hasWeakFDerivOn u).contDiffOn_comp huc (isOpen_setOf_contDiffAt (n := 1) (by simp) f)
    (fun _ hy ↦ ContDiffAt.contDiffWithinAt hy) fun x hx ↦ ?_).congr_ae ?_).congr_ae_deriv
      (coeFn_compFieldL_fderivAlong f u hf).symm
  · rw [zeroExtend_of_mem _ (subset_closure hx)]
    exact hf _
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
      coeFn_closureToLp μ p (compAlong f u hf)] with x hx h
    rw [h, zeroExtend_of_mem _ (subset_closure hx), zeroExtend_of_mem _ (subset_closure hx),
      compAlong_apply]

open scoped Classical in
/-- **The superposition operator** `u ↦ f ∘ u` from `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` to
`W^{1,p}(Ω, G) ∩ C⁰(closure Ω, G)`. The composite is formed when `f` is `C¹` at every value of `u`;
otherwise the value is `0`. -/
def superposition (f : F → G) (u : ContinuousW1p μ Ω p F) : ContinuousW1p μ Ω p G :=
  if hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x) then
    WeakDerivStep.mk _ _ _ (hasWeakFDerivOn_compAlong f u hf) else 0

private theorem prev_superposition {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) :
    prev _ (superposition f u) = compAlong f u hf := by
  rw [superposition, dite_eq_left hf, prev_mk]

private theorem weakFDeriv_superposition {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) :
    weakFDeriv _ (superposition f u) = compFieldL (fderivAlong f u hf) (weakFDeriv _ u) := by
  rw [superposition, dite_eq_left hf, weakFDeriv_mk]

/-- The superposition operator is pointwise composition. -/
theorem prev_superposition_apply {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) (x : closure (Ω : Set E)) :
    prev _ (superposition f u) x = f (prev _ u x) := by
  rw [prev_superposition hf, compAlong_apply]

/-- **The chain rule**: the weak derivative of `f ∘ u` is `x ↦ f'(u x) ∘ Du x`. -/
theorem coeFn_weakFDeriv_superposition {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) :
    weakFDeriv _ (superposition f u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (fderiv ℝ f ((prev _ u).zeroExtend x)).comp (weakFDeriv _ u x) :=
  weakFDeriv_superposition hf ▸ coeFn_compFieldL_fderivAlong f u hf

/-- Superposition with the identity is the identity. -/
@[simp]
theorem superposition_id (u : ContinuousW1p μ Ω p F) : superposition id u = u :=
  WeakDerivStep.ext <| ContinuousMap.ext <| prev_superposition_apply fun _ ↦ contDiffAt_id

/-- Superposition operators compose. -/
theorem superposition_superposition {f : F → G} {g : G → H} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) (hg : ∀ x, ContDiffAt ℝ 1 g (f (prev _ u x))) :
    superposition g (superposition f u) = superposition (g ∘ f) u := by
  have hg' (x) : ContDiffAt ℝ 1 g (prev _ (superposition f u) x) := by
    simpa only [prev_superposition_apply hf] using hg x
  ext x
  simp only [prev_superposition_apply hg', prev_superposition_apply hf,
    prev_superposition_apply fun x ↦ (hg x).comp _ (hf x), Function.comp_apply]

/-- If `g` is a left inverse of `f` at the values of `u`, then superposition with `g` undoes
superposition with `f` at `u`. -/
theorem superposition_superposition_eq_self {f : F → G} {g : G → F} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (prev _ u x)) (hg : ∀ x, ContDiffAt ℝ 1 g (f (prev _ u x)))
    (hgf : ∀ x, g (f (prev _ u x)) = prev _ u x) : superposition g (superposition f u) = u := by
  rw [superposition_superposition hf hg]
  ext x
  rw [prev_superposition_apply fun x ↦ (hg x).comp _ (hf x), Function.comp_apply, hgf]

/-! ### Smoothness -/

omit [CompleteSpace G] in
private theorem contDiffAt_mkD_prev (n : ℕ∞) {f : F → G} {W : Set F} (hW : IsOpen W)
    (hf : ContDiffOn ℝ (n : ℕ∞ω) f W) {u : ContinuousW1p μ Ω p F} (hu : ∀ x, prev _ u x ∈ W) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun v : ContinuousW1p μ Ω p F ↦
      ContinuousMap.mkD (fun x ↦ f (prev _ v x)) 0) u := by
  simp only [← prevL_apply] at hu ⊢
  exact (ContinuousMap.contDiffAt_mkD_comp n hW hf hu 0).comp u
    (prevL (closureToLp μ p (Ω := Ω) (F := F))).contDiff.contDiffAt

private theorem contDiffAt_superposition_nat (n : ℕ) {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ (n + 1) f (prev _ u x)) :
    ContDiffAt ℝ n (superposition f : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G) u := by
  have hn : (n + 1 : ℕ∞ω) ≠ (∞ : ℕ∞ω) := by exact_mod_cast WithTop.coe_injective.ne (by simp)
  have hW := isOpen_setOf_contDiffAt hn f
  have hfW : ContDiffOn ℝ (n + 1) f {y | ContDiffAt ℝ (n + 1) f y} :=
    fun _ hy ↦ ContDiffAt.contDiffWithinAt hy
  have hf1 : ∀ᶠ v : ContinuousW1p μ Ω p F in 𝓝 u, ∀ x, ContDiffAt ℝ 1 f (prev _ v x) := by
    filter_upwards [eventually_contDiffAt hn hf] with v hv x
    exact (hv x).of_le le_add_self
  -- The two components are superpositions of continuous functions and a bounded bilinear map.
  refine contDiffAt_iff_prev_weakFDeriv (n := n).2
    ⟨(contDiffAt_mkD_prev n hW (hfW.of_le (by simp)) hf).congr_of_eventuallyEq ?_,
    (contDiff_compFieldL.contDiffAt.comp u ((contDiffAt_mkD_prev n hW
      (hfW.fderiv_of_isOpen hW (by simp)) hf).prodMk
        (weakFDerivL (closureToLp μ p (Ω := Ω) (F := F))).contDiff.contDiffAt)
          ).congr_of_eventuallyEq ?_⟩
  · filter_upwards [hf1] with v hv
    rw [prev_superposition hv]
    exact (ContinuousMap.mkD_of_continuous (compAlong f v hv).continuous).symm
  · filter_upwards [hf1] with v hv
    rw [weakFDeriv_superposition hv, Function.comp_apply, weakFDerivL_apply]
    congr 2
    exact (ContinuousMap.mkD_of_continuous (fderivAlong f v hv).continuous).symm

/-- **The superposition operator of a `C^{n+1}` map is `C^n`**, `n ≤ ∞`, at every element such that
the map is `C^{n+1}` at its values. -/
theorem contDiffAt_superposition (n : ℕ∞) {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) f (prev _ u x)) :
    ContDiffAt ℝ (n : ℕ∞ω)
      (superposition f : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G) u := by
  induction n using ENat.recTopCoe with
  | top =>
    rw [contDiffAt_infty]
    exact fun m ↦ contDiffAt_superposition_nat m fun x ↦ (hf x).of_le (by simp)
  | coe n => exact contDiffAt_superposition_nat n (by simpa using hf)

/-- **The superposition operator of a `C^{n+1}` map is `C^n`**, on the open set of the elements with
values in the open set where the map is `C^{n+1}`. -/
theorem contDiffOn_superposition (n : ℕ∞) {f : F → G} {W : Set F} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω) f W) :
    ContDiffOn ℝ (n : ℕ∞ω) (superposition f : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G)
      (mapsToSet W) :=
  fun _ hu ↦ (contDiffAt_superposition n fun x ↦
    hf.contDiffAt (hW.mem_nhds (hu x))).contDiffWithinAt

/-- The superposition operator of a `C¹` map is continuous on the elements with values in the open
set where the map is `C¹`. -/
theorem continuousOn_superposition {f : F → G} {W : Set F} (hW : IsOpen W)
    (hf : ContDiffOn ℝ 1 f W) :
    ContinuousOn (superposition f : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G)
      (mapsToSet W) :=
  (contDiffOn_superposition 0 hW (by simpa using hf)).continuousOn

/-- **The derivative of the superposition operator** of a `C²` map is pointwise application of the
derivative along `u`. -/
theorem prev_fderiv_superposition_apply {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 2 f (prev _ u x)) (h : ContinuousW1p μ Ω p F)
    (x : closure (Ω : Set E)) :
    prev _ (fderiv ℝ (superposition f : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G) u h) x =
      fderiv ℝ f (prev _ u x) (prev _ h x) := by
  have hf' (x) : ContDiffAt ℝ ((1 + 1 : ℕ∞) : ℕ∞ω) f (prev _ u x) := by
    simpa [one_add_one_eq_two] using hf x
  have hd := (contDiffAt_superposition 1 hf').differentiableAt (by simp)
  let ev : ContinuousW1p μ Ω p G →L[ℝ] G :=
    ContinuousMap.evalCLM ℝ x ∘L prevL (closureToLp μ p (Ω := Ω) (F := G))
  let ev' : ContinuousW1p μ Ω p F →L[ℝ] F :=
    ContinuousMap.evalCLM ℝ x ∘L prevL (closureToLp μ p (Ω := Ω) (F := F))
  have hev (v) : ev v = prev _ v x := by simp [ev]
  have hev' (v) : ev' v = prev _ v x := by simp [ev']
  have hfx : HasFDerivAt f (fderiv ℝ f (prev _ u x)) (ev' u) :=
    hev' u ▸ ((hf x).differentiableAt (by simp)).hasFDerivAt
  have heq : ev ∘ superposition f =ᶠ[𝓝 u] f ∘ ev' := by
    filter_upwards [eventually_contDiffAt (by decide) hf] with v hv
    simp only [Function.comp_apply, hev, hev',
      prev_superposition_apply fun x ↦ (hv x).of_le one_le_two]
  have key := DFunLike.congr_fun ((ev.hasFDerivAt.comp u hd.hasFDerivAt).unique
    ((hfx.comp u ev'.hasFDerivAt).congr_of_eventuallyEq heq)) h
  simpa only [ContinuousLinearMap.comp_apply, hev, hev'] using key

/-! ### Postcomposition with a continuous linear map -/

variable (μ Ω p) in
/-- Postcomposition with a continuous linear map, as a continuous linear map between the spaces
`W^{1,p} ∩ C⁰`. -/
def postcompL (L : F →L[ℝ] G) : ContinuousW1p μ Ω p F →L[ℝ] ContinuousW1p μ Ω p G :=
  mapL _ _ (L.compLeftContinuous ℝ (closure (Ω : Set E))) L
    (ContinuousMap.closureToLp_comp_compLeftContinuous μ p L)

/-- Postcomposition with a continuous linear map is computed pointwise. -/
@[simp]
theorem prev_postcompL_apply (L : F →L[ℝ] G) (u : ContinuousW1p μ Ω p F)
    (x : closure (Ω : Set E)) : prev _ (postcompL μ Ω p L u) x = L (prev _ u x) := by
  rw [postcompL, prev_mapL, L.compLeftContinuous_apply_apply]

/-- The weak derivative of the postcomposition with `L` is that of `u` followed by `L`. -/
@[simp]
theorem weakFDeriv_postcompL (L : F →L[ℝ] G) (u : ContinuousW1p μ Ω p F) :
    weakFDeriv _ (postcompL μ Ω p L u) =
      (ContinuousLinearMap.compL ℝ E F G L).compLpL p (μ.restrict (Ω : Set E))
        (weakFDeriv _ u) := by
  simp [postcompL]

/-- Superposition with a continuous linear map is postcomposition. -/
@[simp]
theorem superposition_continuousLinearMap (L : F →L[ℝ] G) (u : ContinuousW1p μ Ω p F) :
    superposition L u = postcompL μ Ω p L u := by
  ext x
  rw [prev_superposition_apply fun _ ↦ L.contDiff.contDiffAt, prev_postcompL_apply]

/-! ### Superposition with a map depending on the point -/

variable (μ Ω p F) in
/-- The map `x ↦ (x, 0)`. -/
private def graphZero : ContinuousW1p μ Ω p (E × F) :=
  WeakDerivStep.mk _ ⟨fun x ↦ (x, 0), by fun_prop⟩
    ((memLp_const (ContinuousLinearMap.inl ℝ E F)).toLp _)
    (((hasWeakFDerivOn_of_eqOn_continuousLinearMap fun x hx ↦ by
      simp [zeroExtend_of_mem _ (subset_closure hx)]).congr_ae
        (coeFn_closureToLp μ p _).symm).congr_ae_deriv (MemLp.coeFn_toLp _).symm)

/-- **The graph** `x ↦ (x, u x)` of an element `u` of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`. -/
def graph (u : ContinuousW1p μ Ω p F) : ContinuousW1p μ Ω p (E × F) :=
  graphZero μ Ω p F + postcompL μ Ω p (ContinuousLinearMap.inr ℝ E F) u

/-- The graph of `u` is `x ↦ (x, u x)`. -/
@[simp]
theorem prev_graph_apply (u : ContinuousW1p μ Ω p F) (x : closure (Ω : Set E)) :
    prev _ (graph u) x = (x.val, prev _ u x) := by
  simp [graph, graphZero]

/-- The weak derivative of the graph of `u` is `x ↦ (v ↦ (v, Du x v))`. -/
theorem coeFn_weakFDeriv_graph (u : ContinuousW1p μ Ω p F) :
    weakFDeriv _ (graph u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (ContinuousLinearMap.id ℝ E).prod (weakFDeriv _ u x) := by
  simp only [graph, ← weakFDerivL_apply, map_add]
  simp only [weakFDerivL_apply, weakFDeriv_postcompL, graphZero, weakFDeriv_mk]
  filter_upwards [Lp.coeFn_add ((memLp_const (ContinuousLinearMap.inl ℝ E F)).toLp _)
      ((ContinuousLinearMap.compL ℝ E F (E × F) (.inr ℝ E F)).compLpL p _ (weakFDeriv _ u)),
    (memLp_const (ContinuousLinearMap.inl ℝ E F)).coeFn_toLp (μ := μ.restrict (Ω : Set E)) (p := p),
    (ContinuousLinearMap.compL ℝ E F (E × F) (.inr ℝ E F)).coeFn_compLpL (weakFDeriv _ u)]
    with x h h₁ h₂
  rw [h, Pi.add_apply, h₁, h₂]
  ext v <;> simp

/-- The graph depends smoothly on the map: it is a continuous affine map. -/
theorem contDiff_graph {n : ℕ∞ω} :
    ContDiff ℝ n (graph : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p (E × F)) :=
  contDiff_const.add (postcompL μ Ω p (ContinuousLinearMap.inr ℝ E F)).contDiff

/-- **Superposition with a map depending on the point.** If `g` is `C^{n+1}` at the points of the
graph of `u` over the closure of `Ω`, then `v ↦ (x ↦ g (x, v x))` is `C^n` at `u`, as a map from
`W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` to `W^{1,p}(Ω, G) ∩ C⁰(closure Ω, G)`. -/
theorem contDiffAt_superposition_graph (n : ℕ∞) {g : E × F → G} {u : ContinuousW1p μ Ω p F}
    (hg : ∀ x : closure (Ω : Set E),
      ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) g (x.val, prev _ u x)) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun v : ContinuousW1p μ Ω p F ↦
      (superposition g (graph v) : ContinuousW1p μ Ω p G)) u := by
  have hg' (x) : ContDiffAt ℝ ((n + 1 : ℕ∞) : ℕ∞ω) g (prev _ (graph u) x) := by
    simpa only [prev_graph_apply] using hg x
  exact (contDiffAt_superposition n hg').comp u contDiff_graph.contDiffAt

/-- Superposition with a map depending on the point is computed pointwise. -/
theorem prev_superposition_graph_apply {g : E × F → G} {u : ContinuousW1p μ Ω p F}
    (hg : ∀ x : closure (Ω : Set E), ContDiffAt ℝ 1 g (x.val, prev _ u x))
    (x : closure (Ω : Set E)) :
    prev _ (superposition g (graph u)) x = g (x.val, prev _ u x) := by
  rw [prev_superposition_apply (by simpa using hg), prev_graph_apply]

/-- **The chain rule for a map depending on the point**: the weak derivative of `x ↦ g (x, u x)` is
`x ↦ (v ↦ g'(x, u x) (v, Du x v))`. -/
theorem coeFn_weakFDeriv_superposition_graph {g : E × F → G} {u : ContinuousW1p μ Ω p F}
    (hg : ∀ x : closure (Ω : Set E), ContDiffAt ℝ 1 g (x.val, prev _ u x)) :
    weakFDeriv _ (superposition g (graph u)) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (fderiv ℝ g (x, (prev _ u).zeroExtend x)).comp
        ((ContinuousLinearMap.id ℝ E).prod (weakFDeriv _ u x)) := by
  filter_upwards [coeFn_weakFDeriv_superposition (f := g) (u := graph u) (by simpa using hg),
    coeFn_weakFDeriv_graph u, ae_restrict_mem Ω.isOpen.measurableSet] with x h h₁ hx
  simp only [h, h₁, zeroExtend_of_mem _ (subset_closure hx), prev_graph_apply]

/-! ### Changes of target coordinates -/

/-- **Changes of target coordinates.** An open partial homeomorphism `φ` from `F` to `G` that is
`C¹` in both directions induces, by postcomposition, an open partial homeomorphism from
the elements with values in its source onto those with values in its target. -/
def postcompOpenPartialHomeomorph (φ : OpenPartialHomeomorph F G)
    (hφ : ContDiffOn ℝ 1 φ φ.source) (hφ' : ContDiffOn ℝ 1 φ.symm φ.target) :
    OpenPartialHomeomorph (ContinuousW1p μ Ω p F) (ContinuousW1p μ Ω p G) where
  toFun := superposition φ
  invFun := superposition φ.symm
  source := mapsToSet φ.source
  target := mapsToSet φ.target
  map_source' u hu x := by
    rw [prev_superposition_apply fun x ↦ hφ.contDiffAt (φ.open_source.mem_nhds (hu x))]
    exact φ.mapsTo (hu x)
  map_target' u hu x := by
    rw [prev_superposition_apply fun x ↦ hφ'.contDiffAt (φ.open_target.mem_nhds (hu x))]
    exact φ.symm.mapsTo (hu x)
  left_inv' u hu := superposition_superposition_eq_self
    (fun x ↦ hφ.contDiffAt (φ.open_source.mem_nhds (hu x)))
    (fun x ↦ hφ'.contDiffAt (φ.open_target.mem_nhds (φ.mapsTo (hu x)))) fun x ↦ φ.left_inv (hu x)
  right_inv' u hu := superposition_superposition_eq_self
    (fun x ↦ hφ'.contDiffAt (φ.open_target.mem_nhds (hu x)))
    (fun x ↦ hφ.contDiffAt (φ.open_source.mem_nhds (φ.symm.mapsTo (hu x)))) fun x ↦
      φ.right_inv (hu x)
  open_source := isOpen_mapsToSet φ.open_source
  open_target := isOpen_mapsToSet φ.open_target
  continuousOn_toFun := continuousOn_superposition φ.open_source hφ
  continuousOn_invFun := continuousOn_superposition φ.open_target hφ'

/-- The change of coordinates induced by `φ` is the superposition operator of `φ`. -/
@[simp]
theorem postcompOpenPartialHomeomorph_apply (φ : OpenPartialHomeomorph F G)
    (hφ : ContDiffOn ℝ 1 φ φ.source) (hφ' : ContDiffOn ℝ 1 φ.symm φ.target)
    (u : ContinuousW1p μ Ω p F) :
    postcompOpenPartialHomeomorph φ hφ hφ' u = superposition φ u := (rfl)

/-- The inverse of the change of coordinates induced by `φ` is the superposition operator of the
inverse of `φ`. -/
@[simp]
theorem postcompOpenPartialHomeomorph_symm_apply (φ : OpenPartialHomeomorph F G)
    (hφ : ContDiffOn ℝ 1 φ φ.source) (hφ' : ContDiffOn ℝ 1 φ.symm φ.target)
    (u : ContinuousW1p μ Ω p G) :
    (postcompOpenPartialHomeomorph φ hφ hφ').symm u = superposition φ.symm u := (rfl)

/-- The source of the change of coordinates induced by `φ` consists of the elements with values in
the source of `φ`. -/
@[simp]
theorem postcompOpenPartialHomeomorph_source (φ : OpenPartialHomeomorph F G)
    (hφ : ContDiffOn ℝ 1 φ φ.source) (hφ' : ContDiffOn ℝ 1 φ.symm φ.target) :
    (postcompOpenPartialHomeomorph (μ := μ) (Ω := Ω) (p := p) φ hφ hφ').source =
      mapsToSet φ.source := (rfl)

/-- The target of the change of coordinates induced by `φ` consists of the elements with values in
the target of `φ`. -/
@[simp]
theorem postcompOpenPartialHomeomorph_target (φ : OpenPartialHomeomorph F G)
    (hφ : ContDiffOn ℝ 1 φ φ.source) (hφ' : ContDiffOn ℝ 1 φ.symm φ.target) :
    (postcompOpenPartialHomeomorph (μ := μ) (Ω := Ω) (p := p) φ hφ hφ').target =
      mapsToSet φ.target := (rfl)

end TauCeti.ContinuousW1p
