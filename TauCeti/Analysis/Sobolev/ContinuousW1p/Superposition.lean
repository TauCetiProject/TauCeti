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
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Superposition operators on continuous `W^{1,p}` functions

Let `Ω` be an open subset with compact closure of a finite-dimensional real normed space. A map
`f : F → G` of Banach spaces acts by composition on the space `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` of
`TauCeti.ContinuousW1p`, through the chain rule `D(f ∘ u) = f'(u) ∘ Du`. This file shows that this
superposition (or Nemytskii) operator is `C^n` when `f` is `C^{n+1}`, on the open set of the `u`
with values in the open set where `f` is `C^{n+1}`. One derivative is lost, since the weak
derivative of `f ∘ u` involves `f'`.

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

* `TauCeti.ContinuousW1p.weakFDerivL_superposition_ae`: the chain rule.
* `TauCeti.ContinuousW1p.contDiffAt_superposition`,
  `TauCeti.ContinuousW1p.contDiffOn_superposition`: superposition with a `C^{n+1}` map is `C^n`.
* `TauCeti.ContinuousW1p.valueL_fderiv_superposition_apply`: its derivative at `u` is
  `h ↦ (x ↦ f'(u x) (h x))`.
* `TauCeti.ContinuousW1p.contDiffAt_superposition_graph`: the same for `u ↦ (x ↦ g (x, u x))`.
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
open scoped ContDiff ENNReal

namespace TauCeti.ContinuousW1p

universe u v w

variable {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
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

private theorem compFieldL_ae (A : C(closure (Ω : Set E), F →L[ℝ] G))
    (D : Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E))) :
    compFieldL A D =ᵐ[μ.restrict (Ω : Set E)] fun x ↦ (closureExtend A x).comp (D x) := by
  filter_upwards [(ContinuousLinearMap.compL ℝ E F G).coeFn_holder (r := p)
    (closureToLp μ ∞ A) D, coeFn_closureToLp μ ∞ A] with x hx hA
  exact hx.trans (by rw [hA]; rfl)

end Product

variable {F G H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- The elements of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` with values in `W` on the closure of `Ω`. -/
def mapsToSet (W : Set F) : Set (ContinuousW1p μ Ω p F) := {u | ∀ x, valueL μ Ω p F u x ∈ W}

/-- Membership in `TauCeti.ContinuousW1p.mapsToSet`. -/
@[simp]
theorem mem_mapsToSet {W : Set F} {u : ContinuousW1p μ Ω p F} :
    u ∈ mapsToSet W ↔ ∀ x, valueL μ Ω p F u x ∈ W := Iff.rfl

/-- The elements with values in an open set form an open set. -/
theorem isOpen_mapsToSet {W : Set F} (hW : IsOpen W) :
    IsOpen (mapsToSet W : Set (ContinuousW1p μ Ω p F)) := by
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo (X := closure (Ω : Set E)) isCompact_univ
    hW).preimage (valueL μ Ω p F).continuous
  simpa [mapsToSet, MapsTo, preimage] using h

/-- The values of the derivatives of `f` along `u`, as a continuous field of linear maps. -/
private def fderivAlong (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x)) : C(closure (Ω : Set E), F →L[ℝ] G) :=
  ⟨fun x ↦ fderiv ℝ f (valueL μ Ω p F u x), continuous_iff_continuousAt.2 fun x ↦
    ((hf x).fderiv_right (m := 0) (by simp)).continuousAt.comp
      (valueL μ Ω p F u).continuous.continuousAt⟩

omit [CompleteSpace G] in
private theorem compFieldL_fderivAlong_ae (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x)) :
    compFieldL (fderivAlong f u hf) (weakFDerivL μ Ω p F u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (fderiv ℝ f (closureExtend (valueL μ Ω p F u) x)).comp (weakFDerivL μ Ω p F u x) := by
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    compFieldL_ae (fderivAlong f u hf) (weakFDerivL μ Ω p F u)] with x hx h
  rw [h, closureExtend_of_mem _ (subset_closure hx), closureExtend_of_mem _ (subset_closure hx)]
  rfl

/-- The composite `f ∘ u`, for `f` of class `C¹` at the values of `u`. -/
private def compAux (f : F → G) (u : ContinuousW1p μ Ω p F)
    (hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x)) : ContinuousW1p μ Ω p G :=
  mk ⟨fun x ↦ f (valueL μ Ω p F u x), continuous_iff_continuousAt.2 fun x ↦
      (hf x).continuousAt.comp (valueL μ Ω p F u).continuous.continuousAt⟩
    (fun x ↦ (fderiv ℝ f (closureExtend (valueL μ Ω p F u) x)).comp (weakFDerivL μ Ω p F u x))
    (by
      have huc := (continuousOn_closureExtend (valueL μ Ω p F u)).mono subset_closure
      have hW : IsOpen {y | ContDiffAt ℝ 1 f y} :=
        isOpen_iff_mem_nhds.2 fun _ hy ↦ hy.eventually (by simp)
      refine (u.hasWeakFDerivOn.contDiffOn_comp huc hW
        (fun _ hy ↦ ContDiffAt.contDiffWithinAt hy) fun x hx ↦ ?_).congr_ae ?_
      · rw [closureExtend_of_mem _ (subset_closure hx)]
        exact hf _
      · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        rw [closureExtend_of_mem _ (subset_closure hx), closureExtend_of_mem _ (subset_closure hx)]
        rfl)
    ((Lp.memLp _).ae_eq (compFieldL_fderivAlong_ae f u hf))

open scoped Classical in
/-- **The superposition operator** `u ↦ f ∘ u` from `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` to
`W^{1,p}(Ω, G) ∩ C⁰(closure Ω, G)`. The composite is formed when `f` is `C¹` at every value of `u`;
otherwise the value is `0`. -/
def superposition (f : F → G) (u : ContinuousW1p μ Ω p F) : ContinuousW1p μ Ω p G :=
  if hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x) then compAux f u hf else 0

/-- The superposition operator is pointwise composition. -/
theorem valueL_superposition_apply {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x)) (x : closure (Ω : Set E)) :
    valueL μ Ω p G (superposition f u) x = f (valueL μ Ω p F u x) := by
  rw [superposition, dite_eq_left hf, compAux, valueL_mk]
  rfl

private theorem weakFDerivL_superposition {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x)) :
    weakFDerivL μ Ω p G (superposition f u) =
      compFieldL (fderivAlong f u hf) (weakFDerivL μ Ω p F u) := by
  rw [superposition, dite_eq_left hf, compAux, weakFDerivL_mk]
  exact Lp.ext ((MemLp.coeFn_toLp _).trans (compFieldL_fderivAlong_ae f u hf).symm)

/-- **The chain rule**: the weak derivative of `f ∘ u` is `x ↦ f'(u x) ∘ Du x`. -/
theorem weakFDerivL_superposition_ae {f : F → G} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x)) :
    weakFDerivL μ Ω p G (superposition f u) =ᵐ[μ.restrict (Ω : Set E)] fun x ↦
      (fderiv ℝ f (closureExtend (valueL μ Ω p F u) x)).comp (weakFDerivL μ Ω p F u x) :=
  weakFDerivL_superposition hf ▸ compFieldL_fderivAlong_ae f u hf

/-- Superposition with the identity is the identity. -/
theorem superposition_id (u : ContinuousW1p μ Ω p F) : superposition id u = u :=
  ext fun x ↦ valueL_superposition_apply (fun _ ↦ contDiffAt_id) x

/-- Superposition operators compose. -/
theorem superposition_superposition {f : F → G} {g : G → H} {u : ContinuousW1p μ Ω p F}
    (hf : ∀ x, ContDiffAt ℝ 1 f (valueL μ Ω p F u x))
    (hg : ∀ x, ContDiffAt ℝ 1 g (f (valueL μ Ω p F u x))) :
    superposition g (superposition f u) = superposition (g ∘ f) u := ext fun x ↦ by
  rw [valueL_superposition_apply (fun x ↦ by
      rw [valueL_superposition_apply hf]
      exact hg x),
    valueL_superposition_apply hf, valueL_superposition_apply fun x ↦ (hg x).comp _ (hf x)]
  rfl

/-- Superposition with a `C¹` map sends elements with values in `W` to elements with values in
`V` if the map sends `W` to `V`. -/
theorem superposition_mem_mapsToSet {f : F → G} {W : Set F} {V : Set G} (hW : IsOpen W)
    (hf : ContDiffOn ℝ 1 f W) (hfV : MapsTo f W V) {u : ContinuousW1p μ Ω p F}
    (hu : u ∈ mapsToSet W) : superposition f u ∈ mapsToSet V := fun x ↦ by
  rw [valueL_superposition_apply fun x ↦ hf.contDiffAt (hW.mem_nhds (hu x))]
  exact hfV (hu x)

/-- A left inverse of `f` on `W` gives a left inverse of superposition with `f` on the elements with
values in `W`. -/
theorem leftInvOn_superposition {f : F → G} {g : G → F} {W : Set F} {V : Set G} (hW : IsOpen W)
    (hf : ContDiffOn ℝ 1 f W) (hV : IsOpen V) (hg : ContDiffOn ℝ 1 g V) (hfV : MapsTo f W V)
    (hgf : LeftInvOn g f W) :
    LeftInvOn (superposition g) (superposition f)
      (mapsToSet W : Set (ContinuousW1p μ Ω p F)) := fun u hu ↦ by
  have hf1 (x) := hf.contDiffAt (hW.mem_nhds (hu x))
  have hg1 (x) := hg.contDiffAt (hV.mem_nhds (hfV (hu x)))
  rw [superposition_superposition hf1 hg1]
  refine ext fun x ↦ ?_
  rw [valueL_superposition_apply fun x ↦ (hg1 x).comp _ (hf1 x)]
  exact hgf (hu x)

/-! ### Smoothness -/

section Smooth

variable {F : Type u} {G : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [CompleteSpace G] in
private theorem contDiffAt_mkD_valueL (n : ℕ∞) {f : F → G} {W : Set F} (hW : IsOpen W)
    (hf : ContDiffOn ℝ (n : ℕ∞ω) f W) {u : ContinuousW1p μ Ω p F} (hu : u ∈ mapsToSet W) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun v : ContinuousW1p μ Ω p F ↦
      ContinuousMap.mkD (fun x ↦ f (valueL μ Ω p F v x)) 0) u :=
  (ContinuousMap.contDiffAt_mkD_comp n hW hf hu 0).comp u (valueL μ Ω p F).contDiff.contDiffAt

omit [CompleteSpace F] [CompleteSpace G] in
private theorem contDiff_compFieldL {n : ℕ∞ω} :
    ContDiff ℝ n fun q : C(closure (Ω : Set E), F →L[ℝ] G) ×
      Lp (E →L[ℝ] F) p (μ.restrict (Ω : Set E)) ↦ compFieldL q.1 q.2 :=
  (ContinuousLinearMap.isBoundedBilinearMap _).contDiff

/-- **The superposition operator of a `C^{n+1}` map is `C^n`**, `n ≤ ∞`, on the open set of the
elements with values in the open set where the map is `C^{n+1}`. -/
theorem contDiffAt_superposition (n : ℕ∞) {f : F → G} {W : Set F} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω) f W) {u : ContinuousW1p μ Ω p F}
    (hu : u ∈ mapsToSet W) :
    ContDiffAt ℝ (n : ℕ∞ω) (superposition f : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G) u := by
  have h1 : (1 : ℕ∞ω) ≤ ((n + 1 : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_add_self
  have hn : (n : ℕ∞ω) ≤ ((n + 1 : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_self_add
  have hf1 {v : ContinuousW1p μ Ω p F} (hv : v ∈ mapsToSet W) (x) :
      ContDiffAt ℝ 1 f (valueL μ Ω p F v x) :=
    (hf.of_le h1).contDiffAt (hW.mem_nhds (hv x))
  have hf' : ContDiffOn ℝ (n : ℕ∞ω) (fderiv ℝ f) W := hf.fderiv_of_isOpen hW (by simp)
  -- The two components are superpositions of continuous functions and a bounded bilinear map.
  refine contDiffAt_iff.2 ⟨(contDiffAt_mkD_valueL n hW (hf.of_le hn) hu).congr_of_eventuallyEq ?_,
    (contDiff_compFieldL.contDiffAt.comp u ((contDiffAt_mkD_valueL n hW hf' hu).prodMk
      (weakFDerivL μ Ω p F).contDiff.contDiffAt)).congr_of_eventuallyEq ?_⟩
  · filter_upwards [(isOpen_mapsToSet hW).mem_nhds hu] with v hv
    refine ContinuousMap.ext fun x ↦ ?_
    rw [valueL_superposition_apply (hf1 hv)]
    exact (ContinuousMap.mkD_apply_of_continuous (continuous_iff_continuousAt.2 fun x ↦
      (hf1 hv x).continuousAt.comp (valueL μ Ω p F v).continuous.continuousAt)).symm
  · filter_upwards [(isOpen_mapsToSet hW).mem_nhds hu] with v hv
    have hA : fderivAlong f v (hf1 hv) =
        ContinuousMap.mkD (fun x ↦ fderiv ℝ f (valueL μ Ω p F v x)) 0 :=
      ContinuousMap.ext fun x ↦
        (ContinuousMap.mkD_apply_of_continuous (fderivAlong f v (hf1 hv)).continuous).symm
    rw [weakFDerivL_superposition (hf1 hv), hA]
    rfl

/-- **The superposition operator of a `C^{n+1}` map is `C^n`**, on the open set of the elements with
values in `W`. -/
theorem contDiffOn_superposition (n : ℕ∞) {f : F → G} {W : Set F} (hW : IsOpen W)
    (hf : ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω) f W) :
    ContDiffOn ℝ (n : ℕ∞ω) (superposition f : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G)
      (mapsToSet W) :=
  fun _ hu ↦ (contDiffAt_superposition n hW hf hu).contDiffWithinAt

/-- **The derivative of the superposition operator** of a `C²` map is pointwise application of the
derivative along `u`. -/
theorem valueL_fderiv_superposition_apply {f : F → G} {W : Set F} (hW : IsOpen W)
    (hf : ContDiffOn ℝ 2 f W) {u : ContinuousW1p μ Ω p F} (hu : u ∈ mapsToSet W)
    (h : ContinuousW1p μ Ω p F) (x : closure (Ω : Set E)) :
    valueL μ Ω p G (fderiv ℝ (superposition f) u h) x =
      fderiv ℝ f (valueL μ Ω p F u x) (valueL μ Ω p F h x) := by
  have hd := (contDiffAt_superposition (G := G) 1 hW hf hu).differentiableAt (by simp)
  let ev : ContinuousW1p μ Ω p G →L[ℝ] G := ContinuousMap.evalCLM ℝ x ∘L valueL μ Ω p G
  let ev' : ContinuousW1p μ Ω p F →L[ℝ] F := ContinuousMap.evalCLM ℝ x ∘L valueL μ Ω p F
  have hfx := ((hf.contDiffAt (hW.mem_nhds (hu x))).differentiableAt (by simp)).hasFDerivAt
  have h1 := ev.hasFDerivAt.comp u hd.hasFDerivAt
  have h2 := HasFDerivAt.comp u (f := ev') hfx ev'.hasFDerivAt
  have heq : ev ∘ superposition f =ᶠ[𝓝 u] f ∘ ev' := by
    filter_upwards [(isOpen_mapsToSet hW).mem_nhds hu] with v hv
    exact valueL_superposition_apply (fun x ↦
      (hf.contDiffAt (hW.mem_nhds (hv x))).of_le one_le_two) x
  exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq heq)) h

end Smooth

/-! ### Superposition with a map depending on the point -/

section Graph

variable {F : Type u} {G : Type (max u v)} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private theorem isLinearMap_superposition (L : F →L[ℝ] G) :
    IsLinearMap ℝ (superposition L : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G) where
  map_add u v := ext fun x ↦ by
    rw [valueL_superposition_apply fun _ ↦ L.contDiff.contDiffAt, map_add, map_add, add_apply,
      add_apply, map_add, valueL_superposition_apply fun _ ↦ L.contDiff.contDiffAt,
      valueL_superposition_apply fun _ ↦ L.contDiff.contDiffAt]
  map_smul c u := ext fun x ↦ by
    rw [valueL_superposition_apply fun _ ↦ L.contDiff.contDiffAt, map_smul, map_smul, smul_apply,
      smul_apply, map_smul, valueL_superposition_apply fun _ ↦ L.contDiff.contDiffAt]

private theorem continuous_superposition (L : F →L[ℝ] G) :
    Continuous (superposition L : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p G) :=
  continuous_iff_continuousAt.2 fun _ ↦
    (contDiffAt_superposition 0 isOpen_univ L.contDiff.contDiffOn fun _ ↦ mem_univ _).continuousAt

variable (μ Ω p) in
/-- Postcomposition with a continuous linear map, as a continuous linear map between the spaces
`W^{1,p} ∩ C⁰`. -/
def postcompL (L : F →L[ℝ] G) : ContinuousW1p μ Ω p F →L[ℝ] ContinuousW1p μ Ω p G :=
  ⟨(isLinearMap_superposition L).mk' _, continuous_superposition L⟩

/-- Postcomposition with a continuous linear map is computed pointwise. -/
@[simp]
theorem valueL_postcompL_apply (L : F →L[ℝ] G) (u : ContinuousW1p μ Ω p F)
    (x : closure (Ω : Set E)) : valueL μ Ω p G (postcompL μ Ω p L u) x = L (valueL μ Ω p F u x) :=
  valueL_superposition_apply (fun _ ↦ L.contDiff.contDiffAt) x

end Graph

section Graph

variable {F : Type u} {G : Type (max w u v)} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

variable (μ Ω p F) in
/-- The map `x ↦ (x, 0)`. -/
private def graphZero : ContinuousW1p μ Ω p (E × F) :=
  have := isFiniteMeasure_restrict_of_compactSpace_closure μ Ω
  mk ⟨fun x ↦ (x, 0), by fun_prop⟩ (fun _ ↦ ContinuousLinearMap.inl ℝ E F)
    (hasWeakFDerivOn_of_eqOn_continuousLinearMap fun x hx ↦ by
      rw [closureExtend_of_mem _ (subset_closure hx)]
      rfl)
    (memLp_const _)

/-- **The graph** `x ↦ (x, u x)` of an element `u` of `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)`. -/
def graph (u : ContinuousW1p μ Ω p F) : ContinuousW1p μ Ω p (E × F) :=
  graphZero μ Ω p F + postcompL μ Ω p (ContinuousLinearMap.inr ℝ E F) u

/-- The graph of `u` is `x ↦ (x, u x)`. -/
@[simp]
theorem valueL_graph_apply (u : ContinuousW1p μ Ω p F) (x : closure (Ω : Set E)) :
    valueL μ Ω p (E × F) (graph u) x = (x.val, valueL μ Ω p F u x) := by
  rw [graph, map_add, add_apply, valueL_postcompL_apply, graphZero, valueL_mk]
  simp

/-- The graph depends smoothly on the map: it is a continuous affine map. -/
theorem contDiff_graph {n : ℕ∞ω} :
    ContDiff ℝ n (graph : ContinuousW1p μ Ω p F → ContinuousW1p μ Ω p (E × F)) :=
  contDiff_const.add (postcompL μ Ω p (ContinuousLinearMap.inr ℝ E F)).contDiff

/-- **Superposition with a map depending on the point.** If `g` is `C^{n+1}` on an open set
`W ⊆ E × F` containing the graph of `u` over the closure of `Ω`, then `v ↦ (x ↦ g (x, v x))` is
`C^n` at `u`, as a map from `W^{1,p}(Ω, F) ∩ C⁰(closure Ω, F)` to
`W^{1,p}(Ω, G) ∩ C⁰(closure Ω, G)`. -/
theorem contDiffAt_superposition_graph (n : ℕ∞) {g : E × F → G} {W : Set (E × F)}
    (hW : IsOpen W) (hg : ContDiffOn ℝ ((n + 1 : ℕ∞) : ℕ∞ω) g W) {u : ContinuousW1p μ Ω p F}
    (hu : ∀ x : closure (Ω : Set E), (x.val, valueL μ Ω p F u x) ∈ W) :
    ContDiffAt ℝ (n : ℕ∞ω) (fun v : ContinuousW1p μ Ω p F ↦ superposition g (graph v)) u :=
  (contDiffAt_superposition.{max u w, v, w} n hW hg fun x ↦ by
    rw [valueL_graph_apply]
    exact hu x).comp u contDiff_graph.contDiffAt

/-- Superposition with a map depending on the point is computed pointwise. -/
theorem valueL_superposition_graph_apply {g : E × F → G} {u : ContinuousW1p μ Ω p F}
    (hg : ∀ x : closure (Ω : Set E), ContDiffAt ℝ 1 g (x.val, valueL μ Ω p F u x))
    (x : closure (Ω : Set E)) :
    valueL μ Ω p G (superposition g (graph u)) x = g (x.val, valueL μ Ω p F u x) := by
  rw [valueL_superposition_apply fun x ↦ by rw [valueL_graph_apply]; exact hg x,
    valueL_graph_apply]

end Graph

/-! ### Changes of target coordinates -/

section Chart

variable {F G : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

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
  map_source' _ := superposition_mem_mapsToSet φ.open_source hφ φ.mapsTo
  map_target' _ := superposition_mem_mapsToSet φ.open_target hφ' φ.symm.mapsTo
  left_inv' := leftInvOn_superposition φ.open_source hφ φ.open_target hφ' φ.mapsTo φ.leftInvOn
  right_inv' := leftInvOn_superposition φ.open_target hφ' φ.open_source hφ φ.symm.mapsTo
    φ.rightInvOn
  open_source := isOpen_mapsToSet φ.open_source
  open_target := isOpen_mapsToSet φ.open_target
  continuousOn_toFun := (contDiffOn_superposition 0 φ.open_source (by simpa using hφ)).continuousOn
  continuousOn_invFun :=
    (contDiffOn_superposition 0 φ.open_target (by simpa using hφ')).continuousOn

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

end Chart

end TauCeti.ContinuousW1p
