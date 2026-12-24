/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Diffeomorph.StripReparam.Straighten
public import TauCeti.Geometry.Symplectic.Manifold.Sphere.CapCompactification.Seed
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.Sphere.Ruling.Straighten

/-!
# Recognizing `ℝ⁴` from a product structure on the capped manifold

Let `X` be a symplectic four-manifold with a standard end `φ` (`TauCeti.IsStandardEnd`), and let
`X′` be its capped manifold (`TauCeti.IsStandardEnd.CapCompactification`), obtained by gluing to a
core of `X` the cap of `S²(a) × S²(a)` outside a closed polydisc. This file proves the last step of
Gromov's recognition of the standard symplectic `ℝ⁴`: a diffeomorphism `F : S² × S² → X′` adapted to
two families of symplectic spheres, which near infinity are the leaves of the cap, yields a
symplectomorphism `ℂ × ℂ → X` equal to the given identification `φ` near infinity
(`TauCeti.IsStandardEnd.exists_diffeomorph_eq_near_infinity_of_sameStripLeaves`).

By `TauCeti.SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_sameStripLeaves` the map `F` can
be replaced by a symplectomorphism `G : S²(a) × S²(a) → X′` equal to the inclusion of the cap near
the two spheres at infinity. It remains to remove the two spheres on both sides, where `G` matches
them. On the left this leaves the open polydisc of radius `A = √(a / π)`, by the polydisc chart
(`TauCeti.areaPolydiscChart`). On the right it leaves the core of `X` below radius `A`: the core and
the cap of `X′` cover `X′`, and a point of the cap with polydisc coordinate `z` corresponds to `φ
z`. So `G` restricts to a symplectomorphism from the open polydisc of radius `A` onto the core of
`X` below radius `A`, equal to `φ` near the boundary of the polydisc. Continuing it by `φ` gives a
symplectomorphism from `ℂ × ℂ` onto `X`.

## Main results

* `TauCeti.IsStandardEnd.exists_diffeomorph_eq_near_infinity_of_eventuallyEq_capMap`: a
  symplectomorphism from `S²(a) × S²(a)` to the capped manifold, equal to the inclusion of the cap
  near the two spheres at infinity, gives a symplectomorphism from `ℂ × ℂ` to `X` equal to `φ` near
  infinity.
* `TauCeti.IsStandardEnd.exists_diffeomorph_eq_near_infinity_of_sameStripLeaves`: the same
  conclusion from a diffeomorphism adapted to two families of symplectic spheres.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Inventiones Mathematicae 82
  (1985), 307–347, §0.3.C.
* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52, 2012, proof of Theorem 9.4.7.
-/

public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace OpenPartialHomeomorph
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace TauCeti

/-! ### Pulling pairings back at a point -/

section PullsBackAt

variable {E H M E' H' N E'' H'' P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''} [TopologicalSpace P] [ChartedSpace H'' P]
  {B : ∀ p : M, TangentSpace I p → TangentSpace I p → ℝ}
  {B' : ∀ q : N, TangentSpace J q → TangentSpace J q → ℝ}
  {B'' : ∀ q : P, TangentSpace K q → TangentSpace K q → ℝ}

/-- The map `f` is differentiable at `p` and pulls the pairing `B'` of tangent vectors back to `B`
there. The pairings are the values of the two-forms compared in this file. -/
private def PullsBackAt (B : ∀ p : M, TangentSpace I p → TangentSpace I p → ℝ)
    (B' : ∀ q : N, TangentSpace J q → TangentSpace J q → ℝ) (f : M → N) (p : M) : Prop :=
  MDifferentiableAt I J f p ∧
    ∀ v w, B' (f p) (mfderiv I J f p v) (mfderiv I J f p w) = B p v w

private theorem PullsBackAt.comp {g : N → P} {f : M → N} {p : M} (hg : PullsBackAt B' B'' g (f p))
    (hf : PullsBackAt B B' f p) : PullsBackAt B B'' (g ∘ f) p := by
  refine ⟨hg.1.comp p hf.1, fun v w ↦ ?_⟩
  rw [mfderiv_comp p hg.1 hf.1, ← hf.2, ← hg.2]
  rfl

private theorem PullsBackAt.congr {f g : M → N} {p : M} (hf : PullsBackAt B B' f p)
    (hfg : g =ᶠ[𝓝 p] f) : PullsBackAt B B' g p := by
  refine ⟨hf.1.congr_of_eventuallyEq hfg, fun v w ↦ ?_⟩
  rw [← hf.2, hfg.mfderiv_eq]
  have key : ∀ q, q = f p → ∀ a b : TangentSpace J (f p), B' q a b = B' (f p) a b := by
    rintro _ rfl _ _
    rfl
  exact key _ hfg.eq_of_nhds _ _

private theorem PullsBackAt.symm (Φ : PartialDiffeomorph I J M N ∞) {q : N} (hq : q ∈ Φ.target)
    (h : PullsBackAt B B' Φ (Φ.symm q)) : PullsBackAt B' B Φ.symm q := by
  obtain ⟨p, hp, rfl⟩ : ∃ p ∈ Φ.source, Φ p = q := ⟨Φ.symm q, Φ.map_target hq, Φ.right_inv hq⟩
  have hinv : Φ.symm (Φ p) = p := Φ.left_inv hp
  rw [hinv] at h
  refine ⟨Φ.symm.mdifferentiableAt (by simp) hq, fun v w ↦ ?_⟩
  have hsurj := (Φ.isInvertible_mfderiv (by simp) hp).surjective
  obtain ⟨v, rfl⟩ := hsurj v
  obtain ⟨w, rfl⟩ := hsurj w
  have key : ∀ q, q = p → ∀ a b : TangentSpace I p, B q a b = B p a b := by
    rintro _ rfl _ _
    rfl
  rw [h.2, Φ.mfderiv_symm_apply_mfderiv_apply (by simp) hp,
    Φ.mfderiv_symm_apply_mfderiv_apply (by simp) hp]
  exact key _ hinv v w

end PullsBackAt

namespace IsStandardEnd

variable {X : Type} [TopologicalSpace X] [ChartedSpace (ModelProd ℂ ℂ) X] [T2Space X]
  [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X]
  {φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞}
  (hφ : IsStandardEnd φ) {r R a : ℝ} (hr : ∀ z : ℂ × ℂ, r < ‖z‖ → z ∈ φ.source) (hR₀ : 0 < R)
  (hrR : r < R) (hRa : R < √(a / Real.pi))

/-! ### The inclusion of the open manifold into the capped manifold -/

/-- The inclusion of the core below radius `R` into the capped manifold, as a partial
diffeomorphism from `X`. -/
private def coreMap :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X
      (hφ.CapCompactification hr hR₀ hrR hRa) ∞ :=
  haveI := hφ.nonempty_core hr hR₀ hrR
  (PartialDiffeomorph.subtypeVal _ ∞ _ inferInstance).symm.trans
    (((hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInl.isLocalDiffeomorphOn
      univ).partialDiffeomorphOfInjOn isOpen_univ
        (Injective.injOn fun _ _ h ↦ glueInl_inj.1 h))

/-- On the core, the inclusion of the core is the canonical map of the gluing. -/
private theorem coreMap_apply {x : X} (hx : x ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz)) :
    hφ.coreMap hr hR₀ hrR hRa x =
      (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl ⟨x, hx⟩ := by
  have := hφ.nonempty_core hr hR₀ hrR
  simp only [coreMap, PartialDiffeomorph.coe_trans, comp_apply,
    PartialDiffeomorph.symm_toPartialEquiv, PartialDiffeomorph.subtypeVal_symm_apply _ _ hx]
  exact congrFun (IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _) _

private theorem coreMap_source : (hφ.coreMap hr hR₀ hrR hRa).source =
    hφ.core fun z hz ↦ hr z (hrR.trans_le hz) := by
  ext y
  simp only [coreMap, PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_toPartialEquiv,
    PartialEquiv.symm_source, PartialDiffeomorph.subtypeVal_target, mem_inter_iff, mem_preimage,
    IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source, mem_univ, and_true]

/-- The inclusion of the part `r < ‖φ⁻¹ x‖ < √(a / π)` of the end into the capped manifold, through
the cap: the point `φ z` goes to the point of the cap with polydisc coordinate `z`. -/
private def endMap :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X
      (hφ.CapCompactification hr hR₀ hrR hRa) ∞ :=
  φ.symm.trans ((areaPolydiscChart a).symm.trans (hφ.capMap hr hR₀ hrR hRa))

private theorem endMap_apply (x : X) : hφ.endMap hr hR₀ hrR hRa x =
    hφ.capMap hr hR₀ hrR hRa ((areaPolydiscChart a).symm (φ.symm x)) := by
  simp only [endMap, PartialDiffeomorph.coe_trans, comp_apply]

private theorem mem_endMap_source {x : X} : x ∈ (hφ.endMap hr hR₀ hrR hRa).source ↔
    x ∈ φ.target ∧ r < ‖φ.symm x‖ ∧ ‖φ.symm x‖ < √(a / Real.pi) := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  simp only [endMap, PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_toPartialEquiv,
    PartialEquiv.symm_source, mem_inter_iff, mem_preimage, capMap_source, SetLike.mem_coe,
    mem_areaPolydiscChart_target ha]
  refine and_congr_right fun _ ↦ and_comm.trans (and_congr_left fun hz ↦ ?_)
  have hz' := (mem_areaPolydiscChart_target ha).2 hz
  have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm (φ.symm x)) = φ.symm x :=
    (areaPolydiscChart a).right_inv hz'
  rw [mem_polydiscCap]
  exact ⟨fun h ↦ (h ((areaPolydiscChart a).map_target hz')).trans_eq (congrArg norm hinv),
    fun h _ ↦ h.trans_eq (congrArg norm hinv.symm)⟩

/-- The two inclusions agree at the points of the core with `r < ‖φ⁻¹ x‖`. -/
private theorem coreMap_eq_endMap {x : X} (hx : x ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz))
    (hx' : x ∈ (hφ.endMap hr hR₀ hrR hRa).source) :
    hφ.coreMap hr hR₀ hrR hRa x = hφ.endMap hr hR₀ hrR hRa x := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  obtain ⟨hxt, hrx, hxA⟩ := (hφ.mem_endMap_source hr hR₀ hrR hRa).1 hx'
  have hz := (mem_areaPolydiscChart_target ha).2 hxA
  have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm (φ.symm x)) = φ.symm x :=
    (areaPolydiscChart a).right_inv hz
  have hcap : (areaPolydiscChart a).symm (φ.symm x) ∈ polydiscCap (hrR.trans hRa) :=
    (mem_polydiscCap _).2 fun _ ↦ by rwa [hinv]
  have hys : (⟨_, hcap⟩ : polydiscCap (hrR.trans hRa)) ∈
      (hφ.capGlueMap hr hR₀ hrR hRa).source :=
    (hφ.mem_capGlueMap_source hr hR₀ hrR hRa).2
      ⟨(areaPolydiscChart a).map_target hz, by rw [hinv]; exact hφ.mem_core.1 hx hxt⟩
  rw [endMap_apply, capMap_apply _ _ _ _ _ hcap, coreMap_apply _ _ _ _ _ hx,
    ← glueInl_apply_eq_glueInr (by rwa [PartialDiffeomorph.toOpenPartialHomeomorph_source])]
  congr 1
  refine Subtype.ext ?_
  rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
    hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hys, hinv]
  exact (φ.right_inv hxt).symm

open scoped Classical in
/-- The inclusion of the core of `X` below radius `√(a / π)` into the capped manifold: the canonical
map of the gluing below radius `R`, and the identification of the end with the cap beyond. -/
private def openInclusion (x : X) : hφ.CapCompactification hr hR₀ hrR hRa :=
  if x ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz) then hφ.coreMap hr hR₀ hrR hRa x
  else hφ.endMap hr hR₀ hrR hRa x

private theorem openInclusion_of_mem_core {x : X}
    (hx : x ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz)) :
    hφ.openInclusion hr hR₀ hrR hRa x = hφ.coreMap hr hR₀ hrR hRa x := ite_eq_left hx

private theorem openInclusion_of_mem_end {x : X}
    (hx : x ∈ (hφ.endMap hr hR₀ hrR hRa).source) :
    hφ.openInclusion hr hR₀ hrR hRa x = hφ.endMap hr hR₀ hrR hRa x := by
  by_cases h : x ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz)
  · rw [openInclusion_of_mem_core _ _ _ _ _ h, coreMap_eq_endMap _ _ _ _ _ h hx]
  · exact ite_eq_right h

/-- A point of the core below radius `√(a / π)` lies in the core below radius `R` or in the source
of the inclusion of the end. -/
private theorem mem_core_or_mem_end {x : X}
    (hx : x ∈ hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz)) :
    (x ∈ hφ.core fun z hz ↦ hr z (hrR.trans_le hz)) ∨
      x ∈ (hφ.endMap hr hR₀ hrR hRa).source := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  rw [mem_core, not_forall] at h
  obtain ⟨hxt, hR⟩ := h
  exact (hφ.mem_endMap_source hr hR₀ hrR hRa).2
    ⟨hxt, hrR.trans_le (not_lt.1 hR), hφ.mem_core.1 hx hxt⟩

private theorem isLocalDiffeomorphOn_openInclusion :
    IsLocalDiffeomorphOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (hφ.openInclusion hr hR₀ hrR hRa)
      (hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz)) := by
  rintro ⟨x, hx⟩
  rcases hφ.mem_core_or_mem_end hr hR₀ hrR hRa hx with h | h
  · refine isLocalDiffeomorphAt_of_eqOn (Φ := hφ.coreMap hr hR₀ hrR hRa)
      (by rwa [coreMap_source]) fun y hy ↦ ?_
    rw [coreMap_source] at hy
    exact openInclusion_of_mem_core _ _ _ _ _ hy
  · exact isLocalDiffeomorphAt_of_eqOn h fun y hy ↦ openInclusion_of_mem_end _ _ _ _ _ hy

/-- A point of the core below radius `√(a / π)` is identified with a point `y` of the cap exactly
when `y` is a point of the polydisc chart and `x = φ (areaPolydiscChart a y)`. -/
private theorem openInclusion_eq_capMap_iff {x : X}
    (hx : x ∈ hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz))
    {y : OnePoint ℂ × OnePoint ℂ} (hy : y ∈ polydiscCap (hrR.trans hRa)) :
    hφ.openInclusion hr hR₀ hrR hRa x = hφ.capMap hr hR₀ hrR hRa y ↔
      y ∈ (areaPolydiscChart a).source ∧ φ (areaPolydiscChart a y) = x := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases hφ.mem_core_or_mem_end hr hR₀ hrR hRa hx with hc | he
    · rw [openInclusion_of_mem_core _ _ _ _ _ hc, coreMap_apply _ _ _ _ _ hc,
        capMap_apply _ _ _ _ _ hy, glueInl_eq_glueInr_iff] at h
      obtain ⟨hys, hyx⟩ := h
      rw [PartialDiffeomorph.toOpenPartialHomeomorph_source] at hys
      rw [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hyx
      refine ⟨((hφ.mem_capGlueMap_source hr hR₀ hrR hRa).1 hys).1, ?_⟩
      rw [← hφ.coe_capGlueMap_apply hr hR₀ hrR hRa hys, hyx]
    · have he' := (hφ.mem_endMap_source hr hR₀ hrR hRa).1 he
      have hz := (mem_areaPolydiscChart_target ha).2 he'.2.2
      have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm (φ.symm x)) = φ.symm x :=
        (areaPolydiscChart a).right_inv hz
      rw [openInclusion_of_mem_end _ _ _ _ _ he, endMap_apply] at h
      obtain rfl := hφ.injOn_capMap hr hR₀ hrR hRa
        ((mem_polydiscCap _).2 fun _ ↦ by rw [hinv]; exact he'.2.1) hy h
      exact ⟨(areaPolydiscChart a).map_target hz, by rw [hinv]; exact φ.right_inv he'.1⟩
  · rintro ⟨hys, rfl⟩
    have hrz := (mem_polydiscCap _).1 hy hys
    have hsrc := hr _ hrz
    have hinv : φ.symm (φ (areaPolydiscChart a y)) = areaPolydiscChart a y := φ.left_inv hsrc
    have hA := (mem_areaPolydiscChart_target ha).1 ((areaPolydiscChart a).map_source hys)
    rw [openInclusion_of_mem_end _ _ _ _ _ ((hφ.mem_endMap_source hr hR₀ hrR hRa).2
      ⟨φ.map_source hsrc, by rwa [hinv], by rwa [hinv]⟩), endMap_apply, hinv]
    exact congrArg _ ((areaPolydiscChart a).left_inv hys)

private theorem injOn_openInclusion :
    InjOn (hφ.openInclusion hr hR₀ hrR hRa)
      (hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz)) := by
  -- Two points of the core below `R` are treated by the gluing; otherwise one is `φ z`.
  have key {x x' : X} (hx : x ∈ hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz))
      (he : x' ∈ (hφ.endMap hr hR₀ hrR hRa).source)
      (h : hφ.openInclusion hr hR₀ hrR hRa x = hφ.openInclusion hr hR₀ hrR hRa x') : x = x' := by
    have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
    have he' := (hφ.mem_endMap_source hr hR₀ hrR hRa).1 he
    have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm (φ.symm x')) = φ.symm x' :=
      (areaPolydiscChart a).right_inv ((mem_areaPolydiscChart_target ha).2 he'.2.2)
    rw [openInclusion_of_mem_end _ _ _ _ _ he, endMap_apply,
      openInclusion_eq_capMap_iff _ _ _ _ _ hx
        ((mem_polydiscCap _).2 fun _ ↦ by rw [hinv]; exact he'.2.1), hinv] at h
    exact h.2.symm.trans (φ.right_inv he'.1)
  intro x hx x' hx' h
  rcases hφ.mem_core_or_mem_end hr hR₀ hrR hRa hx' with hc' | he'
  · rcases hφ.mem_core_or_mem_end hr hR₀ hrR hRa hx with hc | he
    · rw [openInclusion_of_mem_core _ _ _ _ _ hc, openInclusion_of_mem_core _ _ _ _ _ hc',
        coreMap_apply _ _ _ _ _ hc, coreMap_apply _ _ _ _ _ hc', glueInl_inj] at h
      exact congrArg Subtype.val h
    · exact (key hx' he h.symm).symm
  · exact key hx he' h

/-- Every point of the capped manifold is the image of a point of the cap outside the polydisc
chart, that is, of the two spheres at infinity, or lies in the image of the core below radius
`√(a / π)`. -/
private theorem exists_openInclusion_eq (p : hφ.CapCompactification hr hR₀ hrR hRa)
    (hp : ∀ y ∉ (areaPolydiscChart a).source, hφ.capMap hr hR₀ hrR hRa y ≠ p) :
    ∃ x ∈ hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz),
      hφ.openInclusion hr hR₀ hrR hRa x = p := by
  rcases exists_glueInl_eq_or_exists_glueInr_eq
    (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph p with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨x, hφ.mem_core.2 fun hxt ↦ (hφ.mem_core.1 x.property hxt).trans hRa, by
      rw [openInclusion_of_mem_core _ _ _ _ _ x.property, coreMap_apply _ _ _ _ _ x.property]⟩
  · have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
    rw [← hφ.capMap_apply hr hR₀ hrR hRa y.property] at hp ⊢
    have hys : (y : OnePoint ℂ × OnePoint ℂ) ∈ (areaPolydiscChart a).source :=
      by_contra fun h ↦ hp y h rfl
    have hsrc := hr _ ((mem_polydiscCap _).1 y.property hys)
    have hx : φ (areaPolydiscChart a y) ∈
        hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz) :=
      (hφ.apply_mem_core_iff hsrc).2
        ((mem_areaPolydiscChart_target ha).1 ((areaPolydiscChart a).map_source hys))
    exact ⟨_, hx, (hφ.openInclusion_eq_capMap_iff hr hR₀ hrR hRa hx y.property).2 ⟨hys, rfl⟩⟩

/-- The inclusion of the core below radius `√(a / π)` into the capped manifold, as a partial
diffeomorphism from `X`. -/
private def openMap :
    PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X
      (hφ.CapCompactification hr hR₀ hrR hRa) ∞ :=
  haveI : Nonempty X := ⟨(hφ.nonempty_core hr hR₀ hrR).some⟩
  (hφ.isLocalDiffeomorphOn_openInclusion hr hR₀ hrR hRa).partialDiffeomorphOfInjOn
    (hφ.core _).isOpen (hφ.injOn_openInclusion hr hR₀ hrR hRa)

private theorem coe_openMap :
    ⇑(hφ.openMap hr hR₀ hrR hRa) = hφ.openInclusion hr hR₀ hrR hRa :=
  haveI : Nonempty X := ⟨(hφ.nonempty_core hr hR₀ hrR).some⟩
  IsLocalDiffeomorphOn.coe_partialDiffeomorphOfInjOn _ _ _

private theorem mem_openMap_source {x : X} : x ∈ (hφ.openMap hr hR₀ hrR hRa).source ↔
    x ∈ hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz) := by
  have : Nonempty X := ⟨(hφ.nonempty_core hr hR₀ hrR).some⟩
  rw [openMap, IsLocalDiffeomorphOn.partialDiffeomorphOfInjOn_source, SetLike.mem_coe]

/-- The point `φ z` of the end goes to the point of the cap with polydisc coordinate `z`. -/
private theorem openMap_apply_end {z : ℂ × ℂ} (hrz : r < ‖z‖) (hzA : ‖z‖ < √(a / Real.pi)) :
    φ z ∈ (hφ.openMap hr hR₀ hrR hRa).source ∧ hφ.openMap hr hR₀ hrR hRa (φ z) =
      hφ.capMap hr hR₀ hrR hRa ((areaPolydiscChart a).symm z) := by
  have hz := (mem_areaPolydiscChart_target (Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa)).2 hzA
  have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm z) = z :=
    (areaPolydiscChart a).right_inv hz
  have hx := (hφ.apply_mem_core_iff (hR := fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz))
    (hr z hrz)).2 hzA
  refine ⟨(hφ.mem_openMap_source hr hR₀ hrR hRa).2 hx, ?_⟩
  rw [coe_openMap, openInclusion_eq_capMap_iff _ _ _ _ _ hx
    ((mem_polydiscCap _).2 fun _ ↦ hrz.trans_eq (congrArg norm hinv.symm))]
  exact ⟨(areaPolydiscChart a).map_target hz, congrArg φ hinv⟩

/-- A bijection from `S² × S²` onto the capped manifold which equals the inclusion of the cap on the
two spheres at infinity maps exactly the source of the polydisc chart into the image of the core
below radius `√(a / π)`. -/
private theorem apply_mem_openMap_target_iff
    (G : OnePoint ℂ × OnePoint ℂ ≃ hφ.CapCompactification hr hR₀ hrR hRa)
    (hG : ∀ y ∉ (areaPolydiscChart a).source, G y = hφ.capMap hr hR₀ hrR hRa y)
    {y : OnePoint ℂ × OnePoint ℂ} :
    G y ∈ (hφ.openMap hr hR₀ hrR hRa).target ↔ y ∈ (areaPolydiscChart a).source := by
  refine ⟨fun h ↦ by_contra fun hy ↦ ?_, fun hy ↦ ?_⟩
  · have hx := (hφ.mem_openMap_source hr hR₀ hrR hRa).1
      ((hφ.openMap hr hR₀ hrR hRa).map_target h)
    refine hy ((hφ.openInclusion_eq_capMap_iff hr hR₀ hrR hRa hx
      (mem_polydiscCap_of_notMem_source (hrR.trans hRa) hy)).1 ?_).1
    rw [← hG y hy, ← coe_openMap]
    exact (hφ.openMap hr hR₀ hrR hRa).right_inv h
  · obtain ⟨x, hx, hxy⟩ := hφ.exists_openInclusion_eq hr hR₀ hrR hRa (G y) fun y' hy' h ↦
      hy' (G.injective ((hG y' hy').trans h) ▸ hy)
    rw [← hxy, ← coe_openMap]
    exact (hφ.openMap hr hR₀ hrR hRa).map_source ((hφ.mem_openMap_source hr hR₀ hrR hRa).2 hx)

omit [T2Space X] [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X] in
/-- The complement of the source of the polydisc chart is the union of the two spheres at
infinity. -/
private theorem compl_areaPolydiscChart_source : (areaPolydiscChart a).sourceᶜ =
    {OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty} := by
  rw [areaPolydiscChart_source, compl_prod_eq_union, compl_compl]

/-- A property holding near the two spheres at infinity of `S² × S²` holds at the points with
polydisc coordinate of norm greater than some `s < √(a / π)`. -/
private theorem exists_lt_forall_areaPolydiscChart_symm (ha : 0 < a)
    {q : OnePoint ℂ × OnePoint ℂ → Prop}
    (hq : ∀ᶠ y in 𝓝ˢ ({OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty}), q y) :
    ∃ s < √(a / Real.pi), ∀ z : ℂ × ℂ, s < ‖z‖ → ‖z‖ < √(a / Real.pi) →
      q ((areaPolydiscChart a).symm z) := by
  rw [← compl_areaPolydiscChart_source (a := a)] at hq
  obtain ⟨O, hO, hOc, hOq⟩ := mem_nhdsSet_iff_exists.1 hq
  have hOs : Oᶜ ⊆ (areaPolydiscChart a).source := compl_subset_comm.1 hOc
  have hK : IsCompact (areaPolydiscChart a '' Oᶜ) :=
    hO.isClosed_compl.isCompact.image_of_continuousOn
      ((areaPolydiscChart a).contMDiffOn.continuousOn.mono hOs)
  obtain ⟨s, hsA, hs⟩ := exists_lt_subset_ball hK.isClosed (x := (0 : ℂ × ℂ))
    (r := √(a / Real.pi)) (by
      rw [← areaPolydiscChart_target ha]
      exact image_subset_iff.2 fun y hy ↦ (areaPolydiscChart a).map_source (hOs hy))
  refine ⟨s, hsA, fun z hz hzA ↦ hOq (by_contra fun h ↦ ?_)⟩
  have hzs := mem_ball_zero_iff.1 (hs (mem_image_of_mem _ h))
  have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm z) = z :=
    (areaPolydiscChart a).right_inv ((mem_areaPolydiscChart_target ha).2 hzA)
  rw [hinv] at hzs
  exact hzs.not_gt hz

/-! ### The symplectic forms -/

section Symplectic

variable {σ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) X}
  (hσ : ∀ z ∈ φ.source, ∀ v w : ℂ × ℂ,
    σ.eval₂ (φ z) (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) φ z w) =
      stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)

omit [T2Space X] in
include hσ in
/-- The identification of the end is symplectic. -/
private theorem pullsBackAt_end {z : ℂ × ℂ} (hz : z ∈ φ.source) :
    PullsBackAt (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun _ v w ↦ stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)
      (fun x v w ↦ σ.eval₂ x v w) φ z :=
  ⟨φ.mdifferentiableAt (by simp) hz, hσ z hz⟩

omit [T2Space X] in
/-- A smooth map pulling a two-form back to another pulls its values back at every point. -/
private theorem pullsBackAt_of_mpullback_eq {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (ModelProd ℂ ℂ) Y] [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ Y] {g : Y → X}
    (hg : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ g)
    {τ : SmoothTwoForm (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Y} (h : SmoothForm.mpullback g hg σ = τ) (y : Y) :
    PullsBackAt (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun y v w ↦ τ.eval₂ y v w) (fun x v w ↦ σ.eval₂ x v w) g y := by
  subst h
  exact ⟨hg.mdifferentiable (by simp) y, fun v w ↦ (SmoothForm.eval₂_mpullback ..).symm⟩

/-- The inverse of the polydisc chart is symplectic. -/
private theorem pullsBackAt_areaPolydiscChart_symm (ha : 0 < a) {z : ℂ × ℂ}
    (hz : z ∈ (areaPolydiscChart a).target) :
    PullsBackAt (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun _ v w ↦ stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)
      (fun y v w ↦ ((a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm)).eval₂ y v w)
      (areaPolydiscChart a).symm z :=
  have hy := (areaPolydiscChart a).map_target hz
  PullsBackAt.symm _ hz ⟨(areaPolydiscChart a).mdifferentiableAt (by simp) hy, fun v w ↦
    (eval₂_prod_smul_fubiniStudyForm_eq_mfderiv_areaPolydiscChart ha hy v w).symm⟩

/-- The inclusion of the core below radius `√(a / π)` into the capped manifold is symplectic. -/
private theorem pullsBackAt_openInclusion {x : X}
    (hx : x ∈ hφ.core fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz)) :
    PullsBackAt (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun x v w ↦ σ.eval₂ x v w)
      (fun p v w ↦ (hφ.capCompactificationForm hr hR₀ hrR hRa hσ).eval₂ p v w)
      (hφ.openInclusion hr hR₀ hrR hRa) x := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  rcases hφ.mem_core_or_mem_end hr hR₀ hrR hRa hx with hc | he
  · -- On the core below radius `R`, the inclusion is the canonical map of the gluing.
    refine PullsBackAt.congr (f := hφ.coreMap hr hR₀ hrR hRa)
      ⟨(hφ.coreMap hr hR₀ hrR hRa).mdifferentiableAt (by simp) (by rwa [coreMap_source]),
        fun v w ↦ ?_⟩ ?_
    · have hg : hφ.coreMap hr hR₀ hrR hRa ∘ Subtype.val =
          (hφ.capGlueMap hr hR₀ hrR hRa).toOpenPartialHomeomorph.glueInl :=
        funext fun y ↦ hφ.coreMap_apply hr hR₀ hrR hRa y.property
      have hg' : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
          (hφ.coreMap hr hR₀ hrR hRa ∘
            (Subtype.val : hφ.core (fun z hz ↦ hr z (hrR.trans_le hz)) → X)) := by
        rw [hg]
        exact (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInl.contMDiff
      refine (SmoothTwoForm.eval₂_mpullback_comp_subtype_val hg' _ ⟨x, hc⟩ v w).symm.trans ?_
      rw [SmoothForm.mpullback_congr hg'
        (hφ.capGlueMap hr hR₀ hrR hRa).isLocalDiffeomorph_glueInl.contMDiff hg,
        mpullback_glueInl_capCompactificationForm]
      exact SmoothTwoForm.eval₂_mpullback_subtype_val _ _ _
    · filter_upwards [(hφ.core fun z hz ↦ hr z (hrR.trans_le hz)).isOpen.mem_nhds hc] with y hy
      exact openInclusion_of_mem_core _ _ _ _ _ hy
  · -- On the end, it is the composite of three symplectic maps.
    obtain ⟨hxt, hrx, hxA⟩ := (hφ.mem_endMap_source hr hR₀ hrR hRa).1 he
    have hz := (mem_areaPolydiscChart_target ha).2 hxA
    have hinv : areaPolydiscChart a ((areaPolydiscChart a).symm (φ.symm x)) = φ.symm x :=
      (areaPolydiscChart a).right_inv hz
    have hcap : (areaPolydiscChart a).symm (φ.symm x) ∈ polydiscCap (hrR.trans hRa) :=
      (mem_polydiscCap _).2 fun _ ↦ by rwa [hinv]
    refine PullsBackAt.congr (f := hφ.capMap hr hR₀ hrR hRa ∘ (areaPolydiscChart a).symm ∘ φ.symm)
      (PullsBackAt.comp ⟨(hφ.capMap hr hR₀ hrR hRa).mdifferentiableAt (by simp)
        (by rwa [capMap_source]),
          hφ.eval₂_capCompactificationForm_capMap hr hR₀ hrR hRa hσ hcap⟩
        ((pullsBackAt_areaPolydiscChart_symm ha hz).comp
          (PullsBackAt.symm φ hxt (pullsBackAt_end hσ (φ.map_target hxt))))) ?_
    filter_upwards [(hφ.endMap hr hR₀ hrR hRa).open_source.mem_nhds he] with y hy
    rw [openInclusion_of_mem_end _ _ _ _ _ hy, endMap_apply, comp_apply, comp_apply]

/-! ### Continuing a symplectomorphism of the polydisc by the end -/

include hφ in
omit [IsManifold (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ X] in
/-- A map equal to a bijection `Θ` from the open ball of radius `A` onto the core of `X` below
radius `A` on that ball, and to `φ` outside it, is a bijection. -/
private theorem bijective_of_eq_end {A : ℝ} (hA : ∀ z : ℂ × ℂ, A ≤ ‖z‖ → z ∈ φ.source)
    (Θ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞)
    (hΘs : ∀ z, z ∈ Θ.source ↔ ‖z‖ < A) (hΘt : ∀ x, x ∈ Θ.target ↔ x ∈ hφ.core hA)
    {f : ℂ × ℂ → X} (hf₁ : ∀ z, ‖z‖ < A → f z = Θ z) (hf₂ : ∀ z, A ≤ ‖z‖ → f z = φ z) :
    Bijective f := by
  have hcore {z : ℂ × ℂ} : f z ∈ hφ.core hA ↔ ‖z‖ < A := by
    refine ⟨fun h ↦ not_le.1 fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rw [hf₂ z hz, hφ.apply_mem_core_iff (hA z hz)] at h
      exact h.not_ge hz
    · rw [hf₁ z hz, ← hΘt]
      exact Θ.map_source ((hΘs z).2 hz)
  refine ⟨fun z z' h ↦ ?_, fun x ↦ ?_⟩
  · have hiff : ‖z‖ < A ↔ ‖z'‖ < A := by rw [← hcore, h, hcore]
    by_cases hz : ‖z‖ < A
    · rw [hf₁ z hz, hf₁ z' (hiff.1 hz)] at h
      exact Θ.injOn ((hΘs z).2 hz) ((hΘs z').2 (hiff.1 hz)) h
    · have hz₁ := not_lt.1 hz
      have hz₂ := not_lt.1 (hiff.not.1 hz)
      rw [hf₂ z hz₁, hf₂ z' hz₂] at h
      exact φ.injOn (hA z hz₁) (hA z' hz₂) h
  · by_cases hx : x ∈ hφ.core hA
    · have hxt := (hΘt x).2 hx
      exact ⟨Θ.symm x, (hf₁ _ ((hΘs _).1 (Θ.map_target hxt))).trans (Θ.right_inv hxt)⟩
    · rw [mem_core, not_forall] at hx
      obtain ⟨hxt, hx⟩ := hx
      exact ⟨φ.symm x, (hf₂ _ (not_lt.1 hx)).trans (φ.right_inv hxt)⟩

include hφ hσ in
/-- **Continuing by the end.** Let `Θ` be a partial diffeomorphism from the open ball of radius `A`
of `ℂ × ℂ` onto the core of `X` below radius `A`, symplectic at every point and equal to `φ` at the
points of norm greater than some `s < A`. Continued by `φ`, it is a symplectomorphism from `ℂ × ℂ`
onto `X` equal to `φ` near infinity. -/
private theorem exists_diffeomorph_of_partialDiffeomorph {A s : ℝ} (hsA : s < A)
    (hA : ∀ z : ℂ × ℂ, A ≤ ‖z‖ → z ∈ φ.source)
    (Θ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (ℂ × ℂ) X ∞)
    (hΘs : ∀ z, z ∈ Θ.source ↔ ‖z‖ < A) (hΘt : ∀ x, x ∈ Θ.target ↔ x ∈ hφ.core hA)
    (hΘ : ∀ z ∈ Θ.source, PullsBackAt (I := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (J := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun _ v w ↦ stdComplexSymplecticForm.prod stdComplexSymplecticForm v w)
      (fun x v w ↦ σ.eval₂ x v w) Θ z)
    (hΘφ : ∀ z : ℂ × ℂ, s < ‖z‖ → ‖z‖ < A → Θ z = φ z) :
    ∃ Ψ : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯ X,
      (∀ z v w : ℂ × ℂ, σ.eval₂ (Ψ z)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Ψ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Ψ z w) =
          stdComplexSymplecticForm.prod stdComplexSymplecticForm v w) ∧
      ∀ᶠ z in cocompact (ℂ × ℂ), Ψ z = φ z := by
  classical
  let f : ℂ × ℂ → X := fun z ↦ if ‖z‖ < A then Θ z else φ z
  have hf₁ {z : ℂ × ℂ} (hz : ‖z‖ < A) : f z = Θ z := ite_eq_left hz
  have hf₂ {z : ℂ × ℂ} (hz : s < ‖z‖) : f z = φ z := by
    by_cases h : ‖z‖ < A
    · rw [hf₁ h, hΘφ z hz h]
    · exact ite_eq_right h
  -- Near every point, `f` is `Θ` or `φ`.
  have hloc (z : ℂ × ℂ) : (z ∈ Θ.source ∧ f =ᶠ[𝓝 z] Θ) ∨ (z ∈ φ.source ∧ f =ᶠ[𝓝 z] φ) := by
    rcases lt_or_ge ‖z‖ A with hz | hz
    · refine Or.inl ⟨(hΘs z).2 hz, ?_⟩
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with y hy
      exact hf₁ hy
    · refine Or.inr ⟨hA z hz, ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (hsA.trans_le hz)] with y hy
      exact hf₂ hy
  have hfd : IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ f := fun z ↦ by
    rcases hloc z with ⟨hz, h⟩ | ⟨hz, h⟩
    · exact (Θ.isLocalDiffeomorphAt _ _ _ hz).congr_of_eventuallyEq h
    · exact (φ.isLocalDiffeomorphAt _ _ _ hz).congr_of_eventuallyEq h
  have hbij : Bijective f := hφ.bijective_of_eq_end hA Θ hΘs hΘt (fun _ ↦ hf₁)
    fun _ hz ↦ hf₂ (hsA.trans_le hz)
  refine ⟨hfd.diffeomorphOfBijective hbij, fun z v w ↦ ?_, ?_⟩
  · rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
    rcases hloc z with ⟨hz, h⟩ | ⟨hz, h⟩
    · exact ((hΘ z hz).congr h).2 v w
    · exact ((pullsBackAt_end hσ hz).congr h).2 v w
  · rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
    filter_upwards [(isCompact_closedBall (0 : ℂ × ℂ) s).compl_mem_cocompact] with z hz
    exact hf₂ (by simpa using hz)

/-- **Removing the spheres at infinity.** Let `φ` be a standard end of the four-manifold `X` pulling
the two-form `σ` back to the standard symplectic form, and let `G` be a diffeomorphism from
`S² × S²` onto the capped manifold which pulls its two-form back to the product form
`a • ω_FS ⊕ a • ω_FS` and equals the inclusion of the cap near the two spheres `{∞} × S²` and
`S² × {∞}` at infinity. Then there is a symplectomorphism from `ℂ × ℂ`, with its standard form,
onto `X`, equal to `φ` near infinity. -/
theorem exists_diffeomorph_eq_near_infinity_of_eventuallyEq_capMap
    (G : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      hφ.CapCompactification hr hR₀ hrR hRa)
    (hG : SmoothForm.mpullback G G.contMDiff (hφ.capCompactificationForm hr hR₀ hrR hRa hσ) =
      (a • OnePoint.fubiniStudyForm).prod (a • OnePoint.fubiniStudyForm))
    (hGc : ∀ᶠ y in 𝓝ˢ ({OnePoint.infty} ×ˢ univ ∪ univ ×ˢ {OnePoint.infty}),
      G y = hφ.capMap hr hR₀ hrR hRa y) :
    ∃ Ψ : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯ X,
      (∀ z v w : ℂ × ℂ, σ.eval₂ (Ψ z)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Ψ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Ψ z w) =
          stdComplexSymplecticForm.prod stdComplexSymplecticForm v w) ∧
      ∀ᶠ z in cocompact (ℂ × ℂ), Ψ z = φ z := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  obtain ⟨s, hsA, hsG⟩ := exists_lt_forall_areaPolydiscChart_symm ha hGc
  have hGy (y) (hy : y ∉ (areaPolydiscChart a).source) : G y = hφ.capMap hr hR₀ hrR hRa y := by
    rw [← mem_compl_iff, compl_areaPolydiscChart_source] at hy
    exact hGc.self_of_nhdsSet y hy
  let P := areaPolydiscChart a
  let ι := hφ.openMap hr hR₀ hrR hRa
  have hGι {y} : G y ∈ ι.target ↔ y ∈ P.source :=
    hφ.apply_mem_openMap_target_iff hr hR₀ hrR hRa G.toEquiv hGy
  -- `G` between the complements of the spheres at infinity, as a map from the polydisc to `X`.
  let Θ := P.symm.trans (G.toPartialDiffeomorph.trans ι.symm)
  have hΘ (z) : Θ z = ι.symm (G (P.symm z)) := by
    simp only [Θ, PartialDiffeomorph.coe_trans, comp_apply, Diffeomorph.coe_toPartialDiffeomorph]
  have hΘs (z) : z ∈ Θ.source ↔ ‖z‖ < √(a / Real.pi) := by
    simp only [Θ, PartialDiffeomorph.trans_source, PartialDiffeomorph.symm_toPartialEquiv,
      PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
      Diffeomorph.toPartialDiffeomorph_toPartialEquiv, Equiv.toPartialEquiv_source, mem_univ,
      true_and]
    exact (and_congr_right fun _ ↦ hGι).trans <|
      (and_iff_left_of_imp P.map_target).trans (mem_areaPolydiscChart_target ha)
  refine hφ.exists_diffeomorph_of_partialDiffeomorph hσ (max_lt hsA (hrR.trans hRa))
    (fun z hz ↦ hr z ((hrR.trans hRa).trans_le hz)) Θ hΘs (fun x ↦ ?_) (fun z hz ↦ ?_)
    fun z hz hzA ↦ ?_
  · rw [← hφ.mem_openMap_source hr hR₀ hrR hRa]
    have hG' (x) : G.symm (ι x) ∈ P.source ↔ ι x ∈ ι.target := by
      rw [← hGι, G.apply_symm_apply]
    simp only [Θ, PartialDiffeomorph.trans_toPartialEquiv, PartialDiffeomorph.symm_toPartialEquiv,
      trans_toPartialEquiv, Diffeomorph.toPartialDiffeomorph_toPartialEquiv,
      PartialDiffeomorph.toOpenPartialHomeomorph_toPartialHomeomorph_toPartialEquiv,
      PartialEquiv.trans_target, PartialEquiv.symm_target, PartialEquiv.symm_symm,
      Equiv.toPartialEquiv_target, preimage_univ, subset_univ, inf_of_le_left,
      PartialEquiv.coe_trans_symm, Equiv.toPartialEquiv_symm_apply, Diffeomorph.toEquiv_coe_symm,
      mem_inter_iff, mem_preimage, comp_apply]
    exact and_iff_left_of_imp fun hx ↦ (hG' x).2 (ι.map_source hx)
  · have hz' := (mem_areaPolydiscChart_target ha).2 ((hΘs z).1 hz)
    have hGt := hGι.2 (P.map_target hz')
    have hιG := hφ.pullsBackAt_openInclusion hr hR₀ hrR hRa hσ
      ((hφ.mem_openMap_source hr hR₀ hrR hRa).1 (ι.map_target hGt))
    rw [← coe_openMap] at hιG
    have hGp := pullsBackAt_of_mpullback_eq G.contMDiff hG (P.symm z)
    exact (PullsBackAt.comp (f := G ∘ P.symm) (PullsBackAt.symm ι hGt hιG)
      (hGp.comp (pullsBackAt_areaPolydiscChart_symm ha hz'))).congr (.of_forall hΘ)
  · obtain ⟨hzs, hrz⟩ := max_lt_iff.1 hz
    obtain ⟨hzι, hι⟩ := hφ.openMap_apply_end hr hR₀ hrR hRa hrz hzA
    rw [hΘ, hsG z hzs hzA, ← hι]
    exact ι.left_inv hzι

/-- **Recognizing `ℝ⁴` from two families of symplectic spheres.** Let `φ` be a standard end of the
symplectic four-manifold `(X, σ)` pulling `σ` back to the standard symplectic form, and let `X′` be
its capped manifold, with the inclusion `capMap` of the cap of `S²(a) × S²(a)`. Let `U` be an open
neighbourhood of `∞` in `S²` outside the closed disc of radius `r` of the disc chart, and
`F : S² × S² → X′` a diffeomorphism such that

* the leaves `S² × {w}` and `{w} × S²` with `w ∈ U` have the same images under `F` and `capMap`, and
  `F = capMap` on the two spheres at infinity;
* the first component of `w ↦ capMap⁻¹ (F (z, w))` is holomorphic on `U` for every `z`, and the
  second component of `z ↦ capMap⁻¹ (F (z, w))` is holomorphic on `U` for every `w`;
* `F` pulls the two-form of `X′` back to a form positive on both coordinate planes.

Then there is a symplectomorphism from `ℂ × ℂ`, with its standard form, onto `X`, equal to `φ` near
infinity. -/
theorem exists_diffeomorph_eq_near_infinity_of_sameStripLeaves (hσs : σ.IsSymplectic)
    {U : Set (OnePoint ℂ)} (hU : IsOpen U) (hU₀ : OnePoint.infty ∈ U)
    (hUr : ∀ w ∈ U, w ∈ (OnePoint.areaDiscChart a).source → r < ‖OnePoint.areaDiscChart a w‖)
    (F : (OnePoint ℂ × OnePoint ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯
      hφ.CapCompactification hr hR₀ hrR hRa)
    (hF : SameStripLeaves U (hφ.capMap hr hR₀ hrR hRa) F)
    (hFh : ∀ z, F (z, OnePoint.infty) = hφ.capMap hr hR₀ hrR hRa (z, OnePoint.infty))
    (hFv : ∀ w, F (OnePoint.infty, w) = hφ.capMap hr hR₀ hrR hRa (OnePoint.infty, w))
    (h₁ : ∀ z, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun w ↦ ((hφ.capMap hr hR₀ hrR hRa).symm (F (z, w))).1) U)
    (h₂ : ∀ w, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ)
      (fun z ↦ ((hφ.capMap hr hR₀ hrR hRa).symm (F (z, w))).2) U)
    (hF₁ : ∀ (p : OnePoint ℂ × OnePoint ℂ) (v v' : TangentSpace 𝓘(ℝ, ℂ) p.1),
      0 < OnePoint.fubiniStudyForm.eval₂ p.1 v v' → 0 < (SmoothForm.mpullback F F.contMDiff
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ)).eval₂ p (v, 0) (v', 0))
    (hF₂ : ∀ (p : OnePoint ℂ × OnePoint ℂ) (w w' : TangentSpace 𝓘(ℝ, ℂ) p.2),
      0 < OnePoint.fubiniStudyForm.eval₂ p.2 w w' → 0 < (SmoothForm.mpullback F F.contMDiff
        (hφ.capCompactificationForm hr hR₀ hrR hRa hσ)).eval₂ p (0, w) (0, w')) :
    ∃ Ψ : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)⟯ X,
      (∀ z v w : ℂ × ℂ, σ.eval₂ (Ψ z)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Ψ z v)
        (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) Ψ z w) =
          stdComplexSymplecticForm.prod stdComplexSymplecticForm v w) ∧
      ∀ᶠ z in cocompact (ℂ × ℂ), Ψ z = φ z := by
  have ha : 0 < a := Real.pos_of_lt_sqrt_div Real.pi_pos hR₀.le hRa
  have hpos {x : OnePoint ℂ} {v v' : TangentSpace 𝓘(ℝ, ℂ) x}
      (h : 0 < (a • OnePoint.fubiniStudyForm).eval₂ x v v') :
      0 < OnePoint.fubiniStudyForm.eval₂ x v v' := by
    rw [SmoothForm.eval₂_smul, smul_eq_mul] at h
    exact pos_of_mul_pos_right h ha.le
  have hcap : univ ×ˢ U ∪ U ×ˢ univ ⊆ (polydiscCap (hrR.trans hRa) : Set _) := by
    rintro ⟨z, w⟩ (⟨-, hw⟩ | ⟨hz, -⟩)
    · exact prodMk_mem_polydiscCap_of_snd _ (hUr w hw) z
    · exact prodMk_mem_polydiscCap_of_fst _ (hUr z hz) w
  obtain ⟨G, hG, hGc⟩ := SmoothTwoForm.exists_mpullback_eq_prod_eventually_eq_of_sameStripLeaves
    (hφ.isSymplectic_capCompactificationForm hr hR₀ hrR hRa hσ hσs)
    (OnePoint.compatible_fubiniStudyForm.tames.smul ha) hU hU₀
    (by rwa [capMap_source]) (fun p hp ↦ hφ.eval₂_capCompactificationForm_capMap hr hR₀ hrR hRa hσ
      (hcap hp)) F hF hFh hFv h₁ h₂ (fun p v v' hv ↦ hF₁ p v v' (hpos hv))
    fun p w w' hw ↦ hF₂ p w w' (hpos hw)
  exact hφ.exists_diffeomorph_eq_near_infinity_of_eventuallyEq_capMap hr hR₀ hrR hRa hσ G hG hGc

end Symplectic

end IsStandardEnd

end TauCeti
