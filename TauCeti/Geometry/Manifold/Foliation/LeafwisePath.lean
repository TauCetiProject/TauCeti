/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Curve
public import TauCeti.Geometry.Manifold.Foliation.Leaf
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Leafwise paths of a foliation

A leafwise path of a foliation `F` (`TauCeti.Foliation.IsLeafwisePath`, defined with the leaves) is
a single curve `γ : ℝ → M`, `C¹` on `[0, 1]`, whose velocity within `[0, 1]` lies in the tangent
space of `F` at every parameter of `[0, 1]`. Two points are joined by a tangent curve
(`TauCeti.Foliation.JoinedByTangentCurve`) when some leafwise path runs between them. Holonomy is
a property of the path itself, not of its ends: the holonomy germ of a leafwise path is read off
from the family of leafwise paths that slide it along the leaves from one transversal to another,
so leafwise paths are named as a predicate on curves.

This file collects the basic properties of leafwise paths. A leafwise path stays in one leaf,
leafwise paths depend only on their values on `[0, 1]`, and being a leafwise path is a local
property on `[0, 1]`: a curve is a leafwise path exactly when it is leafwise at every time of
`[0, 1]` (`TauCeti.Foliation.IsLeafwiseAt`), a condition on the curve near that time. Constant
paths, reparametrizations `γ ∘ φ` by `C¹` maps of `[0, 1]` into itself, and the reverse
`t ↦ γ (1 - t)` of a leafwise path are leafwise.

Leafwise paths are closed under concatenation: if `γ₁` ends where `γ₂` starts, then
`TauCeti.curveConcatIcc γ₁ γ₂`, which runs through `γ₁` and then `γ₂` after reparametrizing both by
`Real.smoothTransition` so that they rest at their ends, is again a leafwise path. This is the
composition `γ₂ · γ₁` of leafwise paths along which holonomy germs compose. Consequently, being
joined by a tangent curve is an equivalence relation, and a chain of tangent curves, as in
`TauCeti.Foliation.SameLeaf`, can be replaced by one leafwise path
(`TauCeti.Foliation.sameLeaf_iff_joinedByTangentCurve`).

## Main results

* `TauCeti.Foliation.IsLeafwisePath.joinedByTangentCurve`: a leafwise path joins its ends by a
  tangent curve.
* `TauCeti.Foliation.IsLeafwisePath.sameLeaf`: the points of a leafwise path on `[0, 1]` lie on one
  leaf.
* `TauCeti.Foliation.isLeafwisePath_iff_forall_isLeafwiseAt` and
  `TauCeti.Foliation.isLeafwisePath_of_forall_eventuallyEq`: being a leafwise path is a local
  property on `[0, 1]`.
* `TauCeti.Foliation.isLeafwisePath_const`, `TauCeti.Foliation.IsLeafwisePath.comp` and
  `TauCeti.Foliation.IsLeafwisePath.reverse`: constant paths, reparametrized leafwise paths and
  reversed leafwise paths are leafwise.
* `TauCeti.Foliation.IsLeafwisePath.curveConcatIcc`: the concatenation of two leafwise paths is a
  leafwise path.
* `TauCeti.Foliation.sameLeaf_iff_joinedByTangentCurve`: two points lie on the same leaf exactly
  when one leafwise path joins them.

## References

* A. Connes, *Noncommutative Geometry*, Academic Press (1994), Chapter II, §8.α, p. 123.
* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008), §2.2;
  arXiv:math/0504095v2, p. 8.
-/

public section

noncomputable section

open Set Filter Topology
open TauCeti.Manifold
open scoped Manifold ContDiff

namespace TauCeti

namespace Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k} {γ : ℝ → M} {x y z : M}

/-- A leafwise path is `C¹` on `[0, 1]`. -/
theorem IsLeafwisePath.contMDiffOn (hγ : F.IsLeafwisePath γ) :
    ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc 0 1) :=
  (isLeafwisePath_iff.1 hγ).1

/-- A leafwise path is continuous on `[0, 1]`. -/
theorem IsLeafwisePath.continuousOn (hγ : F.IsLeafwisePath γ) : ContinuousOn γ (Icc 0 1) :=
  hγ.contMDiffOn.continuousOn

/-- The velocity of a leafwise path within `[0, 1]` is tangent to `F`. -/
theorem IsLeafwisePath.curveVelocityWithin_mem (hγ : F.IsLeafwisePath γ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : curveVelocityWithin I γ (Icc 0 1) t ∈ F.distribution (γ t) :=
  (isLeafwisePath_iff.1 hγ).2 t ht

/-- A leafwise path joins its ends by a curve tangent to `F`. -/
theorem IsLeafwisePath.joinedByTangentCurve (hγ : F.IsLeafwisePath γ) :
    F.JoinedByTangentCurve (γ 0) (γ 1) :=
  joinedByTangentCurve_iff.2 ⟨γ, hγ, rfl, rfl⟩

/-- Any two points of a leafwise path on `[0, 1]` lie on the same leaf. -/
theorem IsLeafwisePath.sameLeaf (hγ : F.IsLeafwisePath γ) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : F.SameLeaf (γ s) (γ t) :=
  sameLeaf_of_contMDiffOn_of_tangent hγ.contMDiffOn (fun _ ↦ hγ.curveVelocityWithin_mem) hs ht

/-- A leafwise path on `[0, 1]` lies in the leaf through its starting point. -/
theorem IsLeafwisePath.mapsTo_leaf (hγ : F.IsLeafwisePath γ) :
    MapsTo γ (Icc 0 1) (F.leaf (γ 0)) :=
  fun _ ht ↦ mem_leaf.2 (hγ.sameLeaf (left_mem_Icc.2 zero_le_one) ht)

variable (F) in
/-- A curve `c` is leafwise at the time `t` if it is `C¹` within `[0, 1]` at `t`, with velocity
within `[0, 1]` tangent to `F` there. A curve is a leafwise path exactly when it is leafwise at
every time of `[0, 1]` (`TauCeti.Foliation.isLeafwisePath_iff_forall_isLeafwiseAt`). -/
def IsLeafwiseAt (c : ℝ → M) (t : ℝ) : Prop :=
  ContMDiffWithinAt 𝓘(ℝ, ℝ) I 1 c (Icc 0 1) t ∧
    curveVelocityWithin I c (Icc 0 1) t ∈ F.distribution (c t)

/-- Unfolds `TauCeti.Foliation.IsLeafwiseAt`. -/
theorem isLeafwiseAt_iff {c : ℝ → M} {t : ℝ} : F.IsLeafwiseAt c t ↔
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I 1 c (Icc 0 1) t ∧
      curveVelocityWithin I c (Icc 0 1) t ∈ F.distribution (c t) :=
  Iff.rfl

/-- A curve is a leafwise path exactly when it is leafwise at every time of `[0, 1]`. -/
theorem isLeafwisePath_iff_forall_isLeafwiseAt {c : ℝ → M} :
    F.IsLeafwisePath c ↔ ∀ t ∈ Icc (0 : ℝ) 1, F.IsLeafwiseAt c t :=
  ⟨fun hc t ht ↦ ⟨hc.contMDiffOn t ht, hc.curveVelocityWithin_mem ht⟩,
    fun h ↦ .of_contMDiffOn (fun t ht ↦ (h t ht).1) fun t ht ↦ (h t ht).2⟩

/-- A leafwise path is leafwise at every time of `[0, 1]`. -/
theorem IsLeafwisePath.isLeafwiseAt {c : ℝ → M} (hc : F.IsLeafwisePath c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : F.IsLeafwiseAt c t :=
  isLeafwisePath_iff_forall_isLeafwiseAt.1 hc t ht

/-- Being leafwise at a time `t` of `[0, 1]` depends only on the curve near `t` within `[0, 1]`. -/
theorem IsLeafwiseAt.congr {c c' : ℝ → M} {t : ℝ} (h : F.IsLeafwiseAt c t)
    (hc : c' =ᶠ[𝓝[Icc 0 1] t] c) (ht : t ∈ Icc (0 : ℝ) 1) : F.IsLeafwiseAt c' t := by
  have hct : c' t = c t := hc.eq_of_nhdsWithin ht
  refine ⟨h.1.congr_of_eventuallyEq hc hct, ?_⟩
  rw [hc.curveVelocityWithin_eq (I := I) hct, hct]
  exact h.2

/-- **Being a leafwise path is a local property on `[0, 1]`.** A curve which agrees near every
parameter of `[0, 1]`, within `[0, 1]`, with some leafwise path is a leafwise path. -/
theorem isLeafwisePath_of_forall_eventuallyEq {c : ℝ → M}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ γ : ℝ → M, F.IsLeafwisePath γ ∧ c =ᶠ[𝓝[Icc 0 1] t] γ) :
    F.IsLeafwisePath c :=
  isLeafwisePath_iff_forall_isLeafwiseAt.2 fun t ht ↦
    have ⟨_, hγ, hcγ⟩ := h t ht
    (hγ.isLeafwiseAt ht).congr hcγ ht

/-- Leafwise paths depend only on their values on `[0, 1]`. -/
theorem IsLeafwisePath.congr (hγ : F.IsLeafwisePath γ) {γ' : ℝ → M}
    (hγγ' : EqOn γ' γ (Icc 0 1)) : F.IsLeafwisePath γ' :=
  isLeafwisePath_of_forall_eventuallyEq fun _ _ ↦ ⟨γ, hγ, eventuallyEq_nhdsWithin_of_eqOn hγγ'⟩

variable (F) in
/-- A constant path is leafwise. -/
@[simp]
theorem isLeafwisePath_const (x : M) : F.IsLeafwisePath fun _ : ℝ ↦ x := by
  refine .of_contMDiffOn contMDiffOn_const fun t _ ↦ ?_
  rw [curveVelocityWithin_const]
  exact zero_mem _

/-- **Reparametrization.** The reparametrization `γ ∘ φ` of a leafwise path `γ` by a map `φ`
which is `C¹` on `[0, 1]` and maps `[0, 1]` into itself is a leafwise path. -/
theorem IsLeafwisePath.comp (hγ : F.IsLeafwisePath γ) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Icc 0 1)) (hmaps : MapsTo φ (Icc 0 1) (Icc 0 1)) :
    F.IsLeafwisePath (γ ∘ φ) := by
  refine .of_contMDiffOn (hγ.contMDiffOn.comp hφ.contMDiffOn hmaps) fun t ht ↦ ?_
  rw [curveVelocityWithin_comp ((hφ.differentiableOn one_ne_zero t ht).hasDerivWithinAt) hmaps
    (hγ.contMDiffOn.mdifferentiableOn one_ne_zero _ (hmaps ht))
    (uniqueDiffOn_Icc zero_lt_one t ht)]
  exact Submodule.smul_mem _ _ (hγ.curveVelocityWithin_mem (hmaps ht))

/-- The reverse `t ↦ γ (1 - t)` of a leafwise path is leafwise. -/
theorem IsLeafwisePath.reverse (hγ : F.IsLeafwisePath γ) :
    F.IsLeafwisePath fun t ↦ γ (1 - t) :=
  hγ.comp (φ := fun t ↦ 1 - t) (contDiff_const.sub contDiff_id).contDiffOn
    fun _ ht ↦ ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩

/-- The reverse `t ↦ γ (1 - t)` of a curve is a leafwise path exactly when the curve is. -/
@[simp]
theorem isLeafwisePath_reverse_iff : F.IsLeafwisePath (fun t ↦ γ (1 - t)) ↔ F.IsLeafwisePath γ :=
  ⟨fun h ↦ by simpa using h.reverse, IsLeafwisePath.reverse⟩

/-- **Concatenation of leafwise paths.** If the leafwise path `γ₁` ends where the leafwise path
`γ₂` starts, their concatenation `TauCeti.curveConcatIcc γ₁ γ₂`, running through `γ₁` and then
through `γ₂`, is a leafwise path. -/
theorem IsLeafwisePath.curveConcatIcc {γ₁ γ₂ : ℝ → M} (h₁ : F.IsLeafwisePath γ₁)
    (h₂ : F.IsLeafwisePath γ₂) (h : γ₁ 1 = γ₂ 0) :
    F.IsLeafwisePath (TauCeti.curveConcatIcc γ₁ γ₂) := by
  -- Near every parameter, the concatenation is a reparametrization of `γ₁` or of `γ₂` by a
  -- smooth map of `ℝ` into `[0, 1]`.
  have hmaps (a : ℝ → ℝ) : MapsTo (fun s ↦ Real.smoothTransition (a s)) (Icc 0 1) (Icc 0 1) :=
    fun _ _ ↦ Real.smoothTransition.mem_Icc _
  refine isLeafwisePath_of_forall_eventuallyEq fun t _ ↦ ?_
  rcases lt_or_ge t (2 / 3) with ht | ht
  · exact ⟨γ₁ ∘ fun s ↦ Real.smoothTransition (3 * s),
      h₁.comp (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
        (hmaps fun s ↦ 3 * s),
      nhdsWithin_le_nhds (eventuallyEq_of_mem (Iio_mem_nhds ht) (eqOn_curveConcatIcc_left h))⟩
  · exact ⟨γ₂ ∘ fun s ↦ Real.smoothTransition (3 * s - 2),
      h₂.comp (Real.smoothTransition.contDiff.comp (by fun_prop)).contDiffOn
        (hmaps fun s ↦ 3 * s - 2),
      nhdsWithin_le_nhds (eventuallyEq_of_mem (Ioi_mem_nhds (by linarith : (1 / 3 : ℝ) < t))
        (eqOn_curveConcatIcc_right h))⟩

variable (F) in
/-- Every point is joined to itself by a curve tangent to `F`, the constant path. -/
theorem JoinedByTangentCurve.refl (x : M) : F.JoinedByTangentCurve x x :=
  joinedByTangentCurve_iff.2 ⟨_, isLeafwisePath_const F x, rfl, rfl⟩

/-- Being joined by a curve tangent to `F` is symmetric: reverse the curve. -/
theorem JoinedByTangentCurve.symm (h : F.JoinedByTangentCurve x y) :
    F.JoinedByTangentCurve y x := by
  obtain ⟨γ, hγ, rfl, rfl⟩ := joinedByTangentCurve_iff.1 h
  exact joinedByTangentCurve_iff.2 ⟨_, hγ.reverse, by simp, by simp⟩

/-- Being joined by a curve tangent to `F` is transitive: concatenate the curves. -/
theorem JoinedByTangentCurve.trans (hxy : F.JoinedByTangentCurve x y)
    (hyz : F.JoinedByTangentCurve y z) : F.JoinedByTangentCurve x z := by
  obtain ⟨γ₁, h₁, rfl, rfl⟩ := joinedByTangentCurve_iff.1 hxy
  obtain ⟨γ₂, h₂, h₂₀, rfl⟩ := joinedByTangentCurve_iff.1 hyz
  exact joinedByTangentCurve_iff.2
    ⟨_, h₁.curveConcatIcc h₂ h₂₀.symm, curveConcatIcc_zero, curveConcatIcc_one⟩

variable (F) in
/-- Being joined by a curve tangent to `F` is an equivalence relation. -/
theorem joinedByTangentCurve_equivalence : Equivalence F.JoinedByTangentCurve :=
  ⟨JoinedByTangentCurve.refl F, JoinedByTangentCurve.symm, JoinedByTangentCurve.trans⟩

/-- **A chain of tangent curves is one tangent curve.** Two points lie on the same leaf of `F`
exactly when a single leafwise path of `F` joins them. -/
theorem sameLeaf_iff_joinedByTangentCurve : F.SameLeaf x y ↔ F.JoinedByTangentCurve x y :=
  ⟨fun h ↦ sameLeaf_le (joinedByTangentCurve_equivalence F) le_rfl x y h,
    JoinedByTangentCurve.sameLeaf⟩

end Foliation

end TauCeti
