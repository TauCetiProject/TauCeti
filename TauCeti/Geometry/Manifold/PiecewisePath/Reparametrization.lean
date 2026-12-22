/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Manifold.PiecewisePath
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Order.Monotone.Union

/-!
# Concatenation and changes of parameter for piecewise smooth curves

This file adds to the regularity predicate `TauCeti.Manifold.IsPiecewiseContMDiffOn` the operations
on the parameter interval: concatenation of two different curves, reversal, and increasing piecewise
`C^n` changes of parameter. A piecewise `C^n` curve is `C^n` on a closed interval on either side of
each parameter, so for `n ≠ 0` it has one-sided derivatives.

The changes of parameter under which one-sided velocities keep their direction are the increasing
piecewise `C¹` functions with positive one-sided derivatives, `IsPiecewiseC1Reparam φ c d`. Such a
`φ` is a strictly increasing bijection of `[c, d]` onto `[φ c, φ d]`, and its inverse is again one:
the regularity of the inverse is a theorem rather than a hypothesis. The positivity cannot be
dropped: `s ↦ s ^ 3` is an increasing `C¹` bijection of `[-1, 1]` whose derivative vanishes at `0`.

## Main definitions

* `TauCeti.Manifold.IsPiecewiseC1Reparam φ c d`: `φ` is piecewise `C¹` on `[c, d]` with positive
  one-sided derivatives.

## Main results

* `TauCeti.Manifold.IsPiecewiseContMDiffOn.exists_contMDiffOn_Icc_right` and
  `TauCeti.Manifold.IsPiecewiseContMDiffOn.exists_contMDiffOn_Icc_left`: the pieces on either side
  of a parameter.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.if_le`: concatenation of two curves.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.comp_neg`: reversal.
* `TauCeti.Manifold.IsPiecewiseContMDiffOn.comp_strictMonoOn`: composition with an increasing
  piecewise `C^n` function.
* `TauCeti.Manifold.IsPiecewiseC1Reparam.bijOn`, `TauCeti.Manifold.IsPiecewiseC1Reparam.comp` and
  `TauCeti.Manifold.IsPiecewiseC1Reparam.of_leftInvOn`: a change of parameter is a bijection of the
  parameter intervals, and changes of parameter are closed under composition and inverses.
-/

public section

open Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ∞ω} {γ δ : ℝ → M} {φ ψ : ℝ → ℝ} {a b c d t : ℝ}

/-! ### One-sided regularity -/

/-- A piecewise `C^n` curve on `[a, b]` is `C^n` on a closed interval to the right of each
parameter `t < b`. -/
theorem IsPiecewiseContMDiffOn.exists_contMDiffOn_Icc_right
    (h : IsPiecewiseContMDiffOn I n γ a b) (ht : t ∈ Ico a b) :
    ∃ u, t < u ∧ u ≤ b ∧ ContMDiffOn 𝓘(ℝ, ℝ) I n γ (Icc t u) :=
  h.induction_on (P := fun x y ↦ t ∈ Ico x y →
      ∃ u, t < u ∧ u ≤ y ∧ ContMDiffOn 𝓘(ℝ, ℝ) I n γ (Icc t u))
    (fun _ y _ hγ ht ↦ ⟨y, ht.2, le_rfl, hγ.mono (Icc_subset_Icc_left ht.1)⟩)
    (fun _ y _ _ hyz ih₁ ih₂ ht ↦ by
      rcases lt_or_ge t y with hty | hyt
      · obtain ⟨u, htu, huy, hu⟩ := ih₁ ⟨ht.1, hty⟩
        exact ⟨u, htu, huy.trans hyz.le, hu⟩
      · exact ih₂ ⟨hyt, ht.2⟩) ht

/-- A piecewise `C^n` curve on `[a, b]` is `C^n` on a closed interval to the left of each
parameter `a < t`. -/
theorem IsPiecewiseContMDiffOn.exists_contMDiffOn_Icc_left
    (h : IsPiecewiseContMDiffOn I n γ a b) (ht : t ∈ Ioc a b) :
    ∃ u, u < t ∧ a ≤ u ∧ ContMDiffOn 𝓘(ℝ, ℝ) I n γ (Icc u t) :=
  h.induction_on (P := fun x y ↦ t ∈ Ioc x y →
      ∃ u, u < t ∧ x ≤ u ∧ ContMDiffOn 𝓘(ℝ, ℝ) I n γ (Icc u t))
    (fun x _ _ hγ ht ↦ ⟨x, ht.1, le_rfl, hγ.mono (Icc_subset_Icc_right ht.2)⟩)
    (fun _ y _ hxy _ ih₁ ih₂ ht ↦ by
      rcases le_or_gt t y with hty | hyt
      · exact ih₁ ⟨ht.1, hty⟩
      · obtain ⟨u, hut, hyu, hu⟩ := ih₂ ⟨hyt, ht.2⟩
        exact ⟨u, hut, hxy.le.trans hyu, hu⟩) ht

/-- A piecewise `C^n` curve on `[a, b]`, `n ≠ 0`, is differentiable from the right at each
parameter `t < b`. -/
theorem IsPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici
    (h : IsPiecewiseContMDiffOn I n γ a b) (hn : n ≠ 0) (ht : t ∈ Ico a b) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Ici t) t := by
  obtain ⟨u, htu, -, hu⟩ := h.exists_contMDiffOn_Icc_right ht
  exact ((hu t (left_mem_Icc.2 htu.le)).mdifferentiableWithinAt hn).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE htu)

/-- A piecewise `C^n` curve on `[a, b]`, `n ≠ 0`, is differentiable from the left at each
parameter `a < t`. -/
theorem IsPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic
    (h : IsPiecewiseContMDiffOn I n γ a b) (hn : n ≠ 0) (ht : t ∈ Ioc a b) :
    MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ (Iic t) t := by
  obtain ⟨u, hut, -, hu⟩ := h.exists_contMDiffOn_Icc_left ht
  exact ((hu t (right_mem_Icc.2 hut.le)).mdifferentiableWithinAt hn).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsLE hut)

/-! ### Concatenation, reversal and changes of parameter -/

/-- **Concatenation of piecewise `C^n` curves.** If `γ` is piecewise `C^n` on `[a, b]`, `δ` is
piecewise `C^n` on `[b, c]` and `γ b = δ b`, then the curve that follows `γ` up to the parameter
`b` and `δ` afterwards is piecewise `C^n` on `[a, c]`. -/
theorem IsPiecewiseContMDiffOn.if_le (hγ : IsPiecewiseContMDiffOn I n γ a b)
    (hδ : IsPiecewiseContMDiffOn I n δ b c) (hb : γ b = δ b) :
    IsPiecewiseContMDiffOn I n (fun t ↦ if t ≤ b then γ t else δ t) a c :=
  (hγ.congr fun _ ht ↦ ite_eq_left ht.2).trans <| hδ.congr fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hbt
    · simpa using hb
    · exact ite_eq_right hbt.not_ge

/-- **Reversal of a piecewise `C^n` curve.** -/
theorem IsPiecewiseContMDiffOn.comp_neg (h : IsPiecewiseContMDiffOn I n γ a b) :
    IsPiecewiseContMDiffOn I n (fun t ↦ γ (-t)) (-b) (-a) :=
  h.induction_on (P := fun x y ↦ IsPiecewiseContMDiffOn I n (fun t ↦ γ (-t)) (-y) (-x))
    (fun _ _ hxy hγ ↦ .of_contMDiffOn (neg_lt_neg hxy) <|
      hγ.comp contDiff_neg.contMDiff.contMDiffOn fun _ ht ↦ ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩)
    (fun _ _ _ _ _ ih₁ ih₂ ↦ ih₂.trans ih₁)

/-- The composition of a piecewise `C^n` curve with an increasing `C^n` function is piecewise
`C^n`. -/
private theorem IsPiecewiseContMDiffOn.comp_contMDiffOn
    (h : IsPiecewiseContMDiffOn I n γ (φ c) (φ d)) (hcd : c < d)
    (hφ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n φ (Icc c d)) (hmono : StrictMonoOn φ (Icc c d)) :
    IsPiecewiseContMDiffOn I n (γ ∘ φ) c d := by
  refine h.induction_on (P := fun x y ↦ ∀ u v, u < v → Icc u v ⊆ Icc c d → φ u = x → φ v = y →
    IsPiecewiseContMDiffOn I n (γ ∘ φ) u v) ?_ ?_ c d hcd subset_rfl rfl rfl
  · rintro _ _ - hγ u v huv hsub rfl rfl
    exact .of_contMDiffOn huv <| hγ.comp (hφ.mono hsub) (hmono.mono hsub).monotoneOn.mapsTo_Icc
  · rintro _ y _ hxy hyz ih₁ ih₂ u v huv hsub rfl rfl
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc huv.le (hφ.continuousOn.mono hsub)
      ⟨hxy.le, hyz.le⟩
    have huw : u < w := hw.1.lt_of_ne fun h ↦ hxy.ne (congrArg φ h)
    have hwv : w < v := hw.2.lt_of_ne fun h ↦ hyz.ne (congrArg φ h)
    exact (ih₁ u w huw ((Icc_subset_Icc_right hwv.le).trans hsub) rfl rfl).trans
      (ih₂ w v hwv ((Icc_subset_Icc_left huw.le).trans hsub) rfl rfl)

/-- **Increasing changes of parameter preserve piecewise `C^n` regularity.** The breakpoints of `φ`
and the preimages of the breakpoints of `γ` need not agree. -/
theorem IsPiecewiseContMDiffOn.comp_strictMonoOn
    (h : IsPiecewiseContMDiffOn I n γ (φ c) (φ d))
    (hφ : IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ) n φ c d) (hmono : StrictMonoOn φ (Icc c d)) :
    IsPiecewiseContMDiffOn I n (γ ∘ φ) c d := by
  refine hφ.induction_on (P := fun x y ↦ IsPiecewiseContMDiffOn I n γ (φ x) (φ y) →
    StrictMonoOn φ (Icc x y) → IsPiecewiseContMDiffOn I n (γ ∘ φ) x y) ?_ ?_ h hmono
  · exact fun x y hxy hφ h hmono ↦ h.comp_contMDiffOn hxy hφ hmono
  · intro x y z hxy hyz ih₁ ih₂ h hmono
    have hx : x ∈ Icc x z := ⟨le_rfl, (hxy.trans hyz).le⟩
    have hy : y ∈ Icc x z := ⟨hxy.le, hyz.le⟩
    have hz : z ∈ Icc x z := ⟨(hxy.trans hyz).le, le_rfl⟩
    have h₁ := hmono hx hy hxy
    have h₂ := hmono hy hz hyz
    exact (ih₁ (h.mono le_rfl h₁ h₂.le) (hmono.mono (Icc_subset_Icc_right hyz.le))).trans
      (ih₂ (h.mono h₁.le h₂ le_rfl) (hmono.mono (Icc_subset_Icc_left hxy.le)))

/-! ### Changes of parameter with positive one-sided derivatives -/

/-- An *increasing piecewise `C¹` change of parameter* on `[c, d]`: a piecewise `C¹` function with
positive right derivative at every parameter of `[c, d)` and positive left derivative at every
parameter of `(c, d]`. It is a strictly increasing bijection onto `[φ c, φ d]`
(`IsPiecewiseC1Reparam.bijOn`) whose inverse is of the same kind
(`IsPiecewiseC1Reparam.of_leftInvOn`). -/
structure IsPiecewiseC1Reparam (φ : ℝ → ℝ) (c d : ℝ) : Prop where
  /-- The change of parameter is piecewise `C¹`. -/
  isPiecewiseContMDiffOn : IsPiecewiseContMDiffOn 𝓘(ℝ, ℝ) 1 φ c d
  /-- The right derivatives are positive. -/
  derivWithin_Ici_pos : ∀ t ∈ Ico c d, 0 < derivWithin φ (Ici t) t
  /-- The left derivatives are positive. -/
  derivWithin_Iic_pos : ∀ t ∈ Ioc c d, 0 < derivWithin φ (Iic t) t

/-- A `C¹` function on `[c, d]`, `c < d`, with positive derivative within `[c, d]` is an increasing
piecewise `C¹` change of parameter. -/
theorem IsPiecewiseC1Reparam.of_contDiffOn (hcd : c < d) (hφ : ContDiffOn ℝ 1 φ (Icc c d))
    (hpos : ∀ t ∈ Icc c d, 0 < derivWithin φ (Icc c d) t) : IsPiecewiseC1Reparam φ c d where
  isPiecewiseContMDiffOn := .of_contMDiffOn hcd hφ.contMDiffOn
  derivWithin_Ici_pos t ht := by
    have ht' := Ico_subset_Icc_self ht
    rw [derivWithin_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht) (uniqueDiffWithinAt_Ici t)
      (hφ.differentiableOn one_ne_zero t ht')]
    exact hpos t ht'
  derivWithin_Iic_pos t ht := by
    have ht' := Ioc_subset_Icc_self ht
    rw [derivWithin_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht) (uniqueDiffWithinAt_Iic t)
      (hφ.differentiableOn one_ne_zero t ht')]
    exact hpos t ht'

namespace IsPiecewiseC1Reparam

/-- The endpoints of the domain of a change of parameter are strictly ordered. -/
theorem lt (h : IsPiecewiseC1Reparam φ c d) : c < d :=
  h.isPiecewiseContMDiffOn.lt

/-- A change of parameter is continuous. -/
theorem continuousOn (h : IsPiecewiseC1Reparam φ c d) : ContinuousOn φ (Icc c d) :=
  h.isPiecewiseContMDiffOn.continuousOn

/-- A change of parameter has a right derivative at every parameter of `[c, d)`. -/
theorem hasDerivWithinAt_Ici (h : IsPiecewiseC1Reparam φ c d) (ht : t ∈ Ico c d) :
    HasDerivWithinAt φ (derivWithin φ (Ici t) t) (Ici t) t :=
  (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Ici
    one_ne_zero ht).differentiableWithinAt.hasDerivWithinAt

/-- A change of parameter has a left derivative at every parameter of `(c, d]`. -/
theorem hasDerivWithinAt_Iic (h : IsPiecewiseC1Reparam φ c d) (ht : t ∈ Ioc c d) :
    HasDerivWithinAt φ (derivWithin φ (Iic t) t) (Iic t) t :=
  (h.isPiecewiseContMDiffOn.mdifferentiableWithinAt_Iic
    one_ne_zero ht).differentiableWithinAt.hasDerivWithinAt

/-- A change of parameter restricts to every nondegenerate subinterval. -/
theorem mono (h : IsPiecewiseC1Reparam φ c d) {s u : ℝ} (hcs : c ≤ s) (hsu : s < u)
    (hud : u ≤ d) : IsPiecewiseC1Reparam φ s u where
  isPiecewiseContMDiffOn := h.isPiecewiseContMDiffOn.mono hcs hsu hud
  derivWithin_Ici_pos t ht := h.derivWithin_Ici_pos t (Ico_subset_Ico hcs hud ht)
  derivWithin_Iic_pos t ht := h.derivWithin_Iic_pos t (Ioc_subset_Ioc hcs hud ht)

/-- Changes of parameter on adjacent intervals glue. -/
theorem trans {e : ℝ} (h : IsPiecewiseC1Reparam φ c d) (h' : IsPiecewiseC1Reparam φ d e) :
    IsPiecewiseC1Reparam φ c e where
  isPiecewiseContMDiffOn := h.isPiecewiseContMDiffOn.trans h'.isPiecewiseContMDiffOn
  derivWithin_Ici_pos t ht := (lt_or_ge t d).elim
    (fun htd ↦ h.derivWithin_Ici_pos t ⟨ht.1, htd⟩)
    fun hdt ↦ h'.derivWithin_Ici_pos t ⟨hdt, ht.2⟩
  derivWithin_Iic_pos t ht := (le_or_gt t d).elim
    (fun htd ↦ h.derivWithin_Iic_pos t ⟨ht.1, htd⟩)
    fun hdt ↦ h'.derivWithin_Iic_pos t ⟨hdt, ht.2⟩

/-- Prove a property of a change of parameter by checking it on `C¹` pieces with positive
derivative and gluing it across adjacent intervals. -/
@[elab_as_elim]
theorem induction_on {P : ℝ → ℝ → Prop} (h : IsPiecewiseC1Reparam φ c d)
    (single : ∀ u v, u < v → ContDiffOn ℝ 1 φ (Icc u v) →
      (∀ t ∈ Icc u v, 0 < derivWithin φ (Icc u v) t) → P u v)
    (join : ∀ u v w, IsPiecewiseC1Reparam φ u v → IsPiecewiseC1Reparam φ v w → P u v → P v w →
      P u w) : P c d := by
  refine h.isPiecewiseContMDiffOn.induction_on
    (P := fun u v ↦ IsPiecewiseC1Reparam φ u v → P u v) (fun u v huv hφ h ↦ ?_)
    (fun u v w huv hvw ih₁ ih₂ h ↦ ?_) h
  · refine single u v huv hφ.contDiffOn fun t ht ↦ ?_
    have hd := hφ.contDiffOn.differentiableOn one_ne_zero t ht
    rcases ht.2.lt_or_eq with htv | rfl
    · rw [← derivWithin_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨ht.1, htv⟩)
        (uniqueDiffWithinAt_Ici t) hd]
      exact h.derivWithin_Ici_pos t ⟨ht.1, htv⟩
    · rw [← derivWithin_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ⟨huv, le_rfl⟩)
        (uniqueDiffWithinAt_Iic t) hd]
      exact h.derivWithin_Iic_pos t ⟨huv, le_rfl⟩
  · have h₁ := h.mono le_rfl huv hvw.le
    have h₂ := h.mono huv.le hvw le_rfl
    exact join u v w h₁ h₂ (ih₁ h₁) (ih₂ h₂)

/-- A change of parameter is strictly increasing. -/
theorem strictMonoOn (h : IsPiecewiseC1Reparam φ c d) : StrictMonoOn φ (Icc c d) := by
  refine h.induction_on (P := fun u v ↦ StrictMonoOn φ (Icc u v)) (fun u v _ hφ hpos ↦ ?_)
    fun u v w huv hvw ih₁ ih₂ ↦ ?_
  · refine strictMonoOn_of_deriv_pos (convex_Icc u v) hφ.continuousOn fun t ht ↦ ?_
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
    exact hpos t (interior_subset ht)
  · rw [← Icc_union_Icc_eq_Icc huv.lt.le hvw.lt.le]
    exact ih₁.union ih₂ (isGreatest_Icc huv.lt.le) (isLeast_Icc hvw.lt.le)

/-- A change of parameter is strictly increasing on its endpoints. -/
theorem apply_lt_apply (h : IsPiecewiseC1Reparam φ c d) : φ c < φ d :=
  h.strictMonoOn (left_mem_Icc.2 h.lt.le) (right_mem_Icc.2 h.lt.le) h.lt

/-- **A change of parameter is a bijection of the parameter intervals.** -/
theorem bijOn (h : IsPiecewiseC1Reparam φ c d) : BijOn φ (Icc c d) (Icc (φ c) (φ d)) :=
  ⟨h.strictMonoOn.monotoneOn.mapsTo_Icc, h.strictMonoOn.injOn,
    intermediate_value_Icc h.lt.le h.continuousOn⟩

/-- **Changes of parameter compose.** -/
theorem comp (hψ : IsPiecewiseC1Reparam ψ (φ c) (φ d)) (hφ : IsPiecewiseC1Reparam φ c d) :
    IsPiecewiseC1Reparam (ψ ∘ φ) c d where
  isPiecewiseContMDiffOn :=
    hψ.isPiecewiseContMDiffOn.comp_strictMonoOn hφ.isPiecewiseContMDiffOn hφ.strictMonoOn
  derivWithin_Ici_pos t ht := by
    have hmem : φ t ∈ Ico (φ c) (φ d) := ⟨hφ.bijOn.mapsTo (Ico_subset_Icc_self ht) |>.1,
      hφ.strictMonoOn (Ico_subset_Icc_self ht) (right_mem_Icc.2 hφ.lt.le) ht.2⟩
    have hmaps : MapsTo φ (Icc t d) (Ici (φ t)) := fun s hs ↦
      hφ.strictMonoOn.monotoneOn (Ico_subset_Icc_self ht) ⟨ht.1.trans hs.1, hs.2⟩ hs.1
    have hcomp := (hψ.hasDerivWithinAt_Ici hmem).comp t
      ((hφ.hasDerivWithinAt_Ici ht).mono Icc_subset_Ici_self) hmaps
    rw [(hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE ht.2)).derivWithin
      (uniqueDiffWithinAt_Ici t)]
    exact mul_pos (hψ.derivWithin_Ici_pos _ hmem) (hφ.derivWithin_Ici_pos t ht)
  derivWithin_Iic_pos t ht := by
    have hmem : φ t ∈ Ioc (φ c) (φ d) :=
      ⟨hφ.strictMonoOn (left_mem_Icc.2 hφ.lt.le) (Ioc_subset_Icc_self ht) ht.1,
        hφ.bijOn.mapsTo (Ioc_subset_Icc_self ht) |>.2⟩
    have hmaps : MapsTo φ (Icc c t) (Iic (φ t)) := fun s hs ↦
      hφ.strictMonoOn.monotoneOn ⟨hs.1, hs.2.trans ht.2⟩ (Ioc_subset_Icc_self ht) hs.2
    have hcomp := (hψ.hasDerivWithinAt_Iic hmem).comp t
      ((hφ.hasDerivWithinAt_Iic ht).mono Icc_subset_Iic_self) hmaps
    rw [(hcomp.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE ht.1)).derivWithin
      (uniqueDiffWithinAt_Iic t)]
    exact mul_pos (hψ.derivWithin_Iic_pos _ hmem) (hφ.derivWithin_Iic_pos t ht)

/-- The inverse of a `C¹` function on `[c, d]` with positive derivative is a change of parameter. -/
private theorem of_leftInvOn_of_contDiffOn (hcd : c < d) (hφ : ContDiffOn ℝ 1 φ (Icc c d))
    (hpos : ∀ t ∈ Icc c d, 0 < derivWithin φ (Icc c d) t) (hψ : LeftInvOn ψ φ (Icc c d)) :
    IsPiecewiseC1Reparam ψ (φ c) (φ d) := by
  have h := of_contDiffOn hcd hφ hpos
  have hlt := h.apply_lt_apply
  have himage := h.bijOn.image_eq
  have hmaps : MapsTo ψ (Icc (φ c) (φ d)) (Icc c d) := by
    rw [← himage]
    rintro _ ⟨t, ht, rfl⟩
    rwa [hψ ht]
  have hright : ∀ y ∈ Icc (φ c) (φ d), φ (ψ y) = y := by
    rw [← himage]
    rintro _ ⟨t, ht, rfl⟩
    rw [hψ ht]
  -- `ψ` is continuous, because `φ` maps closed subsets of the compact `[c, d]` to closed sets.
  have hcont : ContinuousOn ψ (Icc (φ c) (φ d)) := by
    refine continuousOn_iff_isClosed.2 fun F hF ↦ ⟨φ '' (Icc c d ∩ F),
      ((isCompact_Icc.inter_right hF).image_of_continuousOn
        (hφ.continuousOn.mono inter_subset_left)).isClosed, ?_⟩
    ext y
    refine ⟨fun hy ↦ ⟨⟨ψ y, ⟨hmaps hy.2, hy.1⟩, hright y hy.2⟩, hy.2⟩, ?_⟩
    rintro ⟨⟨t, ht, rfl⟩, hy⟩
    exact ⟨by simpa only [mem_preimage, hψ ht.1] using ht.2, hy⟩
  have hderiv : ∀ y ∈ Icc (φ c) (φ d),
      HasDerivWithinAt ψ (derivWithin φ (Icc c d) (ψ y))⁻¹ (Icc (φ c) (φ d)) y := fun y hy ↦
    HasFDerivWithinAt.of_local_left_inverse (f' := ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 _ (hpos _ (hmaps hy)).ne'))
      ((hcont y hy).tendsto_nhdsWithin hmaps)
      (hφ.differentiableOn one_ne_zero _ (hmaps hy)).hasDerivWithinAt.hasFDerivWithinAt hy
      (eventually_mem_nhdsWithin.mono hright)
  have hderiv' : ∀ y ∈ Icc (φ c) (φ d), derivWithin ψ (Icc (φ c) (φ d)) y =
      (derivWithin φ (Icc c d) (ψ y))⁻¹ := fun y hy ↦
    (hderiv y hy).derivWithin (uniqueDiffOn_Icc hlt y hy)
  refine of_contDiffOn hlt ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).2
    ⟨fun y hy ↦ (hderiv y hy).differentiableWithinAt, ?_⟩) fun y hy ↦ ?_
  · exact (((hφ.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl).comp hcont hmaps).inv₀
      fun y hy ↦ (hpos _ (hmaps hy)).ne').congr hderiv'
  · rw [hderiv' y hy]
    exact inv_pos.2 (hpos _ (hmaps hy))

/-- **The inverse of a change of parameter is a change of parameter**, from `[φ c, φ d]` back to
`[c, d]`: the regularity of the inverse follows from the positivity of the one-sided
derivatives. -/
theorem of_leftInvOn (h : IsPiecewiseC1Reparam φ c d) (hψ : LeftInvOn ψ φ (Icc c d)) :
    IsPiecewiseC1Reparam ψ (φ c) (φ d) := by
  refine h.induction_on
    (P := fun u v ↦ LeftInvOn ψ φ (Icc u v) → IsPiecewiseC1Reparam ψ (φ u) (φ v))
    (fun u v huv hφ hpos hψ ↦ of_leftInvOn_of_contDiffOn huv hφ hpos hψ)
    (fun u v w huv hvw ih₁ ih₂ hψ ↦ ?_) hψ
  exact (ih₁ (hψ.mono (Icc_subset_Icc_right hvw.lt.le))).trans
    (ih₂ (hψ.mono (Icc_subset_Icc_left huv.lt.le)))

/-- An increasing affine function is a change of parameter on every nondegenerate interval. -/
theorem const_mul_add_const {m : ℝ} (hm : 0 < m) (q : ℝ) (hcd : c < d) :
    IsPiecewiseC1Reparam (fun t ↦ m * t + q) c d := by
  refine of_contDiffOn hcd (by fun_prop) fun t ht ↦ ?_
  have : HasDerivAt (fun t ↦ m * t + q) m t := by
    simpa using ((hasDerivAt_id t).const_mul m).add_const q
  rwa [this.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hcd t ht)]

end IsPiecewiseC1Reparam

end TauCeti.Manifold
