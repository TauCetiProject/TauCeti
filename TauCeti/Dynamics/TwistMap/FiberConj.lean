/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TwistMap.OpenStrip
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# Changing the height coordinate of a twist map of the open strip

Let `φ` be an open partial homeomorphism of `ℝ` from an interval `J` onto an interval `J'`
(`φ.source = J`, `φ.target = J'`), strictly increasing on `J`. The fibre map
`Φ(x, y) = (x, φ(y))` carries the strip `ℝ × J` onto the strip `ℝ × J'`, and the conjugate
`Φ ∘ F ∘ Φ⁻¹` (`TauCeti.openStripFiberConj φ F`) of a map `F` of `ℝ × J` is

`(x, y') ↦ (F₁(x, φ⁻¹(y')), φ(F₂(x, φ⁻¹(y'))))`.

* `TauCeti.IsOpenStripTwistLift.openStripFiberConj`: if `F` is a positive twist lift of the open
  strip `ℝ × J`, its conjugate is a positive twist lift of `ℝ × J'`: the deck translation only
  moves `x`, an increasing change of height keeps `y ↦ F₁(x, y)` increasing, and it carries the
  ends of `J` to the ends of `J'`.
* `TauCeti.IsMonotoneTwistMap.openStripFiberConj`: if moreover `F` is a monotone twist map, `φ`
  and `φ⁻¹` are `C¹` and `φ⁻¹` has positive derivative on `J'`, the conjugate is a monotone twist
  map: its twist is `∂F₁/∂y · (φ⁻¹)'(y') > 0`.

A decreasing change of height reverses the twist instead (Katok–Hasselblatt, *Introduction to the
Modern Theory of Dynamical Systems*, Section 9.2, for twist maps of the annulus); for the closed
strip this is `TauCeti.isTwistLift_stripFiberConj_iff`.
-/

public section

noncomputable section

open Set Filter Topology

namespace TauCeti

/-- The conjugate `Φ ∘ F ∘ Φ⁻¹` of a map `F` of the plane by the fibre map `Φ(x, y) = (x, φ(y))`,
for an open partial homeomorphism `φ` of `ℝ`: on the strip `ℝ × φ.target` it is
`(x, y') ↦ (F₁(x, φ⁻¹(y')), φ(F₂(x, φ⁻¹(y'))))`. -/
def openStripFiberConj (φ : OpenPartialHomeomorph ℝ ℝ)
    (F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  ((OpenPartialHomeomorph.refl ℝ).prod φ).symm.trans
    (F.trans ((OpenPartialHomeomorph.refl ℝ).prod φ))

variable {ℓ : ℝ} {φ : OpenPartialHomeomorph ℝ ℝ} {F : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)}

@[simp]
theorem openStripFiberConj_apply (p : ℝ × ℝ) :
    openStripFiberConj φ F p = ((F (p.1, φ.symm p.2)).1, φ (F (p.1, φ.symm p.2)).2) :=
  (rfl)

@[simp]
theorem openStripFiberConj_symm_apply (p : ℝ × ℝ) :
    (openStripFiberConj φ F).symm p =
      ((F.symm (p.1, φ.symm p.2)).1, φ (F.symm (p.1, φ.symm p.2)).2) :=
  (rfl)

/-- If `F` maps the strip `ℝ × φ.source` onto itself, the conjugate is defined on the strip
`ℝ × φ.target`. -/
theorem openStripFiberConj_source (hs : F.source = univ ×ˢ φ.source)
    (ht : F.target = univ ×ˢ φ.source) :
    (openStripFiberConj φ F).source = univ ×ˢ φ.target := by
  ext ⟨x, y⟩
  simp only [openStripFiberConj, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, OpenPartialHomeomorph.prod_source,
    OpenPartialHomeomorph.refl_source, mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and,
    OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, hs]
  refine ⟨fun h => h.1, fun hy => ⟨hy, φ.map_target hy, ?_⟩⟩
  have h := F.map_source (hs ▸ ⟨mem_univ x, φ.map_target hy⟩ : (x, φ.symm y) ∈ F.source)
  rw [ht] at h
  exact h.2

/-- If `F` maps the strip `ℝ × φ.source` onto itself, the conjugate maps the strip
`ℝ × φ.target` onto itself. -/
theorem openStripFiberConj_target (hs : F.source = univ ×ˢ φ.source)
    (ht : F.target = univ ×ˢ φ.source) :
    (openStripFiberConj φ F).target = univ ×ˢ φ.target := by
  ext ⟨x, y⟩
  simp only [openStripFiberConj, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.prod_target,
    OpenPartialHomeomorph.refl_target, mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and,
    OpenPartialHomeomorph.prod_symm, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_eq, ht]
  refine ⟨fun h => h.1.1, fun hy => ⟨⟨hy, φ.map_target hy⟩, ?_⟩⟩
  have h := F.map_target (ht ▸ ⟨mem_univ x, φ.map_target hy⟩ : (x, φ.symm y) ∈ F.target)
  rw [hs] at h
  exact h.2

/-- The inverse of a strictly increasing open partial homeomorphism of `ℝ` is strictly
increasing on its target. -/
theorem _root_.StrictMonoOn.symm_openPartialHomeomorph (hφ : StrictMonoOn φ φ.source) :
    StrictMonoOn φ.symm φ.target := by
  intro a ha b hb hab
  by_contra h
  rw [not_lt] at h
  have := hφ.monotoneOn (φ.map_target hb) (φ.map_target ha) h
  rw [φ.right_inv ha, φ.right_inv hb] at this
  exact (lt_irrefl _ (hab.trans_le this))

namespace IsOpenStripTwistLift

/-- **An increasing change of height keeps a twist lift.** If `F` is a positive twist lift of the
open strip `ℝ × J`, `J = φ.source`, and `φ` is strictly increasing on `J`, then the conjugate of
`F` by `(x, y) ↦ (x, φ(y))` is a positive twist lift of the open strip `ℝ × φ.target`. -/
theorem openStripFiberConj (hF : IsOpenStripTwistLift ℓ φ.source F)
    (hφ : StrictMonoOn φ φ.source) :
    IsOpenStripTwistLift ℓ φ.target (TauCeti.openStripFiberConj φ F) := by
  have hφs := hφ.symm_openPartialHomeomorph
  have hmaps : ∀ x, ∀ y ∈ φ.source, (F (x, y)).2 ∈ φ.source := fun x y hy => by
    have h := F.map_source (hF.source_eq ▸ ⟨mem_univ x, hy⟩ : (x, y) ∈ F.source)
    rw [hF.target_eq] at h
    exact h.2
  refine
    { period_pos := hF.period_pos
      nonempty := φ.image_source_eq_target ▸ hF.nonempty.image φ
      isOpen := φ.open_target
      ordConnected := ?_
      source_eq := openStripFiberConj_source hF.source_eq hF.target_eq
      target_eq := openStripFiberConj_target hF.source_eq hF.target_eq
      apply_add_period := fun x y hy => ?_
      strictMonoOn_fst := fun x y₁ hy₁ y₂ hy₂ hlt => ?_
      lower_end := fun c hc => ?_
      upper_end := fun c hc => ?_ }
  · rw [← φ.image_source_eq_target, ← isPreconnected_iff_ordConnected]
    exact hF.ordConnected.isPreconnected.image φ φ.continuousOn
  · simp [hF.apply_add_period x (φ.symm y) (φ.map_target hy)]
  · simp only [openStripFiberConj_apply]
    exact hF.strictMonoOn_fst x (φ.map_target hy₁) (φ.map_target hy₂) (hφs hy₁ hy₂ hlt)
  · obtain ⟨d, hd, h⟩ := hF.lower_end (φ.symm c) (φ.map_target hc)
    refine ⟨φ d, φ.map_source hd, fun x y hy hyd => ?_⟩
    have hy' : φ.symm y < d := by
      rw [← hφ.lt_iff_lt (φ.map_target hy) hd, φ.right_inv hy]
      exact hyd
    have h₁ := h x (φ.symm y) (φ.map_target hy) hy'
    rw [openStripFiberConj_apply, ← φ.right_inv hc]
    exact hφ (hmaps x _ (φ.map_target hy)) (φ.map_target hc) h₁
  · obtain ⟨d, hd, h⟩ := hF.upper_end (φ.symm c) (φ.map_target hc)
    refine ⟨φ d, φ.map_source hd, fun x y hy hyd => ?_⟩
    have hy' : d < φ.symm y := by
      rw [← hφ.lt_iff_lt hd (φ.map_target hy), φ.right_inv hy]
      exact hyd
    have h₁ := h x (φ.symm y) (φ.map_target hy) hy'
    rw [openStripFiberConj_apply, ← φ.right_inv hc]
    exact hφ (φ.map_target hc) (hmaps x _ (φ.map_target hy)) h₁

end IsOpenStripTwistLift

namespace IsMonotoneTwistMap

/-- **An increasing `C¹` change of height keeps a monotone twist map.** If `F` is a monotone twist
map of the open strip `ℝ × J`, `J = φ.source`, and `φ` is strictly increasing on `J`, with `φ` and
`φ⁻¹` of class `C¹` and `(φ⁻¹)' > 0` on `φ.target`, then the conjugate of `F` by
`(x, y) ↦ (x, φ(y))` is a monotone twist map of the open strip `ℝ × φ.target`, with twist
`∂F₁/∂y · (φ⁻¹)'`. -/
theorem openStripFiberConj (hF : IsMonotoneTwistMap ℓ φ.source F)
    (hφ : StrictMonoOn φ φ.source) (hφd : ContDiffOn ℝ 1 φ φ.source)
    (hφsd : ContDiffOn ℝ 1 φ.symm φ.target) (hderiv : ∀ y ∈ φ.target, 0 < deriv φ.symm y) :
    IsMonotoneTwistMap ℓ φ.target (TauCeti.openStripFiberConj φ F) := by
  have hT := hF.toIsOpenStripTwistLift.openStripFiberConj hφ
  have hin : MapsTo (fun p : ℝ × ℝ => (p.1, φ.symm p.2)) (univ ×ˢ φ.target)
      (univ ×ˢ φ.source) := fun p hp => ⟨mem_univ _, φ.map_target hp.2⟩
  have hinC : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => (p.1, φ.symm p.2)) (univ ×ˢ φ.target) :=
    contDiffOn_fst.prodMk (hφsd.comp contDiffOn_snd fun p hp => hp.2)
  have hF₁ : MapsTo F (univ ×ˢ φ.source) (univ ×ˢ φ.source) := fun p hp => by
    have h := F.map_source (hF.source_eq ▸ hp)
    rwa [hF.target_eq] at h
  have hF₂ : MapsTo F.symm (univ ×ˢ φ.source) (univ ×ˢ φ.source) := fun p hp => by
    have h := F.map_target (hF.target_eq ▸ hp)
    rwa [hF.source_eq] at h
  have hout : ∀ {G : ℝ × ℝ → ℝ × ℝ}, ContDiffOn ℝ 1 G (univ ×ˢ φ.source) →
      MapsTo G (univ ×ˢ φ.source) (univ ×ˢ φ.source) →
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ((G (p.1, φ.symm p.2)).1, φ (G (p.1, φ.symm p.2)).2))
        (univ ×ˢ φ.target) := fun {G} hG hGm => by
    have hc := hG.comp hinC hin
    exact (contDiffOn_fst.comp hc (mapsTo_univ _ _)).prodMk
      (hφd.comp (contDiffOn_snd.comp hc (mapsTo_univ _ _)) fun p hp => (hGm (hin hp)).2)
  have hGc : ContDiffOn ℝ 1 (TauCeti.openStripFiberConj φ F) (univ ×ˢ φ.target) :=
    (hout hF.contDiffOn hF₁).congr fun p _ => openStripFiberConj_apply p
  refine
    { toIsOpenStripTwistLift := hT
      contDiffOn := hGc
      contDiffOn_symm :=
        (hout hF.contDiffOn_symm hF₂).congr fun p _ => openStripFiberConj_symm_apply p
      fderiv_fst_pos := fun p hp => ?_ }
  obtain ⟨x, y⟩ := p
  have hy : y ∈ φ.target := hp.2
  have hq : (x, φ.symm y) ∈ univ ×ˢ φ.source := hin hp
  have hFd : DifferentiableAt ℝ F (x, φ.symm y) :=
    (hF.contDiffOn.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_univ.prod φ.open_source).mem_nhds hq)
  have hφsdy : DifferentiableAt ℝ φ.symm y :=
    (hφsd.differentiableOn one_ne_zero).differentiableAt (φ.open_target.mem_nhds hy)
  have hGd : DifferentiableAt ℝ (TauCeti.openStripFiberConj φ F) (x, y) :=
    (hGc.differentiableOn one_ne_zero).differentiableAt
      ((isOpen_univ.prod φ.open_target).mem_nhds hp)
  have h₁ := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt y
    (hGd.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_prodMk_right x y))
  have h₂ : HasDerivAt (fun t => (F (x, t)).1) (fderiv ℝ F (x, φ.symm y) (0, 1)).1
      (φ.symm y) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (φ.symm y)
      (hFd.hasFDerivAt.comp_hasDerivAt (φ.symm y) (hasDerivAt_prodMk_right x (φ.symm y)))
  have h₃ := (h₂.comp y hφsdy.hasDerivAt).congr_of_eventuallyEq
    (f₁ := ⇑(ContinuousLinearMap.fst ℝ ℝ ℝ) ∘ (⇑(TauCeti.openStripFiberConj φ F) ∘ Prod.mk x))
    (Eventually.of_forall fun t => by simp)
  have heq : (fderiv ℝ (TauCeti.openStripFiberConj φ F) (x, y) (0, 1)).1 = _ := h₁.unique h₃
  rw [heq]
  exact mul_pos (hF.fderiv_fst_pos _ hq) (hderiv y hy)

end IsMonotoneTwistMap

end TauCeti
