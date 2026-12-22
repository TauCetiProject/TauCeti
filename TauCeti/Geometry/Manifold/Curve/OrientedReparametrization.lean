/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Curve.Lift
public import TauCeti.Geometry.Manifold.PiecewisePath.Reparametrization
public import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.ChangeOfParameter
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Geometry.Manifold.LipschitzCurve
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Interval
import TauCeti.Order.Hom.Set
import TauCeti.Topology.Order.OpenInterval

/-!
# Oriented reparametrizations of curves

Two curves `γ` on an interval `s` and `δ` on an interval `t`, with values in any type, are *oriented
reparametrizations* of each other, `TauCeti.IsOrientedReparametrization γ s δ t`, when `γ = δ ∘ φ`
on `s` for an oriented change of parameter `φ` from `s` onto `t`: an increasing locally absolutely
continuous homeomorphism with positive derivative almost everywhere. No regularity of the curves is
involved. This is an equivalence relation, it restricts to subintervals, and it is preserved by maps
of the target.

The intervals can be open, half-open or closed, bounded or not. The limit of a curve at an end of
its parameter interval `s` is expressed by the filters `atTop` and `atBot` of the subtype `s`, so
limits are taken from within the parameter interval; for an open interval these are Mathlib's
one-sided neighbourhood filters at a finite endpoint (`map_coe_Ioo_atTop`), and the filters `atTop`
and `atBot` of `ℝ` at an infinite one. Endpoint limits are invariant under oriented
reparametrizations. Every nonempty open interval is the image of `(-1, 1)` under an increasing
smooth diffeomorphism, so for questions about endpoints one can assume that the parameter interval
is bounded.

Velocities transform by positive factors. For a set `C` of tangent vectors closed under
multiplication by positive scalars, such as the future-directed causal vectors of a Lorentzian
manifold, "the velocity exists and lies in `C` at almost every parameter" is therefore a property of
the reparametrization class.

## Main definitions

* `TauCeti.IsOrientedReparametrization γ s δ t`.

## Main results

* `TauCeti.IsOrientedReparametrization.symm` and `TauCeti.IsOrientedReparametrization.trans`.
* `TauCeti.IsOrientedReparametrization.restrict`: restriction to a subinterval.
* `TauCeti.IsOrientedReparametrization.tendsto_atTop_iff` and
  `TauCeti.IsOrientedReparametrization.tendsto_atBot_iff`: endpoint limits.
* `TauCeti.exists_contDiffOn_isOrientedChangeOfParameter_Ioo`: open intervals and `(-1, 1)`.
* `TauCeti.Manifold.IsPiecewiseC1Reparam.isOrientedChangeOfParameter`: piecewise `C¹` changes of
  parameter with positive one-sided derivatives are oriented changes of parameter.
* `TauCeti.IsOrientedChangeOfParameter.ae_curveVelocity_comp_eq_smul`: the chain rule.
* `TauCeti.IsOrientedReparametrization.ae_curveVelocityLift_mem_iff`: almost everywhere conditions
  on the velocity.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### The relation -/

section Relation

variable {X Y : Type*} {γ δ ε : ℝ → X} {φ : ℝ → ℝ} {s t u : Set ℝ}

/-- `γ` on `s` is an *oriented reparametrization* of `δ` on `t` if `γ = δ ∘ φ` on `s` for an
oriented change of parameter `φ` from the interval `s` onto `t`. -/
def IsOrientedReparametrization (γ : ℝ → X) (s : Set ℝ) (δ : ℝ → X) (t : Set ℝ) : Prop :=
  ∃ φ, IsOrientedChangeOfParameter φ s t ∧ EqOn γ (δ ∘ φ) s

/-- Unfolding of the definition of an oriented reparametrization. -/
theorem isOrientedReparametrization_iff :
    IsOrientedReparametrization γ s δ t ↔
      ∃ φ, IsOrientedChangeOfParameter φ s t ∧ EqOn γ (δ ∘ φ) s :=
  Iff.rfl

/-- Composition with an oriented change of parameter is an oriented reparametrization. -/
theorem IsOrientedChangeOfParameter.isOrientedReparametrization_comp
    (h : IsOrientedChangeOfParameter φ s t) (δ : ℝ → X) :
    IsOrientedReparametrization (δ ∘ φ) s δ t :=
  ⟨φ, h, eqOn_refl _ _⟩

namespace IsOrientedReparametrization

/-- A curve on an interval is an oriented reparametrization of itself. -/
protected theorem refl (hs : s.OrdConnected) (γ : ℝ → X) : IsOrientedReparametrization γ s γ s :=
  ⟨id, .id hs, eqOn_refl _ _⟩

/-- The relation of oriented reparametrization is symmetric. -/
protected theorem symm (h : IsOrientedReparametrization γ s δ t) :
    IsOrientedReparametrization δ t γ s := by
  obtain ⟨φ, hφ, heq⟩ := h
  obtain ⟨ψ, hψ, -, hr⟩ := hφ.exists_inverse
  refine ⟨ψ, hψ, fun y hy ↦ ?_⟩
  rw [Function.comp_apply, heq (hψ.mapsTo hy), Function.comp_apply, hr hy]

/-- The relation of oriented reparametrization is transitive. -/
protected theorem trans (h : IsOrientedReparametrization γ s δ t)
    (h' : IsOrientedReparametrization δ t ε u) : IsOrientedReparametrization γ s ε u := by
  obtain ⟨φ, hφ, heq⟩ := h
  obtain ⟨ψ, hψ, heq'⟩ := h'
  exact ⟨ψ ∘ φ, hψ.comp hφ, fun x hx ↦ (heq hx).trans (heq' (hφ.mapsTo hx))⟩

/-- Oriented reparametrizations have the same image. -/
theorem image_eq (h : IsOrientedReparametrization γ s δ t) : γ '' s = δ '' t := by
  obtain ⟨φ, hφ, heq⟩ := h
  rw [heq.image_eq, image_comp, hφ.image_eq]

/-- **Restriction.** An oriented reparametrization restricts to every subinterval of the first
parameter interval, with a corresponding subinterval of the second one. -/
theorem restrict (h : IsOrientedReparametrization γ s δ t) (hu : u.OrdConnected) (hus : u ⊆ s) :
    ∃ v ⊆ t, IsOrientedReparametrization γ u δ v := by
  obtain ⟨φ, hφ, heq⟩ := h
  exact ⟨φ '' u, (image_mono hus).trans hφ.image_eq.subset, φ, hφ.mono hu hus, heq.mono hus⟩

/-- Oriented reparametrizations are preserved by maps of the target. -/
theorem map (h : IsOrientedReparametrization γ s δ t) (f : X → Y) :
    IsOrientedReparametrization (f ∘ γ) s (f ∘ δ) t := by
  obtain ⟨φ, hφ, heq⟩ := h
  exact ⟨φ, hφ, fun _ hx ↦ congrArg f (heq hx)⟩

/-- On subtypes, a curve is the composition of an oriented reparametrization of it with the order
isomorphism induced by the change of parameter. -/
private theorem comp_orderIso_eq (hφ : IsOrientedChangeOfParameter φ s (φ '' s))
    (heq : EqOn γ (δ ∘ φ) s) :
    (fun x : s ↦ γ x) = (fun y : φ '' s ↦ δ y) ∘ hφ.strictMonoOn.orderIso φ s :=
  funext fun x ↦ by rw [Function.comp_apply, StrictMonoOn.orderIso_apply_coe]; exact heq x.property

/-- **Upper endpoint limits** are invariant under oriented reparametrization. The filter `atTop` on
a parameter interval without greatest element describes its upper end, finite or infinite. -/
theorem tendsto_atTop_iff (h : IsOrientedReparametrization γ s δ t) {l : Filter X} :
    Tendsto (fun x : s ↦ γ x) atTop l ↔ Tendsto (fun y : t ↦ δ y) atTop l := by
  obtain ⟨φ, hφ, heq⟩ := h
  obtain rfl := hφ.image_eq
  rw [comp_orderIso_eq hφ heq, ← tendsto_map'_iff, OrderIso.map_atTop]

/-- **Lower endpoint limits** are invariant under oriented reparametrization. The filter `atBot` on
a parameter interval without least element describes its lower end, finite or infinite. -/
theorem tendsto_atBot_iff (h : IsOrientedReparametrization γ s δ t) {l : Filter X} :
    Tendsto (fun x : s ↦ γ x) atBot l ↔ Tendsto (fun y : t ↦ δ y) atBot l := by
  obtain ⟨φ, hφ, heq⟩ := h
  obtain rfl := hφ.image_eq
  rw [comp_orderIso_eq hφ heq, ← tendsto_map'_iff, OrderIso.map_atBot]

end IsOrientedReparametrization

end Relation

/-! ### Open parameter intervals -/

/-- **Open parameter intervals.** Every nonempty open interval of `ℝ`, bounded or not, is the image
of the bounded interval `(-1, 1)` under a smooth oriented change of parameter with smooth
inverse. -/
theorem exists_contDiffOn_isOrientedChangeOfParameter_Ioo {s : Set ℝ} (hs : s.OrdConnected)
    (ho : IsOpen s) (hne : s.Nonempty) :
    ∃ φ ψ : ℝ → ℝ, IsOrientedChangeOfParameter φ (Ioo (-1) 1) s ∧
      IsOrientedChangeOfParameter ψ s (Ioo (-1) 1) ∧ ContDiffOn ℝ ∞ φ (Ioo (-1) 1) ∧
      ContDiffOn ℝ ∞ ψ s ∧ LeftInvOn ψ φ (Ioo (-1) 1) ∧ RightInvOn ψ φ s := by
  obtain ⟨a, b, hab, rfl⟩ := hs.exists_ereal_eq_of_isOpen ho hne
  obtain ⟨Φ, hsource, htarget, hmono⟩ := OpenInterval.exists_partialDiffeomorph_Ioo ∞ hab
  have h₁ : ContDiffOn ℝ ∞ Φ (Ioo (-1) 1) := hsource ▸ contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn
  have h₂ : ContDiffOn ℝ ∞ Φ.symm {x : ℝ | a < x ∧ (x : EReal) < b} :=
    htarget ▸ contMDiffOn_iff_contDiffOn.1 Φ.symm.contMDiffOn
  have hl : LeftInvOn Φ.symm Φ (Ioo (-1) 1) := hsource ▸ Φ.toPartialEquiv.leftInvOn
  have hr : RightInvOn Φ.symm Φ {x : ℝ | a < x ∧ (x : EReal) < b} :=
    htarget ▸ Φ.toPartialEquiv.rightInvOn
  have himage : Φ '' Ioo (-1) 1 = {x : ℝ | a < x ∧ (x : EReal) < b} := by
    rw [← hsource, ← htarget]
    exact Φ.toPartialEquiv.image_source_eq_target
  have hφ : IsOrientedChangeOfParameter Φ (Ioo (-1) 1) {x : ℝ | a < x ∧ (x : EReal) < b} := by
    have := IsOrientedChangeOfParameter.of_locallyLipschitzOn ordConnected_Ioo hmono
      ((h₁.of_le (by simp)).locallyLipschitzOn_of_isOpen isOpen_Ioo)
      (himage ▸ (h₂.of_le (by simp)).locallyLipschitzOn_of_isOpen ho) hl
    rwa [himage] at this
  exact ⟨Φ, Φ.symm, hφ, hφ.of_leftInvOn hl, h₁, h₂, hl, hr⟩

/-- Every curve on a nonempty open interval, bounded or not, has an oriented reparametrization on
`(-1, 1)`. -/
theorem exists_isOrientedReparametrization_Ioo {X : Type*} {s : Set ℝ} (hs : s.OrdConnected)
    (ho : IsOpen s) (hne : s.Nonempty) (γ : ℝ → X) :
    ∃ δ : ℝ → X, IsOrientedReparametrization δ (Ioo (-1) 1) γ s := by
  obtain ⟨φ, -, hφ, -⟩ := exists_contDiffOn_isOrientedChangeOfParameter_Ioo hs ho hne
  exact ⟨γ ∘ φ, hφ.isOrientedReparametrization_comp γ⟩

/-! ### Transport of velocities -/

section Velocity

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {γ δ : ℝ → M} {φ : ℝ → ℝ} {s t : Set ℝ}

/-- An increasing piecewise `C¹` change of parameter of `[c, d]` with positive one-sided derivatives
is an oriented change of parameter from `[c, d]` onto `[φ c, φ d]`. -/
theorem Manifold.IsPiecewiseC1Reparam.isOrientedChangeOfParameter {c d : ℝ}
    (h : IsPiecewiseC1Reparam φ c d) :
    IsOrientedChangeOfParameter φ (Icc c d) (Icc (φ c) (φ d)) where
  ordConnected := ordConnected_Icc
  strictMonoOn := h.strictMonoOn
  image_eq := h.bijOn.image_eq
  locallyAbsolutelyContinuousOn := (isLocallyLipschitzCurveOn_modelSpace_iff.1
    h.isPiecewiseContMDiffOn.isLocallyLipschitzCurveOn).locallyAbsolutelyContinuousOn
  ae_deriv_pos := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).1
      (h.isPiecewiseContMDiffOn.ae_mdifferentiableAt one_ne_zero)] with t hd ht
    replace hd := (hd ht).differentiableAt
    rcases ht.2.lt_or_eq with htd | rfl
    · rw [← hd.derivWithin (uniqueDiffWithinAt_Ici t)]
      exact h.derivWithin_Ici_pos t ⟨ht.1, htd⟩
    · rw [← hd.derivWithin (uniqueDiffWithinAt_Iic t)]
      exact h.derivWithin_Iic_pos t ⟨h.lt, le_rfl⟩

/-- **The chain rule** for an oriented change of parameter: if `δ` is differentiable at almost every
point of `t`, then `δ ∘ φ` is differentiable at almost every point of `s`, and there its velocity is
the velocity of `δ` multiplied by the positive number `φ'`. -/
theorem IsOrientedChangeOfParameter.ae_curveVelocity_comp (h : IsOrientedChangeOfParameter φ s t)
    (hδ : ∀ᵐ y, y ∈ t → MDifferentiableAt 𝓘(ℝ, ℝ) I δ y) :
    ∀ᵐ x, x ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I (δ ∘ φ) x ∧ 0 < deriv φ x ∧
      curveVelocity I (δ ∘ φ) x = deriv φ x • curveVelocity I δ (φ x) := by
  filter_upwards [h.ae_hasDerivAt, h.ae_comp hδ] with x hx hδx hxs
  exact ⟨(hδx hxs).comp x (hx hxs).1.differentiableAt.mdifferentiableAt, (hx hxs).2,
    curveVelocity_comp (hx hxs).1 (hδx hxs)⟩

/-- **The chain rule** for an oriented change of parameter `φ` and an arbitrary curve `δ`: the
velocity of `δ ∘ φ` at almost every `x` is the velocity of `δ` at `φ x` multiplied by `φ' x`. Where
`δ` is not differentiable at `φ x`, neither is `δ ∘ φ` at `x`, and both velocities are `0`. -/
theorem IsOrientedChangeOfParameter.ae_curveVelocity_comp_eq_smul
    (h : IsOrientedChangeOfParameter φ s t) (δ : ℝ → M) :
    ∀ᵐ x, x ∈ s → curveVelocity I (δ ∘ φ) x = deriv φ x • curveVelocity I δ (φ x) := by
  obtain ⟨ψ, hψ, hl, hr⟩ := h.exists_inverse
  filter_upwards [h.ae_hasDerivAt, h.ae_comp hψ.ae_hasDerivAt,
    h.ae_comp hψ.ordConnected.convex.ae_mem_interior] with x hx hψx hxi hxs
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℝ) I δ (φ x)
  · exact curveVelocity_comp (hx hxs).1 hd
  have hd' : ¬MDifferentiableAt 𝓘(ℝ, ℝ) I (δ ∘ φ) x := fun hcon ↦ by
    have hev : δ =ᶠ[𝓝 (φ x)] (δ ∘ φ) ∘ ψ := by
      filter_upwards [mem_interior_iff_mem_nhds.1 (hxi hxs)] with y hy
      rw [Function.comp_apply, Function.comp_apply, hr hy]
    refine hd (MDifferentiableAt.congr_of_eventuallyEq ?_ hev)
    exact MDifferentiableAt.comp (φ x) (by rwa [hl hxs])
      (hψx hxs).1.differentiableAt.mdifferentiableAt
  rw [curveVelocity_apply, curveVelocity_apply, mfderiv_zero_of_not_mdifferentiableAt hd,
    mfderiv_zero_of_not_mdifferentiableAt hd']
  exact (smul_zero _).symm

/-- One direction of `TauCeti.IsOrientedReparametrization.ae_curveVelocityLift_mem_iff`. -/
private theorem IsOrientedReparametrization.ae_curveVelocityLift_mem {C : Set (TangentBundle I M)}
    (hC : ∀ ⦃x : M⦄ ⦃v : TangentSpace I x⦄ ⦃c : ℝ⦄, 0 < c →
      (⟨x, v⟩ : TangentBundle I M) ∈ C → (⟨x, c • v⟩ : TangentBundle I M) ∈ C)
    (h : IsOrientedReparametrization γ s δ t)
    (hδ : ∀ᵐ y, y ∈ t → MDifferentiableAt 𝓘(ℝ, ℝ) I δ y ∧ curveVelocityLift I δ y ∈ C) :
    ∀ᵐ x, x ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ x ∧ curveVelocityLift I γ x ∈ C := by
  obtain ⟨φ, hφ, heq⟩ := h
  filter_upwards [hφ.ae_curveVelocity_comp (hδ.mono fun _ hy hyt ↦ (hy hyt).1), hφ.ae_comp hδ,
    hφ.ordConnected.convex.ae_mem_interior] with x hx hCx hxi hxs
  obtain ⟨hd, hpos, hv⟩ := hx hxs
  have hev : δ ∘ φ =ᶠ[𝓝 x] γ :=
    heq.symm.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.1 (hxi hxs))
  refine ⟨hd.congr_of_eventuallyEq hev.symm, ?_⟩
  have hlift : curveVelocityLift I γ x = curveVelocityLift I (δ ∘ φ) x := by
    rw [← curveVelocityLiftWithin_univ, ← curveVelocityLiftWithin_univ]
    exact (hev.symm.filter_mono nhdsWithin_le_nhds).curveVelocityLiftWithin_eq hev.symm.eq_of_nhds
  rw [hlift, curveVelocityLift_apply, hv]
  have := (hCx hxs).2
  rw [curveVelocityLift_apply] at this
  exact hC hpos this

/-- **Conditions on the velocity.** Let `C` be a set of tangent vectors closed under multiplication
by positive scalars. For oriented reparametrizations `γ` on `s` and `δ` on `t`, almost all
velocities of `γ` exist and lie in `C` iff this holds for `δ`. -/
theorem IsOrientedReparametrization.ae_curveVelocityLift_mem_iff {C : Set (TangentBundle I M)}
    (hC : ∀ ⦃x : M⦄ ⦃v : TangentSpace I x⦄ ⦃c : ℝ⦄, 0 < c →
      (⟨x, v⟩ : TangentBundle I M) ∈ C → (⟨x, c • v⟩ : TangentBundle I M) ∈ C)
    (h : IsOrientedReparametrization γ s δ t) :
    (∀ᵐ x, x ∈ s → MDifferentiableAt 𝓘(ℝ, ℝ) I γ x ∧ curveVelocityLift I γ x ∈ C) ↔
      ∀ᵐ y, y ∈ t → MDifferentiableAt 𝓘(ℝ, ℝ) I δ y ∧ curveVelocityLift I δ y ∈ C :=
  ⟨h.symm.ae_curveVelocityLift_mem hC, h.ae_curveVelocityLift_mem hC⟩

end Velocity

end TauCeti
