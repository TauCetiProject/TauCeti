/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.Riemannian.HodgeStar.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Integral
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# The `L²` pairing of differential forms on an oriented Riemannian manifold

On an oriented Riemannian manifold `M` of dimension `m`, the pointwise Gram inner product
`⟨α, β⟩` of real `k`-forms multiplied by the Riemannian volume form `vol` defines an integrated
`L²` pairing

`(α, β) ↦ ∫_M ⟨α, β⟩ vol = ∫_M α ∧ ⋆β`

through the oriented top-form integral `TauCeti.integralTopForm`.

This pairing is symmetric, homogeneous, and additive on smooth forms whenever either both summands
or the other argument are compactly supported. In positive dimension it is nonnegative for every
rough form and definite on compactly supported smooth forms: `∫_M |α|² vol = 0` holds if and only
if `α = 0`. In particular, a nonzero compactly supported smooth `k`-form `α` satisfies
`∫_M α ∧ ⋆α ≠ 0`, which yields the metric-free consequence that on an oriented T2 sigma-compact
manifold of positive dimension `m = k + l`, every nonzero compactly supported smooth `k`-form
pairs nontrivially with some smooth `l`-form
(`TauCeti.SmoothForm.exists_integralTopForm_wedge_ne_zero`).

## Main results

* `TauCeti.SmoothForm.hodgeStar_mem_compactlySupportedForms`: the Hodge star preserves compact
  support.
* `TauCeti.SmoothForm.integrableTopForm_inner_smul_riemannianVolumeForm`,
  `TauCeti.SmoothForm.integrableTopForm_mul_inner_smul_riemannianVolumeForm`: the top forms
  `⟨α, β⟩ vol` and `h ⟨α, β⟩ vol`, for a continuous function `h`, are integrable when `α` is
  compactly supported.
* `TauCeti.RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg`,
  `TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff`: the
  pairing is positive definite in positive dimension, `∫_M |α|² vol ≥ 0` with equality only for
  `α = 0` when `α` is smooth and compactly supported.
* `TauCeti.SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_pos`: the strict form,
  `∫_M |α|² vol > 0` for a nonzero compactly supported smooth form `α`.
* `TauCeti.RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm`,
  `TauCeti.SmoothForm.integralTopForm_inner_zero_left`,
  `TauCeti.SmoothForm.integralTopForm_inner_smul_left`,
  `TauCeti.SmoothForm.integralTopForm_inner_add_left`: symmetry and bilinearity of the pairing.
* `TauCeti.RoughForm.integralTopForm_inner_hodgeStar_smul_riemannianVolumeForm`: the Hodge star is
  an isometry for the pairing.
* `TauCeti.SmoothForm.integralTopForm_inner_add_add_self`,
  `TauCeti.SmoothForm.neg_add_le_two_mul_integralTopForm_inner`: expansion of `∫_M |α + β|² vol`
  and Young's inequality for compactly supported smooth forms.
* `TauCeti.SmoothForm.integralTopForm_wedge_hodgeStar_self_ne_zero`: `∫_M α ∧ ⋆α ≠ 0` for a
  nonzero compactly supported smooth form `α`.
* `TauCeti.SmoothForm.exists_integralTopForm_wedge_ne_zero`: the metric-free consequence, that a
  nonzero compactly supported smooth form on a T2 sigma-compact oriented manifold of positive
  dimension pairs nontrivially with some form of complementary degree.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, Graduate Texts in
  Mathematics 94, Springer (1983), §6.1–6.2.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace SmoothForm

section RoughPairing

variable {m k : ℕ}

/-- On a positively oriented tangent basis, the top form `|α|² vol` takes a nonnegative value. -/
private theorem inner_self_smul_riemannianVolumeForm_apply_nonneg
    (o : Manifold.Orientation I M (Fin m)) (α : RoughForm I M ℝ k) (x : M)
    (c : Module.Basis (Fin m) ℝ (TangentSpace I x))
    (hc : c.orientation = o.orientationAt x) :
    0 ≤ (alternatingFormInner (TangentSpace I x) k (α x) (α x) • riemannianVolumeForm o x) c := by
  let := o.fact_finrank_tangentSpace x
  rw [_root_.smul_apply, smul_eq_mul, riemannianVolumeForm_apply]
  exact mul_nonneg (alternatingFormInner_self_nonneg _)
    (Orientation.volumeForm_apply_pos_iff.2 hc).le

/-- **The `L²` pairing of forms is nonnegative**: on an oriented Riemannian manifold of positive
dimension, `0 ≤ ∫_M |α|² vol` for every form `α`, where `|α|²` is the pointwise inner product of
`α` with itself and `vol` the Riemannian volume form. -/
theorem _root_.TauCeti.RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg
    [NeZero m] (o : Manifold.Orientation I M (Fin m)) (α : RoughForm I M ℝ k) :
    0 ≤ integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (α x) •
      riemannianVolumeForm o x) :=
  integralTopForm_nonneg o (inner_self_smul_riemannianVolumeForm_apply_nonneg o α)

/-- The `L²` pairing vanishes when its first argument is zero: `∫_M ⟨0, β⟩ vol = 0`. -/
theorem integralTopForm_inner_zero_left (o : Manifold.Orientation I M (Fin m))
    (β : SmoothForm I M ℝ k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k
      ((0 : SmoothForm I M ℝ k).val x) (β.val x) • riemannianVolumeForm o x) = 0 := by
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.map_zero₂, zero_smul]
  exact integralTopForm_zero o

/-- The `L²` pairing of forms is homogeneous in its first argument,
`∫_M ⟨c α, β⟩ vol = c ∫_M ⟨α, β⟩ vol`. -/
theorem integralTopForm_inner_smul_left (o : Manifold.Orientation I M (Fin m)) (c : ℝ)
    (α β : SmoothForm I M ℝ k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k ((c • α).val x) (β.val x) •
      riemannianVolumeForm o x) =
      c * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
        riemannianVolumeForm o x) := by
  rw [← integralTopForm_smul]
  congr 1
  funext x
  rw [Submodule.coe_smul, Pi.smul_apply, LinearMap.map_smul₂, Pi.smul_apply, smul_eq_mul,
    mul_smul]

/-- The `L²` pairing of forms is symmetric: `∫_M ⟨α, β⟩ vol = ∫_M ⟨β, α⟩ vol`. -/
theorem _root_.TauCeti.RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm
    (o : Manifold.Orientation I M (Fin m)) (α β : RoughForm I M ℝ k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (β x) •
      riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β x) (α x) •
        riemannianVolumeForm o x) := by
  congr 1
  funext x
  rw [alternatingFormInner_comm]

/-- **The Hodge star is an isometry for the `L²` pairing**: `∫_M ⟨⋆α, ⋆β⟩ vol = ∫_M ⟨α, β⟩ vol`. -/
theorem _root_.TauCeti.RoughForm.integralTopForm_inner_hodgeStar_smul_riemannianVolumeForm {l : ℕ}
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (α β : RoughForm I M ℝ k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) l
      (RoughForm.hodgeStar o hkl α x) (RoughForm.hodgeStar o hkl β x) •
        riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α x) (β x) •
        riemannianVolumeForm o x) := by
  congr 1
  funext x
  let := o.fact_finrank_tangentSpace x
  rw [RoughForm.hodgeStar_apply, RoughForm.hodgeStar_apply,
    Orientation.alternatingFormInner_formHodgeStar]

end RoughPairing

section SmoothPairing

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

/-- The Hodge star of a compactly supported form is compactly supported. -/
theorem hodgeStar_mem_compactlySupportedForms (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) {β : SmoothForm I M ℝ k} (hβ : β ∈ compactlySupportedForms I M k) :
    hodgeStar o hkl β ∈ compactlySupportedForms I M l :=
  (mem_compactlySupportedForms I).2 (((mem_compactlySupportedForms I).1 hβ).of_isClosed_subset
    (_root_.isClosed_tsupport _) (by
      rw [coe_hodgeStar]
      exact RoughForm.tsupport_hodgeStar_subset o hkl β.val))

/-- The top form `h ⟨α, β⟩ vol` is integrable for a continuous function `h`, a compactly supported
smooth form `α` and a smooth form `β`, being supported in the support of `α`. -/
theorem integrableTopForm_mul_inner_smul_riemannianVolumeForm
    (o : Manifold.Orientation I M (Fin m)) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) (β : SmoothForm I M ℝ k) {h : M → ℝ}
    (hh : Continuous h) :
    IntegrableTopForm (fun x ↦
      (h x * alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x)) •
        riemannianVolumeForm o x) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hαβ : Continuous fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) :=
    (α.isSmoothForm.contMDiff_alternatingFormInner β.isSmoothForm).continuous
  refine (isSmoothForm_smul_riemannianVolumeForm o (f := fun x ↦
    h x * alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x))
    (hh.mul hαβ)).integrableTopForm ?_
      (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm))
  have hc := RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o α.val
    (fun x ↦ h x • β.val x) ((mem_compactlySupportedForms I).1 hα)
  simpa only [map_smul, smul_eq_mul] using hc

/-- The top form `⟨α, β⟩ vol` is integrable for a compactly supported smooth form `α` and a smooth
form `β`, being supported in the support of `α`. -/
theorem integrableTopForm_inner_smul_riemannianVolumeForm (o : Manifold.Orientation I M (Fin m))
    {α : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k) (β : SmoothForm I M ℝ k) :
    IntegrableTopForm (fun x ↦
      alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
        riemannianVolumeForm o x) := by
  simpa only [one_mul] using
    integrableTopForm_mul_inner_smul_riemannianVolumeForm o hα β (h := fun _ ↦ 1) continuous_const

/-- **The `L²` pairing of forms is definite**: on an oriented Riemannian manifold of positive
dimension `m = k + l`, a compactly supported smooth `k`-form `α` satisfies `∫_M |α|² vol = 0`
exactly when `α = 0`. -/
theorem integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
      riemannianVolumeForm o x) = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    obtain ⟨x, hx⟩ : ∃ x, α.val x ≠ 0 := by
      by_contra! h'
      exact hne (Subtype.ext (funext h'))
    -- A positively oriented orthonormal basis at `x`, on which `|α|² vol` is `|α x|² > 0`.
    let := o.fact_finrank_tangentSpace x
    let b := (o.orientationAt x).finOrthonormalBasis (NeZero.pos m) Fact.out
    have hb : b.toBasis.orientation = o.orientationAt x := by simp [b]
    refine (integralTopForm_pos o
      ((isSmoothForm_inner_smul_riemannianVolumeForm o hkl α α).of_le bot_le)
      (RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o α.val α.val
        ((mem_compactlySupportedForms I).mp hα))
      (inner_self_smul_riemannianVolumeForm_apply_nonneg o α.val) ⟨x, b.toBasis, hb, ?_⟩).ne' h
    rw [_root_.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis,
      riemannianVolumeForm_apply_orthonormal o x b hb, mul_one]
    exact (alternatingFormInner_self_nonneg _).lt_of_ne
      (Ne.symm (mt alternatingFormInner_self_eq_zero.1 hx))
  · subst h
    exact integralTopForm_inner_zero_left o 0

/-- **The `L²` pairing is positive definite**: on an oriented Riemannian manifold of positive
dimension `m = k + l`, a nonzero compactly supported smooth `k`-form `α` has `0 < ∫_M |α|² vol`. -/
theorem integralTopForm_inner_self_smul_riemannianVolumeForm_pos [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) (hα₀ : α ≠ 0) :
    0 < integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
      riemannianVolumeForm o x) :=
  (RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o α.val).lt_of_ne
    (Ne.symm (mt (integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl hα).mp
      hα₀))

/-- **A nonzero form pairs nontrivially with its Hodge star**: on an oriented Riemannian manifold
of positive dimension `m = k + l`, a nonzero compactly supported smooth `k`-form `α` satisfies
`∫_M α ∧ ⋆α = ∫_M |α|² vol ≠ 0`. -/
theorem integralTopForm_wedge_hodgeStar_self_ne_zero [NeZero m]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) (hα₀ : α ≠ 0) :
    integralTopForm o (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl
      (wedge α (hodgeStar o hkl α)) : RoughForm I M ℝ m) ≠ 0 := by
  rw [← inner_smul_riemannianVolumeForm_eq_wedge_hodgeStar]
  exact mt (integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff o hkl hα).mp hα₀

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- **The wedge pairing is nondegenerate**: on an oriented manifold of positive dimension
`m = k + l`, a nonzero compactly supported smooth `k`-form `α` pairs nontrivially with some smooth
form `β` of the complementary degree, `∫_M α ∧ β ≠ 0`. No metric enters the statement: `β` is the
Hodge star `⋆α` for an auxiliary Riemannian metric on `M`
(`TauCeti.SmoothForm.integralTopForm_wedge_hodgeStar_self_ne_zero`). -/
theorem exists_integralTopForm_wedge_ne_zero [NeZero m] [T2Space M] [SigmaCompactSpace M]
    (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m) {α : SmoothForm I M ℝ k}
    (hα : α ∈ compactlySupportedForms I M k) (hα₀ : α ≠ 0) :
    ∃ β : SmoothForm I M ℝ l, integralTopForm o
      (LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M ℝ q) hkl (wedge α β) :
        RoughForm I M ℝ m) ≠ 0 := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun y : M ↦ TangentSpace I y)
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun y : M ↦ TangentSpace I y) :=
    Bundle.instIsContMDiffRiemannianBundle g
  exact ⟨_, integralTopForm_wedge_hodgeStar_self_ne_zero o hkl hα hα₀⟩

/-- The `L²` pairing of forms is additive in its first argument,
`∫_M ⟨α + β, γ⟩ vol = ∫_M ⟨α, γ⟩ vol + ∫_M ⟨β, γ⟩ vol`, when `α` and `β` or `γ` are compactly
supported. -/
theorem integralTopForm_inner_add_left (o : Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β γ : SmoothForm I M ℝ k)
    (h : (α ∈ compactlySupportedForms I M k ∧ β ∈ compactlySupportedForms I M k) ∨
      γ ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k ((α + β).val x) (γ.val x) •
      riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (γ.val x) •
        riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β.val x) (γ.val x) •
        riemannianVolumeForm o x) := by
  -- Each top form `⟨φ, γ⟩ vol` is compactly supported, read through the symmetric pairing.
  have hc (φ : SmoothForm I M ℝ k) (hφ : φ ∈ compactlySupportedForms I M k ∨
      γ ∈ compactlySupportedForms I M k) :
      IsCompact (_root_.tsupport (α := E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x ↦ alternatingFormInner (TangentSpace I x) k (φ.val x) (γ.val x) •
          riemannianVolumeForm o x)) := by
    rcases hφ with hφ | hγ
    · exact RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o φ.val γ.val
        ((mem_compactlySupportedForms I).1 hφ)
    · have := RoughForm.isCompact_tsupport_inner_smul_riemannianVolumeForm o γ.val φ.val
        ((mem_compactlySupportedForms I).1 hγ)
      simp_rw [alternatingFormInner_comm (γ.val _)] at this
      exact this
  rw [← integralTopForm_add o ((isSmoothForm_inner_smul_riemannianVolumeForm o hkl α γ).of_le
      bot_le) ((isSmoothForm_inner_smul_riemannianVolumeForm o hkl β γ).of_le bot_le)
      (hc α (h.imp_left And.left)) (hc β (h.imp_left And.right))]
  congr 1
  funext x
  rw [Submodule.coe_add, Pi.add_apply, LinearMap.map_add₂, add_smul, Pi.add_apply]

/-- **The `L²` norm of a sum**: compactly supported smooth `k`-forms satisfy
`∫_M |α + β|² vol = ∫_M |α|² vol + 2 ∫_M ⟨α, β⟩ vol + ∫_M |β|² vol`. -/
theorem integralTopForm_inner_add_add_self (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) {α β : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k)
    (hβ : β ∈ compactlySupportedForms I M k) :
    integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k ((α + β).val x)
        ((α + β).val x) • riemannianVolumeForm o x) =
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
          riemannianVolumeForm o x) +
        2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x)
          (β.val x) • riemannianVolumeForm o x) +
        integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) •
          riemannianVolumeForm o x) := by
  rw [integralTopForm_inner_add_left o hkl α β (α + β) (.inl ⟨hα, hβ⟩),
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o α.val,
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o β.val,
    integralTopForm_inner_add_left o hkl α β α (.inl ⟨hα, hβ⟩),
    integralTopForm_inner_add_left o hkl α β β (.inl ⟨hα, hβ⟩),
    RoughForm.integralTopForm_inner_smul_riemannianVolumeForm_comm o β.val α.val]
  ring

/-- **Young's inequality for the `L²` pairing**: on an oriented Riemannian manifold of positive
dimension `m = k + l`, compactly supported smooth `k`-forms satisfy
`-(∫_M |α|² vol + ∫_M |β|² vol) ≤ 2 ∫_M ⟨α, β⟩ vol`, from `0 ≤ ∫_M |α + β|² vol`. -/
theorem neg_add_le_two_mul_integralTopForm_inner [NeZero m] (o : Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) {α β : SmoothForm I M ℝ k} (hα : α ∈ compactlySupportedForms I M k)
    (hβ : β ∈ compactlySupportedForms I M k) :
    -(integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (α.val x) •
        riemannianVolumeForm o x) +
      integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x) •
        riemannianVolumeForm o x)) ≤
      2 * integralTopForm o (fun x ↦ alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x) •
        riemannianVolumeForm o x) := by
  have hsq := RoughForm.integralTopForm_inner_self_smul_riemannianVolumeForm_nonneg o (α + β).val
  rw [integralTopForm_inner_add_add_self o hkl hα hβ] at hsq
  linarith

end SmoothPairing

end SmoothForm

end TauCeti
