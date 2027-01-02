/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Basic
public import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.Analysis.Sobolev.Strip.Frame

/-!
# Spaces of sections invariant under cutoffs in `s`

Multiplying a section `ξ : ℝ × ℝ → V` by a function `β(s)` of the first coordinate acts on its
jet `(ξ, ∂s ξ, ∂t ξ)` through the coefficient field `TauCeti.StripSobolev.cutoffCoeff`,
`(ξ, ξ_s, ξ_t) ↦ (β ξ, β ξ_s + β' ξ, β ξ_t)`. Cutting sections off along a long neck, and
splicing two of them together, is how the linear gluing of first-order operators over the strip
and over the cylinder proceeds, so the Sobolev spaces `jetClosure p S` used there have to be
invariant under these multiplications.

A space `S` of sections is **invariant under cutoffs** (`TauCeti.StripSobolev.IsCutoffInvariant`)
when `z ↦ β z.1 • ξ z` lies in `S` for every `ξ ∈ S` and every `C²` function `β`. Then:

* on the `Lᵖ` jet of an element `ξ` of `S`, the operator of `cutoffCoeff V β` is the `Lᵖ` jet of
  the product `β ξ`, for `β` and `β'` bounded
  (`TauCeti.StripSobolev.jetOperator_cutoffCoeff_jetLp`);
* so this operator maps the closure `jetClosure p S` into itself
  (`TauCeti.StripSobolev.jetOperator_cutoffCoeff_mem_jetClosure`), which gives the bounded
  operator `TauCeti.StripSobolev.cutoffL` of multiplication by `β(s)` on `jetClosure p S`, of norm
  at most `2 B` when `|β| ≤ B` and `|β'| ≤ B` (`TauCeti.StripSobolev.norm_cutoffL_apply_le`);
* two cutoffs with `γ₁ + γ₂ = 1` add up to the identity
  (`TauCeti.StripSobolev.cutoffL_add_cutoffL`), two cutoffs with `β γ = γ` compose to the second
  (`TauCeti.StripSobolev.cutoffL_cutoffL`), and a cutoff locally equal to a constant `b` on a
  set acts there as multiplication by `b`
  (`TauCeti.StripSobolev.indicatorMultiplication_cutoffL`).

The test sections of the strip with boundary conditions in two subspaces `F₀` and `F₁` are
invariant under cutoffs, since multiplying by the scalar `β(s)` preserves the boundary conditions
(`TauCeti.StripSobolev.smul_fst_mem_testSection`), so `cutoffL` acts on
`W^{1,p}_F(ℝ × [0, 1], V)` (`TauCeti.StripSobolev.W1p F₀ F₁ p`). So are the test sections of the
cylinder, since it preserves periodicity in `t`
(`TauCeti.CylinderSobolev.smul_fst_mem_testSection`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A space `S` of maps `ξ : ℝ × ℝ → V` that is invariant under multiplication by `C²` functions
of the first coordinate, `ξ ↦ β(s) ξ`. The operator of `TauCeti.StripSobolev.cutoffCoeff V β`,
which multiplies jets by `β(s)`, then maps `jetClosure p S` into itself when `β` and `β'` are
bounded (`TauCeti.StripSobolev.jetOperator_cutoffCoeff_mem_jetClosure`). -/
class IsCutoffInvariant (S : Submodule ℝ (ℝ × ℝ → V)) : Prop where
  /-- The product `β(s) ξ` of an element `ξ` of `S` with a `C²` function `β` lies in `S`. -/
  smul_fst_mem : ∀ ξ ∈ S, ∀ β : ℝ → ℝ, ContDiff ℝ 2 β → (fun z ↦ β z.1 • ξ z) ∈ S

section JetClosure

variable {p : ℝ≥0∞} {S : Submodule ℝ (ℝ × ℝ → V)} [HasLpJets p S] [IsCutoffInvariant S]
  {β : ℝ → ℝ} {B : ℝ}

variable (p) in
/-- On the `Lᵖ` jet of an element `ξ` of `S`, multiplication by a `C²` function `β(s)` with `β` and
`β'` bounded gives the `Lᵖ` jet of the product `β(s) ξ`. -/
theorem jetOperator_cutoffCoeff_jetLp [Fact (1 ≤ p)] (hβ : ContDiff ℝ 2 β)
    (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) (ξ : S) :
    jetOperator p stripMeasure (cutoffCoeff V β) (jetLp p S ξ) =
      jetLp p S ⟨_, IsCutoffInvariant.smul_fst_mem _ ξ.property β hβ⟩ := by
  have hβd : Differentiable ℝ β := hβ.differentiable (by norm_num)
  have hξd : Differentiable ℝ (ξ : ℝ × ℝ → V) := HasLpJets.differentiable p _ ξ.property
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (jetLp p S ξ), coeFn_jetLp p ξ,
    coeFn_jetLp p (S := S) ⟨_, IsCutoffInvariant.smul_fst_mem _ ξ.property β hβ⟩]
    with z h₁ h₂ h₃
  rw [h₁, h₂, h₃, cutoffCoeff_eq_frameJetCoeff (hβd z.1)]
  exact (jet_frame_eq_frameJetCoeff (((hβd.comp differentiable_fst).smul_const
    (ContinuousLinearMap.id ℝ V)) z) (hξd z)).symm

variable [Fact (1 ≤ p)]

/-- **Cutoffs preserve `jetClosure p S`.** For a space `S` invariant under cutoffs and a `C²`
function `β` with `β` and `β'` bounded, the operator of the coefficient field `cutoffCoeff V β`,
which multiplies a section by `β(s)`, maps `jetClosure p S` into itself. -/
theorem jetOperator_cutoffCoeff_mem_jetClosure (hβ : ContDiff ℝ 2 β) (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) {f : Lp (V × V × V) p stripMeasure}
    (hf : f ∈ jetClosure p S) :
    jetOperator p stripMeasure (cutoffCoeff V β) f ∈ jetClosure p S := by
  refine jetClosure_subset_of_isClosed
    (s := jetOperator p stripMeasure (cutoffCoeff V β) ⁻¹'
      (jetClosure p S : Set (Lp (V × V × V) p stripMeasure)))
    ((isClosed_jetClosure p S).preimage (jetOperator p stripMeasure _).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  rw [mem_preimage, SetLike.mem_coe, jetOperator_cutoffCoeff_jetLp p hβ hβB hβ'B ξ]
  exact jetLp_mem_jetClosure _

variable (p) in
/-- Multiplication by a `C²` function `β(s)` with `β` and `β'` bounded, as an operator on
`jetClosure p S`: the operator of the coefficient field `cutoffCoeff V β`, restricted to
`jetClosure p S` (`TauCeti.StripSobolev.coe_cutoffL`). -/
def cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) : jetClosure p S →L[ℝ] jetClosure p S :=
  ((jetOperator p stripMeasure (cutoffCoeff V β)).comp (jetClosure p S).subtypeL).codRestrict
    (jetClosure p S) fun x ↦ jetOperator_cutoffCoeff_mem_jetClosure hβ hβB hβ'B x.property

/-- As an `Lᵖ` jet, `cutoffL` is the operator of the coefficient field `cutoffCoeff V β`. -/
@[simp]
theorem coe_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : jetClosure p S) :
    (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =
      jetOperator p stripMeasure (cutoffCoeff V β) (x : Lp (V × V × V) p stripMeasure) :=
  (rfl)

/-- Almost everywhere on the strip, the jet of `cutoffL x` is the jet of `β(s) x`, namely
`cutoffCoeff V β z` applied to the jet of `x`. -/
theorem coeFn_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : jetClosure p S) :
    (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =ᵐ[stripMeasure]
      fun z ↦ cutoffCoeff V β z ((x : Lp (V × V × V) p stripMeasure) z) := by
  rw [coe_cutoffL]
  exact coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B) _

/-- The cutoff operator does not depend on the bound used to define it. -/
theorem cutoffL_congr {β : ℝ → ℝ} (hβ hβ' : ContDiff ℝ 2 β) {B B' : ℝ}
    (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) (hβB' : ∀ s, |β s| ≤ B')
    (hβ'B' : ∀ s, |deriv β s| ≤ B') :
    cutoffL (S := S) p hβ hβB hβ'B = cutoffL p hβ' hβB' hβ'B' :=
  ContinuousLinearMap.ext fun x ↦ Subtype.ext (by rw [coe_cutoffL, coe_cutoffL])

/-- Multiplication by `β(s)` with `|β| ≤ B` and `|β'| ≤ B` has norm at most `2 B` on
`jetClosure p S`. -/
theorem norm_cutoffL_apply_le {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) {B : ℝ} (hβB : ∀ s, |β s| ≤ B)
    (hβ'B : ∀ s, |deriv β s| ≤ B) (x : jetClosure p S) :
    ‖cutoffL p hβ hβB hβ'B x‖ ≤ (B + B) * ‖x‖ := by
  have hb : ∀ᵐ z ∂stripMeasure, ‖cutoffCoeff V β z‖ ≤ B + B :=
    ae_of_all _ fun z ↦ (norm_cutoffCoeff_le β z).trans (add_le_add (hβB _) (hβ'B _))
  have h := norm_jetOperator_apply_le hb (x : Lp (V × V × V) p stripMeasure)
  rw [← Submodule.norm_coe, coe_cutoffL, ← Submodule.norm_coe x]
  exact h

/-- Two cutoff operators on `jetClosure p S` with `γ₁ + γ₂ = 1` add up to the identity. -/
theorem cutoffL_add_cutoffL {γ₁ γ₂ : ℝ → ℝ} {B₁ B₂ : ℝ} (hγ₁ : ContDiff ℝ 2 γ₁)
    (hγ₁B : ∀ s, |γ₁ s| ≤ B₁) (hγ₁'B : ∀ s, |deriv γ₁ s| ≤ B₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₂B : ∀ s, |γ₂ s| ≤ B₂) (hγ₂'B : ∀ s, |deriv γ₂ s| ≤ B₂) (h : γ₁ + γ₂ = 1)
    (x : jetClosure p S) :
    cutoffL p hγ₁ hγ₁B hγ₁'B x + cutoffL p hγ₂ hγ₂B hγ₂'B x = x := by
  refine Subtype.ext (Lp.ext ?_)
  rw [Submodule.coe_add, coe_cutoffL, coe_cutoffL]
  filter_upwards [Lp.coeFn_add
      (jetOperator p stripMeasure (cutoffCoeff V γ₁) (x : Lp (V × V × V) p stripMeasure))
      (jetOperator p stripMeasure (cutoffCoeff V γ₂) (x : Lp (V × V × V) p stripMeasure)),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ₁.of_le one_le_two) hγ₁B hγ₁'B)
      (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ₂.of_le one_le_two) hγ₂B hγ₂'B)
      (x : Lp (V × V × V) p stripMeasure)]
    with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, ← add_apply, cutoffCoeff_add_cutoffCoeff
    (hγ₁.differentiable (by norm_num) _) (hγ₂.differentiable (by norm_num) _), h, cutoffCoeff_one,
    ContinuousLinearMap.id_apply]

/-- **Composition of cutoffs.** Composing two cutoff operators on `jetClosure p S` with `β γ = γ`,
for instance with `β = 1` on the support of `γ`, gives the second one. -/
theorem cutoffL_cutoffL {β γ : ℝ → ℝ} {B₁ B₂ : ℝ} (hβ : ContDiff ℝ 2 β)
    (hβB : ∀ s, |β s| ≤ B₁) (hβ'B : ∀ s, |deriv β s| ≤ B₁) (hγ : ContDiff ℝ 2 γ)
    (hγB : ∀ s, |γ s| ≤ B₂) (hγ'B : ∀ s, |deriv γ s| ≤ B₂) (h : β * γ = γ)
    (x : jetClosure p S) :
    cutoffL p hβ hβB hβ'B (cutoffL p hγ hγB hγ'B x) = cutoffL p hγ hγB hγ'B x := by
  refine Subtype.ext (Lp.ext ?_)
  rw [coe_cutoffL, coe_cutoffL]
  filter_upwards [coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (jetOperator p stripMeasure (cutoffCoeff V γ) (x : Lp (V × V × V) p stripMeasure)),
    coeFn_jetOperator (memLp_cutoffCoeff (hγ.of_le one_le_two) hγB hγ'B)
      (x : Lp (V × V × V) p stripMeasure)]
    with z h₁ h₂
  rw [h₁, h₂, ← ContinuousLinearMap.comp_apply, cutoffCoeff_comp_cutoffCoeff
    (hβ.differentiable (by norm_num) _) (hγ.differentiable (by norm_num) _), h]

/-- Multiplying by a cutoff `β(s)` that is locally constant, equal to `b`, on the first
coordinates of a measurable set `A` is multiplication by `b` on `A`. -/
theorem indicatorMultiplication_cutoffL {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    {B : ℝ} (hβB : ∀ s, |β s| ≤ B) (hβ'B : ∀ s, |deriv β s| ≤ B) {A : Set (ℝ × ℝ)}
    (hA : MeasurableSet A) {b : ℝ} (h : ∀ z ∈ A, β =ᶠ[𝓝 z.1] fun _ ↦ b) (x : jetClosure p S) :
    Lp.indicatorMultiplication ℝ p hA
        (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure) =
      b • Lp.indicatorMultiplication ℝ p hA (x : Lp (V × V × V) p stripMeasure) := by
  refine Lp.ext ?_
  filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA
      (cutoffL p hβ hβB hβ'B x : Lp (V × V × V) p stripMeasure),
    Lp.coeFn_smul b (Lp.indicatorMultiplication ℝ p hA
      (x : Lp (V × V × V) p stripMeasure)),
    Lp.indicatorMultiplication_ae (𝕜 := ℝ) hA (x : Lp (V × V × V) p stripMeasure),
    coeFn_jetOperator (memLp_cutoffCoeff (hβ.of_le one_le_two) hβB hβ'B)
      (x : Lp (V × V × V) p stripMeasure)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz, indicator_of_mem hz, coe_cutoffL, h₄,
      cutoffCoeff_of_eventuallyEq (h z hz), smul_apply,
      ContinuousLinearMap.id_apply]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, smul_zero]

end JetClosure

/-! ### The test sections of the strip -/

variable {F₀ F₁ : Submodule ℝ V} {ξ : ℝ × ℝ → V}

/-- The product `β(s) ξ` of a test section of the strip with a `C²` function `β` is a test
section, with the same boundary conditions. -/
theorem smul_fst_mem_testSection (hξ : ξ ∈ testSection F₀ F₁) {β : ℝ → ℝ} (hβ : ContDiff ℝ 2 β) :
    (fun z ↦ β z.1 • ξ z) ∈ testSection F₀ F₁ := by
  obtain ⟨h2, h0, h1, R, hR⟩ := mem_testSection_iff.1 hξ
  exact mem_testSection_iff.2 ⟨(hβ.comp contDiff_fst).smul h2, fun s ↦ F₀.smul_mem _ (h0 s),
    fun s ↦ F₁.smul_mem _ (h1 s), R, fun s t hs ↦ by simp [hR s t hs]⟩

/-- The test sections of the strip with boundary conditions are invariant under cutoffs in `s`,
so cutoffs act on `W1p F₀ F₁ p` (`TauCeti.StripSobolev.jetOperator_cutoffCoeff_mem_jetClosure`). -/
instance : IsCutoffInvariant (testSection F₀ F₁) :=
  ⟨fun _ hξ _ hβ ↦ smul_fst_mem_testSection hξ hβ⟩

end TauCeti.StripSobolev
