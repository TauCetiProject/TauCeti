/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.Basic
import TauCeti.Analysis.Normed.Algebra.GroupAlgebra.ApproximateIdentity
import TauCeti.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Topology.Algebra.Module.Span

/-!
# Closed translation spans in the group algebra

Let `G` be a locally compact group with a left Haar measure inner regular on
sets of finite measure. For a family in `L¹(G)`, the closed span of all left
translates is the smallest closed left convolution ideal containing the family.
It is also the closed span of its left products by all of `L¹(G)`. Neither
commutativity nor a countability assumption on the group is needed.

This identifies the span in the family version of Wiener's approximation theorem
(Fulsche–Galke, *Quantum harmonic analysis on locally compact abelian groups*,
Theorem 6.10, p. 32) with a generated ideal. We take left translation to send
`f(y)` to `f(x⁻¹ * y)` almost everywhere.
-/

public section

open MeasureTheory Filter

namespace TauCeti.L1GroupAlgebra

variable {G 𝕜 : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}

local notation "A" => L1GroupAlgebra 𝕜 μ

section Bridge

variable [μ.IsMulLeftInvariant] [NormedField 𝕜]

/-- Passing between `L¹` classes and the group algebra identifies a.e. left
translates with the orbit under `leftTranslation`. -/
theorem image_toConv_setOf_ae_eq_leftTranslation (F : Set (Lp 𝕜 1 μ)) :
    toConv '' {g : Lp 𝕜 1 μ | ∃ f ∈ F, ∃ x : G, ∀ᵐ y ∂μ, g y = f (x⁻¹ * y)} =
      {u : A | ∃ f ∈ toConv '' F, ∃ x : G, u = leftTranslation 𝕜 μ x f} := by
  ext u
  constructor
  · rintro ⟨g, ⟨f, hf, x, hx⟩, rfl⟩
    refine ⟨toConv f, ⟨f, hf, rfl⟩, x, ofConv_injective ?_⟩
    rw [ofConv_toConv, ofConv_leftTranslation, ofConv_toConv]
    exact Lp.ext (EventuallyEq.trans hx (Lp.coeFn_leftTranslation x f).symm)
  · rintro ⟨_, ⟨f, hf, rfl⟩, x, rfl⟩
    exact ⟨_, ⟨f, hf, x, coeFn_ofConv_leftTranslation x (toConv f)⟩, toConv_ofConv _⟩

/-- The span of a.e. translates is dense in `L¹` exactly when the corresponding
closed translation span is the entire group algebra. -/
theorem dense_span_ae_eq_leftTranslation_iff (F : Set (Lp 𝕜 1 μ)) :
    Dense (Submodule.span 𝕜 {g : Lp 𝕜 1 μ | ∃ f ∈ F, ∃ x : G,
      ∀ᵐ y ∂μ, g y = f (x⁻¹ * y)} : Set (Lp 𝕜 1 μ)) ↔
    (Submodule.span 𝕜 {u : A | ∃ f ∈ toConv '' F, ∃ x : G,
      u = leftTranslation 𝕜 μ x f}).topologicalClosure = ⊤ := by
  let e := (linearIsometryEquiv 𝕜 𝕜 μ).symm
  have he : (e.toLinearEquiv.toLinearMap : Lp 𝕜 1 μ → A) = toConv := by
    funext f
    exact linearIsometryEquiv_symm_apply f
  rw [← e.toHomeomorph.isDenseEmbedding.dense_image]
  rw [e.coe_toHomeomorph, ← e.coe_toLinearEquiv, ← e.toLinearEquiv.coe_toLinearMap,
    ← Submodule.map_coe]
  rw [Submodule.map_span, he,
    image_toConv_setOf_ae_eq_leftTranslation, Submodule.dense_iff_topologicalClosure_eq_top]

end Bridge

section LeftInvariant

variable [NontriviallyNormedField 𝕜] [NormedSpace ℝ 𝕜]
  [μ.IsMulLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

/-- Left convolution is a Bochner integral of weighted left translates. -/
theorem mul_eq_integral_leftTranslation (h f : A) :
    h * f = ∫ x, h.ofConv x • leftTranslation 𝕜 μ x f ∂μ := by
  apply ofConv_injective
  have hcomm := (linearIsometryEquiv ℝ 𝕜 μ).toContinuousLinearEquiv.integral_comp_comm
    (μ := μ) fun x ↦ h.ofConv x • leftTranslation 𝕜 μ x f
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv, linearIsometryEquiv_apply,
    ofConv_smul, ofConv_leftTranslation] at hcomm
  rw [ofConv_mul, Lp.convolutionL_apply, hcomm]

end LeftInvariant

variable [RCLike 𝕜] [LocallyCompactSpace G] [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop]

/-- A closed subspace contains every left translate of `f` if and only if it contains every
left multiple of `f`. -/
theorem forall_leftTranslation_mem_iff_forall_mul_mem (f : A) {J : Submodule 𝕜 A}
    (hJ : IsClosed (J : Set A)) :
    (∀ x : G, leftTranslation 𝕜 μ x f ∈ J) ↔ ∀ h : A, h * f ∈ J := by
  constructor
  · intro htrans h
    rw [mul_eq_integral_leftTranslation]
    exact integral_mem_of_isClosed hJ (.of_forall fun x ↦ J.smul_mem _ (htrans x))
  · intro hmul x
    have hlim := ((leftTranslation 𝕜 μ x).continuous.tendsto f).comp
      (tendsto_approximateIdentity_mul f)
    apply hJ.mem_of_tendsto hlim
    exact Eventually.of_forall fun U ↦ by
      rw [Function.comp_apply, leftTranslation_mul]
      exact hmul _

/-- The closed span of all left translates of a family equals the closed span of
its convolutions with arbitrary `L¹` kernels on the left. -/
theorem topologicalClosure_span_leftTranslation_eq_topologicalClosure_span_mul (F : Set A) :
    (Submodule.span 𝕜 {u : A | ∃ f ∈ F, ∃ x : G,
      u = leftTranslation 𝕜 μ x f}).topologicalClosure =
      (Submodule.span 𝕜 {u : A | ∃ f ∈ F, ∃ h : A, u = h * f}).topologicalClosure := by
  apply le_antisymm <;>
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
  · rintro _ ⟨f, hf, x, rfl⟩
    apply (forall_leftTranslation_mem_iff_forall_mul_mem f
      (Submodule.isClosed_topologicalClosure _)).mpr _ x
    exact fun h ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, h, rfl⟩)
  · rintro _ ⟨f, hf, h, rfl⟩
    apply (forall_leftTranslation_mem_iff_forall_mul_mem f
      (Submodule.isClosed_topologicalClosure _)).mp _ h
    exact fun x ↦ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, x, rfl⟩)

/-- The closed span of left translates is the closed left ideal generated by the family. -/
theorem isLeast_topologicalClosure_span_leftTranslation (F : Set A) :
    IsLeast {J : Submodule 𝕜 A | IsClosed (J : Set A) ∧ F ⊆ J ∧
      ∀ a b : A, b ∈ J → a * b ∈ J}
      (Submodule.span 𝕜 {u : A | ∃ f ∈ F, ∃ x : G,
        u = leftTranslation 𝕜 μ x f}).topologicalClosure := by
  refine ⟨⟨Submodule.isClosed_topologicalClosure _, ?_, ?_⟩, ?_⟩
  · intro f hf
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, 1, by simp⟩)
  · intro a b hb
    apply (forall_leftTranslation_mem_iff_forall_mul_mem b
      (Submodule.isClosed_topologicalClosure _)).mp _ a
    intro x
    refine (leftTranslation 𝕜 μ x).continuous.apply_mem_of_mem_topologicalClosure_span
      (Submodule.isClosed_topologicalClosure _) ?_ hb
    rintro _ ⟨f, hf, y, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hf, x * y, by simp⟩)
  · rintro J ⟨hJ, hF, hmul⟩
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) hJ
    rintro _ ⟨f, hf, x, rfl⟩
    exact (forall_leftTranslation_mem_iff_forall_mul_mem f hJ).mpr (fun h ↦ hmul h f (hF hf)) x

end TauCeti.L1GroupAlgebra
