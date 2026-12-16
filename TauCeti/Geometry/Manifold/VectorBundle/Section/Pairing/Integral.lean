/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.ContMDiffMap.FundamentalLemma
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Integrals of fibrewise pairings of sections

Let `β x : E x × E' x → ℂ` be a fibrewise complex-bilinear pairing of complex vector bundles `E`
and `E'` over a real manifold `M`. The arguments here require only continuity of the scalar
functions `x ↦ β x (u x) (w x)` in question. The two sections in the integrability result may
have different regularities. The fundamental lemma uses smooth test sections `u` to distinguish
sections `w` of any regularity.

* If `u` or `w` has compact closed support, then `x ↦ β x (u x) (w x)` is integrable for every
  measure finite on compact sets (`Continuous.integrable_pairing_of_isCompact_tsupport`).
* **The fundamental lemma for pairings.** Let `μ` be a locally finite Borel measure positive on
  every nonempty open set. If `β` is nondegenerate in its second argument, the integrals
  `∫ β u w dμ` over compactly supported smooth sections `u` determine `w`
  (`TauCeti.eq_of_forall_integral_pairing_eq`). In particular, if they all vanish, then `w = 0`
  (`TauCeti.eq_zero_of_forall_integral_pairing_eq_zero`). Testing with `u = g • s` determines
  `β s w` by the scalar fundamental lemma `TauCeti.eq_of_forall_integral_contMDiffMap_mul_eq`.
  Every vector in a fibre of `E` is the value of such a smooth section `s`.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {E' : M → Type*} [TopologicalSpace (TotalSpace V' E')] [∀ x, AddCommGroup (E' x)]
  [∀ x, Module ℂ (E' x)] [∀ x, TopologicalSpace (E' x)] [FiberBundle V' E']

/-- A continuous pairing of two sections is integrable whenever one of them has compact
closed support and the measure is finite on compact sets. -/
theorem _root_.Continuous.integrable_pairing_of_isCompact_tsupport
    [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
    {m n : ℕ∞ω} {u : Cₛ^m⟮I; V, E⟯} {w : Cₛ^n⟮I; V', E'⟯}
    (hβ : Continuous fun x ↦ β x (u x) (w x)) (h : IsCompact u.tsupport ∨ IsCompact w.tsupport) :
    Integrable (fun x ↦ β x (u x) (w x)) μ :=
  hβ.integrable_of_hasCompactSupport (hasCompactSupport_pairing h)

variable [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure] {n : ℕ∞ω}
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E I]

/-- **The fundamental lemma for pairings.** Let `μ` be a locally finite Borel measure positive on
every nonempty open set, and let `β` be nondegenerate in its second argument. Two sections with
continuous pairings against smooth sections agree if their integrals against all compactly
supported smooth sections agree. -/
theorem eq_of_forall_integral_pairing_eq (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    {w₁ w₂ : Cₛ^n⟮I; V', E'⟯}
    (h₁ : ∀ s : Cₛ^∞⟮I; V, E⟯, Continuous fun x ↦ β x (s x) (w₁ x))
    (h₂ : ∀ s : Cₛ^∞⟮I; V, E⟯, Continuous fun x ↦ β x (s x) (w₂ x))
    (hβ' : ∀ x, Function.Injective (β x).flip)
    (h : ∀ u : Cₛ^∞⟮I; V, E⟯, IsCompact u.tsupport →
      ∫ x, β x (u x) (w₁ x) ∂μ = ∫ x, β x (u x) (w₂ x) ∂μ) :
    w₁ = w₂ := by
  refine ContMDiffSection.ext fun x ↦ hβ' x (LinearMap.ext fun y ↦ ?_)
  obtain ⟨s, rfl⟩ := ContMDiffSection.evalLinearMap_surjective (I := I) (F := V) ∞ x y
  have heq := eq_of_forall_integral_contMDiffMap_mul_eq (I := I) (μ := μ)
    (h₁ s) (h₂ s) fun g hg ↦ by
      simpa [ContMDiffSection.smul_apply_of_normedAlgebra] using h (g • s)
        (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra
          hg s)
  simpa only [ContMDiffSection.evalLinearMap_apply, LinearMap.flip_apply] using congrFun heq x

/-- Let `μ` be a locally finite Borel measure positive on every nonempty open set, and let `β` be
nondegenerate in its second argument. A section whose pairings with smooth sections are continuous
vanishes if all its pairings with compactly supported smooth sections have integral zero. -/
theorem eq_zero_of_forall_integral_pairing_eq_zero [∀ x, Module ℝ (E' x)] [VectorBundle ℝ V' E']
    (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ) {w : Cₛ^n⟮I; V', E'⟯}
    (hβ : ∀ s : Cₛ^∞⟮I; V, E⟯, Continuous fun x ↦ β x (s x) (w x))
    (hβ' : ∀ x, Function.Injective (β x).flip)
    (h : ∀ u : Cₛ^∞⟮I; V, E⟯, IsCompact u.tsupport → ∫ x, β x (u x) (w x) ∂μ = 0) :
    w = 0 :=
  eq_of_forall_integral_pairing_eq (μ := μ) β hβ (fun _ ↦ by simp [continuous_const]) hβ'
    fun u hu ↦ by simpa using h u hu

end TauCeti
