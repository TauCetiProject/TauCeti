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
and `E'` over a real manifold `M`, smooth on smooth sections (see
`TauCeti.Geometry.Manifold.VectorBundle.Section.Pairing`). This file records the measure theory of
the functions `x ↦ β x (u x) (w x)`.

* If `u` or `w` has compact closed support, so does `x ↦ β x (u x) (w x)`
  (`TauCeti.hasCompactSupport_pairing_of_isCompact_tsupport`), and it is integrable for every
  measure finite on compact sets (`TauCeti.integrable_pairing_of_isCompact_tsupport`).
* **The fundamental lemma for pairings.** If `β` is nondegenerate in its second argument, a smooth
  section `w` of `E'` with `∫ β u w dμ = 0` for every compactly supported smooth section `u` of `E`
  vanishes (`TauCeti.eq_zero_of_forall_integral_pairing_eq_zero`). For every smooth section `s` of
  `E`, the function `β s w` has integral zero against every compactly supported smooth function
  `g`, since that integral is `∫ β (g s) w dμ`, so it vanishes by the scalar fundamental lemma
  `TauCeti.eq_of_forall_integral_contMDiffMap_mul_eq`; sections through every vector of `E` then
  show that `β x · (w x)` vanishes. Hence such a `β` determines a smooth section `w` of `E'` by the
  integrals `∫ β u w dμ` (`TauCeti.eq_of_forall_integral_pairing_eq`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set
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

/-- The function `x ↦ β x (u x) (w x)` has compact support when `u` or `w` has compact closed
support. -/
theorem hasCompactSupport_pairing_of_isCompact_tsupport (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    {u : Cₛ^∞⟮I; V, E⟯} {w : Cₛ^∞⟮I; V', E'⟯}
    (h : IsCompact u.tsupport ∨ IsCompact w.tsupport) :
    HasCompactSupport fun x ↦ β x (u x) (w x) := by
  rcases h with h | h
  · exact HasCompactSupport.intro' h (ContMDiffSection.isClosed_tsupport u) fun x hx ↦ by
      simp [u.eq_zero_of_notMem_tsupport hx]
  · exact HasCompactSupport.intro' h (ContMDiffSection.isClosed_tsupport w) fun x hx ↦ by
      simp [w.eq_zero_of_notMem_tsupport hx]

/-- The function `x ↦ β x (u x) (w x)` is integrable when `u` or `w` has compact closed support,
for every measure finite on compact sets. -/
theorem integrable_pairing_of_isCompact_tsupport [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasureOnCompacts μ] {β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ}
    (hβ : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
    {u : Cₛ^∞⟮I; V, E⟯} {w : Cₛ^∞⟮I; V', E'⟯} (h : IsCompact u.tsupport ∨ IsCompact w.tsupport) :
    Integrable (fun x ↦ β x (u x) (w x)) μ :=
  (hβ u w).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_pairing_of_isCompact_tsupport β h)

variable [FiniteDimensional ℝ EM] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure]
  [∀ x, Module ℝ (E x)] [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E I]
  [∀ x, Module ℝ (E' x)] [VectorBundle ℝ V' E']

/-- **The fundamental lemma for pairings.** If the pairing `β` is nondegenerate in its second
argument, a smooth section `w` of `E'` with `∫ β u w dμ = 0` for every compactly supported smooth
section `u` of `E` vanishes. -/
theorem eq_zero_of_forall_integral_pairing_eq_zero (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    (hβ : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
    (hβ' : ∀ x, Function.Injective (β x).flip) {w : Cₛ^∞⟮I; V', E'⟯}
    (h : ∀ u : Cₛ^∞⟮I; V, E⟯, IsCompact u.tsupport → ∫ x, β x (u x) (w x) ∂μ = 0) :
    w = 0 := by
  -- The function `β s w` vanishes for every smooth section `s`: its integral against every
  -- compactly supported `g` is that of `β (g s) w`.
  have hk (s : Cₛ^∞⟮I; V, E⟯) : sectionPairing β hβ w s = 0 :=
    ContMDiffMap.coe_injective <| eq_of_forall_integral_contMDiffMap_mul_eq (μ := μ)
      (map_continuous _) (map_continuous _) fun g hg ↦ by
      simp only [ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero, integral_zero]
      rw [← h (g • s)
        (ContMDiffSection.isCompact_tsupport_smul_function_of_hasCompactSupport_of_normedAlgebra hg
          s)]
      simp [ContMDiffSection.smul_apply_of_normedAlgebra]
  refine ContMDiffSection.ext fun x ↦ hβ' x (LinearMap.ext fun y ↦ ?_)
  obtain ⟨s, hs, -⟩ := ContMDiffSection.exists_apply_eq_isCompact_tsupport_subset
    (I := I) (n := ∞) (F := V) (V := E) x y univ_mem
  simpa [hs] using congrArg (· x) (hk s)

/-- If the pairing `β` is nondegenerate in its second argument, a smooth section `w` of `E'` is
determined by the integrals `∫ β u w dμ` over the compactly supported smooth sections `u` of `E`. -/
theorem eq_of_forall_integral_pairing_eq (β : ∀ x, E x →ₗ[ℂ] E' x →ₗ[ℂ] ℂ)
    (hβ : ∀ (s : Cₛ^∞⟮I; V, E⟯) (s' : Cₛ^∞⟮I; V', E'⟯),
      ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x ↦ β x (s x) (s' x))
    (hβ' : ∀ x, Function.Injective (β x).flip) {w₁ w₂ : Cₛ^∞⟮I; V', E'⟯}
    (h : ∀ u : Cₛ^∞⟮I; V, E⟯, IsCompact u.tsupport →
      ∫ x, β x (u x) (w₁ x) ∂μ = ∫ x, β x (u x) (w₂ x) ∂μ) :
    w₁ = w₂ :=
  sub_eq_zero.1 <| eq_zero_of_forall_integral_pairing_eq_zero (μ := μ) β hβ hβ' fun u hu ↦ by
    simp only [ContMDiffSection.coe_sub, Pi.sub_apply, map_sub]
    rw [integral_sub (integrable_pairing_of_isCompact_tsupport hβ (.inl hu))
      (integrable_pairing_of_isCompact_tsupport hβ (.inl hu)), h u hu, sub_self]

end TauCeti
