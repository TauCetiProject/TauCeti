/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.DifferentialForm.WeakExtDeriv
import TauCeti.Analysis.Distribution.Gluing
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.DifferentialForm.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Locality of the weak exterior derivative

A candidate for the weak exterior derivative of a form can be checked on an arbitrary open
cover (`TauCeti.hasWeakExtDerivOn_iSup_iff`). Even when the candidate varies from patch to
patch, the local derivatives of a single form glue to a global weak exterior derivative
(`TauCeti.exists_hasWeakExtDerivOn_iSup`). This allows different local representatives in
coordinate calculations.

For each tuple of vectors we localize the alternating sum of distributional derivatives as
a whole using `Distribution.apply_eq_integral_of_locally`. Individual directional derivatives
of coefficients need not be locally integrable functions. As in
`TauCeti.exists_hasWeakFDerivOn_iSup`, gluing representatives uses almost-everywhere uniqueness
and `TauCeti.exists_ae_eq_restrict_iSup_of_local`.
-/

public section

open LineDeriv MeasureTheory TopologicalSpace
open scoped Distributions

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] {μ : Measure V} {Ω : Opens V} {k : ℕ}
  {u : V → Covector V k} {w : V → Covector V (k + 1)}

section Locality

variable [OpensMeasurableSpace V]

/-- A form is the weak exterior derivative of `u` on `Ω` exactly when it is so on some open
neighbourhood of each point of `Ω`. -/
theorem hasWeakExtDerivOn_iff_locally :
    HasWeakExtDerivOn μ Ω u w ↔
      ∀ x ∈ Ω, ∃ U : Opens V, x ∈ U ∧ HasWeakExtDerivOn μ U u w := by
  refine ⟨fun h _ hx ↦ ⟨Ω, hx, h⟩, fun h ↦ ?_⟩
  have hloc {j : ℕ} {f : V → Covector V j}
      (hf : ∀ {U : Opens V}, HasWeakExtDerivOn μ U u w → LocallyIntegrableOn f U μ) :
      LocallyIntegrableOn f Ω μ := by
    refine locallyIntegrableOn_of_forall_exists_mem_nhdsWithin fun x hx ↦ ?_
    obtain ⟨U, hxU, hU⟩ := h x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hxU), hf hU⟩
  have hu := hloc (f := u) fun h ↦ h.locallyIntegrableOn
  have hw := hloc (f := w) fun h ↦ h.locallyIntegrableOn_deriv
  refine hasWeakExtDerivOn_iff_testFunction.2 ⟨hu, hw, fun φ v ↦ ?_⟩
  let T : 𝓓'(Ω, ℝ) := ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
    ∂_{v i} (Distribution.ofFun Ω (fun x ↦ (u x).ofCovector (i.removeNth v)) μ ⊤)
  have hT (ψ : 𝓓(Ω, ℝ)) : T ψ = -∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) •
      ∫ x, lineDeriv ℝ (ψ : V → ℝ) x (v i) • (u x).ofCovector (i.removeNth v) ∂μ := by
    simp only [T, sum_apply, smul_apply, Distribution.lineDerivOp_apply_apply, map_neg]
    simp only [Distribution.ofFun_apply (hu.covector_coefficient _), TestFunction.lineDerivOp_apply,
      smul_neg, Finset.sum_neg_distrib]
  rw [← hT]
  refine (Distribution.apply_eq_integral_of_locally (T := T) (hw.covector_coefficient v)
    (fun x hx ↦ ?_) φ.tsupport_subset).symm
  obtain ⟨U, hxU, hU⟩ := h x hx
  refine ⟨U, U.isOpen, hxU, fun ψ hψ ↦ ?_⟩
  rw [hT]
  exact (hU.integral_testFunction ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, hψ⟩ v).symm

/-- Weak exterior differentiation is local on arbitrary unions of open sets. -/
theorem hasWeakExtDerivOn_iSup_iff {ι : Sort*} (U : ι → Opens V) :
    HasWeakExtDerivOn μ (⨆ i, U i) u w ↔ ∀ i, HasWeakExtDerivOn μ (U i) u w := by
  refine ⟨fun h i ↦ h.mono (le_iSup U i), fun h ↦ ?_⟩
  refine hasWeakExtDerivOn_iff_locally.2 fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact ⟨U i, hi, h i⟩

end Locality

variable [BorelSpace V]

/-- Weak exterior derivatives of the same form on an open cover glue to a weak exterior
derivative on the union agreeing almost everywhere with each local derivative. No separate
compatibility hypothesis is needed, even for uncountable covers. -/
theorem exists_hasWeakExtDerivOn_iSup {ι : Type*} (U : ι → Opens V)
    (W : ι → V → Covector V (k + 1)) (h : ∀ i, HasWeakExtDerivOn μ (U i) u (W i)) :
    ∃ w, HasWeakExtDerivOn μ (⨆ i, U i) u w ∧ ∀ i, w =ᵐ[μ.restrict (U i)] W i :=
  exists_ae_eq_restrict_iSup_of_local (fun Ω w ↦ HasWeakExtDerivOn μ Ω u w)
    (fun h hU ↦ h.mono hU) (fun h h' ↦ h.ae_eq h') (fun h hw ↦ h.congr_ae_deriv hw)
    (fun U _ h ↦ (hasWeakExtDerivOn_iSup_iff U).2 h) U W h

/-- A weak exterior derivative exists on `Ω` if and only if one exists near each point. -/
theorem exists_hasWeakExtDerivOn_iff_locally :
    (∃ w, HasWeakExtDerivOn μ Ω u w) ↔
      ∀ x ∈ Ω, ∃ U : Opens V, x ∈ U ∧ ∃ w, HasWeakExtDerivOn μ U u w := by
  constructor
  · rintro ⟨w, hw⟩ _ hx
    exact ⟨Ω, hx, w, hw⟩
  · intro h
    choose U hxU W hW using fun x : Ω ↦ h x x.property
    obtain ⟨w, hw, -⟩ := exists_hasWeakExtDerivOn_iSup U W hW
    exact ⟨w, hw.mono fun x hx ↦ (le_iSup U ⟨x, hx⟩) (hxU ⟨x, hx⟩)⟩

end TauCeti
