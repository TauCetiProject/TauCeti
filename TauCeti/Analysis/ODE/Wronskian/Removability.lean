/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.Order
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian

/-!
# Removable Wronskian coefficients

For an analytic family over a complete nontrivially normed field of characteristic zero,
if the Wronskian is nonzero on a punctured neighbourhood of a point, the associated Cramer
coefficients have analytic extensions exactly when the Wronskian is nonzero at the point.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

/-- Analytic extensions of all Cramer coefficients prevent a Wronskian zero. -/
private theorem derivWronskian_ne_zero_of_forall_wronskianMonicCoefficient_removable {n : ℕ}
    (f : Fin (n + 1) → 𝕜 → 𝕜) (center : 𝕜)
    (hf : ∀ i, AnalyticAt 𝕜 (f i) center)
    (hpunct : ∀ᶠ z in nhdsWithin center {center}ᶜ, derivWronskian f z ≠ 0)
    (hall : ∀ j, ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g center ∧
      wronskianMonicCoefficient f j =ᶠ[nhdsWithin center {center}ᶜ] g) :
    derivWronskian f center ≠ 0 := by
  intro hzero
  obtain ⟨g, hg, hag⟩ := hall (Fin.last n)
  have hf_eventually : ∀ᶠ z in nhds center, ∀ i, AnalyticAt 𝕜 (f i) z :=
    Filter.eventually_all.2 fun i ↦ (hf i).eventually_analyticAt
  have hquot : wronskianMonicCoefficient f (Fin.last n) =ᶠ[nhdsWithin center {center}ᶜ]
      -logDeriv (derivWronskian f) := by
    filter_upwards [hpunct, hf_eventually.filter_mono nhdsWithin_le_nhds] with z hWz hfz
    have heq := fun i ↦
      TauCeti.iteratedDeriv_add_sum_wronskianMonicCoefficient_mul_eq_zero f z hWz i
    have hderiv := TauCeti.hasDerivAt_derivWronskian_of_iteratedDeriv_add_sum_eq_zero
      (f := f) (x := z) (c := fun j ↦ wronskianMonicCoefficient f j z)
      (fun i k _ ↦ by simpa only [iteratedDeriv_eq_iterate] using
        ((hfz i).iterated_deriv k).differentiableAt) heq
    simp only [Pi.neg_apply, logDeriv, Pi.div_apply]
    rw [hderiv.deriv]
    field_simp
  have hcoefficient_nonneg :
      0 ≤ meromorphicOrderAt (wronskianMonicCoefficient f (Fin.last n)) center := by
    rw [meromorphicOrderAt_congr hag]
    exact hg.meromorphicOrderAt_nonneg
  have hW_analytic : AnalyticAt 𝕜 (derivWronskian f) center :=
    TauCeti.analyticAt_derivWronskian hf
  have hfinite := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    hW_analytic.meromorphicAt).2 hpunct
  have hnonzero : meromorphicOrderAt (derivWronskian f) center ≠ 0 := by
    rw [hW_analytic.meromorphicOrderAt_eq]
    simpa using hW_analytic.analyticOrderAt_ne_zero.mpr hzero
  have hquot_formula : meromorphicOrderAt (-logDeriv (derivWronskian f)) center = -1 := by
    rw [← meromorphicOrderAt_neg]
    exact meromorphicOrderAt_logDeriv_eq_neg_one hnonzero hfinite
  rw [(meromorphicOrderAt_congr hquot).trans hquot_formula] at hcoefficient_nonneg
  exact (not_le_of_gt (WithTop.coe_lt_coe.mpr (neg_one_lt_zero : (-1 : ℤ) < 0)))
    hcoefficient_nonneg

/-- For an arbitrary analytic family whose Wronskian is nonzero on a punctured neighbourhood,
all Cramer coefficients extend analytically exactly when the Wronskian does not vanish at the
centre. -/
theorem forall_wronskianMonicCoefficient_removable_iff_derivWronskian_ne_zero {s : ℕ}
    (f : Fin s → 𝕜 → 𝕜) (center : 𝕜) (hf : ∀ i, AnalyticAt 𝕜 (f i) center)
    (hpunct : ∀ᶠ z in nhdsWithin center {center}ᶜ, derivWronskian f z ≠ 0) :
    (∀ j, ∃ g : 𝕜 → 𝕜, AnalyticAt 𝕜 g center ∧
      wronskianMonicCoefficient f j =ᶠ[nhdsWithin center {center}ᶜ] g) ↔
      derivWronskian f center ≠ 0 := by
  constructor
  · intro hall
    rcases s with _ | n
    · simp
    · exact derivWronskian_ne_zero_of_forall_wronskianMonicCoefficient_removable
        f center hf hpunct hall
  · intro hW j
    refine ⟨wronskianMonicCoefficient f j,
      TauCeti.analyticAt_wronskianMonicCoefficient hf j hW, Filter.EventuallyEq.rfl⟩

end TauCeti
