/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.LocallyConvex.Separation
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Separating a probability from a convex compact set of probabilities

Let `E` be a convex set of probability measures on a compact space with `HasOuterApproxClosed` (for
instance a compact pseudometrizable space) that is compact for the topology of convergence in
distribution. A probability `ν` belongs to `E` as soon as no continuous function
separates it from `E`, that is, as soon as every continuous `ψ` has `∫ ψ dν ≤ ∫ ψ dμ` for some
`μ ∈ E` (`TauCeti.mem_of_forall_exists_integral_le`). The Hahn-Banach theorem is applied to the
finite-dimensional images of `E` under finitely many continuous test functions, and compactness
of `E` gives one `μ ∈ E` with the same integrals as `ν` for all of them.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The integrals of finitely many test functions over a convex set of probabilities form a convex
set. -/
private theorem convex_image_integral {E : Set (ProbabilityMeasure X)}
    (hE : Convex ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' E)) (s : Finset C(X, ℝ)) :
    Convex ℝ ((fun (μ : ProbabilityMeasure X) (ψ : s) ↦ ∫ x, ψ.val x ∂(μ : Measure X)) '' E) := by
  rintro _ ⟨μ₁, h₁, rfl⟩ _ ⟨μ₂, h₂, rfl⟩ a b ha hb hab
  obtain ⟨μ, hμ, he⟩ := hE (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂)
    (zero_le (a := ENNReal.ofReal a)) (zero_le (a := ENNReal.ofReal b))
    (by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one])
  refine ⟨μ, hμ, funext fun ψ ↦ ?_⟩
  simp only [he, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_add_measure ((ψ.val.integrable _).smul_measure ENNReal.ofReal_ne_top)
    ((ψ.val.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul,
    smul_eq_mul]

/-- If no continuous function separates `ν` from the convex compact set `E`, then finitely many
continuous functions have the same integrals against `ν` and some member of `E`. -/
private theorem exists_forall_integral_eq {E : Set (ProbabilityMeasure X)} (hE : IsCompact E)
    (hconv : Convex ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' E))
    {ν : ProbabilityMeasure X}
    (h : ∀ ψ : C(X, ℝ), ∃ μ ∈ E, ∫ x, ψ x ∂(ν : Measure X) ≤ ∫ x, ψ x ∂(μ : Measure X))
    (s : Finset C(X, ℝ)) :
    ∃ μ ∈ E, ∀ ψ ∈ s, ∫ x, ψ x ∂(μ : Measure X) = ∫ x, ψ x ∂(ν : Measure X) := by
  classical
  let L (μ : ProbabilityMeasure X) (ψ : s) : ℝ := ∫ x, ψ.val x ∂(μ : Measure X)
  have hL : Continuous L := continuous_pi fun ψ ↦
    ProbabilityMeasure.continuous_integral_of_compactSpace ψ.val
  suffices hmem : L ν ∈ L '' E by
    obtain ⟨μ, hμ, he⟩ := hmem
    exact ⟨μ, hμ, fun ψ hψ ↦ congrFun he ⟨ψ, hψ⟩⟩
  by_contra hmem
  obtain ⟨f, u, hf, hu⟩ := geometric_hahn_banach_closed_point (convex_image_integral hconv s)
    (hE.image hL).isClosed hmem
  -- The separating functional is integration of a combination of the test functions.
  let Ψ : C(X, ℝ) := ∑ ψ : s, f (Pi.single ψ 1) • ψ.val
  have hΨ (μ : ProbabilityMeasure X) : ∫ x, Ψ x ∂(μ : Measure X) = f (L μ) := by
    rw [pi_eq_sum_univ' (L μ), map_sum]
    simp only [Ψ, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      map_smul, smul_eq_mul]
    rw [integral_finsetSum _ fun ψ _ ↦ (ψ.val.integrable _).const_mul _]
    exact Finset.sum_congr rfl fun ψ _ ↦ by rw [integral_const_mul, mul_comm]
  obtain ⟨μ, hμ, hle⟩ := h Ψ
  rw [hΨ, hΨ] at hle
  exact (hle.trans_lt ((hf _ (mem_image_of_mem L hμ)).trans hu)).false

/-- **Separation of probabilities.** Let `E` be a convex compact set of probability measures on a
compact space with `HasOuterApproxClosed` (for instance a compact pseudometrizable space). If every
continuous function `ψ` has `∫ ψ dν ≤ ∫ ψ dμ` for some `μ ∈ E`, then `ν ∈ E`. -/
theorem mem_of_forall_exists_integral_le [HasOuterApproxClosed X]
    {E : Set (ProbabilityMeasure X)} (hE : IsCompact E)
    (hconv : Convex ℝ≥0∞ (((↑) : ProbabilityMeasure X → Measure X) '' E))
    {ν : ProbabilityMeasure X}
    (h : ∀ ψ : C(X, ℝ), ∃ μ ∈ E, ∫ x, ψ x ∂(ν : Measure X) ≤ ∫ x, ψ x ∂(μ : Measure X)) :
    ν ∈ E := by
  obtain ⟨μ, hμ, he⟩ := hE.inter_iInter_nonempty
    (fun ψ : C(X, ℝ) ↦ {μ | ∫ x, ψ x ∂(μ : Measure X) = ∫ x, ψ x ∂(ν : Measure X)})
    (fun ψ ↦ isClosed_eq (ProbabilityMeasure.continuous_integral_of_compactSpace ψ)
      continuous_const) fun s ↦ by
      obtain ⟨μ, hμ, he⟩ := exists_forall_integral_eq hE hconv h s
      exact ⟨μ, hμ, mem_iInter₂.2 he⟩
  have heq : μ = ν := ProbabilityMeasure.toMeasure_injective <|
    ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ mem_iInter.1 he g.toContinuousMap
  exact heq ▸ hμ

end TauCeti
