/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Topology.Algebra.UniformRing

import Mathlib.Algebra.Regular.Basic
import Mathlib.RingTheory.Ideal.Span
import TauCeti.Analysis.Normed.Ring.Lipschitz

/-!
# Lower bounds for multiplication from finite-level boundary points

Suppose a function and an equation are approximated simultaneously from norm-preserving
charts. A boundary point on each chart detects the norm of the approximating function and
bounds the equation away from zero. The same lower bound for multiplication holds in the
limit. It requires no point attaining a supremum on the limiting space.

For a complete normed commutative ring the bound gives a regular element, a closed principal
ideal and a bijective map from the quotient to its separated completion.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.1.4 and Remark II.1.5 (the application to untilt divisors).
-/

public section

open Topology UniformSpace

namespace TauCeti

/-- A lower bound on boundary points passes to a limit of pairs of elements. The first
coordinate approximates the multiplier, the second the function. At finite level it suffices
to find a single point for each function, and the point may vary with the function. -/
theorem Spectrum.mul_norm_le_norm_mul_of_mem_closure
    {A : Type*} [SeminormedRing A] {ι : Type*} {B : ι → Type*} [∀ i, SeminormedRing (B i)]
    (f : ∀ i, B i →+* A) (hf : ∀ i b, ‖f i b‖ = ‖b‖) (z : ∀ i, B i)
    {c : ℝ} (h : ∀ i b, ∃ v : Spectrum (B i), c ≤ v (z i) ∧ v b = ‖b‖)
    {ξ a : A} (ha : (ξ, a) ∈ closure (⋃ i, Set.range fun b ↦ (f i (z i), f i b))) :
    c * ‖a‖ ≤ ‖ξ * a‖ := by
  let S := {p : A × A | c * ‖p.2‖ ≤ ‖p.1 * p.2‖}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hS ha
  refine Set.iUnion_subset fun i ↦ ?_
  rintro _ ⟨b, rfl⟩
  -- Unfold membership in S and reduce the two projections before rewriting the norm.
  change c * ‖f i b‖ ≤ ‖f i (z i) * f i b‖
  rw [← map_mul, hf, hf]
  obtain ⟨v, hz, hb⟩ := h i b
  calc
    c * ‖b‖ ≤ v (z i) * ‖b‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
    _ = v (z i * b) := by rw [map_mul, hb]
    _ ≤ _ := v.apply_le_norm _

/-- A positive norm lower bound makes left multiplication a closed embedding. -/
theorem isClosedEmbedding_mul_of_bound {A : Type*} [NonUnitalNormedRing A] [CompleteSpace A]
    {ξ : A} {c : ℝ} (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) :
    IsClosedEmbedding (ξ * ·) := by
  have hξ : AntilipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ (ξ * ·) := by
    refine antilipschitzWith_iff_le_mul_dist.mpr fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ← mul_sub]
    exact (le_inv_mul_iff₀ hc).mpr (h (x - y))
  exact hξ.isClosedEmbedding (lipschitzWith_mul_left ξ).uniformContinuous

/-- A multiplier bounded below on a complete normed commutative ring is regular, its ideal is
closed, and the canonical map from the quotient to its separated completion is bijective. -/
theorem regular_and_bijective_completion_quotient_of_bound
    {A : Type*} [NormedCommRing A] [CompleteSpace A] {ξ : A} {c : ℝ}
    (hc : 0 < c) (h : ∀ a, c * ‖a‖ ≤ ‖ξ * a‖) :
    IsRegular ξ ∧ IsClosed (Ideal.span {ξ} : Set A) ∧
      Function.Bijective (Completion.coeRingHom (α := A ⧸ Ideal.span {ξ})) := by
  have he := isClosedEmbedding_mul_of_bound hc h
  have hI : IsClosed (Ideal.span {ξ} : Set A) := by
    have e : (Ideal.span {ξ} : Set A) = Set.range (ξ * ·) := by
      ext x
      exact Ideal.mem_span_singleton.trans ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩,
        fun ⟨a, ha⟩ ↦ ⟨a, ha.symm⟩⟩
    rw [e]
    exact he.isClosed_range
  refine ⟨(Commute.isRegular_iff (Commute.all ξ)).mpr he.injective, hI, ?_⟩
  let Q := A ⧸ Ideal.span {ξ}
  -- The ring homomorphism acts by coercion by definition.
  change Function.Bijective ((↑) : Q → Completion Q)
  rw [← Completion.coe_completeRingEquivSelf_symm]
  exact (Completion.completeRingEquivSelf Q).symm.bijective

end TauCeti
