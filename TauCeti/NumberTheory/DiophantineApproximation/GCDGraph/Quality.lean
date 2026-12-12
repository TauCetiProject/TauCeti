/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quality and nontriviality of weighted GCD graphs

An edge bounds the support of the nonzero valuations, even when infinitely many
primes are recorded. The quality is set to zero for zero edge measure.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Definition 6.6 and Lemma 6.7.
-/

public section
open Finset
namespace DuffinSchaeffer.GCDGraph

variable (G : GCDGraph)

/-- The product part of the graph quality. Its positivity for nontrivial graphs
does not require a finite set of recorded primes. -/
@[expose] noncomputable def factorProduct : ℝ :=
  ∏' p : G.P, localFactor p (G.f p) (G.g p)

/-- Edge density to the tenth power, weighted by the two vertex masses and the
local prime factors. A graph of zero edge measure has quality zero. -/
@[expose] noncomputable def quality : ℝ :=
  if G.edgeMeasure G.E = 0 then 0
  else G.edgeDensity ^ 10 * G.vertexMeasure G.V * G.vertexMeasure G.W * G.factorProduct

/-- An edge contains every prime with a nonzero recorded exponent in one of
its endpoints. -/
theorem finite_nonzero_metadata (h : G.IsNontrivial) :
    {p | p ∈ G.P ∧ (G.f p ≠ 0 ∨ G.g p ≠ 0)}.Finite := by
  obtain ⟨⟨v, w⟩, he⟩ := G.E.nonempty_of_ne_empty (by
    intro he
    simp [IsNontrivial, edgeMeasure, he] at h)
  obtain ⟨hv, hw⟩ := mem_product.mp (G.edges he)
  refine (v.primeFactors ∪ w.primeFactors).finite_toSet.subset ?_
  rintro p ⟨hp, hfg⟩
  apply mem_union.mpr
  rcases hfg with hf | hg
  · exact Or.inl (Nat.mem_primeFactors.mpr ⟨G.prime p hp,
      dvd_trans (dvd_pow_self _ hf) (G.dvdV p hp v hv), (G.posV _ hv).ne'⟩)
  · exact Or.inr (Nat.mem_primeFactors.mpr ⟨G.prime p hp,
      dvd_trans (dvd_pow_self _ hg) (G.dvdW p hp w hw), (G.posW _ hw).ne'⟩)

/-- Nontriviality suffices for convergence, without any extra support hypothesis. -/
theorem quality_product_convergent (h : G.IsNontrivial) :
    Multipliable (fun a : G.P ↦ localFactor a (G.f a) (G.g a)) ∧ 0 < G.factorProduct :=
  quality_product_convergent_of_finite_support G.prime (G.finite_nonzero_metadata h)

/-- The product in the quality formula converges to a positive real number. -/
theorem factorProduct_pos (h : G.IsNontrivial) : 0 < G.factorProduct :=
  (G.quality_product_convergent h).2

/-- Positive edge measure, density and quality are equivalent. -/
theorem isNontrivial_iff : (G.IsNontrivial ↔ 0 < G.edgeDensity) ∧
    (G.IsNontrivial ↔ 0 < G.quality) := by
  by_cases h : G.IsNontrivial
  · obtain ⟨hv, hw⟩ := G.vertexMeasure_pos_of_isNontrivial h
    have hd : 0 < G.edgeDensity := div_pos h (mul_pos hv hw)
    have hq : 0 < G.quality := by
      rw [quality, ite_eq_right (ne_of_gt (show 0 < G.edgeMeasure G.E from h))]
      have := G.factorProduct_pos h
      positivity
    exact ⟨iff_of_true h hd, iff_of_true h hq⟩
  have he := le_antisymm (not_lt.mp h) G.edgeMeasure_nonneg
  simp [quality, edgeDensity, he, h]

/-- At positive vertex masses the normalization consumes nine powers of each
vertex mass. This formula includes graphs with zero edge measure. -/
theorem quality_eq (hv : 0 < G.vertexMeasure G.V) (hw : 0 < G.vertexMeasure G.W) :
    G.quality = G.edgeMeasure G.E ^ 10 /
      (G.vertexMeasure G.V ^ 9 * G.vertexMeasure G.W ^ 9) * G.factorProduct := by
  unfold quality edgeDensity
  split_ifs with h
  · simp [h]
  field_simp

/-- The quality formula is a finite product when the prime metadata is finite. -/
theorem quality_finite (h : G.P.Finite) :
    G.quality = G.edgeDensity ^ 10 * G.vertexMeasure G.V * G.vertexMeasure G.W *
      ∏ p ∈ h.toFinset, localFactor p (G.f p) (G.g p) := by
  rw [quality]
  split_ifs with he
  · simp [edgeDensity, he]
  have H := h.toFinset.tprod_subtype' (fun p ↦ localFactor p (G.f p) (G.g p))
  rw [Set.Finite.coe_toFinset] at H
  rw [factorProduct, H]

end DuffinSchaeffer.GCDGraph
