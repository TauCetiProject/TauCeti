/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.GCDGraph.Product

/-!
# Quality and nontriviality of weighted GCD graphs

Nonempty shores bound the support of nonzero valuations, even when infinitely many
primes are recorded. The quality is set to zero for zero edge measure.

## References

* D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*,
  Definition 6.6 and Lemma 6.7.
-/

public section
open Finset
namespace TauCeti.GCDGraph

variable (G : GCDGraph)

/-- The product of the recorded local factors, totalized to one if they are not multipliable.
For convergence on graphs with two nonempty shores see `multipliable_localFactor`. -/
noncomputable def factorProduct : ℝ :=
  ∏' p : G.P, localFactor p (G.f p) (G.g p)

/-- Edge density to the tenth power, weighted by the two vertex masses and the
local prime factors. A graph of zero edge measure has quality zero. -/
noncomputable def quality : ℝ :=
  if G.edgeMeasure G.E = 0 then 0
  else G.edgeDensity ^ 10 * G.vertexMeasure G.V * G.vertexMeasure G.W * G.factorProduct

/-- Product over the recorded primes. -/
theorem factorProduct_def : G.factorProduct = ∏' p : G.P, localFactor p (G.f p) (G.g p) := (rfl)

/-- The factor product is one in the absence of recorded primes. -/
@[simp] theorem factorProduct_eq_one_of_primes_eq_empty (hP : G.P = ∅) :
    G.factorProduct = 1 := by
  rw [factorProduct_def, hP]
  simp

/-- Pruning preserves the factor product when the set of recorded primes stays fixed. -/
theorem IsSubgraph.factorProduct_eq {G H : GCDGraph} (hHG : H.IsSubgraph G)
    (hP : H.P = G.P) : H.factorProduct = G.factorProduct := by
  calc
    H.factorProduct = ∏' p : G.P, localFactor p (H.f p) (H.g p) :=
      tprod_congr_set_coe (fun p ↦ localFactor p (H.f p) (H.g p)) hP
    _ = G.factorProduct := by
      rw [G.factorProduct_def]
      apply tprod_congr
      intro p
      rw [hHG.f_eqOn p.property, hHG.g_eqOn p.property]

/-- Defining formula, including the zero-edge case. -/
theorem quality_def : G.quality = if G.edgeMeasure G.E = 0 then 0
    else G.edgeDensity ^ 10 * G.vertexMeasure G.V * G.vertexMeasure G.W * G.factorProduct := (rfl)

/-- A graph with zero edge mass has zero quality. -/
@[simp] theorem quality_eq_zero_of_edgeMeasure_eq_zero (he : G.edgeMeasure G.E = 0) :
    G.quality = 0 := by simp [quality_def, he]

/-- With both shores nonempty, only finitely many recorded primes have a nonzero exponent
on either side, regardless of the edge set or weights. -/
theorem finite_exponent_support (hV : G.V.Nonempty) (hW : G.W.Nonempty) :
    {p | p ∈ G.P ∧ (G.f p ≠ 0 ∨ G.g p ≠ 0)}.Finite := by
  obtain ⟨v, hv⟩ := hV
  obtain ⟨w, hw⟩ := hW
  refine (v.primeFactors ∪ w.primeFactors).finite_toSet.subset ?_
  rintro p ⟨hp, hf | hg⟩
  · have hd : p ^ G.f p ∣ v := by simpa only [G.f_of_mem hp] using G.dvdV p hp v hv
    exact mem_union.mpr (Or.inl (Nat.mem_primeFactors.mpr ⟨G.prime p hp,
      dvd_trans (dvd_pow_self _ hf) hd, (G.posV _ hv).ne'⟩))
  · have hd : p ^ G.g p ∣ w := by simpa only [G.g_of_mem hp] using G.dvdW p hp w hw
    exact mem_union.mpr (Or.inr (Nat.mem_primeFactors.mpr ⟨G.prime p hp,
      dvd_trans (dvd_pow_self _ hg) hd, (G.posW _ hw).ne'⟩))

/-- The product of recorded local factors converges when both shores are nonempty. -/
theorem multipliable_localFactor (hV : G.V.Nonempty) (hW : G.W.Nonempty) :
    Multipliable (fun a : G.P ↦ localFactor a (G.f a) (G.g a)) :=
  multipliable_localFactor_of_finite_support (G.finite_exponent_support hV hW)

/-- The totalized product is strictly positive even on graphs with an empty shore. -/
theorem factorProduct_pos : 0 < G.factorProduct := by
  rw [factorProduct_def]
  exact tprod_localFactor_pos (fun p hp ↦ (G.prime p hp).one_lt)

/-- Positive edge density characterizes nontrivial graphs. -/
theorem isNontrivial_iff_edgeDensity_pos : G.IsNontrivial ↔ 0 < G.edgeDensity := by
  constructor
  · intro h
    obtain ⟨hv, hw⟩ := G.vertexMeasure_pos_of_isNontrivial h
    rw [edgeDensity_def]
    exact div_pos (G.isNontrivial_iff_edgeMeasure_pos.mp h) (mul_pos hv hw)
  · contrapose!
    intro h
    simp [edgeDensity_def, G.edgeMeasure_eq_zero_of_not_isNontrivial h]

/-- Positive quality characterizes nontrivial graphs. -/
theorem isNontrivial_iff_quality_pos : G.IsNontrivial ↔ 0 < G.quality := by
  constructor
  · intro h
    obtain ⟨hv, hw⟩ := G.vertexMeasure_pos_of_isNontrivial h
    have hd := G.isNontrivial_iff_edgeDensity_pos.mp h
    have hf := G.factorProduct_pos
    rw [quality_def, ite_eq_right (G.isNontrivial_iff_edgeMeasure_pos.mp h).ne']
    positivity
  · contrapose!
    intro h
    simp [G.edgeMeasure_eq_zero_of_not_isNontrivial h]

/-- The density form of quality holds also when the edge measure is zero. -/
theorem quality_eq_density_pow_ten :
    G.quality = G.edgeDensity ^ 10 * G.vertexMeasure G.V * G.vertexMeasure G.W *
      G.factorProduct := by
  by_cases he : G.edgeMeasure G.E = 0 <;> simp [quality_def, he, edgeDensity_def]

/-- Equivalently, quality is the ninth power of the density times the edge mass
and the product of the recorded local factors. -/
theorem quality_eq_density_pow_nine_mul_edgeMeasure :
    G.quality = G.edgeDensity ^ 9 * G.edgeMeasure G.E * G.factorProduct := by
  rw [quality_eq_density_pow_ten, edgeDensity_def]
  by_cases hv : G.vertexMeasure G.V = 0
  · simp [hv]
  by_cases hw : G.vertexMeasure G.W = 0
  · simp [hw]
  field_simp

/-- The density normalization consumes nine powers of each vertex mass. Real division
makes the formula valid at zero mass as well. -/
theorem quality_eq :
    G.quality = G.edgeMeasure G.E ^ 10 /
      (G.vertexMeasure G.V ^ 9 * G.vertexMeasure G.W ^ 9) * G.factorProduct := by
  rw [quality_eq_density_pow_ten, edgeDensity_def]
  by_cases hv : G.vertexMeasure G.V = 0
  · simp [hv]
  by_cases hw : G.vertexMeasure G.W = 0
  · simp [hw]
  field_simp

/-- Formula for quality as a finite product over a finite set of recorded primes. -/
theorem quality_eq_mul_prod_of_finite_primes (h : G.P.Finite) :
    G.quality = G.edgeDensity ^ 10 * G.vertexMeasure G.V * G.vertexMeasure G.W *
      ∏ p ∈ h.toFinset, localFactor p (G.f p) (G.g p) := by
  rw [quality_eq_density_pow_ten]
  have H := h.toFinset.tprod_subtype' (fun p ↦ localFactor p (G.f p) (G.g p))
  rw [Set.Finite.coe_toFinset] at H
  rw [factorProduct_def, H]

end TauCeti.GCDGraph
