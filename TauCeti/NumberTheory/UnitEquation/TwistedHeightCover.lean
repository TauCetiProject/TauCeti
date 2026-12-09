/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.UnitEquation.LargeSolutions

import TauCeti.NumberTheory.NumberField.SUnits.LogarithmicCover

/-!
# A finite family of twisted-height systems for large unit-equation solutions

`exists_finset_forall_sum_abs_log_normAbs_sub_mul_le` bounds the number of logarithmic patterns
needed for a finite-rank group of tuples of S-units. `exists_twistedHeight_le_of_log_pattern`
chooses retained forms and weights for each pattern. `exists_centered_weights_twistedHeight_eq`
subtracts the local means while preserving the twisted height. The resulting systems for the
parametric Subspace Theorem work uniformly for large solutions with sufficiently small S-unit
perturbations.

## References

* J.-H. Evertse, H. P. Schlickewei and W. M. Schmidt, *Linear equations in variables which lie in a
  multiplicative group*, Annals of Mathematics 155 (2002), Corollary 8.2, Lemma 9.1 and the
  application of Proposition 10.1.
* J.-H. Evertse and R. G. Ferretti, *A further improvement of the quantitative Subspace
  Theorem*, Annals of Mathematics 177 (2013), Lemmas 7.2(i) and 16.4 for the weight shift.
-/

public section

open Finset Function IsDedekindDomain NumberField Real TauCeti.GlobalNumberFields
open scoped NumberField

namespace TauCeti.NumberField.SUnit

variable {K : Type*} [Field K] [NumberField K]

/-- For a group of `n`-tuples of S-units of rank at most `r`, at most `(1 + 8n²)^r` systems
of retained forms and centered weights suffice for all large perturbed unit-equation solutions.
For each system the forms are the coordinate forms outside `S` and the infinite places,
and the weights there are zero. The weights sum to zero at each place and their local maxima
sum to at most one. The unperturbed tuple must have absolute affine logarithmic height
`h > 4n log n`, and the perturbation must have absolute affine logarithmic height at most
`n⁻¹ exp (-(5n)^(3n)) (1 + h)`. If their coordinatewise product sums to one, it has twisted
height at most `Q ^ (-δ)` in one of the systems, with `Q = exp ((4n + 1) h) > n ^ (2 / δ)`
and `δ = 1/(2n(4n + 1))`. -/
theorem exists_finset_forall_twistedHeight_le_of_large_height
    (S : Finset (HeightOneSpectrum (𝓞 K))) {n r : ℕ} (hn : 2 ≤ n)
    {Γ : Subgroup (Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K)}
    (hr : Module.rank ℤ (Additive Γ) ≤ r) :
    ∃ B : Finset ((Place K → Fin (n + 1)) × (Place K → Fin n → ℝ)),
      B.card ≤ (1 + 8 * n ^ 2) ^ r ∧
      (∀ b ∈ B,
        (∀ v ∉ S, b.1 (.inl v) = 0 ∧ b.2 (.inl v) = 0) ∧
        (∀ v, ∑ i, b.2 v i = 0) ∧ (∑ᶠ v, ⨆ i, b.2 v i) ≤ 1) ∧
      ∀ (x : Γ) (z : Fin n → (S : Set (HeightOneSpectrum (𝓞 K))).unit K),
        let h := absoluteLogHeightAff (fun i ↦ ((x.val i : Kˣ) : K))
        let Q := exp ((4 * n + 1) * h)
        let δ := (1 / (2 * n * (4 * n + 1)) : ℝ)
        let y : Fin n → K := fun i ↦ ((x.val i : Kˣ) : K) * (z i : Kˣ)
        4 * n * log n < h →
        absoluteLogHeightAff (fun i ↦ ((z i : Kˣ) : K)) ≤
          (n : ℝ)⁻¹ * exp (-((5 * n : ℝ) ^ (3 * n))) * (1 + h) →
        (∑ i, y i) = 1 →
        ∃ b ∈ B, (n : ℝ) ^ (2 / δ) < Q ∧
          twistedHeight (fun v i k ↦ unitEquationForms K (b.1 v) i k) b.2 Q y ≤ Q ^ (-δ) := by
  classical
  obtain ⟨patterns, hcard, hbalanced, hcover⟩ :=
    exists_finset_forall_sum_abs_log_normAbs_sub_mul_le S (by omega) hr
  have hsystem (m : patterns) := exists_twistedHeight_le_of_log_pattern S hn m.val
    (sum_eq_zero fun i _ ↦ (hbalanced m.val m.property).1 i)
    (hbalanced m.val m.property).2.1
  choose omitted weights hout hsum habs hheight using hsystem
  have hc (m : patterns) : HasFiniteSupport (weights m) := by
    refine (S.disjSum (univ : Finset (InfinitePlace K))).finite_toSet.subset
      (support_subset_iff'.mpr ?_)
    rintro (v | v) hv
    · exact (hout m v (by simpa using hv)).2
    · simp at hv
  let L (m : patterns) (v : Place K) := unitEquationForms K (omitted m v)
  have hL (m : patterns) (v : Place K) : LinearIndependent K (L m v) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (by simp)
  have hLfin (m : patterns) : (Set.range (L m)).Finite :=
    (Set.finite_range (unitEquationForms K (n := n))).subset (Set.range_comp_subset_range _ _)
  choose centered hcenterout hcentersum hcentermax hshift using fun m : patterns ↦
    exists_centered_weights_twistedHeight_eq (by omega) (hL m) (hLfin m) (hc m) (hsum m)
  let system (m : patterns) := (omitted m, centered m)
  have hcount : patterns.card ≤ (1 + 8 * n ^ 2) ^ r := by exact_mod_cast hcard
  refine ⟨patterns.attach.image system, card_image_le.trans (by simpa only [card_attach]
    using hcount), ?_, ?_⟩
  · intro b hb
    obtain ⟨m, -, rfl⟩ := mem_image.mp hb
    exact ⟨fun v hv ↦ ⟨(hout m v hv).1, hcenterout m _ (hout m v hv).2⟩,
      hcentersum m, (hcentermax m).trans (habs m)⟩
  · intro x z h Q δ y hlarge hz hy
    have hn1 : 1 ≤ n := by omega
    have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn1
    have hpos : 0 < h := (mul_nonneg (by positivity) (log_nonneg hn')).trans_lt hlarge
    obtain ⟨m, hm, herr⟩ := hcover x hpos
    let pattern : patterns := ⟨m, hm⟩
    obtain ⟨hQ, hyHeight⟩ := hheight pattern x.val z hlarge hz herr hy
    exact ⟨system pattern, mem_image_of_mem _ (mem_attach _ _), hQ,
      (hshift pattern (Q := Q) (exp_pos _) y).le.trans hyHeight⟩

end TauCeti.NumberField.SUnit
