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
chooses retained forms and weights for each pattern. Subtracting the local means leaves the
twisted height unchanged because the original weights sum to zero over all places. The
resulting systems for the parametric Subspace Theorem work uniformly over the large solutions
and their perturbations.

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

-- The local means have total sum zero, so this shift preserves every twisted height.
private theorem exists_centered_weights {n : ℕ} (hn : 0 < n)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (j : Place K → Fin (n + 1))
    (c : Place K → Fin n → ℝ) (hout : ∀ v ∉ S, c (.inl v) = 0)
    (hsum : (∑ᶠ v, ∑ i, c v i) = 0) (habs : (∑ᶠ v, ∑ i, |c v i|) ≤ 1) :
    ∃ d : Place K → Fin n → ℝ, (∀ v ∉ S, d (.inl v) = 0) ∧
      (∀ v, ∑ i, d v i = 0) ∧ (∑ᶠ v, ⨆ i, d v i) ≤ 1 ∧
      ∀ {Q : ℝ}, 0 < Q → ∀ y : Fin n → K,
        twistedHeight (fun v i k ↦ unitEquationForms K (j v) i k) d Q y =
          twistedHeight (fun v i k ↦ unitEquationForms K (j v) i k) c Q y := by
  classical
  have hc : HasFiniteSupport c := by
    refine (S.disjSum (univ : Finset (InfinitePlace K))).finite_toSet.subset ?_
    rintro (v | v) hv
    · by_contra hmem
      exact hv (hout v (by simpa using hmem))
    · simp
  have hsupport {f : Place K → ℝ} (hf : ∀ v, c v = 0 → f v = 0) : HasFiniteSupport f :=
    hc.subset fun v hv hc0 ↦ hv (hf v hc0)
  let θ (v : Place K) := (∑ i, c v i) / (n : ℝ)
  let d (v : Place K) (i : Fin n) := c v i - θ v
  have hθ : HasFiniteSupport θ := hsupport fun v hv ↦ by simp [θ, hv]
  have hθsum : (∑ᶠ v, θ v) = 0 := by
    simp only [θ, div_eq_mul_inv, ← finsum_mul, hsum, zero_mul]
  have hd (v) (hv : c v = 0) : d v = 0 := by
    ext i
    simp [d, θ, hv]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine ⟨d, fun v hv ↦ hd _ (hout v hv), ?_, ?_, ?_⟩
  · intro v
    simp [d, θ, sum_sub_distrib, nsmul_eq_mul, ← mul_div_assoc, hn0]
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hmass : HasFiniteSupport (fun v ↦ ∑ i, |c v i|) :=
      hsupport fun v hv ↦ by simp [hv]
    have hmax : HasFiniteSupport (fun v ↦ ⨆ i, d v i) :=
      hsupport fun v hv ↦ by simp [hd v hv]
    refine (finsum_le_finsum hmax (hmass.sub hθ) fun v ↦ ciSup_le fun i ↦ ?_).trans ?_
    · exact sub_le_sub_right ((le_abs_self _).trans
        (single_le_sum (fun k _ ↦ abs_nonneg (c v k)) (mem_univ i))) _
    · simpa only [Pi.sub_apply, finsum_sub_distrib hmass hθ, hθsum, sub_zero] using habs
  · intro Q hQ y
    let L (v : Place K) := unitEquationForms K (j v)
    have hL : ∀ v, LinearIndependent K (L v) :=
      fun v ↦ Matrix.linearIndependent_rows_of_det_ne_zero (by simp)
    have hLfin : (Set.range L).Finite :=
      (Set.finite_range (unitEquationForms K (n := n))).subset (Set.range_comp_subset_range _ _)
    simpa only [hθsum, Real.rpow_zero, one_mul] using twistedHeight_shift hQ hL hLfin hc hθ y

/-- For a group of `n`-tuples of S-units of rank at most `r`, at most `(1 + 8n²)^r` systems
of retained forms and centered weights suffice for all large perturbed unit-equation solutions.
For each system the forms are the coordinate forms outside `S` and the infinite places,
and the weights there are zero. The weights sum to zero at each place and their local maxima
sum to at most one. If the unperturbed tuple has absolute affine logarithmic
height `h > 4n log n`, the product tuple of sum one has twisted height at most `Q ^ (-δ)`
in one of the systems, with `Q = exp ((4n + 1) h) > n ^ (2 / δ)` and `δ = 1/(2n(4n + 1))`. -/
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
  choose centered hcenterout hcentersum hcentermax hshift using fun m : patterns ↦
    exists_centered_weights (by omega) S (omitted m) (weights m)
      (fun v hv ↦ (hout m v hv).2) (hsum m) (habs m)
  let system (m : patterns) := (omitted m, centered m)
  have hcount : patterns.card ≤ (1 + 8 * n ^ 2) ^ r := by exact_mod_cast hcard
  refine ⟨patterns.attach.image system, card_image_le.trans (by simpa only [card_attach]
    using hcount), ?_, ?_⟩
  · intro b hb
    obtain ⟨m, -, rfl⟩ := mem_image.mp hb
    exact ⟨fun v hv ↦ ⟨(hout m v hv).1, hcenterout m v hv⟩, hcentersum m, hcentermax m⟩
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
