/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Analysis.CStarAlgebra.SpecialFunctions.PosPart
import TauCeti.Analysis.SpecialFunctions.Ramp

/-!
# Projections in monotone σ-complete C⋆-algebras

If every bounded increasing sequence of a C⋆-algebra has a least upper bound, then its projections
span a norm dense subspace (`CStarAlgebra.topologicalClosure_span_isStarProjection_eq_top`).
C⋆-algebras with a predual and the algebra of bounded Borel functions on a topological space satisfy
the hypothesis. The algebra `C([0, 1])` does not, and its only projections are `0` and `1`.

For a positive contraction `a` one gets a projection `p` with `p ≤ 3 • a` and `‖3 • a - p‖ ≤ 2` as
the least upper bound of continuous functions of `a`. Then `(3 • a - p) / 2` is again a positive
contraction, so that `a` is a norm convergent series of multiples of projections.

## References

* S. Sakai, *C*-algebras and W*-algebras*, Springer, 1971, Proposition 1.3.1 and Lemma 1.7.5, for
  W⋆-algebras, where the density follows from the spectrum of a maximal commutative subalgebra
  being a Stonean space.
-/

public section

open Metric Set TauCeti

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Ramps that increase to the indicator function of `(1 / 3, ∞)`. The first one is `0` left of
`1 / 2` and `1` right of `2 / 3`. -/
private noncomputable def rampSeq (n : ℕ) : ℝ → ℝ := ramp (1 / 3 + 1 / 6 / 2 ^ n) (1 / 6 / 2 ^ n)

@[fun_prop]
private theorem continuous_rampSeq (n : ℕ) : Continuous (rampSeq n) := continuous_ramp _ _

private theorem rampSeq_eq_zero (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 3) : rampSeq n t = 0 :=
  have h : (0 : ℝ) < 1 / 6 / 2 ^ n := by positivity
  ramp_eq_zero h.le (by linarith)

@[simp]
private theorem rampSeq_zero_right (n : ℕ) : rampSeq n 0 = 0 := rampSeq_eq_zero n (by norm_num)

/-- Each of the ramps is `1` where the preceding one is not `0`. -/
private theorem rampSeq_succ_eq_one {n : ℕ} {t : ℝ} (h : rampSeq n t ≠ 0) :
    rampSeq (n + 1) t = 1 := by
  have := (ramp_eq_zero_iff (s := 1 / 3 + 1 / 6 / 2 ^ n) (by positivity)).not.1 h
  refine ramp_eq_one (by positivity) ?_
  rw [pow_succ, ← div_div]
  linarith

private theorem monotone_rampSeq (t : ℝ) : Monotone fun n ↦ rampSeq n t := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases h : rampSeq n t = 0
  · exact h.trans_le (ramp_nonneg _ _ _)
  · exact (ramp_le_one _ _ t).trans_eq (rampSeq_succ_eq_one h).symm

private theorem rampSeq_le_min (n : ℕ) {t : ℝ} (ht : 0 ≤ t) : rampSeq n t ≤ min (3 * t) 1 := by
  rcases le_total t (1 / 3) with h | h
  · rw [rampSeq_eq_zero n h]
    positivity
  · exact (ramp_le_one _ _ t).trans_eq (min_eq_right (by linarith)).symm

/-- If a least upper bound `p` of nonnegative elements `e n` has norm at most `1`, and
`e m * e (m + 1) * e m = e m * e m` for all `m`, then `p` is a projection. -/
private theorem isStarProjection_of_isLUB {e : ℕ → A} {p : A} (hp : IsLUB (range e) p)
    (he0 : ∀ n, 0 ≤ e n) (hp1 : ‖p‖ ≤ 1)
    (he : ∀ n, e n * e (n + 1) * e n = e n * e n) : IsStarProjection p := by
  have hep (n) : e n ≤ p := hp.1 ⟨n, rfl⟩
  have hp0 : 0 ≤ p := (he0 0).trans (hep 0)
  have hesa (n) : star (e n) = e n := (he0 n).isSelfAdjoint.star_eq
  have hpsa : star p = p := hp0.isSelfAdjoint.star_eq
  have hpp : p * p ≤ p := CStarAlgebra.mul_self_le_of_nonneg_of_norm_le_one hp0 hp1
  -- `p` acts as a unit on every `e m`, because `e (m + 1) ≤ p` does.
  have hpe (m) : p * e m = e m := by
    have h1 : e m * e m ≤ e m * p * e m := by
      simpa [hesa, he] using star_left_conjugate_le_conjugate (hep (m + 1)) (e m)
    have h2 : e m * (p * p) * e m ≤ e m * p * e m := by
      simpa [hesa] using star_left_conjugate_le_conjugate hpp (e m)
    have h3 : star (e m - p * e m) * (e m - p * e m) =
        (e m * e m - e m * p * e m) + (e m * (p * p) * e m - e m * p * e m) := by
      simp only [star_sub, star_mul, hesa, hpsa]
      noncomm_ring
    have h4 := star_mul_self_eq_zero.1 <| (h3.trans_le
      (add_nonpos (sub_nonpos.2 h1) (sub_nonpos.2 h2))).antisymm (star_mul_self_nonneg _)
    exact (sub_eq_zero.1 h4).symm
  refine ⟨le_antisymm hpp (hp.2 (forall_mem_range.2 fun m ↦ ?_)), hp0.isSelfAdjoint⟩
  have hep' : e m * p = e m := by simpa [hesa, hpsa] using congrArg star (hpe m)
  calc e m = star p * e m * p := by rw [hpsa, hpe, hep']
    _ ≤ ‖e m‖ • (star p * p) := CStarAlgebra.star_left_conjugate_le_norm_smul p (e m)
    _ ≤ star p * p := smul_le_of_le_one_left (star_mul_self_nonneg p)
      ((CStarAlgebra.norm_le_norm_of_le_of_nonneg (hep m) (he0 m)).trans hp1)
    _ = p * p := by rw [hpsa]

/-- A least upper bound `p` of continuous functions of `a` that increase to the indicator function
of `(1 / 3, ∞)` is a projection with `p ≤ 3 • a` and `‖3 • a - p‖ ≤ 2`. -/
private theorem exists_isStarProjection
    (hA : ∀ e : ℕ → A, Monotone e → BddAbove (range e) → ∃ w, IsLUB (range e) w)
    {a : A} (h0 : 0 ≤ a) (h1 : ‖a‖ ≤ 1) :
    ∃ p : A, IsStarProjection p ∧ p ≤ (3 : ℝ) • a ∧ ‖(3 : ℝ) • a - p‖ ≤ 2 := by
  have hsp {t : ℝ} (ht : t ∈ quasispectrum ℝ a) : 0 ≤ t ∧ t ≤ 1 :=
    ⟨quasispectrum_nonneg_of_nonneg a h0 t ht,
      (Real.le_norm_self t).trans ((quasispectrum.norm_le_norm_of_mem ht).trans h1)⟩
  let e (n : ℕ) : A := cfcₙ (rampSeq n) a
  let g : A := cfcₙ (fun t : ℝ ↦ min (3 * t) 1) a
  have he0 (n) : 0 ≤ e n := cfcₙ_nonneg fun t _ ↦ ramp_nonneg _ _ t
  have heg (n) : e n ≤ g := cfcₙ_mono fun t ht ↦ rampSeq_le_min n (hsp ht).1
  have hg3 : g ≤ (3 : ℝ) • a := by
    rw [← cfcₙ_const_mul_id (3 : ℝ) a]
    exact cfcₙ_mono fun t _ ↦ min_le_left _ _
  have hg1 : ‖g‖ ≤ 1 := norm_cfcₙ_le fun t ht ↦ by
    rw [Real.norm_of_nonneg (le_min (by linarith [(hsp ht).1]) zero_le_one)]
    exact min_le_right _ _
  obtain ⟨p, hp⟩ := hA e (fun m n h ↦ cfcₙ_mono fun t _ ↦ monotone_rampSeq t h)
    ⟨g, forall_mem_range.2 heg⟩
  have hpg : p ≤ g := hp.2 (forall_mem_range.2 heg)
  have hep : e 0 ≤ p := hp.1 ⟨0, rfl⟩
  refine ⟨p, isStarProjection_of_isLUB hp he0 ?_ fun n ↦ ?_, hpg.trans hg3, ?_⟩
  · exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hpg ((he0 0).trans hep)).trans hg1
  · simp only [e]
    rw [← cfcₙ_mul _ _ a, ← cfcₙ_mul _ _ a, ← cfcₙ_mul _ _ a]
    refine cfcₙ_congr fun t _ ↦ ?_
    by_cases h : rampSeq n t = 0
    · simp [h]
    · simp [rampSeq_succ_eq_one h]
  · refine (CStarAlgebra.norm_le_norm_of_le_of_nonneg (sub_le_sub_left hep _)
      (sub_nonneg.2 (hpg.trans hg3))).trans ?_
    rw [← cfcₙ_const_mul_id (3 : ℝ) a, ← cfcₙ_sub _ _ a]
    refine norm_cfcₙ_le fun t ht ↦ abs_le.2 ?_
    have h2 : 0 ≤ rampSeq 0 t := ramp_nonneg _ _ t
    have h3 : rampSeq 0 t ≤ 1 := ramp_le_one _ _ t
    refine ⟨by linarith [(hsp ht).1], ?_⟩
    rcases le_total t (2 / 3) with h | h
    · linarith
    · have : rampSeq 0 t = 1 := ramp_eq_one (by norm_num) (by norm_num; linarith)
      linarith [(hsp ht).2]

/-- If every bounded increasing sequence of a C⋆-algebra has a least upper bound, then the linear
span of its projections is norm dense. -/
theorem CStarAlgebra.topologicalClosure_span_isStarProjection_eq_top
    (hA : ∀ e : ℕ → A, Monotone e → BddAbove (range e) → ∃ w, IsLUB (range e) w) :
    (Submodule.span ℂ {p : A | IsStarProjection p}).topologicalClosure = ⊤ := by
  set K := (Submodule.span ℂ {p : A | IsStarProjection p}).topologicalClosure
  have hK {p : A} (hp : IsStarProjection p) : p ∈ K :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span hp)
  have key (n : ℕ) : ∀ a : A, 0 ≤ a → ‖a‖ ≤ 1 → ∃ q ∈ K, ‖a - q‖ ≤ (2 / 3) ^ n := by
    induction n with
    | zero => exact fun a _ h1 ↦ ⟨0, K.zero_mem, by simpa using h1⟩
    | succ n ih =>
      intro a h0 h1
      obtain ⟨p, hp, h2, h3⟩ := exists_isStarProjection hA h0 h1
      obtain ⟨q, hq, h4⟩ := ih ((1 / 2 : ℝ) • ((3 : ℝ) • a - p))
        (smul_nonneg (by norm_num) (sub_nonneg.2 h2)) (by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
          linarith)
      refine ⟨(1 / 3 : ℂ) • p + (2 / 3 : ℂ) • q,
        K.add_mem (K.smul_mem _ (hK hp)) (K.smul_mem _ hq), ?_⟩
      have h5 : a - ((1 / 3 : ℂ) • p + (2 / 3 : ℂ) • q) =
          (2 / 3 : ℂ) • ((1 / 2 : ℝ) • ((3 : ℝ) • a - p) - q) := by
        rw [← Complex.coe_smul (3 : ℝ) a, ← Complex.coe_smul (1 / 2 : ℝ)]
        push_cast
        module
      rw [h5, norm_smul, pow_succ, mul_comm]
      gcongr
      norm_num
  rw [eq_top_iff, ← CStarAlgebra.span_nonneg_inter_unitClosedBall (A := A), Submodule.span_le]
  rintro a ⟨h0, h1⟩
  refine (Submodule.isClosed_topologicalClosure _).closure_subset
    (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (2 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨q, hq, h2⟩ := key n a h0 (by simpa using h1)
  exact ⟨q, hq, (dist_eq_norm a q).trans_lt (h2.trans_lt hn)⟩
