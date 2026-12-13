/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.CanonicalProduct.PrimaryProduct
import TauCeti.Analysis.PSeries

/-!
# Rank bounds of subsets of the complex plane

A set `Λ ⊆ ℂ` has *rank bound* `p` (`Set.HasRankBound Λ p`) when the series
`∑ λ ∈ Λ \ {0}, ‖λ‖ ^ -(p + 1)` converges. This is the convergence condition under which the
canonical product of genus `p` over `Λ` converges to an entire function with simple zeros
exactly at `Λ`. The series runs over the subtype of nonzero points, so the origin is excluded
and a set carries no enumeration multiplicities. A set has finite rank when it has some rank
bound, and its rank is the least one.

Finite rank is a growth condition on the counting function `R ↦ #(Λ ∩ closedBall 0 R)`: among sets
with finitely many points in each disk, the sets of finite rank are those whose counting function
is bounded by a polynomial in `R`. The exponents do not match exactly: rank bound `p` gives
counting exponent `p + 1`, and counting exponent `B` gives every rank bound `p` with `B < p + 1`.
The integers show that the strict inequality is needed, since they have counting exponent `1` but
no rank bound `0`.

## Main results

* `Set.HasRankBound.subset`, `Set.HasRankBound.mono_exponent`: rank bounds pass to subsets and
  to larger exponents.
* `Set.HasRankBound.countable`: a rank-bounded set is countable.
* `Set.HasRankBound.finite_inter_closedBall`: a rank-bounded set has finitely many points in each
  closed disk about the origin.
* `Set.HasRankBound.compl_mem_codiscrete`, `Set.HasRankBound.isClosed`,
  `Set.HasRankBound.isDiscrete`: a rank-bounded set is closed and discrete, so no sequence of
  other points of it converges to a point (`Set.not_hasRankBound_range_of_tendsto`).
* `Set.HasRankBound.ncard_inter_closedBall_le`: rank bound `p` gives at most
  `1 + S * R ^ (p + 1)` points in the closed disk of radius `R`.
* `Set.hasRankBound_of_ncard_inter_closedBall_le`: conversely, if the points in the disk of radius
  `R` number eventually at most `C * R ^ B`, then `Λ` has rank bound `p` for every `p + 1 > B`.
* `Set.exists_hasRankBound_iff`: a set with finitely many points in each disk has finite rank
  exactly when the number of its points in the disk of radius `R` grows polynomially in `R`.
* `Set.hasRankBound_range_iff`: for an injective family, the rank bound is summability of the
  family's inverse powers, the origin contributing the junk value `0⁻¹ = 0`.
* `Set.hasRankBound_range_intCast_iff`: the integers have rank bound `p` exactly when `0 < p`, so
  their rank is `1`.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Definition 2.1.
-/

public section

open Filter Metric Topology

namespace Set

/-- A set `Λ ⊆ ℂ` has rank bound `p` when the inverse `(p + 1)`-st powers of the norms of its
nonzero points are summable. -/
def HasRankBound (Λ : Set ℂ) (p : ℕ) : Prop :=
  Summable fun w : ↥(Λ \ {0}) ↦ (‖(w : ℂ)‖ ^ (p + 1))⁻¹

variable {Λ Λ' : Set ℂ} {p q : ℕ}

/-- The defining summability condition of a rank bound. -/
theorem hasRankBound_def :
    Λ.HasRankBound p ↔ Summable fun w : ↥(Λ \ {0}) ↦ (‖(w : ℂ)‖ ^ (p + 1))⁻¹ :=
  Iff.rfl

/-- The rank bound as summability over all of `Λ`: the origin contributes the junk value
`0⁻¹ = 0`. -/
theorem hasRankBound_iff_summable :
    Λ.HasRankBound p ↔ Summable fun w : Λ ↦ (‖(w : ℂ)‖ ^ (p + 1))⁻¹ := by
  refine (inclusion_injective (sdiff_subset (s := Λ) (t := {0}))).summable_iff
    (f := fun w : Λ ↦ (‖(w : ℂ)‖ ^ (p + 1))⁻¹) fun w hw ↦ ?_
  have hw0 : (w : ℂ) = 0 := by
    by_contra h
    exact hw ⟨⟨w, w.property, h⟩, rfl⟩
  simp [hw0]

/-- For an injective family, the rank bound of its range is summability of the family's inverse
powers. -/
theorem hasRankBound_range_iff {ι : Type*} {a : ι → ℂ} (ha : Function.Injective a) :
    (range a).HasRankBound p ↔ Summable fun i ↦ (‖a i‖ ^ (p + 1))⁻¹ := by
  rw [hasRankBound_iff_summable]
  exact ((Equiv.ofInjective a ha).summable_iff
    (f := fun w : range a ↦ (‖(w : ℂ)‖ ^ (p + 1))⁻¹)).symm

/-- A rank bound gives summability of `(R / ‖w‖) ^ (p + 1)` over the nonzero points `w` for
every real `R`, the convergence hypothesis of the genus-`p` primary product. -/
theorem HasRankBound.summable_div_pow (h : Λ.HasRankBound p) (R : ℝ) :
    Summable fun w : ↥(Λ \ {0}) ↦ (R / ‖(w : ℂ)‖) ^ (p + 1) := by
  rw [hasRankBound_def] at h
  refine (h.mul_left (R ^ (p + 1))).congr fun w ↦ ?_
  rw [div_pow, div_eq_mul_inv]

/-- A rank bound passes to subsets. -/
theorem HasRankBound.subset (h : Λ.HasRankBound p) (hΛ : Λ' ⊆ Λ) : Λ'.HasRankBound p := by
  rw [hasRankBound_def] at h ⊢
  exact (h.comp_injective (inclusion_injective (sdiff_subset_sdiff_left (t := {0}) hΛ))).congr
    fun _ ↦ by rw [Function.comp_apply, coe_inclusion]

/-- A rank bound passes to every larger exponent: the finitely many points of norm below one do
not affect summability, and beyond them the summands decrease with the exponent. -/
theorem HasRankBound.mono_exponent (h : Λ.HasRankBound p) (hpq : p ≤ q) : Λ.HasRankBound q := by
  rw [hasRankBound_def] at h ⊢
  refine .of_norm_bounded_eventually h ?_
  filter_upwards [h.tendsto_cofinite_zero.eventually (gt_mem_nhds one_pos)] with w hw
  have h0 : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr w.property.2
  have h1 : 1 ≤ ‖(w : ℂ)‖ := by
    by_contra! hlt
    have hpow : ‖(w : ℂ)‖ ^ (p + 1) < 1 := pow_lt_one₀ h0.le hlt (by omega)
    exact (one_lt_inv₀ (by positivity)).mpr hpow |>.not_gt hw
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))

/-- Every finite set has every rank bound. -/
theorem _root_.Set.Finite.hasRankBound (hΛ : Λ.Finite) : Λ.HasRankBound p :=
  have := (hΛ.sdiff (t := {0})).to_subtype
  .of_finite

/-- The empty set has every rank bound. -/
@[simp]
theorem hasRankBound_empty : (∅ : Set ℂ).HasRankBound p :=
  finite_empty.hasRankBound

/-- A rank-bounded set is countable: the summands are positive, so the nonzero points form the
countable support of a summable family. -/
theorem HasRankBound.countable (h : Λ.HasRankBound p) : Λ.Countable := by
  rw [hasRankBound_def] at h
  have hsupp : Function.support (fun w : ↥(Λ \ {0}) ↦ (‖(w : ℂ)‖ ^ (p + 1))⁻¹) = univ := by
    ext w
    simp [show (w : ℂ) ≠ 0 from w.property.2]
  have hdiff : (Λ \ {0}).Countable :=
    countable_coe_iff.mp (countable_univ_iff.mp (hsupp ▸ h.countable_support))
  exact (hdiff.union (countable_singleton 0)).mono
    (by rw [sdiff_union_self]; exact subset_union_left)

/-- A rank-bounded set has only finitely many points in each closed disk about the origin. -/
theorem HasRankBound.finite_inter_closedBall (h : Λ.HasRankBound p) (R : ℝ) :
    (Λ ∩ closedBall 0 R).Finite := by
  have hfin : {w : ↥(Λ \ {0}) | ¬R < ‖(w : ℂ)‖}.Finite :=
    (Complex.tendsto_norm_cofinite_atTop_of_summable_div_pow (p := fun _ ↦ p)
      (fun w ↦ w.property.2) fun R _ ↦ h.summable_div_pow R).eventually_gt_atTop R
  refine ((hfin.image Subtype.val).union (finite_singleton 0)).subset ?_
  rintro z ⟨hzΛ, hzR⟩
  by_cases hz : z = 0
  · exact Or.inr hz
  · exact Or.inl ⟨⟨z, hzΛ, hz⟩, not_lt.mpr (mem_closedBall_zero_iff.mp hzR), rfl⟩

/-- The integers have rank bound `p` exactly when `0 < p`: the harmonic series over `ℤ` diverges
and the series of inverse squares converges, so their rank is `1`. -/
theorem hasRankBound_range_intCast_iff :
    (range ((↑) : ℤ → ℂ)).HasRankBound p ↔ 0 < p := by
  rw [hasRankBound_range_iff Int.cast_injective]
  have hfun : (fun n : ℤ ↦ (‖(n : ℂ)‖ ^ (p + 1))⁻¹) = fun n : ℤ ↦ |1 / (n : ℝ) ^ (p + 1)| := by
    ext n
    simp [abs_inv, abs_pow, Complex.norm_intCast]
  rw [hfun, summable_abs_iff, Real.summable_one_div_int_pow]
  omega

/-! ### Discreteness -/

/-- The complement of a rank-bounded set is codiscrete: each point has a neighbourhood, an open disk
about the origin, meeting `Λ` in finitely many points. -/
theorem HasRankBound.compl_mem_codiscrete (h : Λ.HasRankBound p) : Λᶜ ∈ codiscrete ℂ := by
  rw [codiscrete, codiscreteWithin_iff_locallyFiniteComplementWithin]
  intro z _
  refine ⟨ball 0 (‖z‖ + 1), isOpen_ball.mem_nhds (by simp), ?_⟩
  refine (h.finite_inter_closedBall (‖z‖ + 1)).subset ?_
  rintro w ⟨hw, hwΛ⟩
  simp only [mem_sdiff, mem_univ, mem_compl_iff, not_not, true_and] at hwΛ
  exact ⟨hwΛ, ball_subset_closedBall hw⟩

/-- A rank-bounded set is closed. -/
theorem HasRankBound.isClosed (h : Λ.HasRankBound p) : IsClosed Λ :=
  (compl_mem_codiscrete_iff.mp h.compl_mem_codiscrete).1

/-- A rank-bounded set is discrete. -/
theorem HasRankBound.isDiscrete (h : Λ.HasRankBound p) : IsDiscrete Λ :=
  (compl_mem_codiscrete_iff.mp h.compl_mem_codiscrete).2

/-- The range of a sequence converging to `z` through points eventually different from `z` has no
rank bound: a rank-bounded set is closed and discrete. -/
theorem not_hasRankBound_range_of_tendsto {u : ℕ → ℂ} {z : ℂ} (hu : ∀ᶠ n in atTop, u n ≠ z)
    (hlim : Tendsto u atTop (𝓝 z)) : ¬(range u).HasRankBound p := by
  intro h
  have hdisj := isClosed_and_discrete_iff.mp ⟨h.isClosed, h.isDiscrete⟩ z
  have ht : Tendsto u atTop (𝓝[≠] z ⊓ 𝓟 (range u)) :=
    tendsto_inf.mpr ⟨tendsto_nhdsWithin_iff.mpr ⟨hlim, hu⟩,
      tendsto_principal.mpr (.of_forall mem_range_self)⟩
  exact ht.neBot.ne hdisj.eq_bot

/-! ### Counting points in disks -/

/-- If `Λ` has finitely many points in the closed disk of radius `R`, then finitely many nonzero
points of `Λ` have norm at most `R`. -/
private theorem finite_setOf_norm_le {R : ℝ} (hfin : (Λ ∩ closedBall 0 R).Finite) :
    {w : ↥(Λ \ {0}) | ‖(w : ℂ)‖ ≤ R}.Finite :=
  Finite.of_finite_image (hfin.subset
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w.property.1, mem_closedBall_zero_iff.mpr hw⟩))
    Subtype.val_injective.injOn

/-- A set with rank bound `p` has at most `1 + S * R ^ (p + 1)` points in the closed disk of
radius `R ≥ 0`, where `S = ∑ λ ∈ Λ \ {0}, ‖λ‖ ^ -(p + 1)`; the `1` accounts for the origin. -/
theorem HasRankBound.ncard_inter_closedBall_le (h : Λ.HasRankBound p) {R : ℝ} (hR : 0 ≤ R) :
    ((Λ ∩ closedBall 0 R).ncard : ℝ) ≤
      1 + (∑' w : ↥(Λ \ {0}), (‖(w : ℂ)‖ ^ (p + 1))⁻¹) * R ^ (p + 1) := by
  classical
  set N : Set ↥(Λ \ {0}) := {w | ‖(w : ℂ)‖ ≤ R}
  have hsub : Λ ∩ closedBall 0 R ⊆ insert 0 (Subtype.val '' N) := by
    rintro z ⟨hzΛ, hzR⟩
    by_cases hz : z = 0
    · exact Or.inl hz
    · exact Or.inr ⟨⟨z, hzΛ, hz⟩, mem_closedBall_zero_iff.mp hzR, rfl⟩
  have hN : N.Finite := finite_setOf_norm_le (h.finite_inter_closedBall R)
  have hcard : (Λ ∩ closedBall 0 R).ncard ≤ N.ncard + 1 := by
    refine (ncard_le_ncard hsub ((hN.image _).insert 0)).trans ?_
    exact (ncard_insert_le _ _).trans_eq (by rw [ncard_image_of_injective _ Subtype.val_injective])
  -- Each nonzero point of the disk contributes at least `R ^ -(p + 1)` to the series.
  have hN' : (N.ncard : ℝ) ≤ (∑' w : ↥(Λ \ {0}), (‖(w : ℂ)‖ ^ (p + 1))⁻¹) * R ^ (p + 1) := by
    have hle := Finset.card_nsmul_le_sum hN.toFinset
      (fun w ↦ R ^ (p + 1) * (‖(w : ℂ)‖ ^ (p + 1))⁻¹) 1 fun w hw ↦ by
        have hw0 : 0 < ‖(w : ℂ)‖ ^ (p + 1) := pow_pos (norm_pos_iff.mpr w.property.2) _
        rw [le_mul_inv_iff₀ hw0, one_mul]
        exact pow_le_pow_left₀ (norm_nonneg _) (hN.mem_toFinset.mp hw) _
    rw [nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hle
    rw [ncard_eq_toFinset_card N hN, mul_comm]
    refine hle.trans ?_
    gcongr
    exact (hasRankBound_def.mp h).sum_le_tsum _ fun _ _ ↦ by positivity
  have hcard' : ((Λ ∩ closedBall 0 R).ncard : ℝ) ≤ N.ncard + 1 := by exact_mod_cast hcard
  linarith

/-- If `Λ` has finitely many points in each closed disk about the origin, and the number of its
points in the disk of radius `R` is eventually at most `C * R ^ B` with `B < p + 1`, then `Λ` has
rank bound `p`. -/
theorem hasRankBound_of_ncard_inter_closedBall_le {C B : ℝ}
    (hfin : ∀ R, (Λ ∩ closedBall 0 R).Finite) (hB : B < p + 1)
    (hcount : ∀ᶠ R in atTop, ((Λ ∩ closedBall 0 R).ncard : ℝ) ≤ C * R ^ B) :
    Λ.HasRankBound p := by
  -- Apply the dyadic counting criterion to the radii `max 1 ‖w‖` of the nonzero points.
  let r : ↥(Λ \ {0}) → ℝ := fun w ↦ max 1 ‖(w : ℂ)‖
  have hsub (R : ℝ) : Subtype.val '' {w | r w ≤ R} ⊆ Λ ∩ closedBall 0 R := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨w.property.1, mem_closedBall_zero_iff.mpr ((le_max_right _ _).trans hw)⟩
  have hfinite (R : ℝ) : {w | r w ≤ R}.Finite :=
    (finite_setOf_norm_le (hfin R)).subset fun _ (hw : max 1 _ ≤ R) ↦ (le_max_right _ _).trans hw
  have hs := TauCeti.summable_mul_rpow_of_count_growth r (fun _ ↦ 1) (fun _ ↦ le_max_left _ _)
    (fun _ ↦ zero_le_one) hfinite (p := (p + 1 : ℝ)) (by positivity) hB
    (hcount.mono fun R hR ↦ by
      have := (hfinite R).to_subtype
      rw [tsum_const, Nat.card_coe_set_eq, nsmul_one]
      refine le_trans ?_ hR
      rw [← ncard_image_of_injective _ Subtype.val_injective]
      exact_mod_cast ncard_le_ncard (hsub R) (hfin R))
  -- The radius `max 1 ‖w‖` differs from `‖w‖` only at the finitely many points in the unit disk.
  rw [hasRankBound_def]
  refine hs.congr_cofinite ?_
  filter_upwards [(hfinite 1).compl_mem_cofinite] with w hw
  have h1 : 1 ≤ ‖(w : ℂ)‖ := by
    by_contra! hlt
    exact hw (max_le le_rfl hlt.le)
  simp only [r, max_eq_right h1, one_mul]
  rw [Real.rpow_neg (norm_nonneg _)]
  norm_cast

/-- A set with finitely many points in each closed disk about the origin has finite rank exactly
when the number of its points in the disk of radius `R` is bounded by a polynomial in `R`. -/
theorem exists_hasRankBound_iff (hfin : ∀ R, (Λ ∩ closedBall 0 R).Finite) :
    (∃ p, Λ.HasRankBound p) ↔
      ∃ C : ℝ, ∃ d : ℕ, ∀ R, 0 ≤ R → ((Λ ∩ closedBall 0 R).ncard : ℝ) ≤ C * (1 + R) ^ d := by
  constructor
  · rintro ⟨p, h⟩
    set S := ∑' w : ↥(Λ \ {0}), (‖(w : ℂ)‖ ^ (p + 1))⁻¹
    refine ⟨1 + S, p + 1, fun R hR ↦ (h.ncard_inter_closedBall_le hR).trans ?_⟩
    have h1 : 1 ≤ (1 + R) ^ (p + 1) := one_le_pow₀ (by linarith)
    have h2 : R ^ (p + 1) ≤ (1 + R) ^ (p + 1) := pow_le_pow_left₀ hR (by linarith) _
    have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
    nlinarith
  · rintro ⟨C, d, hC⟩
    refine ⟨d, hasRankBound_of_ncard_inter_closedBall_le (C := C * 2 ^ d) (B := d) hfin
      (by linarith) ?_⟩
    have hC0 : 0 ≤ C := by simpa using (Nat.cast_nonneg _).trans (hC 0 le_rfl)
    filter_upwards [eventually_ge_atTop 1] with R hR
    rw [Real.rpow_natCast]
    calc ((Λ ∩ closedBall 0 R).ncard : ℝ) ≤ C * (1 + R) ^ d := hC R (by linarith)
      _ ≤ C * (2 * R) ^ d := by gcongr; linarith
      _ = C * 2 ^ d * R ^ d := by ring

/-! ### Examples -/

/-- The points `1 / (n + 1)` accumulate at the origin, so they have no rank bound. -/
example : ¬(range fun n : ℕ ↦ 1 / ((n : ℂ) + 1)).HasRankBound p :=
  not_hasRankBound_range_of_tendsto
    (.of_forall fun n ↦ one_div_ne_zero (Nat.cast_add_one_ne_zero n))
    tendsto_one_div_add_atTop_nhds_zero_nat

end Set
