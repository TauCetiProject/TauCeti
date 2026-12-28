/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.HarderNarasimhan.MaxSlope
public import TauCeti.Order.HarderNarasimhan.Shift
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Harder–Narasimhan series under modifications of bounded slope growth

Let `D` and `D'` be ranks and degrees on lattices `L` and `L'`, and let `e : L ≃o L'` be an
isomorphism that preserves the rank. The slopes of the intervals of `L` *grow by at most `M`* along
`e` if `slope (e x) (e y) ≤ slope x y + M` for all `x < y`. For example, a modification of vector
bundles on a curve identifies the lattices of saturated subsheaves of the two bundles through the
common generic fibre, and a bound on the modification bounds the growth of the slopes.

This file proves two stability results for Harder–Narasimhan series.

* Let the slopes grow by at most `M` along `e` and by at most `N` along `e.symm`, and let `p` and
  `q` be Harder–Narasimhan series for `D` and `D'` whose ends correspond under `e`. Then `e` maps
  the common end of two consecutive steps of `p` whose slopes differ by more than `M + N` to a term
  of `q`.
* Let the slopes of `D` grow by at most `M` along an automorphism `φ` of `L` that fixes the ends of
  a Harder–Narasimhan series for `D`. Then `φ` fixes the common end of two consecutive steps whose
  slopes differ by more than `M`. Here a bound in one direction suffices, because `φ` preserves the
  rank. The inequality must be strict: a worked example at the end of the file moves a term at which
  the slopes drop by exactly `M`.

## Main definitions

* `TauCeti.RankDegree.SlopeGrowthLE`: the isomorphism `e` preserves the rank, and it raises the
  degree of each quotient `y / x` by at most `M` times the rank of the quotient.

## Main results

* `TauCeti.RankDegree.slopeGrowthLE_iff_slope_le`: the definition in terms of slopes.
* `TauCeti.RankDegree.SlopeGrowthLE.isCompatible_symm`: if the slopes grow by at most `M` along
  `e`, then `e.symm` and `e` are compatible with `D'` and the degree of `D` shifted by `-M`.
* `TauCeti.RankDegree.SlopeGrowthLE.maxSlope_le`: the maximal slope grows by at most `M`.
* `TauCeti.RankDegree.SlopeGrowthLE.le_apply_of_isThresholdPiece`: the threshold piece for `D'` at
  `ν` lies below the image of the threshold piece for `D` at `μ` if `μ + M ≤ ν`.
* `TauCeti.RankDegree.SlopeGrowthLE.isThresholdPiece_apply`: if the slopes grow by at most `M` along
  `e` and by at most `N` along `e.symm`, then `e` maps an element that is the threshold piece at
  both `μ` and `ν`, where `μ + (M + N) ≤ ν`, to a threshold piece.
* `TauCeti.RankDegree.SlopeGrowthLE.le_apply_succ_of_slope_add_lt`: let `p` and `q` be
  Harder–Narasimhan series for `D` and `D'` such that the ends of `q` lie below the images of the
  ends of `p`. The steps of `q` whose slopes exceed that of a step `j` of `p` by more than `M` end
  below the image of the start of `j`, if `j` is not the first step.
* `TauCeti.RankDegree.SlopeGrowthLE.exists_apply_eq_of_slope_add_lt`: if the ends of `p` and `q`
  correspond under `e`, then `e` maps the common end of two consecutive steps of `p` whose slopes
  differ by more than `M + N` to a term of `q`.
* `TauCeti.RankDegree.SlopeGrowthLE.apply_succ_eq_of_slope_add_lt`: for an automorphism `φ` that
  fixes the ends of `p`, a bound `M` on the growth in one direction suffices, and `φ` fixes the
  common end of two consecutive steps of `p` whose slopes differ by more than `M`.
* `TauCeti.RankDegree.SlopeGrowthLE.apply_eq_of_forall_slope_add_lt`: if `φ` fixes the ends of `p`
  and all consecutive slopes differ by more than `M`, then `φ` fixes every term of `p`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem IX.7.2: modifications of bounded type of a sufficiently unstable bundle respect its
  Harder–Narasimhan filtration.
* L. Hamann, N. Imai, *Dualizing complexes on the moduli of parabolic bundles*, Proposition 4.4 and
  Lemma 4.7.
-/

public section

namespace TauCeti

namespace RankDegree

variable {L L' L'' 𝕜 : Type*} [Lattice L] [Lattice L'] [Lattice L''] [Field 𝕜] [LinearOrder 𝕜]
  [IsStrictOrderedRing 𝕜]
variable {D : RankDegree L 𝕜} {D' : RankDegree L' 𝕜} {D'' : RankDegree L'' 𝕜} {e : L ≃o L'}
  {M N μ ν : 𝕜}

/-- The slopes grow by at most `M` along the isomorphism `e : L ≃o L'`: it preserves the rank, and
it raises the degree of each quotient `y / x` by at most `M` times the rank of the quotient. -/
structure SlopeGrowthLE (D : RankDegree L 𝕜) (D' : RankDegree L' 𝕜) (e : L ≃o L') (M : 𝕜) :
    Prop where
  /-- The isomorphism preserves the rank. -/
  rank_apply (x : L) : D'.rank (e x) = D.rank x
  /-- The degree of `y / x` grows by at most `M` times its rank. -/
  degree_sub_le {x y : L} (hxy : x ≤ y) :
    D'.degree (e y) - D'.degree (e x) ≤ D.degree y - D.degree x + M * (D.rank y - D.rank x)

/-- The slopes grow by at most `M` along `e` exactly when `e` preserves the rank and the slope of
every nontrivial interval grows by at most `M`. -/
theorem slopeGrowthLE_iff_slope_le :
    D.SlopeGrowthLE D' e M ↔ (∀ x, D'.rank (e x) = D.rank x) ∧
      ∀ x y, x < y → D'.slope (e x) (e y) ≤ D.slope x y + M := by
  have key (hr : ∀ x, D'.rank (e x) = D.rank x) {x y : L} (hxy : x < y) :
      D'.slope (e x) (e y) ≤ D.slope x y + M ↔
        D'.degree (e y) - D'.degree (e x) ≤
          D.degree y - D.degree x + M * (D.rank y - D.rank x) := by
    rw [D'.slope_le_iff (e.strictMono hxy), hr, hr, add_mul,
      ← D.degree_sub_degree_eq_slope_mul hxy.le]
  refine ⟨fun h ↦ ⟨h.rank_apply, fun x y hxy ↦ (key h.rank_apply hxy).2 (h.degree_sub_le hxy.le)⟩,
    fun ⟨hr, h⟩ ↦ ⟨hr, fun {x y} hxy ↦ ?_⟩⟩
  rcases hxy.lt_or_eq with hxy | rfl
  · exact (key hr hxy).1 (h x y hxy)
  · simp

namespace SlopeGrowthLE

omit [IsStrictOrderedRing 𝕜] in
/-- The slopes do not grow along the identity. -/
protected theorem refl (D : RankDegree L 𝕜) : D.SlopeGrowthLE D (OrderIso.refl L) 0 :=
  ⟨by simp, by simp⟩

/-- Bounds on the growth of the slopes add up under composition. -/
protected theorem trans {e' : L' ≃o L''} (h : D.SlopeGrowthLE D' e M)
    (h' : D'.SlopeGrowthLE D'' e' N) : D.SlopeGrowthLE D'' (e.trans e') (M + N) where
  rank_apply x := by simp [h'.rank_apply, h.rank_apply]
  degree_sub_le {x y} hxy := by
    have h1 := h.degree_sub_le hxy
    have h2 := h'.degree_sub_le (e.monotone hxy)
    rw [h.rank_apply, h.rank_apply] at h2
    simp only [OrderIso.trans_apply]
    linarith

/-- A bound on the growth of the slopes can be increased. -/
protected theorem mono (h : D.SlopeGrowthLE D' e M) (hMN : M ≤ N) : D.SlopeGrowthLE D' e N where
  rank_apply := h.rank_apply
  degree_sub_le {_ _} hxy := (h.degree_sub_le hxy).trans
    (add_le_add_right (mul_le_mul_of_nonneg_right hMN (D.cast_rank_sub_cast_rank_nonneg hxy)) _)

/-- If the slopes grow by at most `M` along `e`, then the slope of every nontrivial interval grows
by at most `M`. -/
theorem slope_le (h : D.SlopeGrowthLE D' e M) {x y : L} (hxy : x < y) :
    D'.slope (e x) (e y) ≤ D.slope x y + M :=
  (slopeGrowthLE_iff_slope_le.1 h).2 x y hxy

/-- If the slopes grow by at most `M` along `e`, then so do the maximal slopes of nontrivial
intervals. -/
theorem maxSlope_le (h : D.SlopeGrowthLE D' e M) {a b : L} (hab : a < b) :
    D'.maxSlope (e a) (e b) ≤ D.maxSlope a b + M := by
  refine (D'.maxSlope_le_iff (e.strictMono hab)).2 fun y hay hyb ↦ ?_
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [e.lt_iff_lt] at hay
  exact (h.slope_le hay).trans
    (add_le_add_left (D.slope_le_maxSlope hay (e.le_iff_le.1 hyb)) M)

/-- If the slopes grow by at most `M` along `e`, then `e.symm` and `e`, as image and preimage, are
compatible with `D'` and the degree of `D` shifted by the constant `-M`. -/
theorem isCompatible_symm (h : D.SlopeGrowthLE D' e M) :
    IsCompatible D' (D.shift (fun _ ↦ -M) antitone_const) e.symm e where
  rank_add_rank_inf x y := by
    obtain ⟨x, rfl⟩ := e.surjective x
    simp only [rank_shift, e.symm_apply_apply, ← e.map_inf, h.rank_apply]
  degree_add_degree_inf_le x y := by
    obtain ⟨x, rfl⟩ := e.surjective x
    have := h.degree_sub_le (inf_le_left : x ⊓ y ≤ x)
    simp only [degree_shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      e.symm_apply_apply, ← e.map_inf]
    linarith

/-! ### Threshold pieces -/

/-- Let the slopes grow by at most `M` along `e`, and let `μ + M ≤ ν`. Then the threshold piece of
`[a', b']` at `ν` for `D'` lies below the image of the threshold piece of `[a, b]` at `μ` for `D`,
if `a' ≤ e a` and `b' ≤ e b`. -/
theorem le_apply_of_isThresholdPiece (h : D.SlopeGrowthLE D' e M) {a b c : L} {a' b' c' : L'}
    (hc : D.IsThresholdPiece a b μ c) (hc' : D'.IsThresholdPiece a' b' ν c') (hμν : μ + M ≤ ν)
    (ha : a' ≤ e a) (hb : b' ≤ e b) : c' ≤ e c := by
  have hs : (D.shift (fun _ ↦ -M) antitone_const).IsThresholdPiece a b (μ + M) c := by
    rwa [isThresholdPiece_shift_const_iff, add_neg_cancel_right]
  exact e.symm_apply_le.1
    (hc'.map_le hs hμν h.isCompatible_symm (e.symm_apply_le.2 ha) (e.symm_apply_le.2 hb))

/-- Let the slopes grow by at most `M` along `e` and by at most `N` along `e.symm`. If `c` is the
threshold piece of `[a, b]` for `D` at both `μ` and `ν`, then `e c` is the threshold piece of
`[e a, e b]` for `D'` at every `t` with `μ + M ≤ t` and `t + N ≤ ν`. -/
theorem isThresholdPiece_apply (h : D.SlopeGrowthLE D' e M) (h' : D'.SlopeGrowthLE D e.symm N)
    {a b c : L} {t : 𝕜} (hμ : D.IsThresholdPiece a b μ c) (hν : D.IsThresholdPiece a b ν c)
    (hμt : μ + M ≤ t) (htν : t + N ≤ ν) : D'.IsThresholdPiece (e a) (e b) t (e c) := by
  obtain ⟨c', hc'⟩ := D'.exists_isThresholdPiece (e.monotone (hμ.left_le.trans hμ.le_right)) t
  have h1 := h.le_apply_of_isThresholdPiece hμ hc' hμt le_rfl le_rfl
  have h2 := h'.le_apply_of_isThresholdPiece hc' hν htν
    (e.symm_apply_apply a).ge (e.symm_apply_apply b).ge
  rwa [h1.antisymm (e.le_symm_apply.1 h2)] at hc'

/-! ### Harder–Narasimhan series -/

section IsHNSeries

variable {p : LTSeries L} {i j : Fin p.length}

/-- Let the slopes grow by at most `M` along `e`, let `p` and `q` be Harder–Narasimhan series for
`D` and `D'` such that the ends of `q` lie below the images of the ends of `p`, and let `i` and `j`
be consecutive steps of `p`. If the slope of a step `k` of `q` exceeds the slope of `j` by more than
`M`, then the end of the step `k` lies below the image of the common end of `i` and `j`. -/
theorem le_apply_succ_of_slope_add_lt (h : D.SlopeGrowthLE D' e M) (hp : D.IsHNSeries p)
    {q : LTSeries L'} (hq : D'.IsHNSeries q) (hhead : q.head ≤ e p.head) (hlast : q.last ≤ e p.last)
    (hij : i.succ = j.castSucc) {k : Fin q.length}
    (hgap : D.slope (p j.castSucc) (p j.succ) + M < D'.slope (q k.castSucc) (q k.succ)) :
    q k.succ ≤ e (p i.succ) := by
  refine h.le_apply_of_isThresholdPiece
    (hp.isThresholdPiece_succ_min hij (lt_sub_iff_add_lt.2 hgap))
    (hq.isThresholdPiece_succ k) ?_ hhead hlast
  exact (add_le_add_left (min_le_right _ _) M).trans (sub_add_cancel _ _).le

/-- Let the slopes grow by at most `M` along `e` and by at most `N` along `e.symm`, and let `p` and
`q` be Harder–Narasimhan series for `D` and `D'` whose ends correspond under `e`. If the slopes of
the consecutive steps `i` and `j` of `p` differ by more than `M + N`, then the image of their common
end is a term of `q`. -/
theorem exists_apply_eq_of_slope_add_lt (h : D.SlopeGrowthLE D' e M)
    (h' : D'.SlopeGrowthLE D e.symm N) (hp : D.IsHNSeries p) {q : LTSeries L'}
    (hq : D'.IsHNSeries q) (hhead : q.head = e p.head) (hlast : q.last = e p.last)
    (hij : i.succ = j.castSucc)
    (hgap : D.slope (p j.castSucc) (p j.succ) + (M + N) < D.slope (p i.castSucc) (p i.succ)) :
    ∃ k, q k = e (p i.succ) := by
  -- For `D'` use the threshold `N` below the slope of `i`. The lower threshold for `D` is a minimum
  -- because `M + N` can be negative.
  refine hq.exists_eq_of_isThresholdPiece (μ := D.slope (p i.castSucc) (p i.succ) - N) ?_
  rw [hhead, hlast]
  refine h.isThresholdPiece_apply h' (hp.isThresholdPiece_succ_min hij (lt_sub_iff_add_lt.2 hgap))
    (hp.isThresholdPiece_succ i) ?_ (sub_add_cancel _ _).le
  linarith [min_le_right (D.slope (p i.castSucc) (p i.succ))
    (D.slope (p i.castSucc) (p i.succ) - (M + N))]

variable {φ : L ≃o L}

/-- Let the slopes grow by at most `M` along an automorphism `φ` that fixes the ends of a
Harder–Narasimhan series `p`. Then `φ` fixes the common end of two consecutive steps `i` and `j`
whose slopes differ by more than `M`. -/
theorem apply_succ_eq_of_slope_add_lt (h : D.SlopeGrowthLE D φ M) (hp : D.IsHNSeries p)
    (hhead : φ p.head = p.head) (hlast : φ p.last = p.last) (hij : i.succ = j.castSucc)
    (hgap : D.slope (p j.castSucc) (p j.succ) + M < D.slope (p i.castSucc) (p i.succ)) :
    φ (p i.succ) = p i.succ :=
  (D.eq_of_le_of_rank_le (h.le_apply_succ_of_slope_add_lt hp hp hhead.ge hlast.ge hij hgap)
    (h.rank_apply _).le).symm

/-- Let the slopes grow by at most `M` along an automorphism `φ` that fixes the ends of a
Harder–Narasimhan series `p`. If the slopes of any two consecutive steps of `p` differ by more than
`M`, then `φ` fixes every term of `p`. -/
theorem apply_eq_of_forall_slope_add_lt (h : D.SlopeGrowthLE D φ M) (hp : D.IsHNSeries p)
    (hhead : φ p.head = p.head) (hlast : φ p.last = p.last)
    (hgap : ∀ i j : Fin p.length, i.succ = j.castSucc →
      D.slope (p j.castSucc) (p j.succ) + M < D.slope (p i.castSucc) (p i.succ))
    (k : Fin (p.length + 1)) : φ (p k) = p k := by
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
  · rwa [p.apply_zero]
  rcases Fin.eq_castSucc_or_eq_last i.succ with ⟨j, hij⟩ | hi
  · exact h.apply_succ_eq_of_slope_add_lt hp hhead hlast hij (hgap i j hij)
  · rwa [hi, p.apply_last]

end IsHNSeries

end SlopeGrowthLE

/-- The bound in `SlopeGrowthLE.apply_succ_eq_of_slope_add_lt` is sharp. On `Bool × Bool` let the
rank count the entries `true`, and let the first factor have degree `1` and the second degree `0`,
like the coordinate lines of `𝒪(1) ⊕ 𝒪`. Swapping the factors lets the slopes grow by at most `1`.
The series `(false, false) < (true, false) < (true, true)` has slopes `1 > 0`, which differ by
exactly `1`, and the swap moves its middle term. -/
example : ∃ (D : RankDegree (Bool × Bool) ℚ) (p : LTSeries (Bool × Bool)),
    D.SlopeGrowthLE D OrderIso.prodComm 1 ∧ D.IsHNSeries p ∧
      p.head = (false, false) ∧ p.last = (true, true) ∧ p.length = 2 ∧
      ∃ i j : Fin p.length, i.succ = j.castSucc ∧
        D.slope (p j.castSucc) (p j.succ) + 1 = D.slope (p i.castSucc) (p i.succ) ∧
        OrderIso.prodComm (p i.succ) ≠ p i.succ := by
  let D : RankDegree (Bool × Bool) ℚ :=
    { rank := fun x ↦ x.1.toNat + x.2.toNat
      degree := fun x ↦ x.1.toNat
      rank_strictMono := fun x y ↦ by revert x y; simp only [Prod.lt_iff]; decide
      rank_sup_add_rank_inf := by decide
      isSubmodular_neg_degree := (isSubmodular_def _).2 (by simp) }
  let p : LTSeries (Bool × Bool) :=
    { length := 2
      toFun := ![(false, false), (true, false), (true, true)]
      step := fun i ↦ by fin_cases i <;> simp }
  refine ⟨D, p, ⟨by decide, fun {x y} ↦ ?_⟩, ⟨fun i ↦ ?_, ?_⟩, rfl, rfl, rfl, 0, 1, rfl, ?_, ?_⟩
  · revert x y; simp [D]
  · simp only [semistable_iff]
    fin_cases i <;> simp [D, p, slope_def]
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [D, p, slope_def]
  · norm_num [D, p, slope_def]
  · decide

end RankDegree

end TauCeti
