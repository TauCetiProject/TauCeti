/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Face
public import TauCeti.Analysis.Convex.Sequence.TerminalRay
import Mathlib.Order.Lattice.Nat

/-!
# Vertices of convex height sequences

A vertex of a height sequence `h` (`TauCeti.IsVertex h n`) is an index of finite height at which
the unit slope strictly increases; the increase is required only when both adjacent unit edges
are finite. So the endpoints of the finite domain are vertices, collinear pieces are merged, and
an index inside a straight segment is not a vertex.

For a convex sequence the vertices are exactly its exposed points: the indices `n` at which some
line meets the sequence only at `n`, that is, with a finite face `[n, n]`
(`IsConvexSeq.isVertex_iff_exists_isFiniteFace`). Equivalently, they are the endpoints of the
finite domain, the endpoints of the finite faces of positive width and the start of a terminal
ray (`IsConvexSeq.isVertex_iff`). Between two finite indices with no vertex strictly between them
a convex sequence is affine (`IsConvexSeq.eq_affine_of_forall_not_isVertex`), and when the finite
domain is bounded every finite index lies between two consecutive vertices
(`exists_isVertex_le_le_of_bddAbove`), of which there are finitely many.

For a lower convex envelope, every interior strict increase of slope, and hence every vertex, is
an original point of the sequence (`IsLowerConvexEnvelope.eq_of_isVertex`). Equivalently, at a
noncontact interior index the two adjacent slopes agree. Thus subdividing a straight segment does
not introduce geometric vertices, and a missing coefficient cannot be a vertex. The endpoints of
every finite face, including a singleton, are original points as well, whether they are interior
vertices or boundaries of the finite domain. A contact point need not be a vertex: on a straight
segment every original point is a contact point.

The stronger local characterization `IsLowerConvexEnvelope.eq_min_of_finite_neighbors`
says that each interior height is the minimum of its coefficient height and the
average of its two neighboring heights. All results allow unbounded finite domains
and infinite coefficient heights.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

namespace TauCeti

/-! ### Vertices -/

/-- The index `n` is a vertex of the height sequence `h`: its height is finite, and if both
neighbors `n - 1` and `n + 1` have finite height then the unit slope strictly increases at `n`.
In particular the endpoints of the finite domain are vertices, while an index inside a straight
segment is not. -/
def IsVertex (h : ℕ → WithTop ℝ) (n : ℕ) : Prop :=
  h n ≠ ⊤ ∧ ∀ m, m + 1 = n → h m ≠ ⊤ → h (n + 1) ≠ ⊤ → unitSlope h m < unitSlope h n

variable {a h : ℕ → WithTop ℝ}

/-- A vertex is an index of finite height at which the unit slope strictly increases whenever
both neighbors have finite height. -/
theorem isVertex_iff {n : ℕ} :
    IsVertex h n ↔ h n ≠ ⊤ ∧ ∀ m, m + 1 = n → h m ≠ ⊤ → h (n + 1) ≠ ⊤ →
      unitSlope h m < unitSlope h n := Iff.rfl

/-- A vertex has finite height. -/
theorem IsVertex.ne_top {n : ℕ} (hn : IsVertex h n) : h n ≠ ⊤ :=
  hn.1

/-- The index `0` is a vertex exactly when its height is finite. -/
@[simp] theorem isVertex_zero_iff : IsVertex h 0 ↔ h 0 ≠ ⊤ :=
  ⟨IsVertex.ne_top, fun h0 => ⟨h0, fun m hm => absurd hm (Nat.succ_ne_zero m)⟩⟩

/-- A positive index is a vertex exactly when its height is finite and, if both its neighbors
have finite height, the unit slope strictly increases there. -/
theorem isVertex_add_one_iff {m : ℕ} :
    IsVertex h (m + 1) ↔ h (m + 1) ≠ ⊤ ∧
      (h m ≠ ⊤ → h (m + 2) ≠ ⊤ → unitSlope h m < unitSlope h (m + 1)) := by
  refine and_congr_right fun _ => ⟨fun hv => hv m rfl, ?_⟩
  rintro hv k hk
  obtain rfl := Nat.succ_injective hk
  exact hv

/-- The vertices lie in the finite domain. -/
theorem setOf_isVertex_subset (h : ℕ → WithTop ℝ) : {n | IsVertex h n} ⊆ {n | h n ≠ ⊤} :=
  fun _ hn => hn.ne_top

/-- A sequence with bounded finite domain has finitely many vertices. -/
theorem finite_setOf_isVertex (hb : BddAbove {n | h n ≠ ⊤}) : {n | IsVertex h n}.Finite :=
  (Set.finite_iff_bddAbove.mpr hb).subset (setOf_isVertex_subset h)

/-- The first index of the finite domain is a vertex. -/
theorem isVertex_of_isLeast {n : ℕ} (hn : IsLeast {n | h n ≠ ⊤} n) : IsVertex h n := by
  refine ⟨hn.1, fun m hm hmf _ => ?_⟩
  have := hn.2 hmf
  omega

/-- The last index of the finite domain is a vertex. -/
theorem isVertex_of_isGreatest {n : ℕ} (hn : IsGreatest {n | h n ≠ ⊤} n) : IsVertex h n := by
  refine ⟨hn.1, fun m _ _ hnf => ?_⟩
  have := hn.2 hnf
  omega

/-- An affine sequence with every height finite has `0` as its only vertex. -/
theorem isVertex_affine_iff {c σ : ℝ} {n : ℕ} :
    IsVertex (fun k : ℕ => ((c + σ * k : ℝ) : WithTop ℝ)) n ↔ n = 0 := by
  refine ⟨fun hn => ?_, by rintro rfl; simp⟩
  obtain _ | m := n
  · rfl
  have hs := (isVertex_add_one_iff.mp hn).2 WithTop.coe_ne_top WithTop.coe_ne_top
  simp only [unitSlope_def, WithTop.untop₀_coe, Nat.cast_add, Nat.cast_one] at hs
  linarith

namespace IsFiniteFace

variable {σ : ℝ} {l u : ℕ}

/-- The left endpoint of a finite face is a vertex. No convexity is needed. -/
theorem isVertex_left (hf : IsFiniteFace h σ l u) : IsVertex h l := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  rw [isSupportingLine_iff_forall] at hc
  refine ⟨hf.left_ne_top, fun m hm hmf hlf => ?_⟩
  subst hm
  have hl := mem_supportingFace.mp (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
  -- The point before the face lies strictly above the supporting line, the next one on or above.
  have hmlt : ((c + σ * m : ℝ) : WithTop ℝ) < h m := (hc m).lt_of_ne fun heq => by
    have := (hface.subset (mem_supportingFace.mpr heq.symm)).1
    omega
  have hl₁ := hc (m + 1 + 1)
  rw [← WithTop.coe_untop₀_of_ne_top hmf, WithTop.coe_lt_coe] at hmlt
  rw [← WithTop.coe_untop₀_of_ne_top hlf, WithTop.coe_le_coe] at hl₁
  rw [unitSlope_def, unitSlope_def, hl, WithTop.untop₀_coe]
  push_cast at hl₁ ⊢
  linarith

/-- The right endpoint of a finite face is a vertex. No convexity is needed. -/
theorem isVertex_right (hf : IsFiniteFace h σ l u) : IsVertex h u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  rw [isSupportingLine_iff_forall] at hc
  refine ⟨hf.right_ne_top, fun m hm hmf huf => ?_⟩
  subst hm
  have hu := mem_supportingFace.mp (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)
  -- The point after the face lies strictly above the supporting line, the previous one on or
  -- above.
  have hu₁ : ((c + σ * (m + 1 + 1 : ℕ) : ℝ) : WithTop ℝ) < h (m + 1 + 1) :=
    (hc _).lt_of_ne fun heq => by
      have := (hface.subset (mem_supportingFace.mpr heq.symm)).2
      omega
  have hm' := hc m
  rw [← WithTop.coe_untop₀_of_ne_top huf, WithTop.coe_lt_coe] at hu₁
  rw [← WithTop.coe_untop₀_of_ne_top hmf, WithTop.coe_le_coe] at hm'
  rw [unitSlope_def, unitSlope_def, hu, WithTop.untop₀_coe]
  push_cast at hu₁ ⊢
  linarith

end IsFiniteFace

namespace IsConvexSeq

/-- In a convex sequence, `[n, n]` is a finite face of slope `σ` exactly when `σ` lies strictly
between the unit slopes of the finite edges adjacent to `n`. A missing adjacent edge imposes no
bound. -/
theorem isFiniteFace_self_iff (hh : IsConvexSeq h) {n : ℕ} (hn : h n ≠ ⊤) (σ : ℝ) :
    IsFiniteFace h σ n n ↔
      (∀ m, m + 1 = n → h m ≠ ⊤ → unitSlope h m < σ) ∧
      (h (n + 1) ≠ ⊤ → σ < unitSlope h n) := by
  constructor
  · intro hf
    refine ⟨fun m hm hmf => hf.unitSlope_lt hh (mem_finiteEdges.mpr ⟨hmf, hm ▸ hn⟩) (by omega),
      fun hn₁ => hf.lt_unitSlope hh (mem_finiteEdges.mpr ⟨hn, hn₁⟩) le_rfl⟩
  · rintro ⟨hleft, hright⟩
    have hc := (hh.isSupportingLine_iff_unitSlope hn σ).mpr
      ⟨fun m hm hmf => (hleft m hm hmf).le, fun hn₁ => (hright hn₁).le⟩
    have hnface : n ∈ supportingFace h σ ((h n).untop₀ - σ * n) := by
      rw [mem_supportingFace, sub_add_cancel, WithTop.coe_untop₀_of_ne_top hn]
    -- Two consecutive contact indices give a unit edge of slope `σ`.
    have hedge (i : ℕ) (hi : i ∈ supportingFace h σ ((h n).untop₀ - σ * n))
        (hi₁ : i + 1 ∈ supportingFace h σ ((h n).untop₀ - σ * n)) :
        h i ≠ ⊤ ∧ h (i + 1) ≠ ⊤ ∧ unitSlope h i = σ := by
      rw [mem_supportingFace] at hi hi₁
      refine ⟨hi ▸ WithTop.coe_ne_top, hi₁ ▸ WithTop.coe_ne_top, ?_⟩
      rw [unitSlope_def, hi, hi₁, WithTop.untop₀_coe, WithTop.untop₀_coe]
      push_cast
      ring
    refine isFiniteFace_iff.mpr ⟨le_rfl, _, hc, Set.Subset.antisymm (fun k hk => ?_) ?_⟩
    · have hconn := hh.ordConnected_supportingFace hc
      rcases lt_trichotomy k n with hkn | rfl | hnk
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        obtain ⟨hmf, -, hs⟩ := hedge m (hconn.out hk hnface ⟨by omega, by omega⟩) hnface
        exact absurd hs (hleft m rfl hmf).ne
      · exact ⟨le_rfl, le_rfl⟩
      · obtain ⟨-, hn₁, hs⟩ := hedge n hnface (hconn.out hnface hk ⟨by omega, by omega⟩)
        exact absurd hs (hright hn₁).ne'
    · rintro k ⟨hnk, hkn⟩
      rwa [le_antisymm hkn hnk]

/-- The vertices of a convex sequence are exactly its exposed points: the indices `n` at which
some line meets the sequence only at `n`. -/
theorem isVertex_iff_exists_isFiniteFace (hh : IsConvexSeq h) {n : ℕ} :
    IsVertex h n ↔ ∃ σ, IsFiniteFace h σ n n := by
  constructor
  · intro hv
    have hn := hv.ne_top
    by_cases hprev : ∃ m, m + 1 = n ∧ h m ≠ ⊤
    · obtain ⟨m, rfl, hmf⟩ := hprev
      by_cases hn₂ : h (m + 2) = ⊤
      · refine ⟨unitSlope h m + 1, (hh.isFiniteFace_self_iff hn _).mpr
          ⟨fun k hk _ => ?_, fun hn₂' => absurd hn₂ hn₂'⟩⟩
        obtain rfl := Nat.succ_injective hk
        linarith
      · have hs := (isVertex_add_one_iff.mp hv).2 hmf hn₂
        refine ⟨(unitSlope h m + unitSlope h (m + 1)) / 2, (hh.isFiniteFace_self_iff hn _).mpr
          ⟨fun k hk _ => ?_, fun _ => by linarith⟩⟩
        obtain rfl := Nat.succ_injective hk
        linarith
    · push Not at hprev
      exact ⟨unitSlope h n - 1, (hh.isFiniteFace_self_iff hn _).mpr
        ⟨fun m hm hmf => absurd (hprev m hm) hmf, fun _ => by linarith⟩⟩
  · rintro ⟨σ, hf⟩
    exact hf.isVertex_left

end IsConvexSeq

/-- The start of a terminal ray of a convex sequence is a vertex. -/
theorem IsTerminalRay.isVertex {q : ℕ} {σ : ℝ} (hq : IsTerminalRay h q σ) (hh : IsConvexSeq h) :
    IsVertex h q := by
  obtain _ | m := q
  · exact isVertex_zero_iff.mpr
      ((eqAffineFrom_iff_finite_and_unitSlope_eq.mp hq.eqAffineFrom).1 0 le_rfl)
  obtain ⟨hray, hne⟩ := isTerminalRay_add_one_iff.mp hq
  obtain ⟨hfinite, hslope⟩ := eqAffineFrom_iff_finite_and_unitSlope_eq.mp hray
  refine isVertex_add_one_iff.mpr ⟨hfinite _ le_rfl, fun hm hm₂ => ?_⟩
  have hle := hh.monotoneOn (a := m) (b := m + 1) (mem_finiteEdges.mpr ⟨hm, hfinite _ le_rfl⟩)
    (mem_finiteEdges.mpr ⟨hfinite _ le_rfl, hm₂⟩) (Nat.le_succ m)
  rw [hslope _ le_rfl] at hle ⊢
  exact lt_of_le_of_ne hle (hne hm)

namespace IsConvexSeq

/-- The vertices of a convex sequence are exactly the endpoints of its finite domain, the
endpoints of its finite faces of positive width, and the start of a terminal ray. -/
theorem isVertex_iff (hh : IsConvexSeq h) {n : ℕ} :
    IsVertex h n ↔ (IsLeast {k | h k ≠ ⊤} n ∨ IsGreatest {k | h k ≠ ⊤} n) ∨
      (∃ σ l u, l < u ∧ IsFiniteFace h σ l u ∧ (n = l ∨ n = u)) ∨
      ∃ σ, IsTerminalRay h n σ := by
  constructor
  · intro hv
    have hn := hv.ne_top
    by_cases hleast : IsLeast {k | h k ≠ ⊤} n
    · exact Or.inl (Or.inl hleast)
    by_cases hgreatest : IsGreatest {k | h k ≠ ⊤} n
    · exact Or.inl (Or.inr hgreatest)
    refine Or.inr (Or.inl ?_)
    -- Both neighbors of `n` have finite height, so the slope strictly increases at `n`, and `n`
    -- is the right endpoint of the face whose slope is that of the edge before `n`.
    obtain ⟨k, hk, hkn⟩ : ∃ k, h k ≠ ⊤ ∧ k < n := by
      by_contra hcon
      push Not at hcon
      exact hleast ⟨hn, fun k hk => hcon k hk⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm : h m ≠ ⊤ := hh.ne_top_of_le_of_le hk hn (by omega) (by omega)
    obtain ⟨j, hj, hjn⟩ : ∃ j, h j ≠ ⊤ ∧ m + 1 < j := by
      by_contra hcon
      push Not at hcon
      exact hgreatest ⟨hn, hcon⟩
    have hm₂ : h (m + 2) ≠ ⊤ := hh.ne_top_of_le_of_le hn hj (by omega) (by omega)
    have hs := (isVertex_add_one_iff.mp hv).2 hm hm₂
    obtain ⟨l, u, hf, hu⟩ := hh.exists_isFiniteFace_of_lt_unitSlope
      (m := m + 1) (mem_finiteEdges.mpr ⟨hn, hm₂⟩) hs
    have hum : m + 1 ≤ u := by
      by_contra hlt
      exact (hf.lt_unitSlope hh (mem_finiteEdges.mpr ⟨hm, hn⟩) (by omega)).ne rfl
    have hlm : l ≤ m := by
      by_contra hlt
      exact (hf.unitSlope_lt hh (mem_finiteEdges.mpr ⟨hm, hn⟩) (by omega)).ne rfl
    exact ⟨unitSlope h m, l, u, by omega, hf, Or.inr (by omega)⟩
  · rintro ((hleast | hgreatest) | ⟨σ, l, u, -, hf, rfl | rfl⟩ | ⟨σ, hray⟩)
    exacts [isVertex_of_isLeast hleast, isVertex_of_isGreatest hgreatest, hf.isVertex_left,
      hf.isVertex_right, hray.isVertex hh]

/-- Between two finite indices `v ≤ w` with no vertex strictly between them, every unit slope of
a convex sequence equals the one at `v`. -/
theorem unitSlope_eq_of_forall_not_isVertex (hh : IsConvexSeq h) {v w : ℕ} (hv : h v ≠ ⊤)
    (hw : h w ≠ ⊤) (hvw : ∀ k, v < k → k < w → ¬IsVertex h k) {i : ℕ} (hvi : v ≤ i)
    (hiw : i < w) : unitSlope h i = unitSlope h v := by
  induction i, hvi using Nat.le_induction with
  | base => rfl
  | succ i hvi ih =>
    have hfin (k : ℕ) (hvk : v ≤ k) (hkw : k ≤ w) : h k ≠ ⊤ := hh.ne_top_of_le_of_le hv hw hvk hkw
    have hnv := hvw (i + 1) (by omega) hiw
    rw [isVertex_add_one_iff, not_and, not_imp, not_imp] at hnv
    obtain ⟨-, -, hs⟩ := hnv (hfin _ (by omega) (by omega))
    have hle := hh.monotoneOn (a := i) (b := i + 1)
      (mem_finiteEdges.mpr ⟨hfin i hvi (by omega), hfin _ (by omega) (by omega)⟩)
      (mem_finiteEdges.mpr ⟨hfin _ (by omega) (by omega), hfin _ (by omega) hiw⟩) (Nat.le_succ i)
    rw [← ih (by omega)]
    exact (le_antisymm hle (le_of_not_gt hs)).symm

/-- Between two finite indices `v ≤ w` with no vertex strictly between them, a convex sequence is
the affine interpolation of its heights at `v` and `w`. In particular a convex sequence is affine
between consecutive vertices. -/
theorem eq_affine_of_forall_not_isVertex (hh : IsConvexSeq h) {v w : ℕ} (hv : h v ≠ ⊤)
    (hw : h w ≠ ⊤) (hvw : ∀ k, v < k → k < w → ¬IsVertex h k) {n : ℕ} (hvn : v ≤ n)
    (hnw : n ≤ w) :
    h n = (((h v).untop₀ +
      ((n : ℝ) - v) * ((h w).untop₀ - (h v).untop₀) / ((w : ℝ) - v) : ℝ) : WithTop ℝ) := by
  have hsum (k : ℕ) (hvk : v ≤ k) (hkw : k ≤ w) :
      h k = (((h v).untop₀ + ((k : ℝ) - v) * unitSlope h v : ℝ) : WithTop ℝ) := by
    rw [eq_coe_add_sum_unitSlope (hh.ne_top_of_le_of_le hv hw hvk hkw) hvk,
      Finset.sum_congr rfl fun i hi => hh.unitSlope_eq_of_forall_not_isVertex hv hw hvw
        (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega),
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hvk]
  rcases hvn.eq_or_lt with rfl | hvn'
  · rw [sub_self, zero_mul, zero_div, add_zero, WithTop.coe_untop₀_of_ne_top hv]
  have hvw' : (v : ℝ) < w := Nat.cast_lt.mpr (hvn'.trans_le hnw)
  rw [hsum n hvn hnw, hsum w (by omega) le_rfl, WithTop.untop₀_coe, WithTop.coe_eq_coe]
  field_simp [(sub_pos.mpr hvw').ne']
  ring

end IsConvexSeq

/-- When the finite domain is bounded, every index of finite height lies between two vertices
with no vertex strictly between them. Neither convexity nor a bound below is needed. -/
theorem exists_isVertex_le_le_of_bddAbove (hb : BddAbove {k | h k ≠ ⊤}) {n : ℕ} (hn : h n ≠ ⊤) :
    ∃ v w, v ≤ n ∧ n ≤ w ∧ IsVertex h v ∧ IsVertex h w ∧
      ∀ k, v < k → k < w → ¬IsVertex h k := by
  have hfin := finite_setOf_isVertex hb
  have hfirst : IsLeast {k | h k ≠ ⊤} (sInf {k | h k ≠ ⊤}) :=
    ⟨Nat.sInf_mem ⟨n, hn⟩, fun _ hk => Nat.sInf_le hk⟩
  have hlast : IsGreatest {k | h k ≠ ⊤} (sSup {k | h k ≠ ⊤}) :=
    ⟨Nat.sSup_mem ⟨n, hn⟩ hb, fun _ hk => le_csSup hb hk⟩
  -- The greatest vertex at most `n` and the least vertex at least `n`.
  have hbelow : {k | IsVertex h k ∧ k ≤ n}.Finite := hfin.subset fun _ hk => hk.1
  have habove : {k | IsVertex h k ∧ n ≤ k}.Finite := hfin.subset fun _ hk => hk.1
  obtain ⟨v, ⟨hvv, hvn⟩, hvmax⟩ :=
    hbelow.exists_maximal ⟨_, isVertex_of_isLeast hfirst, hfirst.2 hn⟩
  obtain ⟨w, ⟨hww, hnw⟩, hwmin⟩ :=
    habove.exists_minimal ⟨_, isVertex_of_isGreatest hlast, hlast.2 hn⟩
  refine ⟨v, w, hvn, hnw, hvv, hww, fun k hvk hkw hk => ?_⟩
  rcases le_total k n with hkn | hnk
  · exact hvk.not_ge (hvmax ⟨hk, hkn⟩ hvk.le)
  · exact hkw.not_ge (hwmin ⟨hk, hnk⟩ hkw.le)

namespace IsLowerConvexEnvelope

/-- At an index with two finite neighbors, an envelope height is the minimum of
the original point height and the neighboring average. In particular it can lie
strictly below the original point only along a straight segment. -/
theorem eq_min_of_finite_neighbors (hh : IsLowerConvexEnvelope a h) {n : ℕ}
    (hn : h n ≠ ⊤) (hn₂ : h (n + 2) ≠ ⊤) :
    h (n + 1) = min (a (n + 1))
      (((h n).untop₀ + (h (n + 2)).untop₀) / 2 : ℝ) := by
  have hn₁ : h (n + 1) ≠ ⊤ :=
    hh.isConvexSeq.ne_top_of_le_of_le hn hn₂ (by omega) (by omega)
  have hmid := (isConvexSeq_iff_two_mul_le.mp hh.isConvexSeq).2 n hn hn₂
  have havg : h (n + 1) ≤
      ((((h n).untop₀ + (h (n + 2)).untop₀) / 2 : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_untop₀_of_ne_top hn₁, WithTop.coe_le_coe]
    linarith
  let z := min (a (n + 1))
    ((((h n).untop₀ + (h (n + 2)).untop₀) / 2 : ℝ) : WithTop ℝ)
  have hz : z ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
  lift z to ℝ using hz with y hy
  have hlow : h (n + 1) ≤ (y : WithTop ℝ) := by
    rw [hy]
    exact le_min (hh.le _) havg
  have hhigh : (y : WithTop ℝ) ≤
      ((((h n).untop₀ + (h (n + 2)).untop₀) / 2 : ℝ) : WithTop ℝ) := by
    rw [hy]
    exact min_le_right _ _
  have hcv := hh.isConvexSeq.update_of_le (y := y) hn hn₂
    (by rwa [← WithTop.coe_untop₀_of_ne_top hn₁, WithTop.coe_le_coe] at hlow)
    (by rw [WithTop.coe_le_coe] at hhigh; linarith)
  have hle : Function.update h (n + 1) (y : WithTop ℝ) ≤ a :=
    update_le_iff.mpr ⟨by rw [hy]; exact min_le_left _ _, fun k _ => hh.le k⟩
  have hmax := hh.greatest hcv hle (n + 1)
  simp only [Function.update_self] at hmax
  simpa only [hy] using le_antisymm hlow hmax

/-- Every interior strict slope change of a lower convex envelope is an original
point. Both slopes are genuine finite edges; there are no endpoint sentinels. -/
theorem eq_of_unitSlope_lt (hh : IsLowerConvexEnvelope a h) {n : ℕ}
    (hn : h n ≠ ⊤) (hn₂ : h (n + 2) ≠ ⊤)
    (hs : unitSlope h n < unitSlope h (n + 1)) : h (n + 1) = a (n + 1) := by
  have hn₁ : h (n + 1) ≠ ⊤ :=
    hh.isConvexSeq.ne_top_of_le_of_le hn hn₂ (by omega) (by omega)
  have hstrict : h (n + 1) <
      ((((h n).untop₀ + (h (n + 2)).untop₀) / 2 : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_untop₀_of_ne_top hn₁, WithTop.coe_lt_coe]
    simp only [unitSlope_def, Nat.add_assoc] at hs
    linarith
  have heq := hh.eq_min_of_finite_neighbors hn hn₂
  by_cases hle : a (n + 1) ≤
      ((((h n).untop₀ + (h (n + 2)).untop₀) / 2 : ℝ) : WithTop ℝ)
  · simpa only [min_eq_left hle] using heq
  · rw [min_eq_right (le_of_not_ge hle)] at heq
    exact False.elim ((ne_of_lt hstrict) heq)

/-- At a noncontact interior index the two neighboring finite slopes agree.
This also applies when the original point height is infinite. The neighbors of a noncontact
index are automatically finite. -/
theorem unitSlope_eq_of_lt (hh : IsLowerConvexEnvelope a h) {n : ℕ}
    (ha : h (n + 1) < a (n + 1)) : unitSlope h n = unitSlope h (n + 1) := by
  have hn₁ : h (n + 1) ≠ ⊤ := ne_top_of_lt (ha.trans_le le_top)
  have hn : h n ≠ ⊤ := by
    intro hn
    refine ha.ne ?_
    have hfirst : ∀ k < n + 1, a k = ⊤ := by
      intro k hkl
      by_contra hk
      exact (hh.isConvexSeq.ne_top_of_le_of_le (j := n) (ne_top_of_le_ne_top hk (hh.le k)) hn₁
        (by omega) (by omega)) hn
    rw [hh.eq_lowerConvexEnvelope]
    exact lowerConvexEnvelope_eq_of_forall_lt hh.isAdmissible hfirst
  have hn₂ : h (n + 2) ≠ ⊤ := by
    intro hn₂
    refine ha.ne ?_
    have hlast : ∀ k, n + 1 < k → a k = ⊤ := by
      intro k hlk
      by_contra hk
      exact (hh.isConvexSeq.ne_top_of_le_of_le (j := n + 2) hn₁ (ne_top_of_le_ne_top hk (hh.le k))
        (by omega) (by omega)) hn₂
    rw [hh.eq_lowerConvexEnvelope]
    exact lowerConvexEnvelope_eq_of_forall_gt hlast
  have hmono := hh.isConvexSeq.monotoneOn (a := n) (b := n + 1)
    (mem_finiteEdges.mpr ⟨hn, hn₁⟩) (mem_finiteEdges.mpr ⟨hn₁, hn₂⟩) (by omega)
  exact hmono.eq_of_not_lt fun hs => (ne_of_lt ha) (hh.eq_of_unitSlope_lt hn hn₂ hs)

/-- The left endpoint of a finite face, including a singleton, is an original point.
The finite domain of the envelope need not be bounded. -/
theorem eq_left_of_isFiniteFace (hh : IsLowerConvexEnvelope a h) {σ : ℝ} {l u : ℕ}
    (hf : IsFiniteFace h σ l u) : h l = a l := by
  have hl := hf.left_ne_top
  by_cases hnext : h (l + 1) = ⊤
  · have hlast : ∀ k, l < k → a k = ⊤ := by
      intro k hlk
      by_contra hk
      have hk' := ne_top_of_le_ne_top hk (hh.le k)
      exact (hh.isConvexSeq.ne_top_of_le_of_le (j := l + 1) hl hk'
        (by omega) (by omega)) hnext
    rw [hh.eq_lowerConvexEnvelope]
    exact lowerConvexEnvelope_eq_of_forall_gt hlast
  by_cases hprev : ∃ i, i + 1 = l ∧ h i ≠ ⊤
  · obtain ⟨i, rfl, hi⟩ := hprev
    have hs := hf.unitSlope_lt hh.isConvexSeq (mem_finiteEdges.mpr ⟨hi, hl⟩) (Nat.lt_succ_self i)
    have hbound := ((hh.isConvexSeq.isSupportingLine_iff_unitSlope hl σ).mp
      (hf.isSupportingLine_untop₀_sub ⟨le_rfl, hf.left_le_right⟩)).2 hnext
    exact hh.eq_of_unitSlope_lt hi hnext (hs.trans_le hbound)
  · have hfirst : ∀ k < l, a k = ⊤ := by
      intro k hkl
      by_contra hk
      have hk' := ne_top_of_le_ne_top hk (hh.le k)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
      exact hprev ⟨i, rfl, hh.isConvexSeq.ne_top_of_le_of_le hk' hl
        (by omega) (by omega)⟩
    rw [hh.eq_lowerConvexEnvelope]
    exact lowerConvexEnvelope_eq_of_forall_lt hh.isAdmissible hfirst

/-- The right endpoint of a finite face, including a singleton, is an original point.
An unbounded terminal ray is excluded by the finite-face hypothesis. -/
theorem eq_right_of_isFiniteFace (hh : IsLowerConvexEnvelope a h) {σ : ℝ} {l u : ℕ}
    (hf : IsFiniteFace h σ l u) : h u = a u := by
  rcases eq_or_lt_of_le hf.left_le_right with rfl | hlu
  · exact hh.eq_left_of_isFiniteFace hf
  have hu := hf.right_ne_top
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  have hi := hh.isConvexSeq.ne_top_of_le_of_le (j := i) hf.left_ne_top hu (by omega) (by omega)
  by_cases hnext : h (i + 2) = ⊤
  · have hlast : ∀ k, i + 1 < k → a k = ⊤ := by
      intro k huk
      by_contra hk
      have hk' := ne_top_of_le_ne_top hk (hh.le k)
      exact (hh.isConvexSeq.ne_top_of_le_of_le (j := i + 2) hu hk'
        (by omega) (by omega)) hnext
    rw [hh.eq_lowerConvexEnvelope]
    exact lowerConvexEnvelope_eq_of_forall_gt hlast
  · have hs := hf.lt_unitSlope hh.isConvexSeq (mem_finiteEdges.mpr ⟨hu, hnext⟩) le_rfl
    have heq := hf.unitSlope_eq (by omega) (Nat.lt_succ_self i)
    exact hh.eq_of_unitSlope_lt hi hnext (by simpa only [heq] using hs)

/-- The absolute endpoints of a finite envelope face are the first and last original
points touching its supporting line. Interior original points need not lie on the line. -/
theorem exists_isSupportingLine_isLeast_isGreatest_of_isFiniteFace
    (hh : IsLowerConvexEnvelope a h) {σ : ℝ} {l u : ℕ}
    (hf : IsFiniteFace h σ l u) :
    ∃ c : ℝ, IsSupportingLine a σ c ∧
      IsLeast (supportingFace a σ c) l ∧ IsGreatest (supportingFace a σ c) u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hac : IsSupportingLine a σ c := isSupportingLine_iff_forall.mpr
    fun n => (isSupportingLine_iff_forall.mp hc n).trans (hh.le n)
  have hsub : supportingFace a σ c ⊆ Set.Icc l u :=
    (hh.supportingFace_subset hac).trans hface.subset
  refine ⟨c, hac, ⟨?_, fun n hn => (hsub hn).1⟩, ⟨?_, fun n hn => (hsub hn).2⟩⟩
  · rw [mem_supportingFace, ← hh.eq_left_of_isFiniteFace hf]
    exact mem_supportingFace.mp (hface.symm.subset ⟨le_rfl, hf.left_le_right⟩)
  · rw [mem_supportingFace, ← hh.eq_right_of_isFiniteFace hf]
    exact mem_supportingFace.mp (hface.symm.subset ⟨hf.left_le_right, le_rfl⟩)

/-- Every vertex of a lower convex envelope is an original point. -/
theorem eq_of_isVertex (hh : IsLowerConvexEnvelope a h) {n : ℕ} (hn : IsVertex h n) :
    h n = a n := by
  obtain ⟨σ, hf⟩ := hh.isConvexSeq.isVertex_iff_exists_isFiniteFace.mp hn
  exact hh.eq_left_of_isFiniteFace hf

end IsLowerConvexEnvelope

end TauCeti
