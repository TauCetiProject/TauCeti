/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Sequence.Face
public import TauCeti.Analysis.Convex.Sequence.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Interval.Set.OrdConnectedLinear

/-!
# Supporting faces of integer-indexed height sequences

A supporting line of slope `σ` of a two-sided height sequence `h : ℤ → WithTop ℝ` lies below
every height, and its supporting face is the set of indices where equality holds. For a convex
sequence every supporting face is order connected, so a finite nonempty one is an integer
interval `[l, u]`. The predicate `TauCeti.IsIntFiniteFace h σ l u` records these endpoints,
which are unique. A supporting face may also be infinite: the contact set of the heights `|n|`
with the line of slope `1` through the origin consists of all `n ≥ 0`, and `|n|` has no finite
face of slope `1`.

A lower convex envelope `h` of `a` is affine around every index at which it lies strictly below
`a`. Hence a contact point of a supporting line of `h` with a neighbour that is not a contact
point is an original point. In particular the endpoints of each finite face of `h` are the least
and greatest contact points of `a` with its supporting line. No first point is needed: the
finite domain may be unbounded in both directions.

When `a n = ⊤` for `n < k`, the finite faces of `TauCeti.intLowerConvexEnvelope a` are those of
the one-sided envelope of the tail `n ↦ a (k + n)`, translated by `k`. Extending a one-sided
sequence by infinity at the negative indices preserves its supporting lines, contact sets and
finite faces.

## Main definitions

* `TauCeti.IsIntSupportingLine`: an affine line lying below a two-sided sequence.
* `TauCeti.intSupportingFace`: the contact set of a line with a two-sided sequence.
* `TauCeti.IsIntFiniteFace`: a finite face with integer endpoints `l ≤ u`.

## Main results

* `TauCeti.IsIntConvexSeq.ordConnected_intSupportingFace`: contact sets of convex sequences are
  order connected.
* `TauCeti.IsIntConvexSeq.exists_isIntFiniteFace_of_finite_intSupportingFace`: a finite nonempty
  contact set is a finite face.
* `TauCeti.IsIntFiniteFace.unique`: the endpoints of a finite face are unique.
* `TauCeti.IsIntLowerConvexEnvelope.add_self_eq_add_of_lt`: where an envelope lies strictly below
  the original height, it is the average of its two neighbours.
* `TauCeti.IsIntLowerConvexEnvelope.eq_left_of_isIntFiniteFace` and
  `TauCeti.IsIntLowerConvexEnvelope.eq_right_of_isIntFiniteFace`: the endpoints of a finite
  envelope face are original points. Hence they are the least and greatest contact points of the
  original heights with its supporting line.
* `TauCeti.isIntFiniteFace_intLowerConvexEnvelope_add_natCast_iff`: faces of an envelope whose
  finite domain is bounded below are faces of a one-sided envelope.
* `TauCeti.isIntSupportingLine_extend_iff`, `TauCeti.intSupportingFace_extend` and
  `TauCeti.isIntFiniteFace_extend_iff`: comparison with one-sided sequences.

## References

* N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, second edition,
  Graduate Texts in Mathematics 58, Springer, 1984, Chapter IV §§3–4.
* M. Lazard, *Les zéros d'une fonction analytique d'une variable sur un corps valué complet*,
  Publications Mathématiques de l'IHÉS 14 (1962), §1.
-/

public section

namespace TauCeti

variable {a h : ℤ → WithTop ℝ} {σ c d : ℝ}

/-! ### Supporting lines and supporting faces -/

/-- A real affine line of slope `σ` and intercept `c` supports the two-sided sequence `h` from
below. -/
def IsIntSupportingLine (h : ℤ → WithTop ℝ) (σ c : ℝ) : Prop :=
  ∀ n : ℤ, ((c + σ * n : ℝ) : WithTop ℝ) ≤ h n

/-- A line supports a two-sided sequence exactly when it lies below every height. -/
theorem isIntSupportingLine_iff_forall :
    IsIntSupportingLine h σ c ↔ ∀ n : ℤ, ((c + σ * n : ℝ) : WithTop ℝ) ≤ h n :=
  Iff.rfl

/-- A line supports a two-sided sequence exactly when its intercept is at most the supporting
value. -/
theorem isIntSupportingLine_iff :
    IsIntSupportingLine h σ c ↔ (c : EReal) ≤ intSupportingValue h σ :=
  coe_le_intSupportingValue_iff.symm

/-- A two-sided sequence with a supporting line is admissible. -/
theorem IsIntSupportingLine.isIntAdmissible (hc : IsIntSupportingLine h σ c) :
    IsIntAdmissible h :=
  isIntAdmissible_iff.mpr ⟨c, σ, hc⟩

/-- A supporting line of a two-sided sequence supports its one-sided tail from `k`, with the
intercept moved to `k`. -/
theorem IsIntSupportingLine.isSupportingLine (hc : IsIntSupportingLine h σ c) (k : ℤ) :
    IsSupportingLine (fun n : ℕ => h (k + n)) σ (c + σ * k) :=
  isSupportingLine_iff_forall.mpr fun n => by
    simpa only [Int.cast_add, Int.cast_natCast, mul_add, add_assoc] using hc (k + n)

/-- If all heights before `k` are infinite, a line supports a two-sided sequence exactly when it
supports the one-sided tail from `k`, with the intercept moved to `k`. -/
theorem isIntSupportingLine_iff_isSupportingLine {k : ℤ} (hk : ∀ n < k, h n = ⊤) :
    IsIntSupportingLine h σ c ↔ IsSupportingLine (fun n : ℕ => h (k + n)) σ (c + σ * k) := by
  refine ⟨fun hc => hc.isSupportingLine k, fun hc n => ?_⟩
  rcases lt_or_ge n k with hn | hn
  · rw [hk n hn]
    exact le_top
  · obtain ⟨i, rfl⟩ := Int.exists_add_of_le hn
    simpa only [Int.cast_add, Int.cast_natCast, mul_add, add_assoc] using
      isSupportingLine_iff_forall.mp hc i

/-- The contact set of the line of slope `σ` and intercept `c` with a two-sided sequence. -/
def intSupportingFace (h : ℤ → WithTop ℝ) (σ c : ℝ) : Set ℤ :=
  {n | h n = ((c + σ * n : ℝ) : WithTop ℝ)}

/-- Membership in a supporting face means equality with its affine line. -/
@[simp] theorem mem_intSupportingFace {n : ℤ} :
    n ∈ intSupportingFace h σ c ↔ h n = ((c + σ * n : ℝ) : WithTop ℝ) :=
  Iff.rfl

/-- Contact at `k + n` is contact at `n` for the one-sided tail from `k`, with the intercept
moved to `k`. -/
theorem add_natCast_mem_intSupportingFace_iff {k : ℤ} {n : ℕ} :
    k + n ∈ intSupportingFace h σ c ↔
      n ∈ supportingFace (fun m : ℕ => h (k + m)) σ (c + σ * k) := by
  simp only [mem_intSupportingFace, mem_supportingFace, Int.cast_add, Int.cast_natCast, mul_add,
    add_assoc]

/-- A height on a supporting face is finite. -/
theorem ne_top_of_mem_intSupportingFace {n : ℤ} (hn : n ∈ intSupportingFace h σ c) :
    h n ≠ ⊤ := by
  rw [mem_intSupportingFace.mp hn]
  exact WithTop.coe_ne_top

/-- Contact with a supporting line identifies its intercept with the supporting value. -/
theorem intSupportingValue_eq_coe_of_mem_intSupportingFace (hc : IsIntSupportingLine h σ c)
    {n : ℤ} (hn : n ∈ intSupportingFace h σ c) : intSupportingValue h σ = (c : EReal) :=
  intSupportingValue_eq_of_forall_le_of_eq hc hn

/-- Two supporting lines of the same slope that both touch the sequence have the same
intercept. -/
theorem IsIntSupportingLine.intercept_eq (hc : IsIntSupportingLine h σ c)
    (hd : IsIntSupportingLine h σ d) (hc' : (intSupportingFace h σ c).Nonempty)
    (hd' : (intSupportingFace h σ d).Nonempty) : c = d := by
  obtain ⟨m, hm⟩ := hc'
  obtain ⟨n, hn⟩ := hd'
  exact EReal.coe_injective ((intSupportingValue_eq_coe_of_mem_intSupportingFace hc hm).symm.trans
    (intSupportingValue_eq_coe_of_mem_intSupportingFace hd hn))

/-- The contact indices of a supporting line on a convex two-sided sequence are order
connected. -/
theorem IsIntConvexSeq.ordConnected_intSupportingFace (hh : IsIntConvexSeq h)
    (hc : IsIntSupportingLine h σ c) : (intSupportingFace h σ c).OrdConnected := by
  refine ⟨fun i hi j hj k ⟨hik, hkj⟩ => ?_⟩
  -- Read the three indices in the one-sided tail starting at `i`.
  obtain ⟨m, rfl⟩ := Int.exists_add_of_le hik
  obtain ⟨n, rfl⟩ := Int.exists_add_of_le (hik.trans hkj)
  have hi' : 0 ∈ supportingFace (fun n : ℕ => h (i + n)) σ (c + σ * i) :=
    add_natCast_mem_intSupportingFace_iff.mp (by simpa using hi)
  rw [add_natCast_mem_intSupportingFace_iff] at hj ⊢
  exact ((hh.isConvexSeq i).ordConnected_supportingFace (hc.isSupportingLine i)).out hi' hj
    ⟨Nat.zero_le m, by omega⟩

/-! ### Finite faces -/

/-- A finite face of slope `σ` of a two-sided sequence has integer endpoints `l ≤ u`, and the
contact set of its supporting line is exactly the integer interval `[l, u]`. -/
def IsIntFiniteFace (h : ℤ → WithTop ℝ) (σ : ℝ) (l u : ℤ) : Prop :=
  l ≤ u ∧ ∃ c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u

/-- A finite face is given by ordered endpoints together with a supporting intercept whose
contact set is exactly the endpoint interval. -/
theorem isIntFiniteFace_iff {l u : ℤ} :
    IsIntFiniteFace h σ l u ↔
      l ≤ u ∧ ∃ c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u :=
  Iff.rfl

namespace IsIntFiniteFace

variable {l u : ℤ}

/-- The left endpoint of a finite face is at most its right endpoint. -/
theorem left_le_right (hf : IsIntFiniteFace h σ l u) : l ≤ u :=
  hf.1

/-- A finite face admits a supporting intercept whose full contact set is its endpoint
interval. -/
theorem exists_intercept (hf : IsIntFiniteFace h σ l u) :
    ∃ c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u :=
  hf.2

/-- Every height on a finite face is finite, in particular those at its endpoints. -/
theorem ne_top (hf : IsIntFiniteFace h σ l u) {n : ℤ} (hn : n ∈ Set.Icc l u) : h n ≠ ⊤ := by
  obtain ⟨c, -, hface⟩ := hf.exists_intercept
  exact ne_top_of_mem_intSupportingFace (hface.symm.subset hn)

/-- Every supporting line of the slope of a finite face that touches the sequence cuts out this
face. -/
theorem intSupportingFace_eq (hf : IsIntFiniteFace h σ l u) (hc : IsIntSupportingLine h σ c)
    (hne : (intSupportingFace h σ c).Nonempty) : intSupportingFace h σ c = Set.Icc l u := by
  obtain ⟨d, hd, hface⟩ := hf.exists_intercept
  rw [hc.intercept_eq hd hne (hface ▸ Set.nonempty_Icc.mpr hf.left_le_right), hface]

/-- The intercept cutting out a finite face is unique. -/
theorem existsUnique_intercept (hf : IsIntFiniteFace h σ l u) :
    ∃! c : ℝ, IsIntSupportingLine h σ c ∧ intSupportingFace h σ c = Set.Icc l u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hne := Set.nonempty_Icc.mpr hf.left_le_right
  exact ⟨c, ⟨hc, hface⟩, fun d hd => hd.1.intercept_eq hc (hd.2 ▸ hne) (hface ▸ hne)⟩

/-- A finite face has unique endpoints. -/
theorem unique (hf : IsIntFiniteFace h σ l u) {l' u' : ℤ} (hf' : IsIntFiniteFace h σ l' u') :
    l = l' ∧ u = u' := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hface' := hf'.intSupportingFace_eq hc (hface ▸ Set.nonempty_Icc.mpr hf.left_le_right)
  exact (Set.Icc_eq_Icc_iff hf.left_le_right).mp (hface.symm.trans hface')

/-- If all heights before `k` are infinite, a finite face starts at or after `k`. -/
theorem le_left {k : ℤ} (hk : ∀ n < k, h n = ⊤) (hf : IsIntFiniteFace h σ l u) : k ≤ l :=
  not_lt.mp fun hlk => hf.ne_top (Set.left_mem_Icc.mpr hf.left_le_right) (hk l hlk)

end IsIntFiniteFace

/-- A finite nonempty contact set of a supporting line with a convex two-sided sequence is a
finite face. -/
theorem IsIntConvexSeq.exists_isIntFiniteFace_of_finite_intSupportingFace
    (hh : IsIntConvexSeq h) (hc : IsIntSupportingLine h σ c)
    (hfinite : (intSupportingFace h σ c).Finite) (hne : (intSupportingFace h σ c).Nonempty) :
    ∃ l u : ℤ, IsIntFiniteFace h σ l u :=
  ⟨_, _, csInf_le_csSup hne hfinite.bddBelow hfinite.bddAbove, c, hc,
    (hne.ordConnected_iff_of_bdd hfinite.bddBelow hfinite.bddAbove).mp
      (hh.ordConnected_intSupportingFace hc)⟩

/-! ### Faces of lower convex envelopes -/

namespace IsIntLowerConvexEnvelope

/-- A two-sided sequence and its lower convex envelope have the same supporting lines. -/
theorem isIntSupportingLine_iff (hh : IsIntLowerConvexEnvelope a h) :
    IsIntSupportingLine h σ c ↔ IsIntSupportingLine a σ c := by
  rw [TauCeti.isIntSupportingLine_iff, TauCeti.isIntSupportingLine_iff, hh.intSupportingValue_eq]

/-- Every contact point of a supporting line with the original heights is a contact point with
their lower convex envelope. -/
theorem intSupportingFace_subset (hh : IsIntLowerConvexEnvelope a h)
    (hc : IsIntSupportingLine a σ c) : intSupportingFace a σ c ⊆ intSupportingFace h σ c :=
  fun n hn => le_antisymm ((hh.le n).trans_eq hn) (hh.isIntSupportingLine_iff.mpr hc n)

/-- At an index where a lower convex envelope lies strictly below the original height, the
envelope is the average of its two neighbours, which are therefore finite. The finite domain
may be unbounded in both directions. -/
theorem add_self_eq_add_of_lt (hh : IsIntLowerConvexEnvelope a h) {n : ℤ}
    (hlt : h (n + 1) < a (n + 1)) : h (n + 1) + h (n + 1) = h n + h (n + 2) := by
  have hn₁ : h (n + 1) ≠ ⊤ := ne_top_of_lt hlt
  -- Raising the middle height to a real `y ≤ a (n + 1)` must destroy convexity.
  have key (y : ℝ) (hy : (h (n + 1)).untop₀ < y) (hya : (y : WithTop ℝ) ≤ a (n + 1)) :
      h n ≠ ⊤ ∧ h (n + 2) ≠ ⊤ ∧ (h n).untop₀ + (h (n + 2)).untop₀ < 2 * y := by
    by_contra! hbound
    have hle := hh.greatest (hh.isIntConvexSeq.update_of_le hn₁ hy.le hbound)
      (update_le_iff.mpr ⟨hya, fun k _ => hh.le k⟩) (n + 1)
    rw [Function.update_self, ← WithTop.coe_untop₀_of_ne_top hn₁, WithTop.coe_le_coe] at hle
    exact hy.not_ge hle
  obtain ⟨z, hz, hza⟩ := exists_between hlt
  lift z to ℝ using ne_top_of_lt hza
  rw [← WithTop.coe_untop₀_of_ne_top hn₁, WithTop.coe_lt_coe] at hz
  obtain ⟨hn, hn₂, -⟩ := key z hz hza.le
  have havg : 2 * (h (n + 1)).untop₀ = (h n).untop₀ + (h (n + 2)).untop₀ := by
    refine (hh.isIntConvexSeq.two_mul_le n hn hn₂).antisymm (not_lt.mp fun hlt' => ?_)
    -- Otherwise the middle height can be raised to `z` or to the average of its neighbours.
    have hmin := key (min z (((h n).untop₀ + (h (n + 2)).untop₀) / 2))
      (lt_min hz (by linarith)) ((WithTop.coe_le_coe.mpr (min_le_left _ _)).trans hza.le)
    linarith [hmin.2.2, min_le_right z (((h n).untop₀ + (h (n + 2)).untop₀) / 2)]
  rw [← WithTop.coe_untop₀_of_ne_top hn₁, ← WithTop.coe_untop₀_of_ne_top hn,
    ← WithTop.coe_untop₀_of_ne_top hn₂, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_eq_coe]
  linarith

/-- A contact point of a supporting line with a lower convex envelope is an original point if one
of its two neighbours is not a contact point. The finite domain may be unbounded in both
directions. -/
theorem eq_of_mem_intSupportingFace (hh : IsIntLowerConvexEnvelope a h)
    (hc : IsIntSupportingLine h σ c) {n : ℤ} (hn : n ∈ intSupportingFace h σ c)
    (hout : n - 1 ∉ intSupportingFace h σ c ∨ n + 1 ∉ intSupportingFace h σ c) :
    h n = a n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [add_sub_cancel_right, show m + 1 + 1 = m + 2 by ring] at hout
  by_contra hne
  have heq := hh.add_self_eq_add_of_lt ((hh.le _).lt_of_ne hne)
  rw [mem_intSupportingFace.mp hn] at heq
  obtain ⟨hl_top, hr_top⟩ := WithTop.add_ne_top.mp (heq ▸ WithTop.add_ne_top.mpr
    ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩)
  have hl := hc m
  have hr := hc (m + 2)
  obtain ⟨p, hp⟩ := WithTop.ne_top_iff_exists.mp hl_top
  obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp hr_top
  simp only [mem_intSupportingFace, ← hp, ← hq, WithTop.coe_eq_coe, WithTop.coe_le_coe,
    ← WithTop.coe_add] at heq hl hr hout
  push_cast at heq hr hout
  -- The line is affine, so it cannot lie strictly below the envelope at either neighbour.
  rcases hout with hout | hout
  · linarith [hl.lt_of_ne (Ne.symm hout)]
  · linarith [hr.lt_of_ne (Ne.symm hout)]

/-- The left endpoint of a finite face of a lower convex envelope is an original point. -/
theorem eq_left_of_isIntFiniteFace (hh : IsIntLowerConvexEnvelope a h) {l u : ℤ}
    (hf : IsIntFiniteFace h σ l u) : h l = a l := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  refine hh.eq_of_mem_intSupportingFace hc
    (hface.symm.subset (Set.left_mem_Icc.mpr hf.left_le_right)) (.inl ?_)
  rw [hface, Set.mem_Icc]
  omega

/-- The right endpoint of a finite face of a lower convex envelope is an original point. -/
theorem eq_right_of_isIntFiniteFace (hh : IsIntLowerConvexEnvelope a h) {l u : ℤ}
    (hf : IsIntFiniteFace h σ l u) : h u = a u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  refine hh.eq_of_mem_intSupportingFace hc
    (hface.symm.subset (Set.right_mem_Icc.mpr hf.left_le_right)) (.inr ?_)
  rw [hface, Set.mem_Icc]
  omega

/-- The endpoints of a finite face of a lower convex envelope are the least and greatest
original points touching its supporting line. Interior original points need not lie on it. -/
theorem exists_isIntSupportingLine_isLeast_isGreatest_of_isIntFiniteFace
    (hh : IsIntLowerConvexEnvelope a h) {l u : ℤ} (hf : IsIntFiniteFace h σ l u) :
    ∃ c : ℝ, IsIntSupportingLine a σ c ∧
      IsLeast (intSupportingFace a σ c) l ∧ IsGreatest (intSupportingFace a σ c) u := by
  obtain ⟨c, hc, hface⟩ := hf.exists_intercept
  have hac : IsIntSupportingLine a σ c := hh.isIntSupportingLine_iff.mp hc
  have hsub : intSupportingFace a σ c ⊆ Set.Icc l u :=
    (hh.intSupportingFace_subset hac).trans hface.subset
  refine ⟨c, hac, ⟨?_, fun n hn => (hsub hn).1⟩, ⟨?_, fun n hn => (hsub hn).2⟩⟩
  · rw [mem_intSupportingFace, ← hh.eq_left_of_isIntFiniteFace hf]
    exact hface.symm.subset (Set.left_mem_Icc.mpr hf.left_le_right)
  · rw [mem_intSupportingFace, ← hh.eq_right_of_isIntFiniteFace hf]
    exact hface.symm.subset (Set.right_mem_Icc.mpr hf.left_le_right)

end IsIntLowerConvexEnvelope

/-! ### Sequences with a first finite index -/

/-- If all heights of a two-sided sequence before `k` are infinite, its finite faces with
endpoints `k + l` and `k + u` are the finite faces of its one-sided tail from `k` with endpoints
`l` and `u`. By `TauCeti.IsIntFiniteFace.le_left` it has no other finite faces. -/
theorem isIntFiniteFace_add_natCast_iff {k : ℤ} (hk : ∀ n < k, h n = ⊤) {l u : ℕ} :
    IsIntFiniteFace h σ (k + l) (k + u) ↔ IsFiniteFace (fun n : ℕ => h (k + n)) σ l u := by
  constructor
  · rintro ⟨hlu, c, hc, hface⟩
    refine isFiniteFace_iff.mpr
      ⟨by omega, c + σ * k, hc.isSupportingLine k, Set.ext fun n => ?_⟩
    rw [← add_natCast_mem_intSupportingFace_iff, hface, Set.mem_Icc, Set.mem_Icc]
    omega
  · intro hf
    obtain ⟨hlu, d, hd, hface⟩ := isFiniteFace_iff.mp hf
    obtain ⟨c, rfl⟩ : ∃ c, d = c + σ * k := ⟨d - σ * k, by ring⟩
    refine ⟨by omega, c, (isIntSupportingLine_iff_isSupportingLine hk).mpr hd,
      Set.ext fun n => ?_⟩
    rcases lt_or_ge n k with hn | hn
    · exact iff_of_false (fun hmem => ne_top_of_mem_intSupportingFace hmem (hk n hn))
        (by rw [Set.mem_Icc]; omega)
    · obtain ⟨i, rfl⟩ := Int.exists_add_of_le hn
      rw [add_natCast_mem_intSupportingFace_iff, hface, Set.mem_Icc, Set.mem_Icc]
      omega

/-- Extending a one-sided height sequence by infinity at the negative indices does not change its
supporting lines. -/
@[simp]
theorem isIntSupportingLine_extend_iff {h : ℕ → WithTop ℝ} :
    IsIntSupportingLine (Function.extend ((↑) : ℕ → ℤ) h ⊤) σ c ↔ IsSupportingLine h σ c := by
  simpa [Nat.cast_injective.extend_apply] using
    isIntSupportingLine_iff_isSupportingLine (h := Function.extend ((↑) : ℕ → ℤ) h ⊤) (σ := σ)
      (c := c) (k := 0) fun _ hn => Function.extend_natCast_of_neg _ _ hn

/-- Extending a one-sided height sequence by infinity at the negative indices does not change its
contact set with a line: there is no contact at a negative index. The line need not be a supporting
line. -/
@[simp]
theorem intSupportingFace_extend {h : ℕ → WithTop ℝ} :
    intSupportingFace (Function.extend ((↑) : ℕ → ℤ) h ⊤) σ c = (↑) '' supportingFace h σ c := by
  refine Set.ext fun n => ?_
  rcases lt_or_ge n 0 with hn | hn
  · refine iff_of_false (fun hmem => ne_top_of_mem_intSupportingFace hmem
      (Function.extend_natCast_of_neg _ _ hn)) ?_
    rintro ⟨m, -, rfl⟩
    omega
  · lift n to ℕ using hn
    rw [Nat.cast_injective.mem_set_image]
    simp [Nat.cast_injective.extend_apply]

/-- Extending a one-sided height sequence by infinity at the negative indices preserves and
reflects its finite faces. -/
@[simp]
theorem isIntFiniteFace_extend_iff {h : ℕ → WithTop ℝ} {l u : ℕ} :
    IsIntFiniteFace (Function.extend ((↑) : ℕ → ℤ) h ⊤) σ l u ↔ IsFiniteFace h σ l u := by
  simpa [Nat.cast_injective.extend_apply] using
    isIntFiniteFace_add_natCast_iff (h := Function.extend ((↑) : ℕ → ℤ) h ⊤) (σ := σ) (k := 0)
      (l := l) (u := u) fun _ hn => Function.extend_natCast_of_neg _ _ hn

/-- If `a n = ⊤` for `n < k`, the finite faces of the two-sided lower convex envelope of `a` are
those of the one-sided envelope of `n ↦ a (k + n)`, translated by `k`. Every finite face of the
two-sided envelope has this form, by `TauCeti.IsIntFiniteFace.le_left`. -/
theorem isIntFiniteFace_intLowerConvexEnvelope_add_natCast_iff {k : ℤ}
    (hk : ∀ n < k, a n = ⊤) {l u : ℕ} :
    IsIntFiniteFace (intLowerConvexEnvelope a) σ (k + l) (k + u) ↔
      IsFiniteFace (lowerConvexEnvelope fun n : ℕ => a (k + n)) σ l u := by
  have hk' : ∀ n < k, intLowerConvexEnvelope a n = ⊤ := fun n hn => by
    rw [intLowerConvexEnvelope_eq_of_forall_lt hk,
      Function.extend_natCast_of_neg _ _ (by omega), Pi.top_apply]
  have htail : (fun n : ℕ => intLowerConvexEnvelope a (k + n)) =
      lowerConvexEnvelope fun n : ℕ => a (k + n) := funext fun n => by
    rw [intLowerConvexEnvelope_eq_of_forall_lt hk, add_sub_cancel_left,
      Nat.cast_injective.extend_apply]
  rw [isIntFiniteFace_add_natCast_iff hk', htail]

/-! ### Examples -/

/-- The heights `|n|` have the single point `0` as their finite face of slope `0`. -/
example : IsIntFiniteFace (fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) 0 0 0 := by
  refine ⟨le_rfl, 0, fun n => ?_, Set.ext fun n => ?_⟩
  · simp only [zero_mul, add_zero, WithTop.coe_le_coe]
    exact abs_nonneg _
  · simp only [mem_intSupportingFace, WithTop.coe_eq_coe, zero_mul, add_zero, abs_eq_zero,
      Int.cast_eq_zero, Set.Icc_self, Set.mem_singleton_iff]

/-- The line of slope `1` through the origin supports the heights `|n|` and touches them at all
`n ≥ 0`. This contact set is infinite, so `|n|` has no finite face of slope `1`. -/
example {a : ℤ → WithTop ℝ} (ha : a = fun n : ℤ => ((|(n : ℝ)| : ℝ) : WithTop ℝ)) :
    IsIntSupportingLine a 1 0 ∧ intSupportingFace a 1 0 = Set.Ici 0 ∧
      ∀ l u, ¬IsIntFiniteFace a 1 l u := by
  have hline : IsIntSupportingLine a 1 0 := fun n => by
    rw [ha, zero_add, one_mul]
    exact WithTop.coe_le_coe.mpr (le_abs_self _)
  have hface : intSupportingFace a 1 0 = Set.Ici 0 := Set.ext fun n => by
    simp only [ha, mem_intSupportingFace, WithTop.coe_eq_coe, zero_add, one_mul, abs_eq_self,
      Set.mem_Ici, Int.cast_nonneg_iff]
  refine ⟨hline, hface, fun l u hf => Set.Ici_infinite (0 : ℤ) ?_⟩
  rw [← hface, hf.intSupportingFace_eq hline ⟨0, hface.symm.subset (Set.mem_Ici.mpr le_rfl)⟩]
  exact Set.finite_Icc l u

end TauCeti
