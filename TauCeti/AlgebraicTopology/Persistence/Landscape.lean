/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Persistence.Bottleneck
public import TauCeti.Data.List.GetD
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Persistence landscapes

A bar `(b, d)` of a finite barcode has the tent function (`TauCeti.barTent`)
`barTent (b, d) t = max 0 (min (t - b) (d - t))`, a hat of height `(d - b) / 2` over `[b, d]`, and
zero for `d ≤ b`. The `k`-th landscape function of a finite multiset `D` of real bars is
`λ_k(D, t)`, the `k`-th largest of the tent values at `t` (counted from `k = 0`, with
multiplicity), and `0` when `D` has at most `k` bars (`TauCeti.landscape`). The diagram of `D` is
the persistence diagram whose multiplicity at a point `(b, d)` with `b < d` is the number of bars
equal to `(b, d)` (`TauCeti.Diagram.ofMultiset`); bars with `d ≤ b` do not appear in it, and
their tents vanish, so dropping them changes neither the diagram nor the landscape functions
(`TauCeti.Diagram.ofMultiset_filter_lt`, `TauCeti.landscape_filter_lt`).

Landscapes are stable for the bottleneck distance:
`|λ_k(D, t) - λ_k(D', t)| ≤ d_B(D, D')` (`TauCeti.abs_landscape_sub_le`). A matching of cost at
most `η` moves every bar whose tent at `t` exceeds `η` to a bar within `η`, whose tent value
differs by at most `η`; counting the bars whose tent value is at least `r`
(`TauCeti.le_landscape_iff`) then compares the `k`-th largest values. In `t`, every landscape
function is `1`-Lipschitz and nonnegative, and it is at most `c ≥ 0` when every bar has length at
most `2 c` (`TauCeti.landscape_lipschitz_bounded`).

## Main definitions

* `TauCeti.barTent p t`: the tent function of the bar `p`.
* `TauCeti.landscape D k t`: the `k`-th landscape function of the multiset of bars `D`.
* `TauCeti.Diagram.ofMultiset D`: the persistence diagram of the multiset of bars `D`.

## Main results

* `TauCeti.le_landscape_iff`: for `r > 0`, `r ≤ λ_k(D, t)` exactly when more than `k` bars have
  tent value at least `r` at `t`.
* `TauCeti.Diagram.encard_ofMultiset_pt`: the points of `Diagram.ofMultiset D` lying over the bars
  of `D` that satisfy a predicate of proper bars are as many as those bars.
* `TauCeti.abs_landscape_sub_le`: stability of landscapes for the bottleneck distance.
* `TauCeti.landscape_lipschitz_bounded`: landscapes are `1`-Lipschitz, nonnegative, and at most
  `c ≥ 0` when every bar has length at most `2 c`.

## References

* T. K. Dey and Y. Wang, *Computational Topology for Data Analysis*, Cambridge University Press,
  2022, Definition 13.1 (p. 391) and Theorem 13.1 (p. 393).
* P. Bubenik, *Statistical topological data analysis using persistence landscapes*, J. Mach.
  Learn. Res. **16** (2015), 77–102.
-/

public section

noncomputable section

open scoped ENNReal

namespace TauCeti

/-! ### Tent functions -/

/-- The tent function of the bar `p = (b, d)`: `max 0 (min (t - b) (d - t))`, a hat of height
`(d - b) / 2` supported on `[b, d]`, identically zero when `d ≤ b`. -/
def barTent (p : ℝ × ℝ) (t : ℝ) : ℝ := max 0 (min (t - p.1) (p.2 - t))

/-- Unfolding `TauCeti.barTent`. -/
theorem barTent_def (p : ℝ × ℝ) (t : ℝ) : barTent p t = max 0 (min (t - p.1) (p.2 - t)) :=
  (rfl)

/-- Tent functions are nonnegative. -/
theorem barTent_nonneg (p : ℝ × ℝ) (t : ℝ) : 0 ≤ barTent p t :=
  le_max_left _ _

/-- The tent function of a reversed or empty bar, with `p.2 ≤ p.1`, vanishes. -/
theorem barTent_eq_zero_of_le {p : ℝ × ℝ} (h : p.2 ≤ p.1) (t : ℝ) : barTent p t = 0 := by
  refine max_eq_left ?_
  rcases le_total t p.1 with ht | ht
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

/-- A bar with a positive tent value at `t` is born before `t` and dies after `t`. -/
theorem lt_and_lt_of_barTent_pos {p : ℝ × ℝ} {t : ℝ} (h : 0 < barTent p t) : p.1 < t ∧ t < p.2 := by
  rw [barTent_def, lt_max_iff, lt_min_iff] at h
  rcases h with h | ⟨h₁, h₂⟩
  · exact absurd h (lt_irrefl 0)
  · exact ⟨sub_pos.1 h₁, sub_pos.1 h₂⟩

/-- A bar with a positive tent value has birth strictly before death. -/
theorem fst_lt_snd_of_barTent_pos {p : ℝ × ℝ} {t : ℝ} (h : 0 < barTent p t) : p.1 < p.2 := by
  obtain ⟨hb, hd⟩ := lt_and_lt_of_barTent_pos h
  exact hb.trans hd

/-- A nonnegative bound on half the bar length bounds its tent value. -/
theorem barTent_le {p : ℝ × ℝ} {c : ℝ} (hc : 0 ≤ c) (hp : p.2 - p.1 ≤ 2 * c) (t : ℝ) :
    barTent p t ≤ c :=
  max_le hc (by linarith [min_le_left (t - p.1) (p.2 - t), min_le_right (t - p.1) (p.2 - t)])

/-- The tent value of a bar with ordered endpoints is at most half its length. -/
theorem barTent_le_half_sub {p : ℝ × ℝ} (h : p.1 ≤ p.2) (t : ℝ) :
    barTent p t ≤ (p.2 - p.1) / 2 :=
  barTent_le (div_nonneg (sub_nonneg.2 h) zero_le_two) (mul_div_cancel₀ _ two_ne_zero).ge t

/-- Comparison of tent values: if `t - p.1 ≤ s - q.1 + δ` and `p.2 - t ≤ q.2 - s + δ` with
`0 ≤ δ`, then `barTent p t ≤ barTent q s + δ`. -/
theorem barTent_le_barTent_add {p q : ℝ × ℝ} {s t δ : ℝ} (hδ : 0 ≤ δ) (h₁ : t - p.1 ≤ s - q.1 + δ)
    (h₂ : p.2 - t ≤ q.2 - s + δ) : barTent p t ≤ barTent q s + δ := by
  refine max_le (add_nonneg (barTent_nonneg q s) hδ) ?_
  calc min (t - p.1) (p.2 - t) ≤ min (s - q.1 + δ) (q.2 - s + δ) := min_le_min h₁ h₂
    _ = min (s - q.1) (q.2 - s) + δ := min_add_add_right _ _ _
    _ ≤ barTent q s + δ := add_le_add_left (le_max_right _ _) _

/-- Tent functions are `1`-Lipschitz in time. -/
theorem barTent_le_barTent_add_abs_sub (p : ℝ × ℝ) (s t : ℝ) :
    barTent p t ≤ barTent p s + |t - s| :=
  barTent_le_barTent_add (abs_nonneg _) (by linarith [le_abs_self (t - s)])
    (by linarith [neg_abs_le (t - s)])

/-- Tent functions are `1`-Lipschitz in the bar, for the `ℓ^∞` distance of the plane. -/
theorem barTent_le_barTent_add_max (p q : ℝ × ℝ) (t : ℝ) :
    barTent p t ≤ barTent q t + max |p.1 - q.1| |p.2 - q.2| :=
  barTent_le_barTent_add ((abs_nonneg _).trans (le_max_left _ _))
    (by linarith [neg_abs_le (p.1 - q.1), le_max_left |p.1 - q.1| |p.2 - q.2|])
    (by linarith [le_abs_self (p.2 - q.2), le_max_right |p.1 - q.1| |p.2 - q.2|])

/-! ### Landscape functions -/

/-- The `k`-th landscape function of a finite multiset of bars (from `k = 0`): the `k`-th
largest tent value at `t`, counted with multiplicity, and `0` when there are at most `k` bars. -/
def landscape (D : Multiset (ℝ × ℝ)) (k : ℕ) (t : ℝ) : ℝ :=
  (Multiset.sort (D.map fun p => barTent p t)).reverse.getD k 0

/-- Unfolding `TauCeti.landscape`. -/
theorem landscape_def (D : Multiset (ℝ × ℝ)) (k : ℕ) (t : ℝ) :
    landscape D k t = (Multiset.sort (D.map fun p => barTent p t)).reverse.getD k 0 :=
  (rfl)

/-- The `k`-th landscape function of a multiset of at most `k` bars vanishes. -/
theorem landscape_eq_zero_of_card_le {D : Multiset (ℝ × ℝ)} {k : ℕ} (h : Multiset.card D ≤ k)
    (t : ℝ) : landscape D k t = 0 := by
  rw [landscape_def, List.getD_eq_default]
  simpa using h

/-- The landscape functions of the empty multiset of bars vanish. -/
@[simp]
theorem landscape_zero (k : ℕ) (t : ℝ) : landscape 0 k t = 0 :=
  landscape_eq_zero_of_card_le (by simp) t

/-- A landscape value is `0` or the tent value of one of the bars. -/
theorem landscape_eq_zero_or_exists (D : Multiset (ℝ × ℝ)) (k : ℕ) (t : ℝ) :
    landscape D k t = 0 ∨ ∃ p ∈ D, landscape D k t = barTent p t := by
  rw [landscape_def, List.getD_eq_getElem?_getD]
  rcases h : (Multiset.sort (D.map fun p => barTent p t)).reverse[k]? with _ | x
  · exact Or.inl (by rw [h, Option.getD_none])
  · obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 <| (Multiset.mem_sort _).1 <|
      List.mem_reverse.1 (List.mem_of_getElem? h)
    exact Or.inr ⟨p, hp, by rw [h, Option.getD_some]⟩

/-- Landscape functions are nonnegative. -/
theorem landscape_nonneg (D : Multiset (ℝ × ℝ)) (k : ℕ) (t : ℝ) : 0 ≤ landscape D k t := by
  rcases landscape_eq_zero_or_exists D k t with h | ⟨p, -, h⟩ <;> rw [h]
  exact barTent_nonneg p t

/-- For `r > 0`, the `k`-th landscape value at `t` is at least `r` exactly when more than `k`
bars, counted with multiplicity, have tent value at least `r` at `t`. -/
theorem le_landscape_iff {D : Multiset (ℝ × ℝ)} {k : ℕ} {t r : ℝ} (hr : 0 < r) :
    r ≤ landscape D k t ↔ k < (D.filter fun p => r ≤ barTent p t).card := by
  rw [landscape_def, List.le_getD_iff_lt_length_filter
    (List.pairwise_reverse.2 (Multiset.pairwise_sort _ _)) hr.not_ge]
  have hcard (s : Multiset ℝ) :
      ((Multiset.sort s).filter (r ≤ ·)).length = (s.filter (r ≤ ·)).card := by
    rw [← Multiset.coe_card, ← Multiset.filter_coe, Multiset.sort_eq]
  simp only [List.filter_reverse, List.length_reverse, hcard, Multiset.filter_map,
    Multiset.card_map, Function.comp_def]

/-- If, for every level `r > δ`, the bars of `D` with tent value at least `r` at `t` are at most
as many as the bars of `D'` with tent value at least `r - δ` at `s`, then
`λ_k(D, t) ≤ λ_k(D', s) + δ`. -/
theorem landscape_le_landscape_add {D D' : Multiset (ℝ × ℝ)} {k : ℕ} {s t δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ r, δ < r → (D.filter fun p => r ≤ barTent p t).card ≤
      (D'.filter fun p => r - δ ≤ barTent p s).card) :
    landscape D k t ≤ landscape D' k s + δ := by
  rcases le_or_gt (landscape D k t) δ with ha | ha
  · linarith [landscape_nonneg D' k s]
  · have hk := (le_landscape_iff (hδ.trans_lt ha)).1 le_rfl
    linarith [(le_landscape_iff (sub_pos.2 ha)).2 (hk.trans_le (h _ ha))]

/-- Reversed or empty bars, with `q.2 ≤ q.1`, do not change the landscape functions: their tents
vanish. -/
@[simp]
theorem landscape_filter_lt (D : Multiset (ℝ × ℝ)) (k : ℕ) (t : ℝ) :
    landscape (D.filter fun q => q.1 < q.2) k t = landscape D k t := by
  have h : ∀ r, 0 < r → ((D.filter fun q => q.1 < q.2).filter fun p => r ≤ barTent p t) =
      D.filter fun p => r ≤ barTent p t := fun r hr => by
    rw [Multiset.filter_filter]
    exact Multiset.filter_congr fun p _ => and_iff_left_of_imp fun hp =>
      fst_lt_snd_of_barTent_pos (hr.trans_le hp)
  apply le_antisymm <;> simpa using landscape_le_landscape_add le_rfl fun r hr => by
    rw [sub_zero, h r hr]

/-- **Landscapes are `1`-Lipschitz and bounded**: `t ↦ λ_k(D, t)` is `1`-Lipschitz and
nonnegative, and it is at most `c ≥ 0` when every bar has length at most `2 c`. -/
theorem landscape_lipschitz_bounded (D : Multiset (ℝ × ℝ)) (k : ℕ) (s t : ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hD : ∀ p ∈ D, p.2 - p.1 ≤ 2 * c) :
    |landscape D k t - landscape D k s| ≤ |t - s| ∧ 0 ≤ landscape D k t ∧
      landscape D k t ≤ c := by
  have hlip : ∀ s t, landscape D k t ≤ landscape D k s + |t - s| := fun s t ↦
    landscape_le_landscape_add (abs_nonneg _) fun r _ ↦ Multiset.card_le_card <|
      Multiset.monotone_filter_right D fun p hp ↦ by
        linarith [barTent_le_barTent_add_abs_sub p s t]
  refine ⟨abs_sub_le_iff.2 ⟨by linarith [hlip s t], by linarith [hlip t s, abs_sub_comm t s]⟩,
    landscape_nonneg D k t, ?_⟩
  rcases landscape_eq_zero_or_exists D k t with h | ⟨p, hp, h⟩ <;> rw [h]
  exacts [hc, barTent_le hc (hD p hp) t]

/-! ### The diagram of a multiset of bars -/

/-- The persistence diagram of a finite multiset of real bars: the multiplicity of a point
`(b, d)` of the extended plane with `b < d` is the number of bars equal to `(b, d)`. Bars with
`d ≤ b` are dropped, since no point of the diagram lies over them. -/
def Diagram.ofMultiset (D : Multiset (ℝ × ℝ)) : Diagram := fun x =>
  ((D.filter fun q => ((q.1 : EReal), (q.2 : EReal)) = x.val).card : ℕ∞)

/-- Unfolding `TauCeti.Diagram.ofMultiset`. -/
theorem Diagram.ofMultiset_apply (D : Multiset (ℝ × ℝ)) (x : OffDiag) :
    Diagram.ofMultiset D x =
      ((D.filter fun q => ((q.1 : EReal), (q.2 : EReal)) = x.val).card : ℕ∞) :=
  (rfl)

/-- The multiplicity of a point `(b, d)` with real coordinates in `Diagram.ofMultiset D` is the
number of bars of `D` equal to `(b, d)`. -/
@[simp]
theorem Diagram.ofMultiset_apply_coe (D : Multiset (ℝ × ℝ)) {b d : ℝ} (h : (b : EReal) < d) :
    Diagram.ofMultiset D ⟨((b : EReal), (d : EReal)), h⟩ = D.count (b, d) := by
  rw [ofMultiset_apply, Multiset.count_eq_card_filter_eq]
  congr 2
  exact Multiset.filter_congr fun q _ ↦ by simp [Prod.ext_iff, eq_comm]

/-- The diagram of the empty multiset of bars is the empty diagram. -/
@[simp]
theorem Diagram.ofMultiset_zero : Diagram.ofMultiset 0 = 0 := by
  funext x
  simp [ofMultiset_apply]

/-- The diagram of a sum of multisets of bars is the sum of their diagrams. -/
@[simp]
theorem Diagram.ofMultiset_add (D D' : Multiset (ℝ × ℝ)) :
    Diagram.ofMultiset (D + D') = Diagram.ofMultiset D + Diagram.ofMultiset D' := by
  funext x
  simp [ofMultiset_apply, Multiset.filter_add]

/-- Reversed or empty bars, with `q.2 ≤ q.1`, do not change the diagram: no point of the diagram
lies over them. -/
@[simp]
theorem Diagram.ofMultiset_filter_lt (D : Multiset (ℝ × ℝ)) :
    Diagram.ofMultiset (D.filter fun q => q.1 < q.2) = Diagram.ofMultiset D := by
  funext x
  rw [ofMultiset_apply, ofMultiset_apply, Multiset.filter_filter]
  congr 2
  refine Multiset.filter_congr fun q _ => and_iff_left_of_imp fun hq => ?_
  have hx := x.prop
  rw [← hq] at hx
  exact EReal.coe_lt_coe_iff.1 hx

/-- Every point of `Diagram.ofMultiset D` lies over a bar of `D`. -/
theorem Diagram.exists_mem_of_ofMultiset_pt {D : Multiset (ℝ × ℝ)} (x : (ofMultiset D).Pt) :
    ∃ q ∈ D, x.point.val = ((q.1 : EReal), (q.2 : EReal)) := by
  have h := x.index_lt
  rw [ofMultiset_apply] at h
  obtain ⟨q, hq⟩ := Multiset.card_pos_iff_exists_mem.1 (by exact_mod_cast pos_of_gt h)
  obtain ⟨hqD, hqx⟩ := Multiset.mem_filter.1 hq
  exact ⟨q, hqD, hqx.symm⟩

/-- The points of `Diagram.ofMultiset D` lying over the bars of `D` that satisfy a predicate `P`
of proper bars are as many as these bars, counted with multiplicity. -/
theorem Diagram.encard_ofMultiset_pt (D : Multiset (ℝ × ℝ)) (P : ℝ × ℝ → Prop) [DecidablePred P]
    (hP : ∀ q, P q → q.1 < q.2) :
    {x : (ofMultiset D).Pt |
        ∃ q ∈ D.filter P, x.point.val = ((q.1 : EReal), (q.2 : EReal))}.encard =
      (D.filter P).card := by
  classical
  set F := (D.filter P).toFinset
  have hfib : ∀ q ∈ F,
      {x : (ofMultiset D).Pt | x.point.val = ((q.1 : EReal), (q.2 : EReal))}.encard =
        (D.filter P).count q := by
    intro q hq
    have hq' := Multiset.mem_toFinset.1 hq
    have hlt : (q.1 : EReal) < q.2 := EReal.coe_lt_coe_iff.2 (hP q (Multiset.mem_filter.1 hq').2)
    have hset : {x : (ofMultiset D).Pt | x.point.val = ((q.1 : EReal), (q.2 : EReal))} =
        {x : (ofMultiset D).Pt | x.point = ⟨((q.1 : EReal), (q.2 : EReal)), hlt⟩} := by
      ext x
      simp [Subtype.ext_iff]
    rw [hset, encard_setOf_point_eq, ofMultiset_apply_coe,
      Multiset.count_filter_of_pos (Multiset.mem_filter.1 hq').2]
  have hS : {x : (ofMultiset D).Pt | ∃ q ∈ D.filter P,
      x.point.val = ((q.1 : EReal), (q.2 : EReal))} =
      ⋃ q ∈ (F : Set (ℝ × ℝ)), {x | x.point.val = ((q.1 : EReal), (q.2 : EReal))} := by
    ext x
    simp [F]
  have hdisj : (F : Set (ℝ × ℝ)).PairwiseDisjoint
      fun q => {x : (ofMultiset D).Pt | x.point.val = ((q.1 : EReal), (q.2 : EReal))} := by
    intro q _ q' _ hqq'
    refine Set.disjoint_left.2 fun x hx hx' ↦ hqq' ?_
    have h := (Set.mem_ofPred.1 hx).symm.trans (Set.mem_ofPred.1 hx')
    simp only [Prod.mk.injEq, EReal.coe_eq_coe_iff] at h
    exact Prod.ext h.1 h.2
  rw [hS, Set.Finite.encard_biUnion F.finite_toSet hdisj]
  simp only [finsum_mem_coe_finset, Finset.sum_congr rfl hfib]
  exact_mod_cast Multiset.toFinset_sum_count_eq (D.filter P)

/-! ### Stability -/

/-- A matching of cost at most `η ≥ 0` between the diagrams of `D` and `D'` does not decrease,
up to `η`, the number of bars above each level `r > η`: the bars of `D` with tent value at least
`r` at `t` are at most as many as the bars of `D'` with tent value at least `r - η` at `t`. -/
theorem card_filter_le_barTent_of_cost_le {D D' : Multiset (ℝ × ℝ)}
    (M : Matching (Diagram.ofMultiset D) (Diagram.ofMultiset D')) {η r t : ℝ} (hη : 0 ≤ η)
    (hM : M.cost ≤ ENNReal.ofReal η) (hr : η < r) :
    (D.filter fun p => r ≤ barTent p t).card ≤ (D'.filter fun p => r - η ≤ barTent p t).card := by
  have hP : ∀ ρ, 0 < ρ → ∀ q : ℝ × ℝ, ρ ≤ barTent q t → q.1 < q.2 := fun ρ hρ q hq ↦
    fst_lt_snd_of_barTent_pos (hρ.trans_le hq)
  set S := {x : (Diagram.ofMultiset D).Pt | ∃ q ∈ D.filter fun p => r ≤ barTent p t,
    x.point.val = ((q.1 : EReal), (q.2 : EReal))}
  set S' := {y : (Diagram.ofMultiset D').Pt | ∃ q ∈ D'.filter fun p => r - η ≤ barTent p t,
    y.point.val = ((q.1 : EReal), (q.2 : EReal))}
  have hmaps : Set.MapsTo (fun x ↦ M x) S (Option.some '' S') := by
    rintro x ⟨q, hq, hxq⟩
    have hqr := (Multiset.mem_filter.1 hq).2
    rcases hMx : M x with _ | y
    · -- An unmatched point is within `η` of the diagonal, but its tent value exceeds `η`.
      have h := (Matching.diagDist_le_cost_left hMx).trans hM
      rw [diagDist_eq_ofReal (congrArg Prod.fst hxq) (congrArg Prod.snd hxq),
        ENNReal.ofReal_le_ofReal_iff hη] at h
      linarith [barTent_le_half_sub (hP r (hη.trans_lt hr) q hqr).le t]
    · obtain ⟨q', hq'D, hyq'⟩ := Diagram.exists_mem_of_ofMultiset_pt y
      have h := (Matching.pointDist_le_cost hMx).trans hM
      rw [pointDist_eq_ofReal hxq hyq', ENNReal.ofReal_le_ofReal_iff hη] at h
      exact ⟨y, ⟨q', Multiset.mem_filter.2 ⟨hq'D, by linarith [barTent_le_barTent_add_max q q' t]⟩,
        hyq'⟩, hMx.symm⟩
  rw [← ENat.natCast_le_natCast, ← Diagram.encard_ofMultiset_pt D _ (hP r (hη.trans_lt hr)),
    ← Diagram.encard_ofMultiset_pt D' _ (hP _ (sub_pos.2 hr))]
  calc S.encard ≤ (Option.some '' S').encard :=
        Set.encard_le_encard_of_injOn hmaps fun x hx x' _ h ↦ by
          obtain ⟨y, -, hy⟩ := hmaps hx
          exact M.inj (Option.mem_def.2 hy.symm) (Option.mem_def.2 (h ▸ hy.symm))
    _ = S'.encard := (Option.some_injective _).encard_image _

/-- A matching of cost at most `η ≥ 0` between the diagrams of `D` and `D'` gives
`λ_k(D, t) ≤ λ_k(D', t) + η`. -/
theorem landscape_le_landscape_add_of_cost_le {D D' : Multiset (ℝ × ℝ)}
    (M : Matching (Diagram.ofMultiset D) (Diagram.ofMultiset D')) {η : ℝ} (hη : 0 ≤ η)
    (hM : M.cost ≤ ENNReal.ofReal η) (k : ℕ) (t : ℝ) :
    landscape D k t ≤ landscape D' k t + η :=
  landscape_le_landscape_add hη fun _ hr ↦ card_filter_le_barTent_of_cost_le M hη hM hr

/-- **Stability of persistence landscapes**: the landscape functions of two finite multisets of
bars differ by at most the bottleneck distance of their diagrams. -/
theorem abs_landscape_sub_le (D D' : Multiset (ℝ × ℝ)) (k : ℕ) (t : ℝ) :
    ENNReal.ofReal |landscape D k t - landscape D' k t| ≤
      bottleneckDist (Diagram.ofMultiset D) (Diagram.ofMultiset D') := by
  by_contra! h
  obtain ⟨M, hM⟩ := bottleneckDist_lt_iff.1 h
  have hfin : M.cost ≠ ⊤ := ne_top_of_lt hM
  have hM' : M.cost ≤ ENNReal.ofReal M.cost.toReal := (ENNReal.ofReal_toReal hfin).ge
  have h₁ := landscape_le_landscape_add_of_cost_le M ENNReal.toReal_nonneg hM' k t
  have h₂ := landscape_le_landscape_add_of_cost_le M.symm ENNReal.toReal_nonneg
    (by rwa [Matching.cost_symm]) k t
  have habs : |landscape D k t - landscape D' k t| ≤ M.cost.toReal :=
    abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  exact hM.not_ge ((ENNReal.ofReal_le_ofReal habs).trans_eq (ENNReal.ofReal_toReal hfin))

end TauCeti
