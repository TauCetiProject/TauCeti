/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Expansion
public import TauCeti.Data.Finsupp.LexSegment
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import TauCeti.Algebra.Order.Antidiag.Finsupp.Basic

/-!
# How lex segments of monomials grow

Let `σ` be a finite linearly ordered set of variables, and let `L` be a lex segment of the
monomials of degree `d ≥ 1` in these variables (`TauCeti.IsLexSegment ⊤ d L`). Its upper shadow is
a lex segment of degree `d + 1` (`TauCeti.IsLexSegment.monomialUpShadow`). This file counts it:
if `a` monomials of degree `d` lie outside `L`, then exactly `a^⟨d⟩ = Nat.macaulayUpper d a`
monomials of degree `d + 1` lie outside the upper shadow of `L`. This is the numerical content of
Macaulay's bound on the growth of Hilbert functions: a lex ideal with no new generators in degree
`d + 1` has exactly `a^⟨d⟩` standard monomials there.

## Main results

* `TauCeti.IsLexSegment.ncard_diff_monomialUpShadow`: if `L` is a lex segment of the monomials of
  degree `d ≥ 1`, the number of monomials of degree `d + 1` outside its upper shadow is
  `Nat.macaulayUpper d` of the number of monomials of degree `d` outside `L`.

## Implementation notes

Every monomial `v ≠ 0` is `X q * u` for exactly one pair with `q` the last variable of `v`, so that
`q` is at least every variable occurring in `u`; and `v` lies in the upper shadow of a lex segment
`L` exactly when this `u` lies in `L`. Hence the monomials of degree `d + 1` outside the shadow are
counted by summing, over the monomials `u` of degree `d` outside `L`, the number of variables at
least every variable of `u`. The complement of `L` is closed under passing to lexicographically
smaller monomials of degree `d`, and for such a set `C` this sum is computed by induction on `d`:
if `X s` is the first variable of the largest member of `C`, then either `C` consists of all the
monomials in the variables from `s` on, or it consists of all the monomials in the variables after
`s` together with `X s` times such a set of degree `d - 1`. The two pieces are the leading binomial
term of the Macaulay expansion of `#C` and the rest of it.

## References

* J. Mermin, *Lexicographic ideals*, PhD thesis, Cornell University (2006), Theorem 2.2.8.
* S. Eliahou and M. Kervaire, *Minimal resolutions of some monomial ideals*, J. Algebra 129
  (1990), the decomposition of a monomial by its last variable.
-/

public section

open Finset Finsupp

namespace TauCeti

variable {σ : Type*} [LinearOrder σ]

/-- If `X q` is at most every variable of `u`, then `q` is the last variable of `X q * u`. -/
private theorem le_of_add_single_eq {u u' : σ →₀ ℕ} {q q' : σ} (hu : ∀ j ∈ u.support, j ≤ q)
    (h : u + single q 1 = u' + single q' 1) : q' ≤ q := by
  by_contra! hlt
  have h' := DFunLike.congr_fun h q'
  simp only [add_apply, single_eq_same, single_eq_of_ne hlt.ne'] at h'
  exact hlt.not_ge (hu q' (mem_support_iff.2 (by omega)))

/-- Every nonzero monomial is `X q * u`, where `q` is its last variable. -/
private theorem exists_add_single_eq {v : σ →₀ ℕ} (hv : v ≠ 0) :
    ∃ q, v q ≠ 0 ∧ (∀ j ∈ v.support, j ≤ q) ∧ v - single q 1 + single q 1 = v := by
  have hne : v.support.Nonempty := support_nonempty_iff.2 hv
  have hq := mem_support_iff.1 (v.support.max'_mem hne)
  exact ⟨_, hq, fun j hj ↦ le_max' _ _ hj, sub_add_single_one_cancel hq⟩

variable [Fintype σ]

/-- The variables `q` that are at least every variable occurring in `u`. -/
private noncomputable def tailVars (u : σ →₀ ℕ) : Finset σ :=
  {q | ∀ j ∈ u.support, j ≤ q}

private theorem mem_tailVars {u : σ →₀ ℕ} {q : σ} :
    q ∈ tailVars u ↔ ∀ j ∈ u.support, j ≤ q := by
  simp [tailVars]

/-- A set `E` of monomials that consists of the products `X q * u` with `u ∈ C` and `X q` at most
every variable of `u` has `∑ u ∈ C, #(tailVars u)` members. -/
private theorem sum_card_tailVars_eq_card {C E : Finset (σ →₀ ℕ)}
    (hmaps : ∀ u ∈ C, ∀ q ∈ tailVars u, u + single q 1 ∈ E)
    (hsurj : ∀ v ∈ E, ∃ u ∈ C, ∃ q ∈ tailVars u, u + single q 1 = v) :
    ∑ u ∈ C, #(tailVars u) = #E := by
  rw [← card_sigma]
  refine card_bij (fun x _ ↦ x.1 + single x.2 1) (fun x hx ↦ ?_) (fun x hx y hy h ↦ ?_)
    (fun v hv ↦ ?_)
  · rw [mem_sigma] at hx
    exact hmaps _ hx.1 _ hx.2
  · obtain ⟨u, q⟩ := x
    obtain ⟨u', q'⟩ := y
    rw [mem_sigma, mem_tailVars] at hx hy
    obtain rfl := (le_of_add_single_eq hy.2 h.symm).antisymm (le_of_add_single_eq hx.2 h)
    obtain rfl := add_right_cancel h
    rfl
  · obtain ⟨u, hu, q, hq, rfl⟩ := hsurj v hv
    exact ⟨⟨u, q⟩, mem_sigma.2 ⟨hu, hq⟩, rfl⟩

private theorem tailVars_tsub_single {v : σ →₀ ℕ} {q : σ} (hq : ∀ j ∈ v.support, j ≤ q) :
    q ∈ tailVars (v - single q 1) :=
  mem_tailVars.2 fun j hj ↦ hq j (support_mono tsub_le_self hj)

/-- For a set `T` of variables closed upwards, the products `X q * u` with `u` a monomial of
degree `d ≥ 1` in the variables of `T` and `X q` at most every variable of `u` are the monomials
of degree `d + 1` in the variables of `T`. -/
private theorem sum_card_tailVars_finsuppAntidiag {T : Finset σ}
    (hT : IsUpperSet (T : Set σ)) {d : ℕ} (hd : d ≠ 0) :
    ∑ u ∈ T.finsuppAntidiag d, #(tailVars u) = #(T.finsuppAntidiag (d + 1)) := by
  refine sum_card_tailVars_eq_card (fun u hu q hq ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_finsuppAntidiag_iff_degree] at hu ⊢
    rw [mem_tailVars] at hq
    obtain ⟨j, hj⟩ : u.support.Nonempty :=
      support_nonempty_iff.2 fun h ↦ hd (by rw [← hu.1, h, map_zero])
    refine ⟨by simp [hu.1], support_add.trans (union_subset hu.2 ?_)⟩
    exact support_single_subset.trans
      (singleton_subset_iff.2 (hT (hq j hj) (hu.2 hj)))
  · rw [mem_finsuppAntidiag_iff_degree] at hv
    obtain ⟨q, hvq, hmax, hv'⟩ := exists_add_single_eq (v := v) fun h ↦ by
      have := hv.1; rw [h, map_zero] at this; omega
    refine ⟨v - single q 1, ?_, q, tailVars_tsub_single hmax, hv'⟩
    rw [mem_finsuppAntidiag_iff_degree]
    have := degree_tsub_single_add_one hvq
    exact ⟨by omega, (support_mono tsub_le_self).trans hv.2⟩

private theorem tailVars_add_single {u : σ →₀ ℕ} {s j : σ} (hj : j ∈ u.support) (hsj : s ≤ j) :
    tailVars (u + single s 1) = tailVars u := by
  ext q
  simp only [mem_tailVars, mem_support_iff, add_apply, ne_eq]
  refine ⟨fun h i hi ↦ h i (by omega), fun h i hi ↦ ?_⟩
  by_cases hui : u i = 0
  · obtain rfl : s = i := by_contra fun hsi ↦ hi (by simp [hui, single_eq_of_ne' hsi])
    exact hsj.trans (h j (mem_support_iff.1 hj))
  · exact h i hui

variable {d : ℕ} {C : Finset (σ →₀ ℕ)}

/-- A set of monomials of degree `d + 1` in the variables from `s` on that is closed under
passing to lexicographically smaller monomials and contains `X s ^ (d + 1)` consists of all of
them. -/
private theorem eq_finsuppAntidiag_of_single_mem {s : σ} (hC : ∀ u ∈ C, u.degree = d + 1)
    (hdown : ∀ u ∈ C, ∀ v : σ →₀ ℕ, v.degree = d + 1 → toLex v ≤ toLex u → v ∈ C)
    (hsC : ∀ u ∈ C, ∀ j ∈ u.support, s ≤ j) (hs : single s (d + 1) ∈ C) :
    C = ({j | s ≤ j} : Finset σ).finsuppAntidiag (d + 1) := by
  ext u
  rw [mem_finsuppAntidiag_iff_degree]
  refine ⟨fun hu ↦ ⟨hC u hu, fun j hj ↦ by simpa using hsC u hu j hj⟩, fun ⟨hu, hsu⟩ ↦ ?_⟩
  have := toLex_le_toLex_single_degree (u := u) fun j hj ↦ by simpa using hsu hj
  rw [hu] at this
  exact hdown _ hs u hu this

/-- The degree-`d` part of a set `C` of monomials of degree `d + 1` that are divisible by `X s`:
the monomials `u` of degree `d` with `X s * u ∈ C`. -/
private noncomputable def quotSingle (C : Finset (σ →₀ ℕ)) (s : σ) (d : ℕ) :
    Finset (σ →₀ ℕ) :=
  {u ∈ (univ : Finset σ).finsuppAntidiag d | u + single s 1 ∈ C}

private theorem mem_quotSingle {s : σ} {u : σ →₀ ℕ} :
    u ∈ quotSingle C s d ↔ u.degree = d ∧ u + single s 1 ∈ C := by
  simp only [quotSingle, mem_filter, mem_finsuppAntidiag_iff_degree, subset_univ, and_true]

/-- Let `C` be a set of monomials of degree `d + 1`, closed under passing to lexicographically
smaller monomials, all of whose variables come from `s` on, and containing a monomial divisible by
`X s`. Then `C` consists of all monomials in the variables after `s`, together with `X s` times the
monomials of `quotSingle C s d`. -/
private theorem eq_union_image_quotSingle {s : σ} (hC : ∀ u ∈ C, u.degree = d + 1)
    (hdown : ∀ u ∈ C, ∀ v : σ →₀ ℕ, v.degree = d + 1 → toLex v ≤ toLex u → v ∈ C)
    (hsC : ∀ u ∈ C, ∀ j ∈ u.support, s ≤ j) {w : σ →₀ ℕ} (hw : w ∈ C) (hws : w s ≠ 0) :
    C = ({j | s < j} : Finset σ).finsuppAntidiag (d + 1) ∪
      (quotSingle C s d).image (· + single s 1) := by
  ext u
  simp only [mem_union, mem_image, mem_finsuppAntidiag_iff_degree, mem_quotSingle]
  constructor
  · intro hu
    by_cases hus : u s = 0
    · refine Or.inl ⟨hC u hu, fun j hj ↦ ?_⟩
      have hsj := hsC u hu j hj
      simpa using hsj.lt_of_ne (by rintro rfl; exact mem_support_iff.1 hj hus)
    · refine Or.inr ⟨u - single s 1, ⟨?_, ?_⟩, sub_add_single_one_cancel hus⟩
      · have := degree_tsub_single_add_one hus
        rw [hC u hu] at this
        omega
      · rwa [sub_add_single_one_cancel hus]
  · rintro (⟨hu, hsu⟩ | ⟨u, ⟨-, hu⟩, rfl⟩)
    · refine hdown w hw u hu (toLex_lt_toLex_of_forall_lt hws fun j hj ↦ ?_).le
      simpa using hsu hj
    · exact hu

private theorem card_filter_le_eq (s : σ) :
    #({j | s ≤ j} : Finset σ) = #({j | s < j} : Finset σ) + 1 := by
  rw [← card_insert_of_notMem (s := ({j | s < j} : Finset σ)) (a := s) (by simp)]
  congr 1
  ext j
  simp [le_iff_eq_or_lt, eq_comm]

private theorem isUpperSet_filter_le (s : σ) : IsUpperSet (({j | s ≤ j} : Finset σ) : Set σ) :=
  fun _ _ hij hi ↦ by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢; exact hi.trans hij

private theorem isUpperSet_filter_lt (s : σ) : IsUpperSet (({j | s < j} : Finset σ) : Set σ) :=
  fun _ _ hij hi ↦ by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hi ⊢; exact hi.trans_le hij

/-- If `C` lies in the monomials in the variables from `s` on and misses `X s ^ (d + 1)`, then
`quotSingle C s d` is smaller than the set of all monomials of degree `d` in these variables. -/
private theorem card_quotSingle_lt {s : σ} (hsC : ∀ u ∈ C, ∀ j ∈ u.support, s ≤ j)
    (hsing : single s (d + 1) ∉ C) :
    #(quotSingle C s d) < (#({j | s < j} : Finset σ) + d).choose d := by
  have hsub : quotSingle C s d ⊂ ({j | s ≤ j} : Finset σ).finsuppAntidiag d := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun u hu ↦ ?_, fun h ↦ hsing ?_⟩
    · rw [mem_quotSingle] at hu
      refine mem_finsuppAntidiag_iff_degree.2 ⟨hu.1, fun j hj ↦ ?_⟩
      simpa using hsC _ hu.2 j (support_mono le_self_add hj)
    · have : single s d ∈ quotSingle C s d :=
        h ▸ mem_finsuppAntidiag_iff_degree.2 ⟨by simp, support_single_subset.trans (by simp)⟩
      simpa [← single_add] using (mem_quotSingle.1 this).2
  have := card_lt_card hsub
  rwa [card_finsuppAntidiag_nat_eq_choose, card_filter_le_eq,
    show #({j | s < j} : Finset σ) + 1 + d - 1 = #({j | s < j} : Finset σ) + d by omega] at this

/-- The count for `X s` times `quotSingle C s d`, given the count in degree `d`. -/
private theorem sum_card_tailVars_quotSingle {s : σ}
    (hdown : ∀ u ∈ C, ∀ v : σ →₀ ℕ, v.degree = d + 1 → toLex v ≤ toLex u → v ∈ C)
    (hsC : ∀ u ∈ C, ∀ j ∈ u.support, s ≤ j) (hsing : single s (d + 1) ∉ C)
    (ih : d ≠ 0 → ∀ C' : Finset (σ →₀ ℕ), (∀ u ∈ C', u.degree = d) →
      (∀ u ∈ C', ∀ v : σ →₀ ℕ, v.degree = d → toLex v ≤ toLex u → v ∈ C') →
      ∑ u ∈ C', #(tailVars u) = Nat.macaulayUpper d #C') :
    ∑ u ∈ quotSingle C s d, #(tailVars (u + single s 1)) =
      Nat.macaulayUpper d #(quotSingle C s d) := by
  rcases eq_or_ne d 0 with rfl | hd
  · -- in degree zero, `quotSingle C s 0` could only contain `1 = X s ^ 0`
    have : quotSingle C s 0 = ∅ := eq_empty_of_forall_notMem fun u hu ↦ by
      rw [mem_quotSingle, degree_eq_zero_iff] at hu
      exact hsing (by simpa [hu.1] using hu.2)
    simp [this]
  refine (sum_congr rfl fun u hu ↦ ?_).trans
    (ih hd _ (fun u hu ↦ (mem_quotSingle.1 hu).1) fun u hu v hv hvu ↦ ?_)
  · rw [mem_quotSingle] at hu
    obtain ⟨j, hj⟩ : u.support.Nonempty :=
      support_nonempty_iff.2 fun h ↦ hd (by rw [← hu.1, h, map_zero])
    rw [tailVars_add_single hj (hsC _ hu.2 j (support_mono le_self_add hj))]
  · refine mem_quotSingle.2 ⟨hv, hdown _ (mem_quotSingle.1 hu).2 _ (by simp [hv]) ?_⟩
    rw [toLex_add, toLex_add]
    exact add_le_add_left hvu _

/-- The inductive step: the count for a lexicographically downward closed set of monomials of
degree `d + 1`, given it in degree `d`. -/
private theorem sum_card_tailVars_succ (hC : ∀ u ∈ C, u.degree = d + 1)
    (hdown : ∀ u ∈ C, ∀ v : σ →₀ ℕ, v.degree = d + 1 → toLex v ≤ toLex u → v ∈ C)
    (ih : d ≠ 0 → ∀ C' : Finset (σ →₀ ℕ), (∀ u ∈ C', u.degree = d) →
      (∀ u ∈ C', ∀ v : σ →₀ ℕ, v.degree = d → toLex v ≤ toLex u → v ∈ C') →
      ∑ u ∈ C', #(tailVars u) = Nat.macaulayUpper d #C') :
    ∑ u ∈ C, #(tailVars u) = Nat.macaulayUpper (d + 1) #C := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  -- `X s` is the first variable of the lexicographically largest member `w` of `C`
  obtain ⟨w, hw, hwmax⟩ := C.exists_max_image toLex hne
  have hw0 : w.support.Nonempty :=
    support_nonempty_iff.2 fun h ↦ by simpa [h] using hC w hw
  set s := w.support.min' hw0
  have hws : w s ≠ 0 := mem_support_iff.1 (min'_mem _ _)
  have hsC : ∀ u ∈ C, ∀ j ∈ u.support, s ≤ j := fun u hu j hj ↦
    forall_le_of_toLex_le (fun j hj ↦ min'_le _ _ hj) (hwmax u hu) j hj
  set r := #({j | s < j} : Finset σ)
  by_cases hsing : single s (d + 1) ∈ C
  · -- `C` is the set of all monomials of degree `d + 1` in the variables from `s` on
    rw [eq_finsuppAntidiag_of_single_mem hC hdown hsC hsing,
      sum_card_tailVars_finsuppAntidiag (isUpperSet_filter_le s) d.succ_ne_zero,
      card_finsuppAntidiag_nat_eq_choose, card_finsuppAntidiag_nat_eq_choose,
      card_filter_le_eq, Nat.macaulayUpper_choose d.succ_pos,
      show r + 1 + (d + 1) - 1 + 1 = r + 1 + (d + 1 + 1) - 1 by omega]
  -- otherwise `C` splits into its monomials in the variables after `s`, which give the leading
  -- binomial term of `#C`, and `X s` times `quotSingle C s d`, which gives the rest
  have hdisj : Disjoint (({j | s < j} : Finset σ).finsuppAntidiag (d + 1))
      ((quotSingle C s d).image (· + single s 1)) := by
    refine disjoint_left.2 fun u hu hu' ↦ ?_
    obtain ⟨u, -, rfl⟩ := mem_image.1 hu'
    have : s ∈ (u + single s 1).support := mem_support_iff.2 (by simp)
    simpa using (mem_finsuppAntidiag_iff_degree.1 hu).2 this
  rw [eq_union_image_quotSingle hC hdown hsC hw hws, sum_union hdisj,
    card_union_of_disjoint hdisj, sum_image fun _ _ _ _ h ↦ add_right_cancel h,
    card_image_of_injective _ (add_left_injective _),
    sum_card_tailVars_quotSingle hdown hsC hsing ih,
    sum_card_tailVars_finsuppAntidiag (isUpperSet_filter_lt s) d.succ_ne_zero,
    card_finsuppAntidiag_nat_eq_choose, card_finsuppAntidiag_nat_eq_choose,
    show r + (d + 1) - 1 = r + d by omega,
    Nat.macaulayUpper_choose_add (card_quotSingle_lt hsC hsing),
    show r + (d + 1 + 1) - 1 = r + d + 1 by omega]

/-- For a set `C` of monomials of degree `d ≥ 1` that is closed under passing to lexicographically
smaller monomials of degree `d`, the sum of `#(tailVars u)` over `C` is `#C^⟨d⟩`. -/
private theorem sum_card_tailVars_eq_macaulayUpper (hd : d ≠ 0) (hC : ∀ u ∈ C, u.degree = d)
    (hdown : ∀ u ∈ C, ∀ v : σ →₀ ℕ, v.degree = d → toLex v ≤ toLex u → v ∈ C) :
    ∑ u ∈ C, #(tailVars u) = Nat.macaulayUpper d #C := by
  induction d generalizing C with
  | zero => exact absurd rfl hd
  | succ d ih => exact sum_card_tailVars_succ hC hdown fun hd' _ ↦ ih hd'

/-- The monomials of degree `d + 1` outside the upper shadow of a lex segment `L` of degree `d`
are the products `X q * u` with `u` of degree `d` outside `L` and `X q` at most every variable of
`u`. -/
private theorem sum_card_tailVars_sdiff {L : Finset (σ →₀ ℕ)} (hL : IsLexSegment ⊤ d L) :
    ∑ u ∈ (univ : Finset σ).finsuppAntidiag d \ L, #(tailVars u) =
      #((univ : Finset σ).finsuppAntidiag (d + 1) \ L.monomialUpShadow) := by
  refine sum_card_tailVars_eq_card (fun u hu q hq ↦ ?_) (fun v hv ↦ ?_)
  · rw [mem_sdiff, mem_finsuppAntidiag_iff_degree] at hu ⊢
    rw [mem_tailVars] at hq
    refine ⟨⟨by simp [hu.1.1], subset_univ _⟩, fun h ↦ hu.2 ?_⟩
    -- `X i * w = X q * u` with `w ∈ L` forces `w ≤ u`, so `u ∈ L`
    obtain ⟨w, hw, i, hwi⟩ := mem_monomialUpShadow.1 h
    have hmax : ∀ j ∈ (u + single q 1).support, j ≤ q := fun j hj ↦ by
      by_cases huj : u j = 0
      · obtain rfl : q = j := by_contra fun hqj ↦ mem_support_iff.1 hj (by
          simp [huj, single_eq_of_ne' hqj])
        exact le_rfl
      · exact hq j (mem_support_iff.2 huj)
    have hwd : w.degree = d := (mem_boxMonomials.1 (hL.subset_boxMonomials hw)).1
    have hwu := toLex_le_toLex_tsub_single (u := w) (by simp [hwd, hu.1.1]) hmax
      (congrArg toLex hwi).le
    rw [add_tsub_cancel_right] at hwu
    exact hL.mem_of_toLex_le hw (by simpa using hu.1.1) hwu
  · rw [mem_sdiff, mem_finsuppAntidiag_iff_degree] at hv
    obtain ⟨q, hvq, hmax, hv'⟩ := exists_add_single_eq (v := v) fun h ↦ by
      have := hv.1.1; rw [h, map_zero] at this; omega
    refine ⟨v - single q 1, ?_, q, tailVars_tsub_single hmax, hv'⟩
    rw [mem_sdiff, mem_finsuppAntidiag_iff_degree]
    have := degree_tsub_single_add_one hvq
    refine ⟨⟨by omega, subset_univ _⟩, fun h ↦ hv.2 ?_⟩
    rw [← hv']
    exact add_single_mem_monomialUpShadow h q

/-- **Growth of lex segments.** Let `L` be a lex segment of the monomials of degree `d ≥ 1` in
finitely many linearly ordered variables. If `a` monomials of degree `d` lie outside `L`, then
exactly `a^⟨d⟩ = Nat.macaulayUpper d a` monomials of degree `d + 1` lie outside its upper shadow,
which is itself a lex segment (`TauCeti.IsLexSegment.monomialUpShadow`). -/
theorem IsLexSegment.ncard_diff_monomialUpShadow (hd : 0 < d) {L : Finset (σ →₀ ℕ)}
    (hL : IsLexSegment ⊤ d L) :
    ({u : σ →₀ ℕ | u.degree = d + 1} \ L.monomialUpShadow).ncard =
      Nat.macaulayUpper d ({u : σ →₀ ℕ | u.degree = d} \ L).ncard := by
  have hset : ∀ k, {u : σ →₀ ℕ | u.degree = k} = ((univ : Finset σ).finsuppAntidiag k) :=
    fun k ↦ by ext; simp [mem_finsuppAntidiag_iff_degree (s := univ)]
  rw [hset, hset, ← coe_sdiff, ← coe_sdiff, Set.ncard_coe_finset, Set.ncard_coe_finset,
    ← sum_card_tailVars_sdiff hL]
  refine sum_card_tailVars_eq_macaulayUpper hd.ne' (fun u hu ↦ ?_) (fun u hu v hv hvu ↦ ?_)
  · exact (mem_finsuppAntidiag_iff_degree.1 (mem_sdiff.1 hu).1).1
  · rw [mem_sdiff, mem_finsuppAntidiag_iff_degree] at hu ⊢
    exact ⟨⟨hv, subset_univ _⟩, fun h ↦ hu.2 (hL.mem_of_toLex_le h (by simpa using hu.1.1) hvu)⟩

end TauCeti
