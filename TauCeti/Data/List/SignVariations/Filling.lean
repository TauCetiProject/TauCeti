/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.List.SignVariations.Basic

/-!
# Sign variations under deletion, filling and alternation

Deleting entries of a list never increases its number of sign variations
(`List.Sublist.signVariations_le`). Consequently, giving the zero entries of a list nonzero values
never decreases it (`List.signVariations_le_of_forall₂`), and the zero entries can always be given
values `±1` without changing it (`List.exists_forall₂_signVariations_eq`): each zero takes the
sign of the nearest nonzero entry to its left, or to its right when there is none. A list whose
nonzero entries have the signs of entries of `l` at increasing positions has at most as many sign
variations as `l` (`List.signVariations_ofFn_le_of_strictMonoOn`).

For a tuple `y` of `n + 1` nonzero entries and its alternation `y'ᵢ = (-1)ⁱ yᵢ`, every adjacent pair
is a sign change of exactly one of `y` and `y'`, so their sign variations add up to `n`
(`List.signVariations_ofFn_add_signVariations_ofFn_alternate`).
-/

public section

namespace List

section Order

variable {R : Type*} [Zero R] [LinearOrder R]

/-- Deleting entries of a list does not increase its number of sign variations. -/
theorem Sublist.signVariations_le {l₁ l₂ : List R} (h : l₁ <+ l₂) :
    signVariations l₁ ≤ signVariations l₂ := by
  unfold signVariations
  exact Nat.sub_le_sub_right (IsChain.length_le_length_destutter_ne
    ((destutter_sublist _ _).trans ((h.map _).filter _)) (isChain_destutter _ _)) 1

/-- Giving zero entries of a list arbitrary values does not decrease its number of sign
variations. -/
theorem signVariations_le_of_forall₂ {l₁ l₂ : List R}
    (h : Forall₂ (fun a b ↦ a ≠ 0 → b = a) l₁ l₂) :
    signVariations l₁ ≤ signVariations l₂ := by
  have hsub : l₁.filter (fun x ↦ !decide (x = 0)) <+ l₂ := by
    induction h with
    | nil => exact Sublist.slnil
    | @cons a b l₁ l₂ hab _ ih =>
      rcases eq_or_ne a 0 with rfl | ha
      · simpa using ih.cons b
      · simpa [ha, hab ha] using ih.cons_cons a
  simpa using hsub.signVariations_le

/-- If every nonzero entry of `v` has the sign of an entry of `l`, at positions of `l` that
increase with the position in `v`, then `v` has at most as many sign variations as `l`. -/
theorem signVariations_ofFn_le_of_strictMonoOn {m : ℕ} {v : Fin m → R} {l : List R}
    {ι : Fin m → ℕ}
    (hι : ∀ r, v r ≠ 0 → ∃ h : ι r < l.length, SignType.sign (v r) = SignType.sign l[ι r])
    (hmono : StrictMonoOn ι {r | v r ≠ 0}) :
    (ofFn v).signVariations ≤ l.signVariations := by
  -- The signs of the nonzero entries of `v` form a sublist of the signs of `l`.
  suffices h : ((ofFn v).filter fun x ↦ !decide (x = 0)).map SignType.sign <+
      l.map SignType.sign by
    simpa using h.signVariations_le
  induction m generalizing l with
  | zero => simp
  | succ m ih =>
    have hι' : ∀ r : Fin m, v r.succ ≠ 0 → ∃ h : ι r.succ < l.length,
        SignType.sign (v r.succ) = SignType.sign l[ι r.succ] := fun r ↦ hι r.succ
    rw [ofFn_succ]
    by_cases h0 : v 0 = 0
    · simpa [h0] using ih hι' fun r hr s hs hrs ↦ hmono hr hs (Fin.succ_lt_succ_iff.2 hrs)
    obtain ⟨hlt, hsign⟩ := hι 0 h0
    have hpos : ∀ r : Fin m, v r.succ ≠ 0 → ι 0 < ι r.succ := fun r hr ↦
      hmono h0 hr (Fin.succ_pos r)
    -- The remaining nonzero entries are matched in the entries of `l` after position `ι 0`.
    have key := ih (l := l.drop (ι 0 + 1)) (ι := fun r ↦ ι r.succ - (ι 0 + 1))
      (fun r hr ↦ by
        obtain ⟨h, hs⟩ := hι' r hr
        have := hpos r hr
        refine ⟨by simp; omega, ?_⟩
        rw [hs, getElem_drop]
        congr 2
        omega)
      (fun r hr s hs hrs ↦ by
        have := hpos r hr
        have := hpos s hs
        have := hmono hr hs (Fin.succ_lt_succ_iff.2 hrs)
        dsimp only
        omega)
    rw [← take_append_drop (ι 0) l, drop_eq_getElem_cons hlt, map_append, map_cons]
    simpa [h0, hsign] using sublist_append_of_sublist_right (key.cons_cons _)

end Order

section Ring

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The zero entries of a list can be given values `±1` without changing its number of sign
variations. -/
theorem exists_forall₂_signVariations_eq (l : List R) :
    ∃ l' : List R, Forall₂ (fun a b ↦ (a ≠ 0 → b = a) ∧ (a = 0 → b = 1 ∨ b = -1)) l l' ∧
      signVariations l' = signVariations l := by
  -- Filling each zero with the sign of the nearest nonzero entry to its left, where a sign
  -- `d = ±1` is placed in front of the list, keeps the sign variations of `d :: l`.
  have key : ∀ (t : List R) (d : R), (d = 1 ∨ d = -1) → ∃ t' : List R,
      Forall₂ (fun a b ↦ (a ≠ 0 → b = a) ∧ (a = 0 → b = 1 ∨ b = -1)) t t' ∧
      signVariations (d :: t') = signVariations (d :: t) := by
    intro t
    induction t with
    | nil => exact fun _ _ ↦ ⟨[], Forall₂.nil, rfl⟩
    | cons a t ih =>
      intro d hd
      have hd0 : d ≠ 0 := by rcases hd with rfl | rfl <;> simp
      rcases eq_or_ne a 0 with rfl | ha
      · obtain ⟨t', ht', hS⟩ := ih d hd
        refine ⟨d :: t', Forall₂.cons ⟨fun h ↦ absurd rfl h, fun _ ↦ hd⟩ ht', ?_⟩
        rw [signVariations_cons_cons_of_ne_zero _ hd0 hd0, hS, signVariations_cons_zero_cons]
        simp
      · set c : R := if 0 < a then 1 else -1 with hc_def
        have hc : c = 1 ∨ c = -1 := by
          simp only [hc_def]
          split_ifs <;> simp
        have hca : SignType.sign c = SignType.sign a := by
          rcases ha.lt_or_gt with h | h <;> simp [hc_def, h, h.not_gt, sign_neg, sign_pos]
        -- The sign variations of `a :: s` only depend on the sign of `a`.
        have hac : ∀ s : List R, signVariations (a :: s) = signVariations (c :: s) :=
          fun s ↦ signVariations_congr (by simp [hca])
        obtain ⟨t', ht', hS⟩ := ih c hc
        refine ⟨a :: t', Forall₂.cons ⟨fun _ ↦ rfl, fun h ↦ absurd h ha⟩ ht', ?_⟩
        rw [signVariations_cons_cons_of_ne_zero _ hd0 ha,
          signVariations_cons_cons_of_ne_zero _ hd0 ha, hac, hac, hS]
  set d : R := if firstSign l = -1 then -1 else 1 with hd_def
  have hd : d = 1 ∨ d = -1 := by
    simp only [hd_def]
    split_ifs <;> simp
  obtain ⟨l', hl', hS⟩ := key l d hd
  have hdl : signVariations (d :: l) = signVariations l := by
    rw [signVariations_cons]
    by_cases hf : firstSign l = -1
    · have h : d = -1 := by simp [hd_def, hf]
      simp [h, hf]
    · have h : d = 1 := by simp [hd_def, hf]
      simp [h, hf]
  refine ⟨l', hl', le_antisymm ?_ (signVariations_le_of_forall₂ (hl'.imp fun _ _ h ↦ h.1))⟩
  rw [← hdl, ← hS]
  exact (sublist_cons_self d l').signVariations_le

/-- For a tuple `y` of `n + 1` nonzero entries and its alternation `y'ᵢ = (-1)ⁱ yᵢ`, the sign
variations of `y` and `y'` add up to `n`: every adjacent pair is a sign change of exactly one of
them. -/
theorem signVariations_ofFn_add_signVariations_ofFn_alternate {n : ℕ} (y : Fin (n + 1) → R)
    (hy : ∀ i, y i ≠ 0) :
    signVariations (ofFn y) + signVariations (ofFn fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * y i) =
      n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := ih (fun i ↦ y i.succ) fun i ↦ hy i.succ
    set Lalt := ofFn fun i : Fin (n + 1) ↦ (-1) ^ (i : ℕ) * y i.succ with hLalt
    -- The alternation of the tail is the negated alternation of `i ↦ y (i + 1)`.
    have htail : (ofFn fun i : Fin (n + 1) ↦ (-1) ^ ((i.succ : Fin (n + 2)) : ℕ) * y i.succ) =
        Lalt.map fun b ↦ -1 * b := by
      rw [hLalt, map_ofFn]
      congr 1
      funext i
      simp [pow_succ]
    have hfs : firstSign (ofFn fun i : Fin (n + 1) ↦ y i.succ) = SignType.sign (y 1) := by
      rw [ofFn_succ, firstSign_cons_of_ne_zero _ (hy _), Fin.succ_zero_eq_one]
    have hfs' : firstSign (Lalt.map fun b ↦ -1 * b) = -SignType.sign (y 1) := by
      rw [hLalt, ofFn_succ, map_cons, firstSign_cons_of_ne_zero _ (by simpa using hy 1)]
      simp [Left.sign_neg]
    rw [ofFn_succ (f := y), ofFn_succ (f := fun i : Fin (n + 2) ↦ (-1) ^ (i : ℕ) * y i), htail,
      signVariations_cons, signVariations_cons, hfs, hfs',
      signVariations_map_mul_left _ (by simp : (-1 : R) ≠ 0)]
    have h0 : SignType.sign (y 0) ≠ 0 := by rw [ne_eq, sign_eq_zero_iff]; exact hy 0
    have h1 : SignType.sign (y 1) ≠ 0 := by rw [ne_eq, sign_eq_zero_iff]; exact hy 1
    simp only [Fin.val_zero, pow_zero, one_mul]
    generalize SignType.sign (y 0) = s₀ at h0
    generalize SignType.sign (y 1) = s₁ at h1
    cases s₀ <;> cases s₁ <;> simp_all <;> omega

end Ring

end List
