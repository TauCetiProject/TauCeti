/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Prefixes of repeated lists, prefix chains, and infixes of concatenations

Concatenating fewer copies of a list gives a prefix of concatenating more copies, and the factor of
length `|l|` of `m` concatenated copies of `l` starting at position `d` is the rotation of `l` by
`d`. Hence a factor of a concatenation of copies of `l` that is at least as long as `l` begins with
a rotation of `l`, and a factor of a concatenation of copies of a nonempty `l` also occurs in it at
a position `o < |l|`. Two concatenations of copies of `ℓ` have the same prefix of length `m` when
both are at least `m` long (`List.take_flatten_replicate_eq`), and in a concatenation of copies of
`ℓ` the prefix of length `e|ℓ| + r` is `ℓᵉ ++ ℓ.take r` (`List.take_flatten_replicate`) and the
entry at `e|ℓ| + r` is `ℓ[r]` (`List.getElem_flatten_replicate`). A list which, followed by an entry
`y`, begins with `k` copies of an entry `x ≠ y` itself begins with these `k` copies. When neither
`v₁` nor `v₂` starts with `x`, an equality `replicate m x ++ v₁ = replicate n x ++ v₂` forces `m =
n` and `v₁ = v₂` (`List.replicate_append_eq_replicate_append_iff`). A list with no entry in `l₁`
that is an infix of `l₁ ++ l₂` is an infix of `l₂`. An injective map preserves and reflects infixes.
A list has extensions with a prescribed entry at any position at or beyond its length
(`List.exists_prefix_getElem?_eq_some`). A prefix-monotone sequence of lists of bounded length
eventually stabilizes (`List.exists_eq_of_forall_prefix_succ_of_length_le`). A bijection of lists
preserving and reflecting prefixes preserves the parent `l ↦ l.dropLast`. In the tree of lists,
with an edge between each nonempty list and its parent, a path from `[]` out of a set containing
`[]` crosses an edge that leaves the set (`List.exists_prefix_notMem_and_dropLast_mem`).
-/

public section

namespace List

variable {α : Type*}

/-- `m` concatenated copies of a list form a prefix of `n` concatenated copies when `m ≤ n`. -/
theorem flatten_replicate_prefix_flatten_replicate (l : List α) {m n : ℕ} (h : m ≤ n) :
    (replicate m l).flatten <+: (replicate n l).flatten := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [replicate_add, flatten_append]
  exact prefix_append _ _

/-- The factor of length `|l|` starting at position `d` of `m` concatenated copies of `l` is the
rotation of `l` by `d`, provided it fits: `d + |l| ≤ m * |l|`. -/
theorem take_drop_flatten_replicate (l : List α) {m d : ℕ} (h : d + l.length ≤ m * l.length) :
    (((replicate m l).flatten).drop d).take l.length = l.rotate d := by
  induction m generalizing d with
  | zero =>
    obtain rfl : l = [] := length_eq_zero_iff.1 (by lia)
    simp
  | succ m ih =>
    rw [replicate_succ, flatten_cons]
    obtain hd | hd := le_or_gt l.length d
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hd
      rw [drop_length_add_append, ih (by rw [Nat.succ_mul] at h; lia), ← rotate_rotate,
        rotate_length]
    · rw [drop_append_of_le_length hd.le, take_append, length_drop, take_of_length_le (by simp),
        rotate_eq_drop_append_take hd.le, Nat.sub_sub_self hd.le]
      congr 1
      cases m with
      | zero =>
        obtain rfl : d = 0 := by lia
        simp
      | succ m => rw [replicate_succ, flatten_cons, take_append_of_le_length hd.le]

/-- The factor of the concatenation of `m` copies of `l` that starts at position `o` and is at
least as long as `l` begins with the rotation of `l` by `o`. -/
theorem take_eq_rotate_of_prefix_drop_flatten_replicate {w l : List α} {m o : ℕ}
    (h : w <+: ((replicate m l).flatten).drop o) (hl : l.length ≤ w.length) :
    w.take l.length = l.rotate o := by
  rcases eq_or_ne l [] with rfl | hl0
  · simp
  obtain ⟨t, ht⟩ := h
  have hlen := congrArg length ht
  simp only [length_append, length_drop, length_flatten, map_replicate, sum_replicate_nat] at hlen
  have := length_pos_iff.2 hl0
  rw [← take_drop_flatten_replicate l (m := m) (by lia), ← ht, take_append_of_le_length hl]

/-- A factor of the concatenation of `n` copies of a nonempty list `l` also occurs in it at a
position `o < |l|`. -/
theorem IsInfix.exists_prefix_drop_flatten_replicate {w l : List α} {n : ℕ}
    (h : w <:+: (replicate n l).flatten) (hl : l ≠ []) :
    ∃ o < l.length, w <+: ((replicate n l).flatten).drop o := by
  obtain ⟨s, t, hst⟩ := h
  -- the position `|s|` is `q` whole copies of `l` followed by `o` letters
  set q := s.length / l.length
  set o := s.length % l.length
  have hs : s.length = q * l.length + o := (Nat.div_add_mod' _ _).symm
  have hq : q ≤ n := Nat.div_le_of_le_mul (by have := congrArg length hst; simp at this; lia)
  -- dropping the `q` whole copies leaves `n - q` copies
  have hdrop : ((replicate n l).flatten).drop (q * l.length) = (replicate (n - q) l).flatten := by
    simpa [Nat.min_eq_left hq] using drop_sum_flatten (replicate n l) q
  have hw : w <+: ((replicate n l).flatten).drop s.length :=
    ⟨t, by rw [← hst, append_assoc, drop_left]⟩
  rw [hs, ← drop_drop, hdrop] at hw
  exact ⟨o, Nat.mod_lt _ (length_pos_iff.2 hl),
    hw.trans ((flatten_replicate_prefix_flatten_replicate l (Nat.sub_le n q)).drop o)⟩

/-- A factor of a concatenation of copies of `l`, at least as long as `l`, begins with a rotation
of `l`. -/
theorem IsInfix.take_isRotated_of_flatten_replicate {w l : List α} {n : ℕ}
    (h : w <:+: (replicate n l).flatten) (hl : l.length ≤ w.length) : w.take l.length ~r l := by
  rcases eq_or_ne l [] with rfl | hl0
  · simp
  obtain ⟨o, -, ho⟩ := h.exists_prefix_drop_flatten_replicate hl0
  rw [take_eq_rotate_of_prefix_drop_flatten_replicate ho hl]
  exact IsRotated.forall l o

/-- If `l ++ y :: t` begins with `k` copies of `x` and `x ≠ y`, then `l` begins with these `k`
copies: the entry `y` cannot lie among them. -/
theorem replicate_prefix_of_append_cons_eq {x y : α} (hxy : x ≠ y) {l t r : List α} {k : ℕ}
    (h : l ++ y :: t = replicate k x ++ r) : replicate k x <+: l := by
  obtain ⟨c, hc, hc'⟩ | ⟨c, hc, -⟩ := append_eq_append_iff.1 h
  · cases c with
    | nil => exact ⟨[], by simpa using hc⟩
    | cons z c =>
      obtain rfl : y = z := by simpa using congrArg head? hc'
      exact absurd (eq_of_mem_replicate (hc ▸ by simp : y ∈ replicate k x)).symm hxy
  · exact ⟨c, hc.symm⟩

/-- Uniqueness of a leading replicated block: if `v₁` and `v₂` do not start with `x`, then
`replicate m x ++ v₁ = replicate n x ++ v₂` if and only if `m = n` and `v₁ = v₂`. -/
theorem replicate_append_eq_replicate_append_iff {x : α} {m n : ℕ} {v₁ v₂ : List α}
    (hv₁ : v₁.head? ≠ some x) (hv₂ : v₂.head? ≠ some x) :
    replicate m x ++ v₁ = replicate n x ++ v₂ ↔ m = n ∧ v₁ = v₂ := by
  refine ⟨fun h => ?_, ?_⟩
  · induction m generalizing n with
    | zero =>
      cases n with
      | zero => simpa using h
      | succ n =>
        simp only [replicate_zero, nil_append, replicate_succ, cons_append] at h
        exact absurd (by simp [h]) hv₁
    | succ m ih =>
      cases n with
      | zero =>
        simp only [replicate_zero, nil_append, replicate_succ, cons_append] at h
        exact absurd (by simp [← h]) hv₂
      | succ n =>
        simp only [replicate_succ, cons_append, cons.injEq, true_and] at h
        exact (ih h).imp_left (congrArg Nat.succ)
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Along a sequence of lists where each term is a prefix of the next, every earlier term is a
prefix of every later term. -/
theorem prefix_of_forall_prefix_succ {σs : ℕ → List α} (hpref : ∀ s, σs s <+: σs (s + 1))
    {m n : ℕ} (h : m ≤ n) : σs m <+: σs n := by
  induction h with
  | refl => exact prefix_rfl
  | step _ ih => exact ih.trans (hpref _)

/-- Along a prefix-monotone sequence of lists `σs`, any two terms defining index `x` assign the
same entry there. -/
theorem eq_of_forall_prefix_succ_of_getElem?_eq_some {σs : ℕ → List α}
    (hpref : ∀ s, σs s <+: σs (s + 1)) {s₁ s₂ x : ℕ} {b₁ b₂ : α}
    (h₁ : (σs s₁)[x]? = some b₁) (h₂ : (σs s₂)[x]? = some b₂) : b₁ = b₂ := by
  rcases Nat.le_total s₁ s₂ with h | h
  · obtain ⟨hlt₁, rfl⟩ := getElem?_eq_some_iff.1 h₁
    exact Option.some.inj
      ((prefix_iff_getElem?.1 (prefix_of_forall_prefix_succ hpref h) x hlt₁).symm.trans h₂)
  · obtain ⟨hlt₂, rfl⟩ := getElem?_eq_some_iff.1 h₂
    exact Option.some.inj
      (h₁.symm.trans (prefix_iff_getElem?.1 (prefix_of_forall_prefix_succ hpref h) x hlt₂))

/-- A prefix-monotone sequence of lists whose lengths are uniformly bounded eventually
stabilizes. -/
theorem exists_eq_of_forall_prefix_succ_of_length_le {σs : ℕ → List α} {N : ℕ}
    (hpref : ∀ s, σs s <+: σs (s + 1)) (hbdd : ∀ s, (σs s).length ≤ N) :
    ∃ m₀, ∀ m ≥ m₀, σs m = σs m₀ := by
  have haux : ∀ k m, (∀ s ≥ m, (σs s).length < (σs m).length + k) →
      ∃ m₀ ≥ m, ∀ s ≥ m₀, σs s = σs m₀ := by
    intro k
    induction k with
    | zero =>
      intro m hm
      have := hm m le_rfl
      omega
    | succ k ih =>
      intro m hm
      by_cases hgt : ∃ s ≥ m, (σs m).length < (σs s).length
      · obtain ⟨s, hs, hlen⟩ := hgt
        obtain ⟨m₀, hm₀, heq⟩ := ih s fun t ht => by
          have := hm t (hs.trans ht)
          omega
        exact ⟨m₀, hs.trans hm₀, heq⟩
      · refine ⟨m, le_rfl, fun s hs => ?_⟩
        have hp := prefix_of_forall_prefix_succ hpref hs
        have hle : (σs s).length ≤ (σs m).length := Nat.le_of_not_lt fun h => hgt ⟨s, hs, h⟩
        exact (hp.eq_of_length (le_antisymm hp.length_le hle)).symm
  obtain ⟨m₀, -, heq⟩ := haux (N + 1) 0 fun s _ => by have := hbdd s; omega
  exact ⟨m₀, heq⟩

/-- A list extends to one with a prescribed entry at any position at or beyond its length. -/
theorem exists_prefix_getElem?_eq_some (l : List α) {n : ℕ} (hn : l.length ≤ n) (a : α) :
    ∃ l', l <+: l' ∧ l'[n]? = some a :=
  ⟨l ++ replicate (n - l.length + 1) a, prefix_append _ _, by
    rw [getElem?_append_right hn, getElem?_replicate, ite_eq_left (Nat.lt_succ_self _)]⟩

/-- A list with no entry in `l₁` that is an infix of `l₁ ++ l₂` is an infix of `l₂`. This is the
infix analogue of `List.Sublist.of_sublist_append_right`. -/
theorem IsInfix.of_infix_append_right {l l₁ l₂ : List α} (w : ∀ a ∈ l, a ∉ l₁)
    (h : l <:+: l₁ ++ l₂) : l <:+: l₂ := by
  induction l₁ with
  | nil => simpa using h
  | cons e l₁ ih =>
    rcases infix_cons_iff.1 h with h | h
    · rcases l with _ | ⟨e', l⟩
      · exact nil_infix
      · exact absurd ((cons_prefix_cons.1 h).1 ▸ mem_cons_self) (w e' mem_cons_self)
    · exact ih (fun a ha ha' ↦ w a ha (mem_cons_of_mem _ ha')) h

/-- An injective map preserves and reflects `List.IsInfix`. -/
theorem infix_map_iff_of_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    {l₁ l₂ : List α} : l₁.map f <:+: l₂.map f ↔ l₁ <:+: l₂ :=
  ⟨fun h ↦ by obtain ⟨l, hl, he⟩ := infix_map_iff.1 h; rwa [hf.list_map he], fun h ↦ h.map f⟩

/-- A proper prefix of `l₂` is a prefix of `l₂.dropLast`. -/
theorem IsPrefix.prefix_dropLast {l₁ l₂ : List α} (h : l₁ <+: l₂) (hne : l₁ ≠ l₂) :
    l₁ <+: l₂.dropLast := by
  have hlen : l₁.length ≠ l₂.length := fun he => hne (h.eq_of_length he)
  have := h.length_le
  exact prefix_of_prefix_length_le h (dropLast_prefix l₂) (by rw [length_dropLast]; omega)

/-- A nonempty list differs from its `dropLast`. -/
theorem dropLast_ne_self {l : List α} (hl : l ≠ []) : l.dropLast ≠ l := fun h => by
  have := congrArg length h
  rw [length_dropLast] at this
  have := length_pos_of_ne_nil hl
  omega

/-- If a set of lists contains `[]` but not `l`, the path from `[]` to `l` leaves it: some prefix
of `l` is not in the set, while its parent is. -/
theorem exists_prefix_notMem_and_dropLast_mem {A : Set (List α)} (h0 : [] ∈ A) {l : List α}
    (hl : l ∉ A) : ∃ v, v <+: l ∧ v ∉ A ∧ v.dropLast ∈ A := by
  induction l using reverseRecOn with
  | nil => exact absurd h0 hl
  | append_singleton l x ih =>
    by_cases h : l ∈ A
    · exact ⟨_, prefix_rfl, hl, by rwa [dropLast_concat]⟩
    · obtain ⟨v, hv, hvA⟩ := ih h
      exact ⟨v, hv.trans (prefix_append _ _), hvA⟩

/-- **The parent is the greatest proper prefix.** A proper prefix `l'` of `l` of which every proper
prefix of `l` is a prefix is `l.dropLast`. -/
theorem eq_dropLast_of_forall_prefix {l l' : List α} (h : l' <+: l) (hne : l' ≠ l)
    (hmax : ∀ m, m <+: l → m ≠ l → m <+: l') : l' = l.dropLast := by
  have hl : l ≠ [] := by
    rintro rfl
    exact hne (prefix_nil.1 h)
  have h₁ := h.prefix_dropLast hne
  have h₂ := hmax _ (dropLast_prefix l) (dropLast_ne_self hl)
  exact h₁.eq_of_length (le_antisymm h₁.length_le h₂.length_le)

/-- Two prefixes of the same length of powers of a word are equal. -/
theorem take_flatten_replicate_eq {ℓ : List α} {a b m : ℕ} (ha : m ≤ a * ℓ.length)
    (hb : m ≤ b * ℓ.length) :
    (replicate a ℓ).flatten.take m = (replicate b ℓ).flatten.take m := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [replicate_add, flatten_append, take_append_of_le_length (by simpa using ha)]

/-- The prefix of length `e |ℓ| + r` of a power of `ℓ` with more than `e` factors, `r ≤ |ℓ|`. -/
theorem take_flatten_replicate {ℓ : List α} {q e r : ℕ} (he : e < q) (hr : r ≤ ℓ.length) :
    (replicate q ℓ).flatten.take (e * ℓ.length + r) = (replicate e ℓ).flatten ++ ℓ.take r := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt he
  rw [show e + c + 1 = e + (c + 1) by omega, replicate_add, flatten_append, replicate_succ,
    flatten_cons, take_append, take_of_length_le (by simp), take_append]
  simp [hr]

/-- The letter at position `e |ℓ| + r` of a power of `ℓ` with more than `e` factors. -/
theorem getElem_flatten_replicate {ℓ : List α} {q e r : ℕ} (hr : r < ℓ.length)
    (h : e * ℓ.length + r < (replicate q ℓ).flatten.length) :
    (replicate q ℓ).flatten[e * ℓ.length + r] = ℓ[r] := by
  have he : e < q := by
    have hlen : (replicate q ℓ).flatten.length = q * ℓ.length := by simp
    rw [hlen] at h
    by_contra hqe
    have := Nat.mul_le_mul_right ℓ.length (not_lt.mp hqe)
    omega
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt he
  simp only [show e + c + 1 = e + (c + 1) by omega, replicate_add, flatten_append,
    replicate_succ, flatten_cons]
  rw [getElem_append_right (by simp), getElem_append_left (by simp [hr])]
  simp

end List

/-- **A prefix-preserving bijection of lists preserves the parent.** If a bijection `Ψ` between
lists preserves and reflects the prefix relation, then `Ψ l.dropLast = (Ψ l).dropLast`. -/
theorem Equiv.map_dropLast_of_prefix_iff {α β : Type*} (Ψ : List α ≃ List β)
    (h : ∀ l l', Ψ l <+: Ψ l' ↔ l <+: l') (l : List α) : Ψ l.dropLast = (Ψ l).dropLast := by
  have hnil : Ψ [] = [] := by
    obtain ⟨l', hl'⟩ := Ψ.surjective []
    exact List.prefix_nil.1 (hl' ▸ (h [] l').2 (List.nil_prefix))
  rcases eq_or_ne l [] with rfl | hl
  · rw [List.dropLast_nil, hnil, List.dropLast_nil]
  refine List.eq_dropLast_of_forall_prefix ((h _ _).2 (List.dropLast_prefix l))
    (fun he => List.dropLast_ne_self hl (Ψ.injective he)) fun m hm hne => ?_
  obtain ⟨m, rfl⟩ := Ψ.surjective m
  exact (h _ _).2 (((h _ _).1 hm).prefix_dropLast fun he => hne (he ▸ rfl))
