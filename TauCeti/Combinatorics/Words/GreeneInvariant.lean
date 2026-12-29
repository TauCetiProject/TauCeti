/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Plactic
public import TauCeti.Data.List.MaxUnionLength

/-!
# Knuth equivalence preserves the Greene invariants

The **Greene invariants** of a word `w` over an ordered alphabet are the numbers `I_k(w)` and
`D_k(w)`: the largest size of a union of `k` weakly increasing, respectively of `k` strictly
decreasing, subsequences of `w`. They are `w.maxUnionLength (· ≤ ·) k` and
`w.maxUnionLength (· > ·) k`. This file proves that Knuth equivalent words have the same Greene
invariants. By this invariance they can be computed on any word of a Knuth class, for example on the
reading word of a tableau.

## Main statements

* `List.KnuthEquiv.maxUnionLength_le_eq`: Knuth equivalent words have the same `I_k`.
* `List.KnuthEquiv.maxUnionLength_gt_eq`: Knuth equivalent words have the same `D_k`.

## References

* C. Greene, *An extension of Schensted's theorem*, Advances in Math. 14 (1974), 254–265.
* W. Fulton, *Young Tableaux*, Cambridge University Press (1997), Section 3.1.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press (1999),
  Appendix 1, Lemma A1.1.7.
* C. Defant, AxiomMath/EnumerativeCombinatorics,
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, Apache-2.0. The two main statements follow
  `EnumerativeCombinatorics.KnuthEquiv.maxIncUnionLength_eq`, in
  `EnumerativeCombinatorics/YoungTableau/GreeneTheorem.lean`, and
  `EnumerativeCombinatorics.KnuthEquiv.maxDecUnionLength_eq`, in
  `EnumerativeCombinatorics/YoungTableau/Knuth/GreeneInvariants.lean`, which use strict
  inequalities in the Knuth relations, strictly increasing subsequences, and natural numbers as
  letters. The exchange of the colors follows
  `EnumerativeCombinatorics.card_biUnion_le_maxIncUnionLength_of_swap`,
  `EnumerativeCombinatorics.exists_update_update_of_bac` and
  `EnumerativeCombinatorics.exists_update_insert_erase_of_bac`, in the first of these files.
-/

public section

namespace List

variable {α : Type*} {r : α → α → Prop} {k : ℕ}

/-- The colorings of `List.le_maxUnionLength_iff`: `r` relates every colored entry to every later
entry of the same color. -/
private abbrev IsChainColoring (r : α → α → Prop) (l : List (α × Option (Fin k))) : Prop :=
  l.Pairwise fun a b => a.2.isSome → a.2 = b.2 → r a.1 b.1

/-- The condition on a coloring around three consecutive entries `x`, `y`, `z`. -/
private theorem isChainColoring_append_append_iff {l₁ l₂ : List (α × Option (Fin k))}
    {x y z : α × Option (Fin k)} :
    IsChainColoring r (l₁ ++ [x, y, z] ++ l₂) ↔
      IsChainColoring r l₁ ∧ IsChainColoring r l₂ ∧
        ((x.2.isSome → x.2 = y.2 → r x.1 y.1) ∧ (x.2.isSome → x.2 = z.2 → r x.1 z.1) ∧
          (y.2.isSome → y.2 = z.2 → r y.1 z.1)) ∧
        (∀ s ∈ l₁, (s.2.isSome → s.2 = x.2 → r s.1 x.1) ∧ (s.2.isSome → s.2 = y.2 → r s.1 y.1) ∧
          (s.2.isSome → s.2 = z.2 → r s.1 z.1)) ∧
        (∀ s ∈ l₁, ∀ t ∈ l₂, s.2.isSome → s.2 = t.2 → r s.1 t.1) ∧
        ∀ t ∈ l₂, (x.2.isSome → x.2 = t.2 → r x.1 t.1) ∧ (y.2.isSome → y.2 = t.2 → r y.1 t.1) ∧
          (z.2.isSome → z.2 = t.2 → r z.1 t.1) := by
  simp only [pairwise_append, pairwise_cons, Pairwise.nil, mem_append, mem_cons, not_mem_nil,
    or_false, or_imp, forall_and, forall_eq, IsEmpty.forall_iff, implies_true, and_true]
  tauto

/-- To bound the unions of `k` chains in `u ++ [a, b, c] ++ v`, it suffices to bound the number of
colored entries in its colorings. -/
private theorem maxUnionLength_append_append_le {u v : List α} {a b c : α} {n : ℕ}
    (h : ∀ (l₁ l₂ : List (α × Option (Fin k))) (p q s : Option (Fin k)),
      l₁.map Prod.fst = u → l₂.map Prod.fst = v →
      IsChainColoring r (l₁ ++ [(a, p), (b, q), (c, s)] ++ l₂) →
      (l₁ ++ [(a, p), (b, q), (c, s)] ++ l₂).countP (·.2.isSome) ≤ n) :
    (u ++ [a, b, c] ++ v).maxUnionLength r k ≤ n := by
  refine maxUnionLength_le_iff.mpr fun l hlw hl => ?_
  obtain ⟨l', l₂, rfl, h', hv⟩ := map_eq_append_iff.mp hlw
  obtain ⟨l₁, l₃, rfl, hu, h₃⟩ := map_eq_append_iff.mp h'
  match l₃, h₃ with
  | [(_, p), (_, q), (_, s)], rfl => exact h l₁ l₂ p q s hu hv hl

/-- If the neighboring entries `x`, `y` of a coloring do not share a color, then the list with `x`
and `y` exchanged has unions of `k` chains with at least as many positions as there are colored
entries. -/
private theorem countP_le_maxUnionLength_of_not_color_eq {l₁ l₂ : List (α × Option (Fin k))}
    {x y z : α × Option (Fin k)} (hxy : ¬(x.2.isSome ∧ x.2 = y.2))
    (hl : IsChainColoring r (l₁ ++ [x, y, z] ++ l₂)) :
    (l₁ ++ [x, y, z] ++ l₂).countP (·.2.isSome) ≤
      (l₁.map Prod.fst ++ [y.1, x.1, z.1] ++ l₂.map Prod.fst).maxUnionLength r k := by
  rw [isChainColoring_append_append_iff] at hl
  refine le_maxUnionLength_iff.mpr ⟨l₁ ++ [y, x, z] ++ l₂, by simp,
    isChainColoring_append_append_iff.mpr (by grind), ?_⟩
  simp only [countP_append, countP_cons]
  grind

/-- Let `r` be a transitive relation that relates `a` to `c` but not `b` to `c`, such that every
letter related to `c` is related to `b`, and `c` is related to every letter to which `b` is. If the
neighboring entries `a`, `b` of a coloring share a color, and the next entry is `c`, then the list
with `a` and `b` exchanged has unions of `k` chains with at least as many positions as there are
colored entries. -/
private theorem countP_le_maxUnionLength_of_color_eq [IsTrans α r] {a b c : α} (hac : r a c)
    (hbc : ¬r b c) (hcb : ∀ t, r t c → r t b) (hbc' : ∀ t, r b t → r c t)
    {l₁ l₂ : List (α × Option (Fin k))} {p s : Option (Fin k)} (hp : p.isSome)
    (hl : IsChainColoring r (l₁ ++ [(a, p), (b, p), (c, s)] ++ l₂)) :
    (l₁ ++ [(a, p), (b, p), (c, s)] ++ l₂).countP (·.2.isSome) ≤
      (l₁.map Prod.fst ++ [b, a, c] ++ l₂.map Prod.fst).maxUnionLength r k := by
  have htrans {x y z : α} : r x y → r y z → r x z := _root_.trans
  obtain ⟨h₁, h₂, h₃, hl₁, h₁₂, hl₂⟩ := isChainColoring_append_append_iff.mp hl
  -- Now `a` and `c` get the color `p`, and `b` gets the color `s`. After `c`, the colors `p` and
  -- `s` are exchanged if `c` was colored.
  let σ : Equiv.Perm (Option (Fin k)) := if s.isSome then Equiv.swap p s else Equiv.refl _
  have hσ (i) : (σ i).isSome = i.isSome := by grind
  have hσc : ∀ y ∈ l₂, σ y.2 = p → r c y.1 := by grind
  have hσb : ∀ y ∈ l₂, s.isSome → σ y.2 = s → r b y.1 := by grind
  have hσi : ∀ i, (σ i).isSome → σ i ≠ p → σ i ≠ s → σ i = i := by grind
  refine le_maxUnionLength_iff.mpr
    ⟨l₁ ++ [(b, s), (a, p), (c, p)] ++ l₂.map (Prod.map id σ), by simp,
      isChainColoring_append_append_iff.mpr ⟨h₁, ?_, by grind, by grind, ?_, ?_⟩, ?_⟩
  · exact pairwise_map.mpr (h₂.imp fun h hx hxy => h (by simpa [hσ] using hx) (σ.injective hxy))
  · simp only [forall_mem_map, Prod.map_fst, Prod.map_snd, id]
    grind
  · simp only [forall_mem_map, Prod.map_fst, Prod.map_snd, id]
    grind
  · simp only [countP_append, countP_cons, countP_map, Function.comp_def, Prod.map_snd, hσ]
    grind

/-- The common form of the Knuth relations. For a transitive relation `r`, exchanging the first two
of three consecutive letters `a b c` does not change the largest size of a union of `k` chains, if
`r` relates `a` to `c` but not `b` to `c`, every letter related to `c` is related to `b`, and `c` is
related to every letter to which `b` is. -/
private theorem maxUnionLength_exchange [IsTrans α r] {a b c : α} (hac : r a c)
    (hbc : ¬r b c) (hcb : ∀ t, r t c → r t b) (hbc' : ∀ t, r b t → r c t) (u v : List α) (k : ℕ) :
    (u ++ [a, b, c] ++ v).maxUnionLength r k = (u ++ [b, a, c] ++ v).maxUnionLength r k := by
  have hba : ¬r b a := fun h => hbc (_root_.trans h hac)
  apply le_antisymm
  · refine maxUnionLength_append_append_le ?_
    rintro l₁ l₂ p q s rfl rfl hl
    by_cases hpq : p.isSome ∧ p = q
    · obtain ⟨hp, rfl⟩ := hpq
      exact countP_le_maxUnionLength_of_color_eq hac hbc hcb hbc' hp hl
    · exact countP_le_maxUnionLength_of_not_color_eq hpq hl
  · refine maxUnionLength_append_append_le ?_
    rintro l₁ l₂ q p s rfl rfl hl
    refine countP_le_maxUnionLength_of_not_color_eq (fun h => hba ?_) hl
    exact (isChainColoring_append_append_iff.mp hl).2.2.1.1 h.1 h.2

/-- The mirror image of `List.maxUnionLength_exchange`. For a transitive relation `r`, exchanging
the last two of three consecutive letters `c b a` does not change the largest size of a union of `k`
chains, if `r` relates `c` to `a` but not to `b`, `b` is related to every letter to which `c` is,
and every letter related to `b` is related to `c`. -/
private theorem maxUnionLength_exchange' [IsTrans α r] {a b c : α} (hca : r c a) (hcb : ¬r c b)
    (hbc : ∀ t, r c t → r b t) (hcb' : ∀ t, r t b → r t c) (u v : List α) (k : ℕ) :
    (u ++ [c, b, a] ++ v).maxUnionLength r k = (u ++ [c, a, b] ++ v).maxUnionLength r k := by
  have : IsTrans α fun a b => r b a :=
    inferInstanceAs (IsTrans α (Function.swap r))
  have hrev (w : List α) : w.maxUnionLength r k = w.reverse.maxUnionLength (fun a b => r b a) k :=
    (maxUnionLength_reverse (fun a b => r b a) w k).symm
  rw [hrev (u ++ [c, b, a] ++ v), hrev (u ++ [c, a, b] ++ v)]
  simpa using
    maxUnionLength_exchange (r := fun a b => r b a) hca hcb hbc hcb' v.reverse u.reverse k

section Preorder

variable [Preorder α] {u v : List α}

/-- **Knuth equivalence preserves the invariants `I_k`**: Knuth equivalent words have the same
largest size of a union of `k` weakly increasing subsequences. -/
theorem KnuthEquiv.maxUnionLength_le_eq (h : KnuthEquiv u v) (k : ℕ) :
    u.maxUnionLength (· ≤ ·) k = v.maxUnionLength (· ≤ ·) k := by
  refine Relation.eqvGen_le (r' := InvImage Eq (maxUnionLength (· ≤ ·) · k)) (fun u v h => ?_) _ _
    (knuthEquiv_iff_eqvGen.mp h)
  cases h with
  | xzy u v hxy hyz =>
    exact maxUnionLength_exchange hxy hyz.not_ge (fun _ h => h.trans hyz.le)
      (fun _ h => hyz.le.trans h) u v k
  | yxz u v hxy hyz =>
    exact maxUnionLength_exchange' hyz hxy.not_ge (fun _ h => hxy.le.trans h)
      (fun _ h => h.trans hxy.le) u v k

/-- **Knuth equivalence preserves the invariants `D_k`**: Knuth equivalent words have the same
largest size of a union of `k` strictly decreasing subsequences. -/
theorem KnuthEquiv.maxUnionLength_gt_eq (h : KnuthEquiv u v) (k : ℕ) :
    u.maxUnionLength (· > ·) k = v.maxUnionLength (· > ·) k := by
  refine Relation.eqvGen_le (r' := InvImage Eq (maxUnionLength (· > ·) · k)) (fun u v h => ?_) _ _
    (knuthEquiv_iff_eqvGen.mp h)
  cases h with
  | xzy u v hxy hyz =>
    exact (maxUnionLength_exchange (r := (· > ·)) hyz hxy.not_gt (fun _ h => hxy.trans_lt h)
      (fun _ h => h.trans_le hxy) u v k).symm
  | yxz u v hxy hyz =>
    exact (maxUnionLength_exchange' (r := (· > ·)) hxy hyz.not_gt (fun _ h => h.trans_le hyz)
      (fun _ h => hyz.trans_lt h) u v k).symm

end Preorder

end List
