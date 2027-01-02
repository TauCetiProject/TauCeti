/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Sym.Basic

/-!
# Unordered pairs as elements of `Sym α 2`

Every `s : Sym α 2` is a pair `x ::ₛ y ::ₛ .nil` (`Sym.exists_eq_pair`), which is the unordered
tuple of `![x, y]` (`Sym.ofFn_pair`, and `Sym.ofFn_two` for a function on `Fin 2`). An unordered
pair `s : Sym α 2` containing two distinct points `a` and `b` is the pair `a ::ₛ b ::ₛ .nil`
(`Sym.mem_and_mem_iff`), as for `Sym2` (`Sym2.mem_and_mem_iff`). This is how a fibre of a
two-to-one map, known to contain two distinct points, is identified with them. More
generally, an unordered pair is determined by its set of points (`Sym.eq_iff_forall_mem_iff`), as
for `Sym2` (`Sym2.ext_iff`): a pair with a single point is that point doubled.
-/

public section

namespace Sym

variable {α : Type*}

/-- Every unordered pair `s : Sym α 2` is `x ::ₛ y ::ₛ .nil` for some `x` and `y`. -/
theorem exists_eq_pair (s : Sym α 2) : ∃ x y, s = x ::ₛ y ::ₛ .nil := by
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 s.property
  exact ⟨x, y, Sym.coe_injective (by simpa [Sym.coe_cons] using hxy)⟩

/-- The unordered tuple of `![x, y]` is the pair `x ::ₛ y ::ₛ .nil`. -/
theorem ofFn_pair (x y : α) : ofFn ![x, y] = x ::ₛ y ::ₛ .nil :=
  (ofFn_cons x ![y]).trans <| congrArg _ <|
    (ofFn_cons y ![]).trans <| congrArg _ <| Subsingleton.elim _ _

/-- The unordered tuple of an ordered pair `f` consists of `f 0` and `f 1`. -/
theorem ofFn_two (f : Fin 2 → α) : ofFn f = f 0 ::ₛ f 1 ::ₛ .nil :=
  (congrArg ofFn (show f = ![f 0, f 1] from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))).trans
    (ofFn_pair (f 0) (f 1))

/-- An unordered pair contains the two distinct points `a` and `b` exactly when it is the pair
`a ::ₛ b ::ₛ .nil`. -/
theorem mem_and_mem_iff {s : Sym α 2} {a b : α} (hab : a ≠ b) :
    a ∈ s ∧ b ∈ s ↔ s = a ::ₛ b ::ₛ .nil := by
  refine ⟨fun ⟨ha, hb⟩ => Sym.coe_injective (Multiset.eq_of_le_of_card_le ?_ (by simp)).symm,
    by rintro rfl; simp⟩
  rw [Multiset.le_iff_subset (by simp [Sym.coe_cons, hab])]
  intro w hw
  simp only [Sym.coe_cons, Sym.coe_nil, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hw
  rcases hw with rfl | rfl
  exacts [ha, hb]

/-- **An unordered pair is determined by its points**, as for `Sym2` (`Sym2.ext_iff`): two pairs
`s, s' : Sym α 2` are equal exactly when they contain the same points. A pair whose points are all
equal to `a` is `a` doubled. -/
theorem eq_iff_forall_mem_iff {s s' : Sym α 2} : s = s' ↔ ∀ a, a ∈ s ↔ a ∈ s' := by
  refine ⟨fun h _ => h ▸ Iff.rfl, fun h => ?_⟩
  obtain ⟨x, y, hs⟩ := exists_eq_pair s
  have hx : x ∈ s := by simp [hs]
  have hy : y ∈ s := by simp [hs]
  by_cases hne : x = y
  · subst hne
    rw [(Sym.eq_replicate_iff (s := s) (a := x)).2 fun b hb => by simpa [hs] using hb,
      (Sym.eq_replicate_iff (s := s') (a := x)).2 fun b hb => by simpa [hs] using (h b).2 hb]
  · exact hs.trans ((mem_and_mem_iff hne).1 ⟨(h x).1 hx, (h y).1 hy⟩).symm

end Sym
