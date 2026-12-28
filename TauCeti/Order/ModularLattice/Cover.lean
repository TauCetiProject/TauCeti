/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension

/-!
# Covers in semimodular lattices

In an upper modular lattice, joining both sides of `a ⩿ b` with a fixed element preserves the
relation `⩿`; in a lower modular lattice so does taking the meet with a fixed element.

If `a ⋖ b` in a strongly coatomic weakly lower modular lattice, then the height of `b` is the height
of `a` plus one. This is an equation in `ℕ∞`, so both heights may be `⊤`; when all heights are
finite, it says that the height is a grading. Dually, if `a ⋖ b` in a strongly atomic weakly upper
modular lattice, then the coheight of `a` is the coheight of `b` plus one.

If any two comparable elements of a lattice are joined by a finite sequence of covers, then weak
upper modularity implies upper modularity, and weak lower modularity implies lower modularity. The
hypothesis holds in lattices graded by `ℕ` and in locally finite lattices; the file
`TauCeti/Order/ModularLattice/LocallyFinite.lean` states the upper case for the latter.

In a lattice that is both weakly upper and weakly lower modular, two distinct elements `a` and `b`
have as many common upper covers as common lower covers: the only candidates are `a ⊔ b` and
`a ⊓ b`, and `a ⊔ b` covers both exactly when both cover `a ⊓ b`. This is axiom (D3) of a
differential poset, so modular lattices, distributive ones in particular, satisfy it.

## Main results

* `WCovBy.sup_right`, `WCovBy.inf_right`: joins and meets with a fixed element preserve `⩿` in
  upper, respectively lower, modular lattices.
* `CovBy.height_eq_add_one`, `CovBy.coheight_eq_add_one`: the heights of the two ends of a cover in
  a weakly lower modular lattice, and their coheights in a weakly upper modular lattice.
* `TauCeti.isUpperModularLattice_of_reflTransGen_covBy`,
  `TauCeti.isLowerModularLattice_of_reflTransGen_covBy`: weak modularity implies the strong form
  when comparable elements are joined by finitely many covers.
* `TauCeti.encard_commonUpperCovers_eq_encard_commonLowerCovers`: in a weakly upper and weakly
  lower modular lattice, distinct elements have as many common upper covers as common lower covers.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, §3.3, proof of Proposition 3.3.2.
* Colin Defant's Lean formalization in AxiomMath/EnumerativeCombinatorics (Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/Poset/Lattice/Basic.lean`. The induction in `CovBy.height_eq_add_one` is
  adapted from the dual of its
  `IsWeakUpperModularLattice.coheight_eq_coheight_add_one_of_covBy`, and `WCovBy.sup_right` is a
  step in its `posetRank_inf_add_posetRank_sup_le_of_isWeakUpperModularLattice`. The argument for
  `TauCeti.isUpperModularLattice_of_reflTransGen_covBy` is given there for finite lattices, as
  `IsWeakUpperModularLattice.covBy_sup_of_inf_covBy_of_finite`.
-/

public section

variable {L : Type*} [Lattice L] {a b : L}

/-- In an upper modular lattice, joining both sides of `a ⩿ b` with a fixed element preserves
`⩿`. -/
theorem WCovBy.sup_right [IsUpperModularLattice L] (h : a ⩿ b) (c : L) : a ⊔ c ⩿ b ⊔ c := by
  obtain h | rfl := h.covBy_or_eq
  · have hsup : b ⊔ (a ⊔ c) = b ⊔ c := by rw [← sup_assoc, sup_eq_left.2 h.le]
    rw [← hsup]
    obtain hinf | hinf := h.eq_or_eq (le_inf h.le le_sup_left) (inf_le_left : b ⊓ (a ⊔ c) ≤ b)
    · exact (covBy_sup_of_inf_covBy_left (hinf.symm ▸ h)).wcovBy
    · rw [sup_eq_right.2 (inf_eq_left.1 hinf)]
      exact WCovBy.rfl
  · exact WCovBy.rfl

/-- In a lower modular lattice, taking the meet of both sides of `a ⩿ b` with a fixed element
preserves `⩿`. -/
theorem WCovBy.inf_right [IsLowerModularLattice L] (h : a ⩿ b) (c : L) : a ⊓ c ⩿ b ⊓ c :=
  (h.toDual.sup_right (OrderDual.toDual c)).ofDual

/-- If `a ⋖ b` in a strongly coatomic weakly lower modular lattice, then the height of `b` is the
height of `a` plus one, as elements of `ℕ∞`; both may be `⊤`. -/
theorem CovBy.height_eq_add_one [IsWeakLowerModularLattice L] [IsStronglyCoatomic L] (h : a ⋖ b) :
    Order.height b = Order.height a + 1 := by
  induction hn : Order.height a using WellFoundedLT.induction generalizing a b with
  | ind n ih =>
    subst hn
    refine le_antisymm ?_ (Order.height_add_one_le h.lt)
    obtain htop | hfin := eq_top_or_lt_top (Order.height a)
    · simp [htop]
    rw [Order.height_eq_iSup_lt_height]
    refine iSup₂_le fun x hx ↦ ?_
    -- It suffices to bound the height of an element `c ≥ x` that `b` covers.
    obtain ⟨c, hxc, hcb⟩ := exists_le_covBy_of_lt hx
    gcongr ?_ + 1
    refine (Order.height_mono hxc).trans ?_
    obtain rfl | hne := eq_or_ne a c
    · exact le_rfl
    -- Now `a ⊔ c = b`, so both `a` and `c` cover `a ⊓ c`.
    have hsup : a ⊔ c = b := h.wcovBy.sup_eq hcb.wcovBy hne
    subst hsup
    have hac : a ⊓ c ⋖ a := inf_covBy_of_covBy_sup_of_covBy_sup_left h hcb
    rw [ih _ (Order.height_strictMono hac.lt ((Order.height_mono hac.le).trans_lt hfin))
      (inf_covBy_of_covBy_sup_of_covBy_sup_right h hcb) rfl]
    exact Order.height_add_one_le hac.lt

/-- If `a ⋖ b` in a strongly atomic weakly upper modular lattice, then the coheight of `a` is the
coheight of `b` plus one, as elements of `ℕ∞`; both may be `⊤`. -/
theorem CovBy.coheight_eq_add_one [IsWeakUpperModularLattice L] [IsStronglyAtomic L] (h : a ⋖ b) :
    Order.coheight a = Order.coheight b + 1 :=
  h.toDual.height_eq_add_one

namespace TauCeti

/-- A weakly upper modular lattice in which any two comparable elements are joined by a finite
sequence of covers is upper modular. -/
theorem isUpperModularLattice_of_reflTransGen_covBy [IsWeakUpperModularLattice L]
    (h : ∀ a b : L, a ≤ b → Relation.ReflTransGen (· ⋖ ·) a b) : IsUpperModularLattice L := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  -- Follow a sequence of covers from `a ⊓ b` up to `b`: each term `c` is covered by `a ⊔ c`. For a
  -- cover `c ⋖ d` in the sequence, `c` is the meet of `a ⊔ c` and `d`, and both of them cover it.
  have key {c : L} (hc : Relation.ReflTransGen (· ⋖ ·) (a ⊓ b) c) (hac : ¬a ≤ c) : c ⋖ a ⊔ c := by
    induction hc with
    | refl => rwa [sup_eq_left.2 inf_le_left]
    | @tail c d _ hcd ih =>
      have hc : c ⋖ a ⊔ c := ih fun h ↦ hac (h.trans hcd.le)
      have hinf : (a ⊔ c) ⊓ d = c :=
        (hc.eq_or_eq (le_inf le_sup_right hcd.le) inf_le_left).resolve_right fun h ↦
          hac (le_sup_left.trans (inf_eq_left.1 h))
      have hd : d ⋖ a ⊔ c ⊔ d :=
        covBy_sup_of_inf_covBy_of_inf_covBy_right (by rwa [hinf]) (by rwa [hinf])
      rwa [sup_assoc, sup_eq_right.2 hcd.le] at hd
  exact key (h _ _ inf_le_right) (inf_lt_left.1 hab.lt)

/-- A weakly lower modular lattice in which any two comparable elements are joined by a finite
sequence of covers is lower modular. -/
theorem isLowerModularLattice_of_reflTransGen_covBy [IsWeakLowerModularLattice L]
    (h : ∀ a b : L, a ≤ b → Relation.ReflTransGen (· ⋖ ·) a b) : IsLowerModularLattice L := by
  have : IsUpperModularLattice Lᵒᵈ := isUpperModularLattice_of_reflTransGen_covBy fun a b hab ↦
    Relation.reflTransGen_swap.1 <| Relation.ReflTransGen.lift OrderDual.toDual
      (fun _ _ hcov ↦ hcov.toDual) _ _ (h (OrderDual.ofDual b) (OrderDual.ofDual a) hab)
  exact ⟨fun hab ↦ (covBy_sup_of_inf_covBy_left hab.toDual).ofDual⟩

/-- In a weakly upper and weakly lower modular lattice, two distinct elements have as many common
upper covers as common lower covers. Both numbers are `0` or `1`: a common upper cover can only be
`a ⊔ b` and a common lower cover only `a ⊓ b`, and `a ⊔ b` covers `a` and `b` exactly when both
cover `a ⊓ b`. -/
theorem encard_commonUpperCovers_eq_encard_commonLowerCovers [IsWeakUpperModularLattice L]
    [IsWeakLowerModularLattice L] (hab : a ≠ b) :
    {u | a ⋖ u ∧ b ⋖ u}.encard = {u | u ⋖ a ∧ u ⋖ b}.encard := by
  have hU : {u | a ⋖ u ∧ b ⋖ u} = {u | u = a ⊔ b ∧ a ⋖ a ⊔ b ∧ b ⋖ a ⊔ b} := by
    ext u
    refine ⟨fun h ↦ ?_, fun ⟨rfl, h⟩ ↦ h⟩
    obtain rfl := h.1.wcovBy.sup_eq h.2.wcovBy hab
    exact ⟨rfl, h⟩
  have hL : {u | u ⋖ a ∧ u ⋖ b} = {u | u = a ⊓ b ∧ a ⊓ b ⋖ a ∧ a ⊓ b ⋖ b} := by
    ext u
    refine ⟨fun h ↦ ?_, fun ⟨rfl, h⟩ ↦ h⟩
    obtain rfl := h.1.wcovBy.inf_eq h.2.wcovBy hab
    exact ⟨rfl, h⟩
  have hiff : (a ⋖ a ⊔ b ∧ b ⋖ a ⊔ b) ↔ (a ⊓ b ⋖ a ∧ a ⊓ b ⋖ b) :=
    ⟨fun h ↦ ⟨inf_covBy_of_covBy_sup_of_covBy_sup_left h.1 h.2,
        inf_covBy_of_covBy_sup_of_covBy_sup_right h.1 h.2⟩,
      fun h ↦ ⟨covBy_sup_of_inf_covBy_of_inf_covBy_left h.1 h.2,
        covBy_sup_of_inf_covBy_of_inf_covBy_right h.1 h.2⟩⟩
  rw [hU, hL]
  by_cases h : a ⊓ b ⋖ a ∧ a ⊓ b ⋖ b
  · simp [h, hiff.2 h]
  · simp [h, mt hiff.1 h]

end TauCeti
