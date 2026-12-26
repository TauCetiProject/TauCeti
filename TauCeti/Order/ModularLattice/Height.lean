/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.KrullDimension
public import Mathlib.Order.ModularLattice
import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Order.Catenary
import TauCeti.Order.Interval.Set.OrdConnected
import TauCeti.Order.KrullDimension
import TauCeti.Order.ModularLattice.Atomistic

/-!
# Heights in upper modular lattices

In an upper modular (semimodular) lattice, the length `Order.krullDim (Set.Icc m x)` of an interval
rises by exactly one when `x` moves up along a cover or `m` moves down along one. Hence the height
of an element also rises by exactly one along every cover, so in the finite case the height is a
rank function. This is a form of the Jordan–Dedekind chain condition. It needs no finiteness: the
statements are equations in `ℕ∞` or `WithBot ℕ∞`, whose two sides may be infinite.

In particular, joining an atom to an element that does not lie above it raises the height by one.

## Main results

* `CovBy.krullDim_Icc_left_eq_add_one`: if `m ⋖ a ≤ b` in an upper modular lattice, then the
  length of `[m, b]` is the length of `[a, b]` plus one.
* `CovBy.krullDim_Icc_right_eq_add_one`: if `m ≤ x ⋖ y` in an upper modular lattice, then the
  length of `[m, y]` is the length of `[m, x]` plus one.
* `CovBy.height_eq_add_one_of_isUpperModularLattice`: if `x ⋖ y` in an upper modular lattice,
  then the height of `y` is the height of `x` plus one.
* `IsAtom.height_sup`: the height of `a ⊔ x` for an atom `a` not below `x`.

## References

* G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25 (1967), Chapter II
  (the Jordan–Dedekind chain condition in semimodular lattices).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press, 2012,
  §3.3, Proposition 3.3.2.
-/

public section

open Order Set

variable {L : Type*} [Lattice L] [IsUpperModularLattice L] {m a b x y : L}

/-- If `m ⋖ a ≤ b` in an upper modular lattice, then the length of `[m, b]` is the length of
`[a, b]` plus one. Both may be infinite. -/
theorem CovBy.krullDim_Icc_left_eq_add_one (h : m ⋖ a) (hab : a ≤ b) :
    krullDim (Icc m b) = krullDim (Icc a b) + 1 := by
  refine le_antisymm ?_ ?_
  swap
  · rw [add_comm, ← h.krullDim_Icc]
    exact krullDim_Icc_add_krullDim_Icc_le h.le hab
  let f : Icc m b → Icc a b := fun c ↦ ⟨a ⊔ c, le_sup_left, sup_le hab c.property.2⟩
  have hf : Monotone f := fun c d hcd ↦ sup_le_sup_left (Subtype.coe_le_coe.2 hcd) a
  -- If `f` stalls at a step `c < d`, then `d = a ⊔ c`, so `f` stalls only where a chain enters
  -- the elements above `a`.
  have hstall {c d : Icc m b} (hcd : c < d) (hfcd : ¬f c < f d) :
      ¬a ≤ (c : L) ∧ a ≤ (d : L) := by
    have heq : a ⊔ (c : L) = a ⊔ d :=
      congrArg Subtype.val ((hf hcd.le).eq_or_lt.resolve_right hfcd)
    have hcd' : (c : L) < d := Subtype.coe_lt_coe.2 hcd
    have hac : ¬a ≤ (c : L) := fun hac ↦
      hcd'.not_ge (le_sup_right.trans (heq.symm.trans (sup_eq_right.2 hac)).le)
    have hinf : a ⊓ c = m := (h.eq_or_eq (le_inf h.le c.property.1) inf_le_left).resolve_right
      fun he ↦ hac (inf_eq_left.1 he)
    have hcov : (c : L) ⋖ a ⊔ c := covBy_sup_of_inf_covBy_left (hinf.symm ▸ h)
    have hd : (d : L) = a ⊔ c :=
      (hcov.eq_or_eq hcd'.le (heq ▸ le_sup_right)).resolve_left hcd'.ne'
    exact ⟨hac, hd ▸ le_sup_left⟩
  refine krullDim_le_krullDim_add_of_monotone f hf (n := 1) fun p ↦ ?_
  have key {i j : Fin p.length} (hi : ¬f (p i.castSucc) < f (p i.succ))
      (hj : ¬f (p j.castSucc) < f (p j.succ)) : ¬i < j := fun hij ↦
    (hstall (p.strictMono j.castSucc_lt_succ) hj).1 <|
      (hstall (p.strictMono i.castSucc_lt_succ) hi).2.trans <|
        p.strictMono.monotone (Fin.succ_le_castSucc_iff.2 hij)
  have : Subsingleton {i : Fin p.length // ¬f (p i.castSucc) < f (p i.succ)} :=
    ⟨fun i j ↦ Subtype.ext <|
      le_antisymm (not_lt.1 (key j.property i.property)) (not_lt.1 (key i.property j.property))⟩
  exact_mod_cast Finite.card_le_one_iff_subsingleton.2 this

/-- If `m ≤ x ⋖ y` in an upper modular lattice, then the length of `[m, y]` is the length of
`[m, x]` plus one. Both may be infinite. -/
theorem CovBy.krullDim_Icc_right_eq_add_one (h : x ⋖ y) (hm : m ≤ x) :
    krullDim (Icc m y) = krullDim (Icc m x) + 1 := by
  by_cases htop : krullDim (Icc m x) = ⊤
  · have hle : krullDim (Icc m x) ≤ krullDim (Icc m y) :=
      krullDim_le_of_strictMono (inclusion (Icc_subset_Icc_right h.le)) fun _ _ hcd ↦ hcd
    rw [htop, top_le_iff] at hle
    simp [htop, hle]
  have : Nonempty (Icc m x) := ⟨⟨m, le_rfl, hm⟩⟩
  have : FiniteDimensionalOrder (Icc m x) :=
    finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.2 ⟨krullDim_ne_bot_iff.2 this, htop⟩
  have := FiniteDimensionalOrder.wellFoundedLT (α := Icc m x)
  have := FiniteDimensionalOrder.wellFoundedGT (α := Icc m x)
  -- Move the lower end of the interval from `x` down to `m`, one cover at a time.
  suffices ∀ c : Icc m x, krullDim (Icc (c : L) y) = krullDim (Icc (c : L) x) + 1 from
    this ⟨m, le_rfl, hm⟩
  intro c
  induction c using WellFoundedGT.induction with
  | ind c ih =>
    by_cases hc : IsMax c
    · have hcx : (c : L) = x :=
        c.property.2.antisymm (Subtype.coe_le_coe.2 (hc (b := ⟨x, hm, le_rfl⟩) c.property.2))
      rw [hcx, h.krullDim_Icc, Icc_self, krullDim_eq_zero_of_unique, zero_add]
    · obtain ⟨d, hcd⟩ := exists_covBy_of_wellFoundedLT hc
      have hcd' : (c : L) ⋖ d := ordConnected_Icc.coe_covBy_coe.2 hcd
      rw [hcd'.krullDim_Icc_left_eq_add_one (d.property.2.trans h.le),
        hcd'.krullDim_Icc_left_eq_add_one d.property.2, ih d hcd.lt]

/-- In an upper modular lattice, the height rises by exactly one along every cover. Both heights may
be infinite. -/
theorem CovBy.height_eq_add_one_of_isUpperModularLattice (h : x ⋖ y) :
    height y = height x + 1 := by
  by_cases htop : height x = ⊤
  · rw [htop, top_add, ← top_le_iff, ← htop]
    exact height_mono h.le
  -- As the height of `x` is finite, there is a minimal element below `x`, which is the least one.
  have : FiniteDimensionalOrder (Iic x) := finiteDimensionalOrder_iff_krullDim_ne_bot_and_top.2
    ⟨krullDim_ne_bot_iff.2 inferInstance, by
      rw [← height_eq_krullDim_Iic]; exact WithBot.coe_injective.ne htop⟩
  have := FiniteDimensionalOrder.wellFoundedLT (α := Iic x)
  obtain ⟨m, hm⟩ := exists_minimal_of_wellFoundedLT (fun _ : Iic x ↦ True) ⟨⟨x, le_rfl⟩, trivial⟩
  have hbot : IsBot (m : L) := IsMin.isBot fun c hc ↦
    (minimal_true.1 hm) (b := ⟨c, hc.trans m.property⟩) hc
  have hIic (z : L) : Icc (m : L) z = Iic z := by simp [← Ici_inter_Iic, hbot.Ici_eq]
  have key := h.krullDim_Icc_right_eq_add_one m.property
  rw [hIic, hIic, ← height_eq_krullDim_Iic, ← height_eq_krullDim_Iic] at key
  exact_mod_cast key

/-- In an upper modular lattice, joining an atom `a` to an element `x` that does not lie above `a`
raises the height by one. -/
theorem IsAtom.height_sup [OrderBot L] (ha : IsAtom a) (hax : ¬a ≤ x) :
    height (a ⊔ x) = height x + 1 :=
  (ha.covBy_sup_iff.2 hax).height_eq_add_one_of_isUpperModularLattice
