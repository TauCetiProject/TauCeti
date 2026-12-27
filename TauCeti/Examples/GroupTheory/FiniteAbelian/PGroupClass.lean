/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass.Basic
import TauCeti.Data.ZMod.Aut

/-!
# Examples of partition classes of finite abelian `p`-groups

The classes `(2, (2))` and `(2, (1, 1))` both have representatives of order `p ^ 2`, but the
representatives `ZMod (p ^ 2)` and `ZMod p × ZMod p` are not isomorphic, so a carrier indexed by
the order alone would be wrong; their `p`-ranks are `1` and `2`. The representative of the class
`(1, (1))` is `ZMod p`, with `p - 1` automorphisms, and the trivial class has exactly one
automorphism.
-/

public section

open TauCeti FinAbPGroupClass

/-- The class `(2, (1, 1))` has a representative of order `p ^ 2`. -/
example (p : ℕ) :
    Nat.card (toGroup p (⟨2, ⟨{1, 1}, by simp, rfl⟩⟩ : FinAbPGroupClass)) = p ^ 2 :=
  card_toGroup p _

/-- The class `(2, (2))` has a representative of order `p ^ 2`. -/
example (p : ℕ) :
    Nat.card (toGroup p (⟨2, Nat.Partition.indiscrete 2⟩ : FinAbPGroupClass)) = p ^ 2 :=
  card_toGroup p _

/-- Two classes of the same order with non-isomorphic representatives. -/
example {p : ℕ} (hp : 1 < p) :
    IsEmpty (toGroup p (⟨2, Nat.Partition.indiscrete 2⟩ : FinAbPGroupClass) ≃+
      toGroup p (⟨2, ⟨{1, 1}, by simp, rfl⟩⟩ : FinAbPGroupClass)) := by
  rw [← not_nonempty_iff, nonempty_addEquiv_toGroup_iff hp]
  intro h
  have := congrArg (fun A : FinAbPGroupClass ↦ A.2.parts) h
  simp at this

/-- The class `(2, (1, 1))` has `p`-rank `2`. -/
example (p : ℕ) [NeZero p] :
    Nat.card (AddSubgroup.torsionBy
      (toGroup p (⟨2, ⟨{1, 1}, by simp, rfl⟩⟩ : FinAbPGroupClass)) (p : ℤ)) = p ^ 2 :=
  card_torsionBy_prime _

/-- The class `(2, (2))` has `p`-rank `1`. -/
example (p : ℕ) [NeZero p] :
    Nat.card (AddSubgroup.torsionBy
      (toGroup p (⟨2, Nat.Partition.indiscrete 2⟩ : FinAbPGroupClass)) (p : ℤ)) = p := by
  rw [card_torsionBy_prime]
  simp

/-- The trivial class has exactly one automorphism. -/
example (p : ℕ) : Nat.card (toGroup p 0 ≃+ toGroup p 0) = 1 :=
  Nat.card_eq_one_iff_unique.2
    ⟨⟨fun _ _ ↦ AddEquiv.ext fun _ ↦ Subsingleton.elim _ _⟩, ⟨AddEquiv.refl _⟩⟩

/-- The class `(1, (1))` of `ZMod p` has `p - 1` automorphisms. -/
example {p : ℕ} (hp : p.Prime) :
    Nat.card (toGroup p ⟨1, Nat.Partition.indiscrete 1⟩ ≃+
      toGroup p ⟨1, Nat.Partition.indiscrete 1⟩) = p - 1 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨A, ⟨e⟩⟩ := exists_nonempty_addEquiv_toGroup hp (ZMod p)
    (ZModModule.isAddPGroup p (ZMod p))
  have hA : A = ⟨1, Nat.Partition.indiscrete 1⟩ := by
    have h := card_toGroup p A
    rw [← Nat.card_congr e.toEquiv, Nat.card_zmod] at h
    have h1 : A.1 = 1 := (Nat.pow_eq_self_iff hp.one_lt).1 h.symm
    obtain ⟨n, μ⟩ := A
    subst h1
    exact congrArg _ (Subsingleton.elim _ _)
  subst hA
  rw [← Nat.card_congr (AddAut.congr e).toEquiv, AddAut, ZMod.natCard_addEquiv,
    Nat.totient_prime hp]
