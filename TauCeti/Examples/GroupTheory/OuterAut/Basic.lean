/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Automorphism.IntLattice
public import TauCeti.GroupTheory.Automorphism.Outer.Basic
public import Mathlib.Data.ZMod.Aut
import TauCeti.GroupTheory.CompleteGroup

/-!
# Outer automorphism groups of small groups

Checks for `TauCeti.OuterAut`, the automorphisms of a group modulo the inner automorphisms:

* the outer automorphism groups of the trivial group and of `S₃` are trivial: every automorphism
  of `S₃` is conjugation by an element (from Hölder's theorem,
  `TauCeti.isCompleteGroup_perm_fin_three`);
* `OuterAut ℤ` has exactly two elements, `±id`;
* `OuterAut ℤ² ≅ GL₂(ℤ)`: for the abelian `ℤ²` there are no nontrivial inner automorphisms, and
  the automorphisms of `ℤ²` are the invertible integer matrices (the case `ι = Fin 2` of the
  library's `TauCeti.outerAutIntPiEquiv`).

The groups `ℤ` and `ℤ²` are written multiplicatively, as `Multiplicative ℤ` and
`Multiplicative (Fin 2 → ℤ)`.
-/

public section

namespace TauCeti.OuterAutExamples

open TauCeti Multiplicative

/-- The outer automorphism group of the trivial group is trivial. -/
example : Subsingleton (OuterAut Unit) :=
  inferInstance

/-- **Every automorphism of `S₃` is inner**, so `OuterAut S₃` is trivial. -/
instance subsingleton_outerAut_perm_fin_three : Subsingleton (OuterAut (Equiv.Perm (Fin 3))) :=
  ⟨fun a b ↦ by
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨ψ, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨g, rfl⟩ := isCompleteGroup_perm_fin_three.surjective_conj φ
    obtain ⟨h, rfl⟩ := isCompleteGroup_perm_fin_three.surjective_conj ψ
    rw [OuterAut.mk_conj, OuterAut.mk_conj]⟩

/-- **`OuterAut ℤ² ≅ GL₂(ℤ)`**: the outer automorphisms of the abelian group `ℤ²` are its
automorphisms, the invertible `2 × 2` integer matrices. -/
noncomputable example :
    OuterAut (Multiplicative (Fin 2 → ℤ)) ≃* Matrix.GeneralLinearGroup (Fin 2) ℤ :=
  outerAutIntPiEquiv (Fin 2)

/-- The matrix in `GL₂(ℤ)` of the outer class of `φ` has as its `j`-th column the image under `φ`
of the `j`-th standard basis vector. -/
example (φ : MulAut (Multiplicative (Fin 2 → ℤ))) (i j : Fin 2) :
    (outerAutIntPiEquiv (Fin 2) (φ : OuterAut _) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      (φ (ofAdd (Pi.single j 1))).toAdd i := by
  simp

/-- **`OuterAut ℤ` has exactly two elements**, the classes of `id` and of `-id`. -/
theorem card_outerAut_int : Nat.card (OuterAut (Multiplicative ℤ)) = 2 := by
  -- `ZMod 0` is `ℤ`, so `ZMod.AddAutEquivUnits 0` identifies `AddAut ℤ` with `ℤˣ`.
  rw [Nat.card_congr ((OuterAut.mulEquivOfIsMulCommutative.trans
      (MulAutMultiplicative ℤ)).toEquiv.trans (ZMod.AddAutEquivUnits 0).toEquiv)]
  exact (Nat.card_congr (Additive.toMul : Additive ℤˣ ≃ ℤˣ)).trans
    (Nat.card_eq_fintype_card.trans Fintype.card_units_int)

end TauCeti.OuterAutExamples
