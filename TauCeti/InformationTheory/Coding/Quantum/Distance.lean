/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Coding.Quantum.KnillLaflamme
public import TauCeti.InformationTheory.Coding.Quantum.Weight

/-!
# Detection and correction of Pauli errors of bounded weight

A quantum code `Q` on qubits indexed by a finite type `ι` **detects** a Pauli error `X(a) Z(b)`
when `Q.IsDetectable (pauliOp a b)`, and it detects all Pauli errors of weight at most `t` when this
holds for every `(a, b)` with `pauliWeight a b ≤ t` (`Submodule.DetectsUpTo`). A code has distance
at least `d` when it detects every Pauli error of weight at most `d - 1`.

The main result `Submodule.isCorrectable_pauliOp_iff` is the bounded-weight form of the
Knill–Laflamme theorem: `Q` corrects every Pauli operator of weight at most `t` if and only if it
detects every Pauli operator of weight at most `2 * t`. It follows from the
Knill–Laflamme theorem `Submodule.isCorrectable_iff_isDetectable`, the adjoint product rule
`TauCeti.conjTranspose_pauliOp_mul_pauliOp` and the weight splitting
`TauCeti.exists_add_eq_and_pauliWeight_le_of_pauliWeight_le_add`.

## Main definitions

* `Submodule.DetectsUpTo Q t`: the code `Q` detects every Pauli error of weight at most `t`.

## Main results

* `Submodule.isCorrectable_pauliOp_iff`: `Q` corrects every Pauli error of weight at most `t` if
  and only if `Q` detects every Pauli error of weight at most `2 * t`.

## References

* D. Gottesman, *An introduction to quantum error correction and fault-tolerant quantum
  computation*, Proceedings of Symposia in Applied Mathematics 68 (2010), §2.2, equation (34)
  and the discussion before it; arXiv:0904.2557.
-/

public section

open Matrix Module

namespace Submodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The code `Q` detects every Pauli operator of weight at most `t`. A code has distance at least
`d` when it detects every Pauli operator of weight at most `d - 1`. -/
def DetectsUpTo (Q : Submodule ℂ ((ι → ZMod 2) → ℂ)) (t : ℕ) : Prop :=
  ∀ a b : ι → ZMod 2, TauCeti.pauliWeight a b ≤ t → Q.IsDetectable (TauCeti.pauliOp a b)

/-- The defining property of `Submodule.DetectsUpTo`: `Q` detects every Pauli operator of weight
at most `t`. -/
theorem detectsUpTo_iff {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {t : ℕ} :
    Q.DetectsUpTo t ↔
      ∀ a b : ι → ZMod 2, TauCeti.pauliWeight a b ≤ t → Q.IsDetectable (TauCeti.pauliOp a b) :=
  Iff.rfl

/-- `Submodule.DetectsUpTo` is monotone in the weight bound: a code that detects every Pauli
operator of weight at most `t` detects every Pauli operator of weight at most `s ≤ t`. -/
theorem DetectsUpTo.mono {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} {s t : ℕ}
    (h : Q.DetectsUpTo t) (hst : s ≤ t) : Q.DetectsUpTo s :=
  fun a b hab ↦ h a b (hab.trans hst)

/-- A code detects `(X(a) Z(b))ᴴ X(a') Z(b')` if and only if it detects `X(a + a') Z(b + b')`. -/
theorem isDetectable_conjTranspose_pauliOp_mul_pauliOp_iff
    {Q : Submodule ℂ ((ι → ZMod 2) → ℂ)} (a b a' b' : ι → ZMod 2) :
    Q.IsDetectable ((TauCeti.pauliOp a b)ᴴ * TauCeti.pauliOp a' b') ↔
      Q.IsDetectable (TauCeti.pauliOp (a + a') (b + b')) := by
  rw [TauCeti.conjTranspose_pauliOp_mul_pauliOp]
  exact isDetectable_smul_iff (Q := Q) (pow_ne_zero _ (by norm_num))

/-- **Bounded-weight Knill–Laflamme**: a code corrects every Pauli error of weight at most `t` if
and only if it detects every Pauli error of weight at most `2 * t`. -/
theorem isCorrectable_pauliOp_iff (Q : Submodule ℂ ((ι → ZMod 2) → ℂ)) (t : ℕ) :
    Q.IsCorrectable
        (fun v : {v : (ι → ZMod 2) × (ι → ZMod 2) //
            TauCeti.pauliWeight v.1 v.2 ≤ t} ↦
          TauCeti.pauliOp v.val.1 v.val.2) ↔
      Q.DetectsUpTo (2 * t) := by
  rw [isCorrectable_iff_isDetectable]
  constructor
  · intro h a b hab
    obtain ⟨a₁, b₁, a₂, b₂, rfl, rfl, h₁, h₂⟩ :=
      TauCeti.exists_add_eq_and_pauliWeight_le_of_pauliWeight_le_add
        (a := a) (b := b) (t₁ := t) (t₂ := t) (by omega)
    rw [← isDetectable_conjTranspose_pauliOp_mul_pauliOp_iff (Q := Q)]
    exact h ⟨(a₁, b₁), h₁⟩ ⟨(a₂, b₂), h₂⟩
  · intro h k l
    obtain ⟨⟨a, b⟩, hab⟩ := k
    obtain ⟨⟨a', b'⟩, hab'⟩ := l
    rw [isDetectable_conjTranspose_pauliOp_mul_pauliOp_iff (Q := Q)]
    refine h (a + a') (b + b') ?_
    calc
      TauCeti.pauliWeight (a + a') (b + b')
          ≤ TauCeti.pauliWeight a b + TauCeti.pauliWeight a' b' :=
            TauCeti.pauliWeight_add_le a b a' b'
      _ ≤ t + t := Nat.add_le_add hab hab'
      _ = 2 * t := (two_mul t).symm

end Submodule
