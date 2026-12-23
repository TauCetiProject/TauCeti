/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.PGroupClass
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.FiniteAbelian.Duality

/-!
# Hall numbers of abelian groups and their symmetry

For an additive commutative group `G` and additive groups `A` and `B`, the Hall number
`TauCeti.hallNumber G A B` counts the subgroups `H` of `G` with `G ⧸ H ≃+ A` and `H ≃+ B` (as a
`Nat.card`, so it is `0` when there are infinitely many). For a prime `p` and partition classes
`λ`, `μ`, `ν` of finite abelian `p`-groups, `TauCeti.hallCoeff p λ μ ν` is the Hall number of the
standard representatives, Macdonald's `G^λ_{μν}(p)`: the number of subgroups of type `ν` and
cotype `μ` in the group of type `λ`. These numbers are the structure constants of the Hall algebra.

## Main results

* `TauCeti.card_eq_mul_of_hallNumber_ne_zero` gives `Nat.card G = Nat.card A * Nat.card B`
  whenever `hallNumber G A B ≠ 0`.
* `TauCeti.hallNumber_congr`: Hall numbers only depend on the isomorphism types of `G`, `A`
  and `B`.
* `TauCeti.hallNumber_comm`: **symmetry of Hall numbers.** For a finite `G`, exchanging the
  roles of the subgroup and the quotient does not change the count:
  `hallNumber G A B = hallNumber G B A`.
* `TauCeti.hallCoeff_comm`: `G^λ_{μν}(p) = G^λ_{νμ}(p)`.

Finiteness of `G` is needed: in `ℤ` the subgroup `2ℤ` is the only subgroup `H` with
`ℤ ⧸ H ≃+ ZMod 2` and `H ≃+ ℤ`, while no subgroup of `ℤ` is isomorphic to `ZMod 2`.

## Proof

Let `G^` be the group of complex characters of `G`, and send a subgroup `H` to the subgroup
`H^⊥ ≤ G^` of characters trivial on `H`. This is a bijection between the subgroups of `G` and
those of `G^` (Mathlib's `CommGroup.subgroupOrderIsoSubgroupMonoidHom`), with `H^⊥ ≃ G ⧸ H` and
`G^ ⧸ H^⊥ ≃ H` (`CommGroup.nonempty_subgroupOrderIsoSubgroupMonoidHom_mulEquiv_quotient` and
`CommGroup.nonempty_quotient_subgroupOrderIsoSubgroupMonoidHom_mulEquiv`). So it carries the
subgroups counted by `hallNumber G A B` onto those counted by `hallNumber G^ B A`, and
`G^ ≃ G` finishes the proof. Mathlib's character duality is multiplicative, so the count is
transported through `Multiplicative G`.

## References

* I. G. Macdonald, *Symmetric functions and Hall polynomials*, second edition, Oxford
  University Press, 1995, Chapter II.
* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Theorem 2.6 i) and its proof,
  for nilpotent modules over `𝔽_q[t]` with the transpose in place of characters.
-/

public section

namespace TauCeti

/-- The Hall number of `G` with respect to `A` and `B`: the number of subgroups `H` of `G` with
`G ⧸ H ≃+ A` and `H ≃+ B`, as a `Nat.card` (so `0` when there are infinitely many). -/
noncomputable def hallNumber (G A B : Type*) [AddCommGroup G] [AddGroup A] [AddGroup B] : ℕ :=
  Nat.card {H : AddSubgroup G // Nonempty ((G ⧸ H) ≃+ A) ∧ Nonempty (H ≃+ B)}

/-- Unfolds `TauCeti.hallNumber` to the count of subgroups it is defined as. -/
theorem hallNumber_def (G A B : Type*) [AddCommGroup G] [AddGroup A] [AddGroup B] :
    hallNumber G A B =
      Nat.card {H : AddSubgroup G // Nonempty ((G ⧸ H) ≃+ A) ∧ Nonempty (H ≃+ B)} :=
  (rfl)

/-- A nonzero Hall number forces the ambient order to be the product of the orders of
the two factors. -/
theorem card_eq_mul_of_hallNumber_ne_zero {G A B : Type*} [AddCommGroup G] [AddGroup A]
    [AddGroup B] (h : hallNumber G A B ≠ 0) : Nat.card G = Nat.card A * Nat.card B := by
  rw [hallNumber_def] at h
  obtain ⟨H, ⟨e⟩, ⟨f⟩⟩ := (Nat.card_ne_zero.mp h).1
  rw [H.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_congr e.toEquiv,
    Nat.card_congr f.toEquiv]

/-- Hall numbers only depend on the isomorphism types of the three groups. -/
theorem hallNumber_congr {G G' A A' B B' : Type*} [AddCommGroup G] [AddCommGroup G']
    [AddGroup A] [AddGroup A'] [AddGroup B] [AddGroup B'] (e : G ≃+ G')
    (eA : A ≃+ A') (eB : B ≃+ B') : hallNumber G A B = hallNumber G' A' B' := by
  refine Nat.card_congr <| (AddEquiv.mapAddSubgroup e).toEquiv.subtypeEquiv fun H ↦ ?_
  have eQ : G ⧸ H ≃+ G' ⧸ AddEquiv.mapAddSubgroup e H := QuotientAddGroup.congr H _ e rfl
  have eH : H ≃+ AddEquiv.mapAddSubgroup e H := e.addSubgroupMap H
  exact and_congr
    (Nonempty.congr (fun f ↦ eQ.symm.trans (f.trans eA)) fun f ↦ eQ.trans (f.trans eA.symm))
    (Nonempty.congr (fun f ↦ eH.symm.trans (f.trans eB)) fun f ↦ eH.trans (f.trans eB.symm))

/-- The Hall number of `G`, counted through the subgroups of `Multiplicative G`. -/
private theorem hallNumber_eq_natCard_subgroup (G A B : Type*) [AddCommGroup G] [AddGroup A]
    [AddGroup B] :
    hallNumber G A B = Nat.card {H : Subgroup (Multiplicative G) //
      Nonempty ((Multiplicative G ⧸ H) ≃* Multiplicative A) ∧
        Nonempty (H ≃* Multiplicative B)} :=
  -- `Multiplicative G ⧸ H.toSubgroup` and `H.toSubgroup` are `Multiplicative (G ⧸ H)` and
  -- `Multiplicative H` by definition, so `AddEquiv.toMultiplicative` matches the conditions.
  Nat.card_congr <| AddSubgroup.toSubgroup.toEquiv.subtypeEquiv fun _ ↦
    and_congr AddEquiv.toMultiplicative.nonempty_congr AddEquiv.toMultiplicative.nonempty_congr

/-- **Symmetry of Hall numbers.** In a finite commutative group `G` there are as many subgroups
`H` with `G ⧸ H ≃+ A` and `H ≃+ B` as with `G ⧸ H ≃+ B` and `H ≃+ A`. -/
theorem hallNumber_comm (G A B : Type*) [AddCommGroup G] [AddGroup A] [AddGroup B]
    [Finite G] : hallNumber G A B = hallNumber G B A := by
  have : NeZero ((Monoid.exponent (Multiplicative G) : ℕ) : ℂ) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  -- `Φ` sends a subgroup to the characters trivial on it.
  let Φ := CommGroup.subgroupOrderIsoSubgroupMonoidHom (Multiplicative G) ℂ
  obtain ⟨e⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity (Multiplicative G) ℂ
  calc hallNumber G A B
      = Nat.card {K : Subgroup (Multiplicative G →* ℂˣ) //
          Nonempty (((Multiplicative G →* ℂˣ) ⧸ K) ≃* Multiplicative B) ∧
            Nonempty (K ≃* Multiplicative A)} := by
        rw [hallNumber_eq_natCard_subgroup]
        refine Nat.card_congr <| (Φ.toEquiv.trans OrderDual.ofDual).subtypeEquiv fun H ↦ ?_
        obtain ⟨eK⟩ :=
          CommGroup.nonempty_subgroupOrderIsoSubgroupMonoidHom_mulEquiv_quotient ℂ H
        obtain ⟨eQ⟩ :=
          CommGroup.nonempty_quotient_subgroupOrderIsoSubgroupMonoidHom_mulEquiv ℂ H
        exact and_comm.trans <| and_congr
          (Nonempty.congr eQ.trans eQ.symm.trans) (Nonempty.congr eK.trans eK.symm.trans)
    -- `Multiplicative (Additive G^)` is `G^` by definition.
    _ = hallNumber (Additive (Multiplicative G →* ℂˣ)) B A :=
        (hallNumber_eq_natCard_subgroup (Additive (Multiplicative G →* ℂˣ)) B A).symm
    _ = hallNumber G B A :=
        hallNumber_congr (MulEquiv.toAdditiveLeft e) (AddEquiv.refl B) (AddEquiv.refl A)

/-- Macdonald's Hall number `G^λ_{μν}(p)`: the number of subgroups `H` of the standard
representative of the class `λ` with `H` isomorphic to the representative of `ν` and quotient
isomorphic to the representative of `μ`. The second class is the cotype (quotient), the third
the type (subgroup). -/
noncomputable def hallCoeff (p : ℕ) (lam mu nu : FinAbPGroupClass) : ℕ :=
  hallNumber (lam.toGroup p) (mu.toGroup p) (nu.toGroup p)

/-- Unfolds `TauCeti.hallCoeff` to the Hall number of the standard representatives. -/
theorem hallCoeff_def (p : ℕ) (lam mu nu : FinAbPGroupClass) :
    hallCoeff p lam mu nu = hallNumber (lam.toGroup p) (mu.toGroup p) (nu.toGroup p) :=
  (rfl)

/-- **Symmetry of Hall numbers.** `G^λ_{μν}(p) = G^λ_{νμ}(p)`. -/
theorem hallCoeff_comm (p : ℕ) [NeZero p] (lam mu nu : FinAbPGroupClass) :
    hallCoeff p lam mu nu = hallCoeff p lam nu mu :=
  hallNumber_comm _ _ _

end TauCeti
