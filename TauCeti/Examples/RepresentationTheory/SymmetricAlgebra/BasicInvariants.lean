/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Pi.External
public import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Permutation
import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.Diagonal
import TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.SignChanges

/-!
# Examples of basic invariants

These examples test the definition `Representation.IsBasicInvariants` of a system of basic
invariants, and the statement that the multiset of its degrees is intrinsic.

* **Permutations of coordinates.** The elementary symmetric polynomials `e₁, …, eₙ` and the power
  sums `p₁, …, pₙ` are different families for `n ≥ 2` over a nontrivial ring
  (`Representation.esymm_ne_psum_ofMulAction_perm_dual`). When `n!` is invertible both are systems
  of basic invariants, of the same degrees `1, …, n`. So in general a representation has no
  distinguished system of basic invariants. The case `n = 3` is spelled out.
* **Sign changes of coordinates.** For two coordinates the multiset of degrees is `{2, 2}`; the set
  of degrees would not remember the number of coordinates. The general case, and characteristic two,
  are in `TauCeti.RepresentationTheory.SymmetricAlgebra.BasicInvariants.SignChanges`.
* **Roots of unity on a line.** If the domain `K` contains `m` distinct `m`-th roots of unity, the
  group of these roots, acting on the line `K` by multiplication, has the one basic invariant
  `x ^ m`, of degree `m`.
* **The zero space.** A faithful action on the zero space is that of a trivial group, the invariants
  are the scalars, and the empty family is a system of basic invariants.
-/

public section

open MvPolynomial MonoidAlgebra Representation TauCeti.SymmetricAlgebra

namespace TauCeti.Examples.BasicInvariants

/-! ### Permutations of coordinates -/

section Permutations

variable (K : Type*) [Field K]

/-- The elementary symmetric polynomials `e₁, e₂, e₃` are a system of basic invariants of the
permutations of three coordinates, of degrees `1, 2, 3`. -/
example : (ofMulAction K (Equiv.Perm (Fin 3)) (Fin 3)).dual.IsBasicInvariants
    (fun i ↦ esymmSymmetricAlgebraInvariantsEquiv K (Fin 3) (Fintype.card_fin 3) (X i))
    ![1, 2, 3] := by
  rw [show (![1, 2, 3] : Fin 3 → ℕ) = fun i : Fin 3 ↦ (i : ℕ) + 1 by decide]
  exact isBasicInvariants_esymm_ofMulAction_perm_dual K (Fin 3) (Fintype.card_fin 3)

/-- In characteristic zero, so are the power sums `p₁, p₂, p₃`, of the same degrees. -/
example [CharZero K] : (ofMulAction K (Equiv.Perm (Fin 3)) (Fin 3)).dual.IsBasicInvariants
    (fun i : Fin 3 ↦ (symmetricAlgebraInvariantsPermEquiv K (Fin 3)).symm
      ⟨psum (Fin 3) K (i + 1), psum_isSymmetric (Fin 3) K _⟩) ![1, 2, 3] := by
  rw [show (![1, 2, 3] : Fin 3 → ℕ) = fun i : Fin 3 ↦ (i : ℕ) + 1 by decide]
  exact isBasicInvariants_psum_ofMulAction_perm_dual K (Fin 3) (Fintype.card_fin 3)
    (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero 3)))

end Permutations

/-! ### Sign changes of coordinates -/

section SignChanges

/-- For two coordinates the multiset of degrees is `{2, 2}`, not the set `{2}`. -/
example {ι : Type*} [Fintype ι] {f : ι → (externalPi fun _ : Fin 2 ↦
      ofDistribMulAction ℚ ℤˣ ℚ).dual.symmetricAlgebraInvariants} {d : ι → ℕ}
    (h : (externalPi fun _ : Fin 2 ↦ ofDistribMulAction ℚ ℤˣ ℚ).dual.IsBasicInvariants f d) :
    Finset.univ.val.map d = {2, 2} := by
  rw [h.map_univ_eq_replicate_signChanges_dual, Fintype.card_fin, Multiset.replicate_succ,
    Multiset.replicate_one, Multiset.insert_eq_cons]

end SignChanges

/-! ### Roots of unity on a line -/

/-- If the domain `K` contains `m ≠ 0` distinct `m`-th roots of unity, the group of these roots
acting on the line `K` has one basic invariant, the power `x ^ m` of the coordinate, of degree
`m`. -/
example {K : Type*} [CommRing K] [IsDomain K] {m : ℕ} [NeZero m]
    (h : Nat.card (rootsOfUnity m K) = m) :
    ∃ f : Fin 1 → (ofLinearCharacter (rootsOfUnity m K).subtype).dual.symmetricAlgebraInvariants,
      (f 0 : SymmetricAlgebra K (Module.Dual K K)) = SymmetricAlgebra.ι K _ LinearMap.id ^ m ∧
      (ofLinearCharacter (rootsOfUnity m K).subtype).dual.IsBasicInvariants f fun _ ↦ m := by
  obtain ⟨ζ, hζ⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.1 h
  exact exists_isBasicInvariants_rootsOfUnity_dual (NeZero.ne m) hζ

/-! ### The zero space -/

/-- A faithful action of `G` on the zero space forces `G` to be trivial, its invariants are the
scalars, and the empty family is a system of basic invariants. -/
example {K G V : Type*} [CommSemiring K] [Group G] [AddCommMonoid V] [Module K V] [Subsingleton V]
    {ρ : Representation K G V} (hρ : Function.Injective ρ) :
    Subsingleton G ∧ ρ.dual.symmetricAlgebraInvariants = ⊥ ∧
      ρ.dual.IsBasicInvariants (Fin.elim0 : Fin 0 → _) Fin.elim0 :=
  ⟨hρ.subsingleton, ρ.dual.symmetricAlgebraInvariants_eq_bot_of_subsingleton,
    ρ.dual.isBasicInvariants_of_subsingleton _ _⟩

end TauCeti.Examples.BasicInvariants
