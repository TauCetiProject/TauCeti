/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Centralizer
import TauCeti.Algebra.AlgebraicGroup.Borel.Conjugacy.Containment
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.Lie.Subalgebra.Invariant

/-!
# Parabolic subgroups stable under a semisimple action on the Lie algebra

Let `P` be a parabolic subgroup of a connected affine group `G` over an algebraically closed field
of characteristic zero. Let a group `Γ` act on the Lie algebra of `G` by automorphisms, such that it
is a semisimple representation and `Lie P` is stable. If every vector of `Lie P` that `Γ` fixes is
central in `Lie G`, then `P = G`. The action of `Γ` does not have to come from rational points of
`G`. It can come, for example, from a subgroup of the L-group.

The proof uses that `P` contains the dynamic subgroup `P(λ)` of some cocharacter `λ` of `G`. So
`Lie P` contains the eigenspaces of `ad d` for the nonnegative integers, where `d` is the
differential of `λ`, and the statement on Lie algebras
`LieSubalgebra.eq_top_of_forall_mem_center` applies.

## Main results

* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.exists_le_parabolicDefiningHopfIdeal`: each parabolic
  subgroup of a smooth connected affine group contains `P(λ)` for some cocharacter `λ`.
* `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.eq_bot_of_forall_mem_center`: the statement above.

## References

* T. A. Springer, *Linear Algebraic Groups*, 2nd ed. (1998), §8.4, for parabolic subgroups and
  cocharacters.
-/

public section

namespace TauCeti.HopfIdeal.IsParabolicOverAlgClosed

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H.obj}

/-- **Parabolic subgroups contain dynamic ones.** A parabolic subgroup of a smooth connected affine
group contains `P(l)` for some cocharacter `l`. The characteristic is arbitrary and the group need
not be reductive. -/
theorem exists_le_parabolicDefiningHopfIdeal [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
    (hI : IsParabolicOverAlgClosed k H I) :
    ∃ l : H →ₐc[k] LaurentPolynomial k, I ≤ Cocharacter.parabolicDefiningHopfIdeal l := by
  have := hI.isAlgClosed
  obtain ⟨B, hB, hIB⟩ := hI.exists_le_isBorelOverAlgClosed
  obtain ⟨J, hBJ, hJ⟩ := hB.exists_isMaximalTorus_ge
  obtain ⟨T, hT⟩ := hJ.exists_splitMaximalTorus
  obtain ⟨ψ, -, h⟩ := T.exists_le_parabolicDefiningHopfIdeal_cocharacter hB (hT.symm ▸ hBJ)
  exact ⟨_, hIB.trans h⟩

/-- **A parabolic subgroup stable under a semisimple group with central invariants is the whole
group.** Let a group `Γ` act semisimply, by Lie algebra automorphisms, on the Lie algebra of a
connected affine group `G` in characteristic zero. Suppose that it preserves the Lie algebra of a
parabolic subgroup `P`, and that each vector of `Lie P` fixed by `Γ` is central in `Lie G`. Then
`P = G`. -/
theorem eq_bot_of_forall_mem_center [CharZero k] (hI : IsParabolicOverAlgClosed k H I)
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) {Γ : Type*} [Group Γ]
    {ρ : Representation k Γ (Derivation k H (Bialgebra.CounitAlgebra k H k))}
    [ρ.IsSemisimpleRepresentation] (hρ : ∀ γ x y, ρ γ ⁅x, y⁆ = ⁅ρ γ x, ρ γ y⁆)
    (hρI : ∀ γ, ∀ x ∈ I.lieSubalgebra (B := k), ρ γ x ∈ I.lieSubalgebra (B := k))
    (hc : ∀ x ∈ ρ.invariants, x ∈ I.lieSubalgebra (B := k) → x ∈ LieAlgebra.center k _) :
    I = ⊥ := by
  have := hH.connectedSpace
  have : Algebra.Smooth k H :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)
  obtain ⟨l, hl⟩ := hI.exists_le_parabolicDefiningHopfIdeal
  have : Module.Finite k (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
    .equiv (Derivation.cotangentLinearEquiv (R := k) (A := H) (B := k))
  refine eq_bot_of_lieSubalgebra_eq_top_of_charZero hH I <|
    LieSubalgebra.eq_top_of_forall_mem_center hρ hρI l.iSup_eigenspace_ad_derivationComp_eq_top
      (fun n hn ↦ ?_) hc
  refine le_trans ?_ (lieSubalgebra_antitone hl)
  rw [l.lieSubalgebra_parabolicDefiningHopfIdeal_eq_iSup_eigenspace]
  exact le_iSup₂_of_le n hn le_rfl

end TauCeti.HopfIdeal.IsParabolicOverAlgClosed
