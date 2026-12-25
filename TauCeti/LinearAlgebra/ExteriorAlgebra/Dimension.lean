/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Freeness and dimension of an exterior algebra

Mathlib records the graded pieces of an exterior algebra in full: `exteriorPower.instFree` says
that `⋀[R]^n M` is free when `M` is, and `exteriorPower.finrank_eq` computes its rank as
`(finrank R M).choose n`. It also builds the basis `Module.Basis.ExteriorAlgebra` of the whole
algebra, indexed by the *finite subsets* of the index set of a basis of `M`. This file records the
consequences for the whole algebra: `ExteriorAlgebra R M` is a free module when `M` is free, hence
without `ℤ`-torsion when `R` has none, a finite module when `M` is finite, and of rank
`2 ^ finrank R M` when `M` is finite free.

The rank count is `Fintype.card_finset`, the observation that a finite set with `n` elements has
`2 ^ n` subsets, which is the same `∑ₖ (n choose k) = 2 ^ n` that summing
`exteriorPower.finrank_eq` over the graded pieces would give. These counts are what the dimension
count for a Clifford algebra rests on: over a ring in which `2` is invertible,
`CliffordAlgebra.equivExterior` identifies `CliffordAlgebra Q` with `ExteriorAlgebra R M` as a
module, so every rank statement about the Clifford algebra is a rank statement about the exterior
algebra transported along that isomorphism. See
`TauCeti/LinearAlgebra/CliffordAlgebra/Dimension.lean`.

No invertibility of `2` is needed here: the exterior algebra of a free module has a basis over any
commutative ring.

## Main results

* `TauCeti.ExteriorAlgebra.instFree`: the exterior algebra of a free module is free.
* `TauCeti.ExteriorAlgebra.instHasUniqueDiv`: the exterior algebra of a free module over a ring
  without `ℤ`-torsion has no `ℤ`-torsion.
* `TauCeti.ExteriorAlgebra.instFinite`: the exterior algebra of a finite module is a finite module.
* `TauCeti.ExteriorAlgebra.finrank_eq_two_pow`: `finrank R (ExteriorAlgebra R M) = 2 ^ finrank R M`.
* `TauCeti.ExteriorAlgebra.finrank_exteriorPower_sup`: exterior powers of two distinct degrees of
  a finite free module meet in zero, so their sum has rank `n.choose i + n.choose j`;
  `TauCeti.ExteriorAlgebra.finrank_one_sup_exteriorPower_finrank`: the scalars and the top exterior
  power of a free module of nonzero finite rank span a submodule of rank two.
-/

public section

open Module

universe u v

namespace TauCeti

namespace ExteriorAlgebra

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The exterior algebra of a free module is free, on the finite subsets of a basis index set. -/
instance instFree [Module.Free R M] : Module.Free R (ExteriorAlgebra R M) :=
  let : LinearOrder (Free.ChooseBasisIndex R M) := WellOrderingRel.isWellOrder.linearOrder
  .of_basis (Free.chooseBasis R M).ExteriorAlgebra

/-- The exterior algebra of a free module over a ring without `ℤ`-torsion, for instance of a free
`ℤ`-module or of a free module over a domain of characteristic zero, has no `ℤ`-torsion: as an
additive group it is a direct sum of copies of the ring. -/
instance instHasUniqueDiv [HasUniqueDiv R] [Module.Free R M] :
    HasUniqueDiv (ExteriorAlgebra R M) :=
  let : LinearOrder (Free.ChooseBasisIndex R M) := WellOrderingRel.isWellOrder.linearOrder
  Function.Injective.hasUniqueDiv (Free.chooseBasis R M).ExteriorAlgebra.repr.toAddMonoidHom
    (Free.chooseBasis R M).ExteriorAlgebra.repr.injective

/-- The exterior algebra of a finite module is a finite module. -/
instance instFinite [Module.Finite R M] : Module.Finite R (ExteriorAlgebra R M) := by
  -- A surjection `(Fin n → R) → M` induces a surjection of exterior algebras, and the exterior
  -- algebra of `Fin n → R` has a finite basis.
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  have : Module.Finite R (ExteriorAlgebra R (Fin n → R)) :=
    .of_basis (Pi.basisFun R (Fin n)).ExteriorAlgebra
  exact .of_surjective (ExteriorAlgebra.map f).toLinearMap (ExteriorAlgebra.map_surjective_iff.2 hf)

/-- The exterior algebra of a finite free module of rank `n` has rank `2 ^ n`. -/
theorem finrank_eq_two_pow [Nontrivial R] [Module.Free R M] [Module.Finite R M] :
    finrank R (ExteriorAlgebra R M) = 2 ^ finrank R M := by
  let : LinearOrder (Free.ChooseBasisIndex R M) := WellOrderingRel.isWellOrder.linearOrder
  rw [finrank_eq_card_basis (Free.chooseBasis R M).ExteriorAlgebra, Fintype.card_finset,
    finrank_eq_card_chooseBasisIndex]

/-- The exterior powers of two distinct degrees `i ≠ j` of a finite free module meet in zero, so
their sum has rank `n.choose i + n.choose j` for `n = finrank R M`. -/
theorem finrank_exteriorPower_sup [Nontrivial R] [Module.Free R M] [Module.Finite R M] {i j : ℕ}
    (hij : i ≠ j) :
    finrank R ↥(⋀[R]^i M ⊔ ⋀[R]^j M) = (finrank R M).choose i + (finrank R M).choose j := by
  have hdisj : Disjoint (⋀[R]^i M) (⋀[R]^j M) :=
    (DirectSum.Decomposition.isInternal fun k : ℕ ↦ ⋀[R]^k M).submodule_iSupIndep.pairwiseDisjoint
      hij
  -- The sum map `⋀ⁱ M × ⋀ʲ M → ⋀ⁱ M ⊔ ⋀ʲ M` is an isomorphism.
  have hf : LinearMap.ker ((⋀[R]^i M).subtype.coprod (⋀[R]^j M).subtype) = ⊥ := by
    rw [LinearMap.ker_coprod_of_disjoint_range _ _ (by simpa using hdisj)]
    simp
  rw [Submodule.sup_eq_range, ← (LinearEquiv.ofInjective _ (LinearMap.ker_eq_bot.1 hf)).finrank_eq,
    finrank_prod, exteriorPower.finrank_eq, exteriorPower.finrank_eq]

/-- **The scalars and the top exterior power span a submodule of rank two**: for a free module `M`
of nonzero finite rank `n`, the scalars `1 = ⋀⁰ M` and the top exterior power `⋀ⁿ M` have rank one
and lie in different degrees. -/
theorem finrank_one_sup_exteriorPower_finrank [Nontrivial R] [Module.Free R M]
    (h : finrank R M ≠ 0) : finrank R ↥(1 ⊔ ⋀[R]^(finrank R M) M) = 2 := by
  have : Module.Finite R M := finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have hone : (1 : Submodule R (ExteriorAlgebra R M)) = ⋀[R]^0 M := (pow_zero _).symm
  rw [hone, finrank_exteriorPower_sup h.symm, Nat.choose_zero_right, Nat.choose_self]

end ExteriorAlgebra

end TauCeti
