/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterKernel
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Construction
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Candidate
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced

/-!
# Points and characters of the unipotent radical

Let `G` be an affine group of finite type over a field `k`. Its unipotent radical `R_u(G)` is a
smooth unipotent closed subgroup, so its rational points are unipotent and it has no nontrivial
characters. This file records both facts as statements about `G`:

* every rational point of `R_u(G)` is a unipotent point of `G`;
* the characters of `G` are trivial on `R_u(G)`, scheme-theoretically: the common kernel of the
  characters of `G` contains `R_u(G)`.

For a reduced connected solvable `G` over an algebraically closed field both inclusions are
equalities; see
`TauCeti.FiniteTypeCommHopfAlgCat.mem_quotientPointsSubgroup_unipotentRadical_iff` and
`TauCeti.FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal_eq_characterKernelIdeal`.

The second fact is a case of a statement about every homomorphism from a unipotent group to an
affine group: `TauCeti.unipotentCommHopfAlgProperty.characterKernelIdeal_toIdeal_le_ker`.

## Main declarations

* `FiniteTypeCommHopfAlgCat.isUnipotentPoint_of_mem_quotientPointsSubgroup_unipotentRadical`:
  rational points of `R_u(G)` are unipotent.
* `FiniteTypeCommHopfAlgCat.characterKernelIdeal_le_unipotentRadicalDefiningIdeal`: the
  characters of `G` are trivial on `R_u(G)`.
-/

public section

open CategoryTheory WithConv

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]
variable (G : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- Every rational point of the unipotent radical `R_u(G)` is unipotent. -/
theorem isUnipotentPoint_of_mem_quotientPointsSubgroup_unipotentRadical
    {g : WithConv (G →ₐ[k] k)}
    (hg : g ∈ CommHopfAlgCat.quotientPointsSubgroup G.obj (unipotentRadicalDefiningIdeal G)
      (CommAlgCat.of k k)) :
    HopfAlgebra.IsUnipotentPoint g := by
  obtain ⟨q, rfl⟩ := hg
  exact ((isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G).smoothUnipotent
    |>.isUnipotentPoint q).mapDomain
    (CommHopfAlgCat.mkQuotient G.obj (unipotentRadicalDefiningIdeal G)).hom

/-- The characters of `G` are trivial on its unipotent radical, scheme-theoretically. -/
theorem characterKernelIdeal_le_unipotentRadicalDefiningIdeal :
    _root_.CommHopfAlgCat.characterKernelIdeal G.obj ≤ unipotentRadicalDefiningIdeal G := by
  rw [← HopfIdeal.toIdeal_le_toIdeal,
    ← CommHopfAlgCat.mkQuotient_ker G.obj (unipotentRadicalDefiningIdeal G)]
  exact (isUnipotentRadicalCandidate_unipotentRadicalDefiningIdeal G).unipotent
    |>.characterKernelIdeal_toIdeal_le_ker (CommHopfAlgCat.mkQuotient G.obj _).hom

end TauCeti.FiniteTypeCommHopfAlgCat
