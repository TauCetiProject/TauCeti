/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.LeviDecomposition.Existence
public import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# Checks for Levi decompositions

The zero Hopf ideal cuts out the whole group and the augmentation ideal the trivial subgroup. Over
any field `k`, a Levi decomposition `G = N ⋊ M` of the whole group `G`

* has `N = 1` and `M = G` for `G = 𝔾ₘ`;
* has `N = G` and `M = 1` for `G = 𝔾ₐ`;
* has `N = 1` and `M = G` for `G = GL_n`, in particular for `GL₂`,

and these choices of `N` and `M` do form Levi decompositions.
-/

public section

namespace TauCeti.Examples

open FiniteTypeCommHopfAlgCat HopfIdeal

variable (k : Type) [Field k]

/-- For `𝔾ₘ` the unipotent part is trivial and the reductive part is the whole group. -/
example (N M : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k (LaurentPolynomial k))) :
    IsLeviDecomposition ⊥ N M ↔ N = augmentation k _ ∧ M = ⊥ :=
  isLeviDecomposition_iff_of_reductive <|
    (reductiveCommHopfAlgProperty k).prop_of_iso (quotientBotIso _).symm
      (splitTorusCommHopfAlgProperty_laurentPolynomial k).reductive

/-- For `𝔾ₐ` the unipotent part is the whole group and the reductive part is trivial. -/
example (N M : HopfIdeal k (FiniteTypeCommHopfAlgCat.of k (SymmetricAlgebra k k))) :
    IsLeviDecomposition ⊥ N M ↔ N = ⊥ ∧ M = augmentation k _ :=
  isLeviDecomposition_iff_of_smoothUnipotent <|
    (smoothUnipotentCommHopfAlgProperty k).prop_of_iso (quotientBotIso _).symm
      (AdditiveGroup.smoothUnipotentCommHopfAlgProperty_coordinateHopfAlgebra k)

/-- For `GL_n` the unipotent part is trivial and the reductive part is the whole group. -/
example (n : ℕ) (N M : HopfIdeal k (GeneralLinear.finiteTypeCoordinateHopfAlgebra k n)) :
    IsLeviDecomposition ⊥ N M ↔ N = augmentation k _ ∧ M = ⊥ :=
  isLeviDecomposition_iff_of_reductive <|
    (reductiveCommHopfAlgProperty k).prop_of_iso (quotientBotIso _).symm
      (GeneralLinear.reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra k n)

end TauCeti.Examples
