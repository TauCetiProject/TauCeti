/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveFrobeniusKernel.Basic
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Coconnected
public import TauCeti.Examples.Algebra.AlgebraicGroup.Unipotent.Comodule

/-!
# Checks for coconnected coordinate algebras

* The coordinate algebra `k[x]` of `𝔾ₐ` is coconnected.
* The coordinate algebra of `μₙ`, for `n ≠ 1`, is not coconnected, in every characteristic: it
  has a group-like element different from `1`.
* In characteristic `p`, the Frobenius kernel `αₚ` is unipotent as a closed subgroup of `𝔾ₐ`:
  the quotient map `k[x] → k[x] / (xᵖ)` is a surjective morphism of Hopf algebras.
-/

public section

namespace TauCeti.Examples.UnipotentCoconnected

open TauCeti

universe u

variable (k : Type u) [Field k]

/-- The coordinate algebra of `𝔾ₐ` is coconnected. -/
example : Bialgebra.IsCoconnected k (SymmetricAlgebra k k) :=
  (AdditiveGroup.unipotentCommHopfAlgProperty_coordinateHopfAlgebra k).isCoconnected

/-- The coordinate algebra of `μₙ`, for `n ≠ 1`, is not coconnected. -/
example (n : ℕ) (hn : n ≠ 1) :
    ¬ Bialgebra.IsCoconnected k
      (DiagonalizableGroup.coordinateRing k (RootsOfUnityGroup.characterGroup.{u} n)).obj :=
  fun h ↦ UnipotentComodule.not_unipotent_rootsOfUnity k n hn
    (unipotentCommHopfAlgProperty_of_isCoconnected h)

/-- In characteristic `p`, `αₚ` is unipotent as a closed subgroup of `𝔾ₐ`. -/
example (p : ℕ) [Fact p.Prime] [CharP k p] :
    unipotentCommHopfAlgProperty k (CommHopfAlgCat.of k (AlphaP.CoordinateRing (R := k) p)) :=
  (AdditiveGroup.unipotentCommHopfAlgProperty_coordinateHopfAlgebra k).of_surjective
    (Bialgebra.Quotient.mkBialgHom _) Ideal.Quotient.mk_surjective

end TauCeti.Examples.UnipotentCoconnected
