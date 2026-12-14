/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Torus.Characterization
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup

/-!
# Quotients of algebraic tori

An injection of coordinate Hopf algebras into that of a torus presents another torus.
In particular this applies to the image factor of any homomorphism out of a torus.
We use the characterization by geometric connectedness, geometric reducedness and
multiplicative type, and the quotient theorem for diagonalizable groups over the
algebraic closure.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

/-- A quotient of a torus over a field is a torus. The quotient is presented by an
injective morphism of finite-type coordinate Hopf algebras. -/
theorem torusCommHopfAlgProperty.of_injective {k : Type u} [Field k]
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k} (hK : torusCommHopfAlgProperty k K)
    (f : H ⟶ K) (hf : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom f)) :
    torusCommHopfAlgProperty k H := by
  rw [iff_multiplicativeType_and_geometricallyConnected_and_geometricallyReduced]
  refine ⟨?_, geometricallyConnectedCommHopfAlgProperty.of_injective
    f.hom.hom.toAlgHom hf hK.geometricallyConnected,
    geometricallyReducedCommHopfAlgProperty.of_injective
      f.hom.hom.toAlgHom hf hK.geometricallyReduced⟩
  rw [multiplicativeTypeCommHopfAlgProperty_iff]
  exact DiagonalizableGroup.groupLikeSpannedProperty.of_injective
    (AlgebraicClosure k) _ _ (FiniteTypeCommHopfAlgCat.baseChangeMap f)
    (CommHopfAlgCat.baseChangeMap_injective f.hom hf)
    ((multiplicativeTypeCommHopfAlgProperty_iff k K).mp hK.multiplicativeType)

end TauCeti
