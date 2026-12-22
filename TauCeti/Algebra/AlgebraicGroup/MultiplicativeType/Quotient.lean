/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Basic
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.QuotientGroup

/-!
# Quotients of groups of multiplicative type

An injective coordinate morphism presents a quotient group. After extension to an
algebraic closure it remains injective, so the quotient theorem for diagonalizable
groups applies. This gives the multiplicative-type part of the quotient theorem for tori.
-/

public section

open CategoryTheory

namespace TauCeti.multiplicativeTypeCommHopfAlgProperty

universe u

/-- A quotient of a group of multiplicative type over a field is of multiplicative type. -/
theorem of_injective {k : Type u} [Field k] {H K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hK : multiplicativeTypeCommHopfAlgProperty k K) (f : H ⟶ K)
    (hf : Function.Injective (FiniteTypeCommHopfAlgCat.toBialgHom f)) :
    multiplicativeTypeCommHopfAlgProperty k H := by
  rw [multiplicativeTypeCommHopfAlgProperty_iff] at hK ⊢
  exact DiagonalizableGroup.groupLikeSpannedProperty.of_injective
    (AlgebraicClosure k) _ _ (FiniteTypeCommHopfAlgCat.baseChangeMap f)
    (CommHopfAlgCat.baseChangeMap_injective f.hom hf) hK

end TauCeti.multiplicativeTypeCommHopfAlgProperty
