/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Diagonalizable
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Smooth
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Smooth.LieAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Tangent.FiniteType

/-!
# Adjoint weights detect the dynamic subgroups of a smooth connected group

Let `G` be a smooth geometrically connected affine group of finite type over a field `k` of any
characteristic, and let `λ : 𝔾ₘ → G` be a cocharacter, with dynamic parabolic `P(λ)` and dynamic
Levi subgroup `Z(λ)`. This file proves that

* `P(λ) = G` exactly when `λ` has no negative adjoint weights, and
* `Z(λ) = G`, that is, `λ` is central, exactly when `λ` has no nontrivial adjoint weights.

Both subgroups are smooth because `G` is, their Lie algebras are the sums of the nonnegative
weight spaces and the zero weight space, and a smooth closed subgroup of a geometrically connected
group with the full Lie algebra is the whole group. No hypothesis on the characteristic or on the
field is needed. In characteristic zero every affine group of finite type is smooth by Cartier's
theorem (`TauCeti.smoothCommHopfAlgProperty_of_charZero`), so there the smoothness hypothesis is
automatic.

When `λ` is the cocharacter of a homomorphism `ψ` through a diagonalizable subgroup `D(X) → G`,
for instance a split maximal torus, the two criteria read: `P(λ) = G` exactly when `⟨χ, ψ⟩ ≥ 0` for
every nontrivial adjoint weight `χ` of `D(X)`, and `Z(λ) = G` exactly when `⟨χ, ψ⟩ = 0` for every
such `χ`.

## Main declarations

* `BialgHom.parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot`: `P(λ) = G`
  if and only if `λ` has no negative adjoint weights.
* `BialgHom.leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty`: `Z(λ) = G` if and
  only if `λ` has no nontrivial adjoint weights.
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_eq_bot_iff` and
  `BialgHom.leviDefiningHopfIdeal_cocharacter_eq_bot_iff`: the same criteria for a cocharacter
  of a diagonalizable subgroup, in terms of the pairing with its adjoint weights.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u w

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} [Algebra.Smooth k H]

/-- **The dynamic parabolic of a cocharacter of a smooth geometrically connected affine group of
finite type over a field is the whole group exactly when the cocharacter has no negative adjoint
weights.** The field and its characteristic are arbitrary. -/
theorem parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (l : H →ₐc[k] LaurentPolynomial k) :
    parabolicDefiningHopfIdeal l = ⊥ ↔ ∀ n : ℤ, n < 0 →
      Derivation.adjointWeightSpace
        ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l)
        (Multiplicative.ofAdd n) = ⊥ := by
  have : Algebra.Smooth k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal l)
  rw [← lieSubalgebra_parabolicDefiningHopfIdeal_eq_top_iff]
  exact ⟨fun h ↦ by rw [h, HopfIdeal.lieSubalgebra_bot],
    HopfIdeal.eq_bot_of_lieSubalgebra_eq_top hH _⟩

/-- **A cocharacter of a smooth geometrically connected affine group of finite type over a field
is central exactly when it acts trivially on the Lie algebra**: its dynamic Levi subgroup is the
whole group if and only if it has no nontrivial adjoint weights. The field and its characteristic
are arbitrary. -/
theorem leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (l : H →ₐc[k] LaurentPolynomial k) :
    leviDefiningHopfIdeal l = ⊥ ↔ Derivation.nontrivialAdjointWeights
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l) = ∅ := by
  have : Algebra.Smooth k (H ⧸ (leviDefiningHopfIdeal l).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_quotient_leviDefiningHopfIdeal l)
  rw [← lieSubalgebra_leviDefiningHopfIdeal_eq_top_iff]
  exact ⟨fun h ↦ by rw [h, HopfIdeal.lieSubalgebra_bot],
    HopfIdeal.eq_bot_of_lieSubalgebra_eq_top hH _⟩

variable {X : Type w} [CommGroup X]

/-- The dynamic parabolic of a cocharacter `ψ` of a diagonalizable subgroup `D(X)` of a smooth
geometrically connected affine group of finite type over a field is the whole group exactly when
`ψ` pairs nonnegatively with every nontrivial adjoint weight of `D(X)`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_eq_bot_iff
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X)
    (ψ : X →* Multiplicative ℤ) :
    parabolicDefiningHopfIdeal (π.cocharacter ψ) = ⊥ ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ := by
  rw [parabolicDefiningHopfIdeal_eq_bot_iff_forall_neg_adjointWeightSpace_eq_bot hH]
  refine ⟨fun h χ hχ ↦ not_lt.mp fun hlt ↦ ?_, fun h n hn ↦ ?_⟩
  · exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hlt.ne).mp (h _ hlt) χ hχ rfl
  · exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hn.ne).mpr
      fun χ hχ hpair ↦ (hpair ▸ h χ hχ).not_gt hn

/-- A cocharacter `ψ` of a diagonalizable subgroup `D(X)` of a smooth geometrically connected
affine group of finite type over a field is central exactly when `ψ` pairs to zero with every
nontrivial adjoint weight of `D(X)`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_bot_iff
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj) (π : H →ₐc[k] MonoidAlgebra k X)
    (ψ : X →* Multiplicative ℤ) :
    leviDefiningHopfIdeal (π.cocharacter ψ) = ⊥ ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, DiagonalizableGroup.pairing χ ψ = 0 := by
  rw [leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty hH,
    Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h χ hχ ↦ by_contra fun hne ↦ ?_, fun h α hα ↦ ?_⟩
  · refine h (Multiplicative.ofAdd (DiagonalizableGroup.pairing χ ψ))
      (Derivation.mem_nontrivialAdjointWeights.mpr ⟨by simpa using hne, fun hbot ↦ ?_⟩)
    exact (π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hne).mp hbot χ hχ rfl
  · obtain ⟨hα₁, hα₂⟩ := Derivation.mem_nontrivialAdjointWeights.mp hα
    have hn : α.toAdd ≠ 0 := fun h0 ↦ hα₁ (by rw [← ofAdd_toAdd α, h0, ofAdd_zero])
    exact hα₂ ((π.adjointWeightSpace_cocharacter_eq_bot_iff ψ hn).mpr
      fun χ hχ hpair ↦ hn (hpair ▸ h χ hχ))

end BialgHom
