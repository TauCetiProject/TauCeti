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
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals

/-!
# Adjoint weights detect the dynamic subgroups of a smooth connected group

Let `G` be a smooth geometrically connected affine group of finite type over a field `k` of any
characteristic, and let `λ : 𝔾ₘ → G` be a cocharacter, with dynamic parabolic `P(λ)` and dynamic
Levi subgroup `Z(λ)`. This file proves that

* `P(λ) = G` exactly when `λ` has no negative adjoint weights, and
* `Z(λ) = G`, that is, `λ` is central, exactly when `λ` has no nontrivial adjoint weights.

The subgroup `P(λ)` is smooth because `G` is, its Lie algebra is the sum of the nonnegative weight
spaces, and a smooth closed subgroup of a geometrically connected group with the full Lie algebra is
the whole group. The second statement is the case of a cocharacter of the criterion for
homomorphisms from diagonalizable groups in
`TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight`, which does not need
`G` to be smooth. No hypothesis on the characteristic or on the field is needed. In characteristic
zero every affine group of finite type is smooth by Cartier's theorem
(`TauCeti.smoothCommHopfAlgProperty_of_charZero`), so there the smoothness hypothesis is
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
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff`: a smooth connected
  subgroup containing the diagonalizable subgroup lies in the dynamic parabolic subgroup of `ψ` if
  and only if `ψ` pairs nonnegatively with its adjoint weights.
* `BialgHom.parabolicDefiningHopfIdeal_cocharacter_le_iff`: the inclusion between the dynamic
  parabolic subgroups of two cocharacters, in terms of the adjoint weights.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
* J. S. Milne, *Algebraic Groups* (2017), Chapter 13.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u w

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-! ### The dynamic Levi subgroup -/

/-- **A cocharacter of a geometrically connected affine group of finite type over a field
is central exactly when it acts trivially on the Lie algebra**: its dynamic Levi subgroup is the
whole group if and only if it has no nontrivial adjoint weights. The field and its characteristic
are arbitrary, and the group need not be smooth. -/
theorem leviDefiningHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty
    (hH : geometricallyConnectedCommHopfAlgProperty k H.obj)
    (l : H →ₐc[k] LaurentPolynomial k) :
    leviDefiningHopfIdeal l = ⊥ ↔ Derivation.nontrivialAdjointWeights
      ((AddMonoidAlgebra.toMultiplicativeBialgEquiv k k ℤ).toBialgHom.comp l) = ∅ := by
  have := hH.connectedSpace
  rw [leviDefiningHopfIdeal_eq_centralizerHopfIdeal,
    centralizerHopfIdeal_eq_bot_iff_nontrivialAdjointWeights_eq_empty]

/-- A cocharacter `ψ` of a diagonalizable subgroup `D(X)` of a geometrically connected
affine group of finite type over a field is central exactly when `ψ` pairs to zero with every
nontrivial adjoint weight of `D(X)`. -/
theorem leviDefiningHopfIdeal_cocharacter_eq_bot_iff {X : Type w} [CommGroup X]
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

/-! ### The dynamic parabolic subgroup -/

variable [Algebra.Smooth k H]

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
  rw [← lieSubalgebra_parabolicDefiningHopfIdeal_eq_top_iff]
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

omit [Algebra.Smooth k H] in
/-- **A smooth connected subgroup lies in a dynamic parabolic subgroup exactly when the cocharacter
pairs nonnegatively with its adjoint weights.** Let `B = Spec (H ⧸ I)` be a smooth geometrically
connected closed subgroup of an affine group `G = Spec H` of finite type over a field, and let `π`
present a homomorphism `D(X) → B`. Then `B` lies in the dynamic parabolic subgroup of `G` for a
cocharacter `ψ` of `D(X)` exactly when `⟨χ, ψ⟩ ≥ 0` for every nontrivial weight `χ` of `D(X)` on
the Lie algebra of `B`. No smoothness or connectedness of `G` is needed. -/
theorem parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff (I : HopfIdeal k H)
    [Algebra.Smooth k (H ⧸ I.toIdeal)]
    (hI : geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.quotient H.obj I))
    (π : H ⧸ I.toIdeal →ₐc[k] MonoidAlgebra k X) (ψ : X →* Multiplicative ℤ) :
    parabolicDefiningHopfIdeal
        ((π.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal)).cocharacter ψ) ≤ I ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ := by
  have hsurj := Bialgebra.Quotient.mkBialgHom_surjective (R := k) I.toIdeal
  rw [← parabolicDefiningHopfIdeal_cocharacter_eq_bot_iff
    (H := FiniteTypeCommHopfAlgCat.quotient H I) hI π ψ,
    parabolicDefiningHopfIdeal_eq_map_of_surjective _ hsurj, cocharacter_comp]
  exact (HopfIdeal.map_eq_bot_iff_le_ker _ _ hsurj).trans
    (by rw [HopfIdeal.kerOfSurjective_mkBialgHom]) |>.symm

/-- **Inclusion of dynamic parabolic subgroups.** Let `ψ` and `ψ'` be cocharacters of a
diagonalizable group `D(X)` with a homomorphism `D(X) → G`, for a smooth connected affine group `G`
over a field. The dynamic parabolic subgroup of `ψ` lies in that of `ψ'` exactly when `⟨χ, ψ'⟩ ≥ 0`
for every nontrivial adjoint weight `χ` with `⟨χ, ψ⟩ ≥ 0`, that is, for every nontrivial weight of
`D(X)` on the Lie algebra of the dynamic parabolic subgroup of `ψ`. -/
theorem parabolicDefiningHopfIdeal_cocharacter_le_iff {X : Type u} [CommGroup X]
    [ConnectedSpace (PrimeSpectrum H)] (π : H →ₐc[k] MonoidAlgebra k X)
    (ψ ψ' : X →* Multiplicative ℤ) :
    parabolicDefiningHopfIdeal (π.cocharacter ψ') ≤ parabolicDefiningHopfIdeal (π.cocharacter ψ) ↔
      ∀ χ ∈ Derivation.nontrivialAdjointWeights π, 0 ≤ DiagonalizableGroup.pairing χ ψ →
        0 ≤ DiagonalizableGroup.pairing χ ψ' := by
  set I := parabolicDefiningHopfIdeal (π.cocharacter ψ)
  let πI := Bialgebra.Quotient.liftBialgHom I.toIdeal π
    (π.parabolicDefiningHopfIdeal_cocharacter_le_ker ψ)
  have h := parabolicDefiningHopfIdeal_cocharacter_comp_mkBialgHom_le_iff I
    (π.cocharacter ψ).geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
    πI ψ'
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at h
  rw [h]
  simp_rw [πI, I, π.mem_nontrivialAdjointWeights_liftBialgHom_parabolicDefiningHopfIdeal_iff ψ,
    and_imp]

end BialgHom
