/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Central

/-!
# Weakly admissible pairs with a central cocharacter over a local field

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its Frobenius and `K` an extension of `Breve E`. Let `G` be an affine group over `E`,
let `b ∈ G(Breve E)`, and let `l` be a central cocharacter of `G` over `E`. This file proves that
the pair `(b, l)` is weakly admissible over `K` if and only if `l`, regarded as a homomorphism from
the slope protorus, is a rational Newton representative of the class of `b` in Kottwitz's set
`B(G)`. This class is then basic.

## Main results

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `isWeaklyAdmissiblePair_iff_newtonHom_eq`, `isWeaklyAdmissiblePair_iff_isNewtonRepresentative`:
  the criterion for a central cocharacter.
* `isWeaklyAdmissiblePair_trivialCocharacter_iff`: the criterion for the trivial cocharacter.
* `KottwitzSet.isBasic_mk_of_isWeaklyAdmissiblePair`: the class of `b` is basic if `b` forms a
  weakly admissible pair with a central cocharacter.

## References

* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

variable {E H K : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Field K] [Algebra E K] [Algebra (Breve E) K]
  [IsScalarTower E (Breve E) K] [CommRing H] [HopfAlgebra E H]
  {b : WithConv (H →ₐ[E] Breve E)} {l : H →ₐc[E] LaurentPolynomial E}

/-- **Weak admissibility for a central cocharacter.** The pair of `b ∈ G(Breve E)` and a central
cocharacter `l` of `G` over `E` is weakly admissible if and only if the Newton morphism of `b` is
`l`, regarded as a homomorphism from the slope protorus through the character of slope `1`. -/
theorem isWeaklyAdmissiblePair_iff_newtonHom_eq
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) :
    IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b (l.baseChangeCocharacter K) ↔
      newtonHom b = ((SlopeProtorus.character E 1).comp l).monoidAlgebraBaseChange (Breve E) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hϖ]
  exact TauCeti.isWeaklyAdmissiblePair_iff_newtonHom_eq (L := Breve E) (K := K)
    (discreteNormalization_frobenius E)
    (discreteNormalization_algebraMap_of_irreducible hϖ) _ _ _ hl

/-- The pair of `b ∈ G(Breve E)` and the trivial cocharacter is weakly admissible if and only if the
Newton morphism of `b` is trivial. -/
theorem isWeaklyAdmissiblePair_trivialCocharacter_iff :
    IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b (trivialCocharacter K (K ⊗[E] H)) ↔
      newtonHom b = (Bialgebra.unitBialgHom (Breve E) (SlopeProtorus.CoordinateRing (Breve E))).comp
        (Bialgebra.counitBialgHom (Breve E) (Breve E ⊗[E] H)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  rw [newtonHom_eq_of_irreducible b hϖ]
  exact TauCeti.isWeaklyAdmissiblePair_trivialCocharacter_iff (L := Breve E) (K := K)
    (discreteNormalization_frobenius E) (discreteNormalization_algebraMap_of_irreducible hϖ) _ _ _

/-- **Weak admissibility for a central cocharacter, in terms of classes.** The pair of
`b ∈ G(Breve E)` and a central cocharacter `l` of `G` over `E` is weakly admissible if and only if
`l`, regarded as a homomorphism from the slope protorus, is a rational Newton representative of the
class of `b`. -/
theorem isWeaklyAdmissiblePair_iff_isNewtonRepresentative
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) :
    IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b (l.baseChangeCocharacter K) ↔
      KottwitzSet.IsNewtonRepresentative (.mk _ b) ((SlopeProtorus.character E 1).comp l) := by
  rw [isWeaklyAdmissiblePair_iff_newtonHom_eq hl]
  refine ⟨fun h ↦ KottwitzSet.isNewtonRepresentative_def.2 ⟨b, rfl, h⟩, fun h ↦ ?_⟩
  obtain ⟨b', hb', h'⟩ := KottwitzSet.isNewtonRepresentative_def.1 h
  rw [(h.isBasic_of_character_comp hl).newtonHom_eq hb'.symm, h']

/-- If `b ∈ G(Breve E)` forms a weakly admissible pair with a central cocharacter of `G` over `E`,
then the class of `b` is basic. -/
theorem KottwitzSet.isBasic_mk_of_isWeaklyAdmissiblePair
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom))
    (h : IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
      (frobenius E : Breve E →ₐ[E] Breve E) b (l.baseChangeCocharacter K)) :
    KottwitzSet.IsBasic (.mk _ b) :=
  ((isWeaklyAdmissiblePair_iff_isNewtonRepresentative hl).1 h).isBasic_of_character_comp hl

end TauCeti.MaxUnramifiedCompletion
