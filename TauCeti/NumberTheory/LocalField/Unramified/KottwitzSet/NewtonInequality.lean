/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Dominance
import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Central

/-!
# The Newton point of a weakly admissible pair over a local field

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its Frobenius and `K` an extension of `Breve E`. Let `G` be an affine group over `E`.
For a point `b ∈ G(Breve E)` and a cocharacter `l` of `G` over `K`, this file relates the weak
admissibility of `(b, l)` to the Newton point of the class of `b` in Kottwitz's set `B(G)`.

* *The Newton inequality.* Let `G` be smooth and connected with a closed diagonalizable subgroup
  `D(X)` and a root datum, as for a split maximal torus of a connected reductive group. Let `l` be
  conjugate to a dominant cocharacter `μ` of `D(X)`, and let `ν : X → ℚ` be a rational Newton
  representative of the class of `b`. If `(b, l)` is weakly admissible, then `μ - ν` is a
  nonnegative rational combination of simple coroots.
* *Central cocharacters.* Let `l` be defined over `E` and central. Then `(b, l)` is weakly
  admissible if and only if `l` is a rational Newton representative of the class of `b`, and this
  class is then basic.

## Main results

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `KottwitzSet.IsNewtonRepresentative.exists_nonneg_eq_add_sum_coroot'`: the Newton inequality.
* `isWeaklyAdmissiblePair_iff_newtonHom_eq`, `isWeaklyAdmissiblePair_iff_isNewtonRepresentative`:
  the criterion for a central cocharacter.
* `isWeaklyAdmissiblePair_trivialCocharacter_iff`: the criterion for the trivial cocharacter.
* `KottwitzSet.isBasic_mk_of_isWeaklyAdmissiblePair`: the class of `b` is basic if `b` forms a
  weakly admissible pair with a central cocharacter.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of `F`-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, Section 2.
* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Multiplicative ValuativeRel WithConv
open scoped TensorProduct

namespace TauCeti.MaxUnramifiedCompletion

section Central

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

/-- A class with a rational Newton representative that factors through a central cocharacter `l` of
`G` is basic. -/
private theorem isBasic_of_isNewtonRepresentative_character_comp
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom)) {x : KottwitzSet E H}
    (h : x.IsNewtonRepresentative ((SlopeProtorus.character E 1).comp l)) : x.IsBasic :=
  h.isBasic_iff.2 <| by
    simpa only [AlgHom.mapValue_apply, ofConv_toConv, BialgHom.comp_toAlgHom] using
      hl.mapValue (SlopeProtorus.character E 1).toAlgHom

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
  rw [(isBasic_of_isNewtonRepresentative_character_comp hl h).newtonHom_eq hb'.symm, h']

/-- If `b ∈ G(Breve E)` forms a weakly admissible pair with a central cocharacter of `G` over `E`,
then the class of `b` is basic. -/
theorem KottwitzSet.isBasic_mk_of_isWeaklyAdmissiblePair
    (hl : HopfAlgebra.IsCentralPoint (toConv l.toAlgHom))
    (h : IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
      (frobenius E : Breve E →ₐ[E] Breve E) b (l.baseChangeCocharacter K)) :
    KottwitzSet.IsBasic (.mk _ b) :=
  isBasic_of_isNewtonRepresentative_character_comp hl
    ((isWeaklyAdmissiblePair_iff_isNewtonRepresentative hl).1 h)

end Central

section RootDatum

universe u

variable {E H X : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [CommRing H] [HopfAlgebra E H] [AddCommGroup X]
  [Algebra.Smooth E H] [ConnectedSpace (PrimeSpectrum H)]
  {π : H →ₐc[E] MonoidAlgebra E (Multiplicative X)}
  {K : Type*} [Field K] [Algebra E K] [Algebra (Breve E) K] [IsScalarTower E (Breve E) K]
  {b : WithConv (H →ₐ[E] Breve E)} {ν : X →+ ℚ} {μ : X →+ ℤ} {g : WithConv (K ⊗[E] H →ₐ[K] K)}

/-- **The Newton inequality.** Let `G` be smooth and connected, and let `D(X)` be a closed
diagonalizable subgroup whose nontrivial adjoint weights are roots of a finite root datum `P` with
weight lattice `X` and base `B`, the simple reflections of which are induced by the Weyl group of
`D(X)` in `G`. Let `ν : X → ℚ` give a rational Newton representative of the class of
`b ∈ G(Breve E)`, and let `μ : X → ℤ` be nonnegative on the simple roots. If `b` and some conjugate
of the cocharacter `μ` under `G(K)` form a weakly admissible pair, then `μ - ν` is a nonnegative
rational combination of simple coroots. -/
theorem KottwitzSet.IsNewtonRepresentative.exists_nonneg_eq_add_sum_coroot'
    (hν : KottwitzSet.IsNewtonRepresentative (.mk _ b)
      ((SlopeProtorus.toDiagonalizable E ν).comp π))
    (hadm : IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
      (frobenius E : Breve E →ₐ[E] Breve E) b
        (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter g))
    (hπ : Function.Surjective π) {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (B : P.Base)
    (hroots : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, ∃ i, P.root i = χ.toAdd)
    (hW : ∀ i ∈ B.support, ∃ w ∈ BialgHom.weylGroup π hπ,
      ∀ x : X, w (.ofAdd x) = .ofAdd (P.reflection i x))
    (hμ : ∀ i ∈ B.support, 0 ≤ μ (P.root i)) :
    ∃ c : ι → ℚ, (∀ i ∈ B.support, 0 ≤ c i) ∧
      ∀ x, (μ x : ℚ) = ν x + ∑ i ∈ B.support, P.coroot' i x • c i := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  -- Replace `b` by the element of its class whose Newton morphism is `ν`.
  obtain ⟨g₀, hg₀⟩ := KottwitzSet.isNewtonRepresentative_mk_iff.1 hν
  rw [← newtonHom_mul_mul_mapValue_inv, newtonHom_eq_of_irreducible _ hϖ] at hg₀
  have hadm' := hadm.conj (discreteNormalization_frobenius E) g₀
  rw [BialgHom.conjCocharacter_conjCocharacter] at hadm'
  exact hadm'.exists_nonneg_eq_add_sum_coroot' (discreteNormalization_frobenius E)
    (discreteNormalization_algebraMap_of_irreducible hϖ) _ _ _ hg₀ hπ B hroots hW hμ

end RootDatum

end TauCeti.MaxUnramifiedCompletion
