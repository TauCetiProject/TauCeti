/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Dominance

/-!
# The Newton inequality over a local field

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension, `σ` its Frobenius and `K` an extension of `Breve E`. Let `G` be a smooth connected affine
group over `E` with a closed diagonalizable subgroup `D(X)` and a root datum, as for a split maximal
torus of a connected reductive group. Let `b ∈ G(Breve E)`, let `ν : X → ℚ` be a rational Newton
representative of the class of `b` in Kottwitz's set `B(G)`, and let `l` be a cocharacter of `G`
over `K` which is conjugate to a dominant cocharacter `μ` of `D(X)`. This file proves that if
`(b, l)` is weakly admissible, then `μ - ν` is a nonnegative rational combination of simple coroots.

Conversely, if `ν` is dominant and `μ - ν` is such a combination, then some conjugate of `μ` over
some field extension of `Breve E` forms a weakly admissible pair with `b`. This is proved in
`TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.WeaklyAdmissible.Existence`. It does not
hold for every conjugate.

For a central cocharacter over `E` there is a criterion for weak admissibility, in
`TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.WeaklyAdmissible.Central`.

## Main results

The name is in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `KottwitzSet.IsNewtonRepresentative.exists_nonneg_eq_add_sum_coroot'`: the Newton inequality.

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

end TauCeti.MaxUnramifiedCompletion
