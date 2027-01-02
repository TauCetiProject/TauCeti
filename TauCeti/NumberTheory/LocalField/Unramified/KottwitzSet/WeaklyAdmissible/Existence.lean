/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.SlopeTuple
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Rational
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Existence.Dominance
import TauCeti.NumberTheory.LocalField.Unramified.KottwitzSet.WeaklyAdmissible.NewtonInequality

/-!
# Existence of weakly admissible conjugates over a local field

Let `E` be a nonarchimedean local field, `Breve E` the completion of its maximal unramified
extension and `σ` its Frobenius. Let `G` be a smooth connected affine group over `E` with a closed
diagonalizable subgroup `D(X)` and a root datum, as for a split maximal torus of a connected
reductive group. Let `b ∈ G(Breve E)`, let `ν : X → ℚ` be a dominant rational Newton representative
of the class of `b` in Kottwitz's set `B(G)`, and let `μ` be a dominant cocharacter of `D(X)`.

This file proves that some conjugate of `μ` over some field extension `K` of `Breve E` forms a
weakly admissible pair with `b` if and only if `μ - ν` is a nonnegative rational combination of
simple coroots. For reductive `G` the conjugates of `μ` correspond to the points of its flag
variety, and this is the criterion for the weakly admissible locus to have a point over some
extension of `Breve E`. The correspondence is not proved here. Nor is it proved that the extension
can be chosen finite: the proof uses the generic point of `G`, which is defined over the function
field of `G` over `Breve E`.

One direction is the Newton inequality
(`KottwitzSet.IsNewtonRepresentative.exists_nonneg_eq_add_sum_coroot'`).

## Main results

The names are in the namespace `TauCeti.MaxUnramifiedCompletion`.

* `KottwitzSet.IsNewtonRepresentative.exists_isWeaklyAdmissiblePair_conjCocharacter_iff`: the
  criterion over a fixed field `K` which contains the coordinate ring of `G` over `Breve E`.
* `KottwitzSet.IsNewtonRepresentative.exists_field_isWeaklyAdmissiblePair_conjCocharacter_iff`: the
  criterion over varying fields `K`.

## References

* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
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
  {b : WithConv (H →ₐ[E] Breve E)} {ν : X →+ ℚ} {μ : X →+ ℤ}

/-- **Existence of weakly admissible conjugates over a local field.** Let `G` be smooth and
connected, and let `D(X)` be a closed diagonalizable subgroup whose nontrivial adjoint weights are
roots of a finite root datum `P` with weight lattice `X` and base `B`, the simple reflections of
which are induced by the Weyl group of `D(X)` in `G`. Let `ν : X → ℚ` give a rational Newton
representative of the class of `b ∈ G(Breve E)`, and let `ν` and `μ : X → ℤ` be nonnegative on the
simple roots. Let `K` be a field which contains the coordinate ring of `G` over `Breve E`. Some
conjugate of the cocharacter `μ` under `G(K)` forms a weakly admissible pair with `b` if and only if
`μ - ν` is a nonnegative rational combination of simple coroots. -/
theorem KottwitzSet.IsNewtonRepresentative.exists_isWeaklyAdmissiblePair_conjCocharacter_iff
    {K : Type*} [Field K] [Algebra E K] [Algebra (Breve E) K] [IsScalarTower E (Breve E) K]
    [Algebra (Breve E ⊗[E] H) K] [IsScalarTower (Breve E) (Breve E ⊗[E] H) K]
    [FaithfulSMul (Breve E ⊗[E] H) K]
    (hν : KottwitzSet.IsNewtonRepresentative (.mk _ b)
      ((SlopeProtorus.toDiagonalizable E ν).comp π))
    (hπ : Function.Surjective π) {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (B : P.Base)
    (hroots : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, ∃ i, P.root i = χ.toAdd)
    (hW : ∀ i ∈ B.support, ∃ w ∈ BialgHom.weylGroup π hπ,
      ∀ x : X, w (.ofAdd x) = .ofAdd (P.reflection i x))
    (hν0 : ∀ i ∈ B.support, 0 ≤ ν (P.root i)) (hμ0 : ∀ i ∈ B.support, 0 ≤ μ (P.root i)) :
    (∃ g : WithConv (K ⊗[E] H →ₐ[K] K),
      IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b
          (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter g)) ↔
      ∃ c : ι → ℚ, (∀ i ∈ B.support, 0 ≤ c i) ∧
        ∀ x, (μ x : ℚ) = ν x + ∑ i ∈ B.support, P.coroot' i x • c i := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[E]
  -- Replace `b` by the element of its class whose Newton morphism is `ν`.
  obtain ⟨g₀, hg₀⟩ := KottwitzSet.isNewtonRepresentative_mk_iff.1 hν
  rw [← newtonHom_mul_mul_mapValue_inv, newtonHom_eq_of_irreducible _ hϖ] at hg₀
  rw [← exists_isWeaklyAdmissiblePair_conjCocharacter_iff_exists_nonneg_eq_add_sum_coroot' (K := K)
    (discreteNormalization_frobenius E) (fun _ ↦ frobenius_eq_self_iff.1)
    (discreteNormalization_algebraMap_of_irreducible hϖ) _ _ hg₀ hπ B hroots hW hν0 hμ0]
  refine (exists_congr fun g ↦ ?_).trans (Equiv.mulLeft (AlgHom.baseChangePointsMulEquiv (K := K)
    (AlgHom.mapValue (IsScalarTower.toAlgHom E (Breve E) K) g₀))).exists_congr_right
  rw [Equiv.coe_mulLeft, ← BialgHom.conjCocharacter_conjCocharacter,
    isWeaklyAdmissiblePair_conj_iff (discreteNormalization_frobenius E)]

/-- **Existence of weakly admissible conjugates over some extension.** Let `G` be smooth and
connected, and let `D(X)` be a closed diagonalizable subgroup whose nontrivial adjoint weights are
roots of a finite root datum `P` with weight lattice `X` and base `B`, the simple reflections of
which are induced by the Weyl group of `D(X)` in `G`. Let `ν : X → ℚ` give a rational Newton
representative of the class of `b ∈ G(Breve E)`, and let `ν` and `μ : X → ℤ` be nonnegative on the
simple roots. Over some field extension `K` of `Breve E`, a conjugate of the cocharacter `μ` under
`G(K)` forms a weakly admissible pair with `b` if and only if `μ - ν` is a nonnegative rational
combination of simple coroots. -/
theorem KottwitzSet.IsNewtonRepresentative.exists_field_isWeaklyAdmissiblePair_conjCocharacter_iff
    (hν : KottwitzSet.IsNewtonRepresentative (.mk _ b)
      ((SlopeProtorus.toDiagonalizable E ν).comp π))
    (hπ : Function.Surjective π) {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (B : P.Base)
    (hroots : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, ∃ i, P.root i = χ.toAdd)
    (hW : ∀ i ∈ B.support, ∃ w ∈ BialgHom.weylGroup π hπ,
      ∀ x : X, w (.ofAdd x) = .ofAdd (P.reflection i x))
    (hν0 : ∀ i ∈ B.support, 0 ≤ ν (P.root i)) (hμ0 : ∀ i ∈ B.support, 0 ≤ μ (P.root i)) :
    (∃ (K : Type u) (_ : Field K) (_ : Algebra E K) (_ : Algebra (Breve E) K)
      (_ : IsScalarTower E (Breve E) K) (g : WithConv (K ⊗[E] H →ₐ[K] K)),
      IsWeaklyAdmissiblePair (valuation (Breve E)).discreteNormalization
        (frobenius E : Breve E →ₐ[E] Breve E) b
          (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter g)) ↔
      ∃ c : ι → ℚ, (∀ i ∈ B.support, 0 ≤ c i) ∧
        ∀ x, (μ x : ℚ) = ν x + ∑ i ∈ B.support, P.coroot' i x • c i := by
  refine ⟨fun ⟨K, _, _, _, _, g, hadm⟩ ↦
    hν.exists_nonneg_eq_add_sum_coroot' hadm hπ B hroots hW hμ0, fun hc ↦ ?_⟩
  -- The fraction field of the coordinate ring. It is constructed for an arbitrary field in place of
  -- `Breve E`, where the algebra structures are found without unfolding `Breve E`.
  have key (L : Type u) [Field L] [Algebra E L] : ∃ (K : Type u) (_ : Field K) (_ : Algebra E K)
      (_ : Algebra L K) (_ : IsScalarTower E L K) (_ : Algebra (L ⊗[E] H) K),
      IsScalarTower L (L ⊗[E] H) K ∧ FaithfulSMul (L ⊗[E] H) K := by
    have := HopfAlgebra.isDomain_tensorProduct_of_smooth_of_connectedSpace E L H
    exact ⟨FractionRing (L ⊗[E] H), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance⟩
  obtain ⟨K, _, _, _, _, _, _, _⟩ := key (Breve E)
  exact ⟨K, _, _, _, ‹_›,
    (hν.exists_isWeaklyAdmissiblePair_conjCocharacter_iff hπ B hroots hW hν0 hμ0).2 hc⟩

end TauCeti.MaxUnramifiedCompletion
