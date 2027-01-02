/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.HighestWeight.SlopeTuple
public import TauCeti.Algebra.AlgebraicGroup.SlopeProtorus.Newton.Basic
public import TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Tower
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Existence

/-!
# The Newton inequality for weakly admissible pairs

Let `G = Spec H` be an affine group over a field `E`, let `L / E` be a field extension with an
endomorphism `σ` over `E` which preserves a valuation `v` with values in `ℤᵐ⁰`, and let `K / L` be a
field extension. Let `D(X) → G` be a homomorphism from a diagonalizable group, given by
`π : H →ₐc[E] E[X]`. An additive map `μ : X → ℤ` is a cocharacter of `D(X)`, and an additive map
`ν : X → ℚ` is a homomorphism `D → D(X)` from the slope protorus. Suppose that the Newton morphism
of a point `b ∈ G(L)` is the composite of `ν` with `D(X) → G`, and let `l` be a cocharacter of `G`
over `K` which is conjugate under `G(K)` to the composite of `μ` with `D(X) → G`.

This file proves that if `(b, l)` is weakly admissible, then `ν ≤ μ` in the following two senses.

* In every finite-dimensional representation of `G`, the decreasing tuple of the slopes `ν x` of the
  weights `x` of `D(X)` is at most the tuple of the integers `μ x` in the dominance order.
* Let `G` be smooth and connected and let `D(X)` be a closed subgroup with a root datum, as for a
  split maximal torus of a connected reductive group. If `μ` is dominant, then `μ - ν` is a
  nonnegative rational combination of simple coroots.

The second statement is one direction of the criterion for a period domain to be nonempty: if some
point of the flag variety of `μ` is weakly admissible for `b`, then the Newton point of `b` is at
most `μ`. On the elements `x` of `X` which are orthogonal to the simple coroots it gives
`μ x = ν x`, the equality of the images of `μ` and `b` in the fundamental group tensored with `ℚ`.

The first statement is the case of `GL_n`, where the inequality compares the slopes of a semilinear
map with the type of a weakly admissible filtration (`LinearMap.IsWeaklyAdmissible.majorizes`). The
second follows because representations detect the dominance order
(`BialgHom.exists_nonneg_eq_add_sum_coroot'_of_forall_dominates_slopeTuple`).

Under additional hypotheses there are converses about existence, in
`TauCeti.Algebra.AlgebraicGroup.WeaklyAdmissible.Existence.Dominance`. There `σ` is an automorphism
of `L` with fixed field `E`, and for groups with a root datum `ν` is dominant as well. Then the
inequalities imply that the conjugate of `μ` by a generic point of `G` forms a weakly admissible
pair with `b`; they do not imply it for every conjugate.

## Main results

* `TauCeti.exists_hasNewtonSlopes_hasFiltrationType_and_dominates_iff_majorizes`: in a
  representation, comparing the slope tuples of `ν` and `μ` amounts to comparing Newton slopes of
  `b` with a type of the filtration.
* `TauCeti.IsWeaklyAdmissiblePair.dominates_slopeTuple`: the inequality in a representation.
* `TauCeti.IsWeaklyAdmissiblePair.exists_nonneg_eq_add_sum_coroot'`: the Newton inequality for
  groups with a root datum.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of `F`-isocrystals with
  additional structure*, Compositio Math. 103 (1996), 153–181, Lemma 2.2, for the reduction to
  representations.
* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
* M. Rapoport and E. Viehmann, *Towards a theory of local Shimura varieties*, Münster J. Math. 7
  (2014), Proposition 3.1.
-/

public section

open Module Multiplicative TauCeti WithConv
open scoped TensorProduct WithZero

attribute [local instance] Comodule.baseChange

namespace TauCeti

section Representation

variable {E L K H X : Type*} [Field E] [Field L] [Algebra E L] [Field K]
  [Algebra E K] [Algebra L K] [IsScalarTower E L K] [CommRing H] [HopfAlgebra E H] [AddCommGroup X]
  {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {ϖ : L}
  {π : H →ₐc[E] MonoidAlgebra E (Multiplicative X)} {ν : X →+ ℚ}
  {μ : X →+ ℤ} {g : WithConv (K ⊗[E] H →ₐ[K] K)}

variable (μ g) in
/-- **Slopes and weights of a representation.** Let the Newton morphism of `b` be the composite of
`ν : X → ℚ` with `D(X) → G`, and let `μ : X → ℤ`. In every finite-dimensional representation of `G`
there are a tuple `s` of Newton slopes of `b` and a type `w` of the filtration defined by the
conjugate of `μ` by `g`, such that the slope tuple of `ν` lies below that of `μ` in the dominance
order exactly when `w` majorizes `s`. -/
theorem exists_hasNewtonSlopes_hasFiltrationType_and_dominates_iff_majorizes (hϖ : ϖ ≠ 0)
    (hσϖ : σ ϖ = ϖ)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace ϖ))
    (hν : SlopeProtorus.newtonHom hϖ hσϖ h =
      ((SlopeProtorus.toDiagonalizable E ν).comp π).monoidAlgebraBaseChange L)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V] [FiniteDimensional E V] :
    letI : Comodule E (MonoidAlgebra E (Multiplicative X)) V :=
      Comodule.Corestrict (M := V) π.toCoalgHom
    ∃ (s : Fin (finrank E V) → ℚ) (w : Fin (finrank E V) → ℤ),
      (Comodule.semilinearEndOfPoint V σ b).HasNewtonSlopes ϖ s ∧
      HasFiltrationType (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter
        K).conjCocharacter g |>.towerWeightFiltration L V) w ∧
      (Dominates (Comodule.slopeTuple E (Multiplicative X) V ν.toMultiplicative)
          (Comodule.slopeTuple E (Multiplicative X) V
            ((Int.castAddHom ℚ).comp μ).toMultiplicative) ↔
        Majorizes s fun i ↦ (w i : ℚ)) := by
  let : Comodule E (MonoidAlgebra E (Multiplicative X)) V :=
    Comodule.Corestrict (M := V) π.toCoalgHom
  obtain ⟨e, wt, he'⟩ := Comodule.exists_basis_fin_mem_weightSpace E (Multiplicative X) V
  have he := he'
  simp only [← DiagonalizableGroup.weightSpace_eq_comoduleWeightSpace] at he
  refine ⟨fun i ↦ ν (wt i).toAdd, fun i ↦ μ (wt i).toAdd,
    SlopeProtorus.hasNewtonSlopes_of_newtonHom_eq hϖ hσϖ h hν e he, ?_,
    by simpa only [AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd, AddMonoidHom.comp_apply,
      Int.coe_castAddHom] using e.dominates_comoduleSlopeTuple_iff_majorizes he' ν.toMultiplicative
        ((Int.castAddHom ℚ).comp μ).toMultiplicative⟩
  simpa only [DiagonalizableGroup.pairing_def, AddMonoidHom.toMultiplicative_apply_apply,
    toAdd_ofAdd] using BialgHom.hasFiltrationType_towerWeightFiltration_conjCocharacter (L := L)
      (π.cocharacter μ.toMultiplicative) g e fun i ↦
        π.weightSpace_le_cocharacterWeightSpace_cocharacter V _ _ (he i)

namespace IsWeaklyAdmissiblePair

/-- **The Newton inequality in a representation.** Let the Newton morphism of `b` be the composite
of `ν : X → ℚ` with `D(X) → G`, and let `b` form a weakly admissible pair with a conjugate of the
composite of `μ : X → ℤ` with `D(X) → G`. In every finite-dimensional representation of `G`, the
slope tuple of `ν` lies below that of `μ` in the dominance order. -/
theorem dominates_slopeTuple (hadm : IsWeaklyAdmissiblePair v σ b
      (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter g))
    (hv : ∀ x, v (σ x) = v x) (hvϖ : v ϖ = WithZero.exp (-1)) (hϖ : ϖ ≠ 0) (hσϖ : σ ϖ = ϖ)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace ϖ))
    (hν : SlopeProtorus.newtonHom hϖ hσϖ h =
      ((SlopeProtorus.toDiagonalizable E ν).comp π).monoidAlgebraBaseChange L)
    (V : Type*) [AddCommGroup V] [Module E V] [Comodule E H V] [FiniteDimensional E V] :
    letI : Comodule E (MonoidAlgebra E (Multiplicative X)) V :=
      Comodule.Corestrict (M := V) π.toCoalgHom
    Dominates (Comodule.slopeTuple E (Multiplicative X) V ν.toMultiplicative)
      (Comodule.slopeTuple E (Multiplicative X) V
        ((Int.castAddHom ℚ).comp μ).toMultiplicative) := by
  obtain ⟨_, _, hN, hF, hiff⟩ :=
    exists_hasNewtonSlopes_hasFiltrationType_and_dominates_iff_majorizes μ g hϖ hσϖ h hν V
  exact hiff.2 ((hadm.isWeaklyAdmissible hv V).majorizes hv hvϖ hN hF)

end IsWeaklyAdmissiblePair

end Representation

section RootDatum

universe u

variable {E H X : Type u} [Field E] [CommRing H] [HopfAlgebra E H] [AddCommGroup X]
  [Algebra.Smooth E H] [ConnectedSpace (PrimeSpectrum H)]
  {π : H →ₐc[E] MonoidAlgebra E (Multiplicative X)}
  {L K : Type*} [Field L] [Algebra E L] [Field K] [Algebra E K] [Algebra L K] [IsScalarTower E L K]
  {v : Valuation L ℤᵐ⁰} {σ : L →ₐ[E] L} {b : WithConv (H →ₐ[E] L)} {ϖ : L} {ν : X →+ ℚ}
  {μ : X →+ ℤ} {g : WithConv (K ⊗[E] H →ₐ[K] K)}

/-- **The Newton inequality for weakly admissible pairs.** Let `G` be smooth and connected, and let
`D(X)` be a closed diagonalizable subgroup whose nontrivial adjoint weights are roots of a finite
root datum `P` with weight lattice `X` and base `B`, the simple reflections of which are induced by
the Weyl group of `D(X)` in `G`. Let the Newton morphism of `b` be the composite of `ν : X → ℚ` with
`D(X) → G`, and let `μ : X → ℤ` be nonnegative on the simple roots. If `b` and some conjugate of the
cocharacter `μ` under `G(K)` form a weakly admissible pair, then `μ - ν` is a nonnegative rational
combination of simple coroots. It is not assumed that `ν` is dominant. -/
theorem IsWeaklyAdmissiblePair.exists_nonneg_eq_add_sum_coroot' (hadm : IsWeaklyAdmissiblePair v σ b
      (((π.cocharacter μ.toMultiplicative).baseChangeCocharacter K).conjCocharacter g))
    (hv : ∀ x, v (σ x) = v x) (hvϖ : v ϖ = WithZero.exp (-1)) (hϖ : ϖ ≠ 0) (hσϖ : σ ϖ = ϖ)
    (h : DirectSum.IsInternal ((Comodule.semilinearEndOfPoint H σ b).slopeSpace ϖ))
    (hν : SlopeProtorus.newtonHom hϖ hσϖ h =
      ((SlopeProtorus.toDiagonalizable E ν).comp π).monoidAlgebraBaseChange L)
    (hπ : Function.Surjective π) {ι Y : Type*} [Finite ι] [AddCommGroup Y]
    {P : RootPairing ι ℤ X Y} (B : P.Base)
    (hroots : ∀ χ ∈ Derivation.nontrivialAdjointWeights π, ∃ i, P.root i = χ.toAdd)
    (hW : ∀ i ∈ B.support, ∃ w ∈ BialgHom.weylGroup π hπ,
      ∀ x : X, w (.ofAdd x) = .ofAdd (P.reflection i x))
    (hμ : ∀ i ∈ B.support, 0 ≤ μ (P.root i)) :
    ∃ c : ι → ℚ, (∀ i ∈ B.support, 0 ≤ c i) ∧
      ∀ x, (μ x : ℚ) = ν x + ∑ i ∈ B.support, P.coroot' i x • c i :=
  BialgHom.exists_nonneg_eq_add_sum_coroot'_of_forall_dominates_slopeTuple
    (ν' := (Int.castAddHom ℚ).comp μ) hπ B hroots hW (fun i hi ↦ Int.cast_nonneg (hμ i hi))
    fun V ↦ hadm.dominates_slopeTuple hv hvϖ hϖ hσϖ h hν V

end RootDatum

end TauCeti
