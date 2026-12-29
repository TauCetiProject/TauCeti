/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Cohomology
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.WeightFiltration.Induced.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.Induced.DegreeOne
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.GroupLike
import TauCeti.Algebra.AlgebraicGroup.Cocharacter.Weight.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Basic

/-!
# First cohomology of representations induced from a dynamic parabolic

Let `l` be a cocharacter of an affine group `G` over a field `k` whose dynamic Levi subgroup `Z(l)`
is linearly reductive. This file shows that `H¹(G, –)` vanishes on the representations induced from
the dynamic parabolic `P(l)`, under conditions on the weights of `l`, and on their tensor products.

The main example is a split reductive group `G` over a field of any characteristic with a
cocharacter `l` which is negative on the positive roots. Then `P(l)` is the Borel subgroup `B⁻`
opposite to the positive one, its Levi subgroup is a split maximal torus, and for a character `χ`
of `B⁻` the representation

`∇(χ) = Ind_{B⁻}^G χ = {F ∈ O(G) | F(b g) = χ(b) F(g)}`

is the costandard module. For `l = -2ρ^∨`, a representative of the longest element of the Weyl group
conjugates `l` to its opposite `t ↦ l(t⁻¹)`. In this situation the results are `H¹(G, ∇(χ)) = 0`
and `H¹(G, ∇(χ) ⊗ ∇(ψ)) = 0` for all characters `χ` and `ψ`. They hold in every characteristic and
their proof does not use the vanishing of the higher derived functors of induction.

## Proof

Since `H¹` of an induced representation embeds into `H¹` of the inducing one
(`BialgHom.isZero_cohomology_one_tensor_induced`), it is enough that `H¹(P(l), X ⊗ χ) = 0`. This
holds if `l` has no positive weight on `X ⊗ χ`
(`BialgHom.isZero_cohomology_succ_parabolic_of_weightFiltration_one_eq_bot`). Let `n` and `m` be the
weights of `l` on `χ` and `ψ`. All weights of `∇(χ)` are at least `n`, so by the symmetry under the
longest element they are at most `-n`. Hence those of `∇(χ) ⊗ ψ` are at most `m - n`, which is not
positive if `m ≤ n`. Otherwise exchange `χ` and `ψ`.

## Main results

* `BialgHom.isZero_cohomology_one_tensor_induced_parabolic`: `H¹(G, X ⊗ Ind V) = 0` if the weights
  of `l` on `X` and `V` are at most `a` and `-a`.
*
  `BialgHom.isZero_cohomology_one_tensor_leftWeightSubcomodule_parabolic_of_weightFiltration_eq_bot`:
  `H¹(G, X ⊗ ∇(χ)) = 0` if the weights of `l` on `X` are at most `-n`, for `n` the weight of `χ`.
* `BialgHom.isZero_cohomology_one_leftWeightSubcomodule_parabolic`: `H¹(G, ∇(χ)) = 0` if the weight
  of `l` on `χ` is not positive.
* `BialgHom.isZero_cohomology_one_leftWeightSubcomodule_parabolic_of_conjCocharacter`: the same for
  every character `χ` if a rational point conjugates `l` to its opposite.
* `BialgHom.isZero_cohomology_one_tensor_leftWeightSubcomodule_parabolic`:
  `H¹(G, ∇(χ) ⊗ ∇(ψ)) = 0` under the same condition.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Proposition II.4.13, which treats
  all degrees for a split reductive group.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.Cocharacter TauCeti.Comodule
  TauCeti.Comodule.Cohomology
open scoped TensorProduct

universe u w

namespace BialgHom

attribute [local instance] Comodule.tensor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  (l : H →ₐc[k] LaurentPolynomial k)
  (hL : Coalgebra.IsLinearlyReductive.{u, u, u} k (H ⧸ (leviDefiningHopfIdeal l).toIdeal))
include hL

/-- Suppose that `Z(l)` is linearly reductive. If `l` has no positive weight on a representation `V`
of `P(l)`, then `H¹(G, Ind V) = 0`. -/
theorem isZero_cohomology_one_induced_parabolic
    (V : ComoduleCat.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal))
    (hV : l.parabolicCocharacter.weightFiltration V 1 = ⊥) :
    IsZero (cohomology.{u, u, max u w} k H ((ComoduleCat.inducedFunctor
      (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom).obj V)
      1) :=
  isZero_cohomology_one_induced.{u, u, u, w} _ V
    (l.isZero_cohomology_succ_parabolic_of_weightFiltration_one_eq_bot.{u, w} hL V hV 0)

/-- Suppose that `Z(l)` is linearly reductive. Let `X` be a representation of `G` on which every
weight of `l` is at most `a`, and `V` a representation of `P(l)` on which every weight is at most
`-a`. Then `H¹(G, X ⊗ Ind V) = 0`. -/
theorem isZero_cohomology_one_tensor_induced_parabolic
    (X : ComoduleCat.{u, u, max u w} k H)
    (V : ComoduleCat.{u, u, max u w} k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) {a : ℤ}
    (hX : l.weightFiltration X (a + 1) = ⊥)
    (hV : l.parabolicCocharacter.weightFiltration V (-a + 1) = ⊥) :
    IsZero (cohomology.{u, u, max u w} k H ((ComoduleCat.tensorLeftFunctor X).obj
      ((ComoduleCat.inducedFunctor (Bialgebra.Quotient.mkBialgHom
        (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom).obj V)) 1) := by
  refine isZero_cohomology_one_tensor_induced.{u, u, u, w} _ X V
    (l.isZero_cohomology_succ_parabolic_of_weightFiltration_one_eq_bot.{u, w} hL _ ?_ 0)
  have hX' : l.parabolicCocharacter.weightFiltration ((ComoduleCat.corestrict
      (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom).obj X)
      (a + 1) = ⊥ := by
    refine (l.parabolicCocharacter.weightFiltration_corestrict (M := X) _ _).trans ?_
    rw [parabolicCocharacter_comp_mkBialgHom]
    exact hX
  have h := l.parabolicCocharacter.weightFiltration_tensor_eq_bot hX' hV
  rwa [add_neg_cancel_left] at h

/-- Suppose that `Z(l)` is linearly reductive. Let `χ` be a character of `P(l)` of weight `n` for
`l`. If every weight of `l` on a representation `X` of `G` is at most `-n`, then
`H¹(G, X ⊗ Ind_{P(l)}^G χ) = 0`. -/
theorem isZero_cohomology_one_tensor_leftWeightSubcomodule_parabolic_of_weightFiltration_eq_bot
    (X : ComoduleCat.{u, u, u} k H)
    {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)} {n : ℤ}
    (hχ : l.parabolicCocharacter χ = LaurentPolynomial.T n)
    (hX : l.weightFiltration X (-n + 1) = ⊥) :
    IsZero ((cohomologyFunctor.{u, u, u} k H 1).obj ((ComoduleCat.tensorLeftFunctor X).obj
      (.of k H (χ.leftWeightSubcomodule (Bialgebra.Quotient.mkBialgHom
        (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom)))) := by
  let : Comodule k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) k := groupLike χ
  refine (l.isZero_cohomology_one_tensor_induced_parabolic.{u, u} hL X (.of k _ k) hX ?_).of_iso
    ((cohomologyFunctor.{u, u, u} k H 1).mapIso ((ComoduleCat.tensorLeftFunctor X).mapIso
      (inducedFunctorObjGroupLikeIso.{u, u, u} _ χ).symm))
  exact (l.parabolicCocharacter.weightFiltration_groupLike k χ hχ _).trans
    (ite_eq_right (by omega))

/-- **First cohomology of an induced representation.** Suppose that `Z(l)` is linearly reductive.
Let `χ` be a character of `P(l)` whose weight `n` for `l` is not positive. Then
`H¹(G, Ind_{P(l)}^G χ) = 0`. -/
theorem isZero_cohomology_one_leftWeightSubcomodule_parabolic
    {χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)} {n : ℤ}
    (hχ : l.parabolicCocharacter χ = LaurentPolynomial.T n) (hn : n ≤ 0) :
    IsZero ((cohomologyFunctor.{u, u, u} k H 1).obj (.of k H (χ.leftWeightSubcomodule
      (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom))) := by
  let : Comodule k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal) k := groupLike χ
  refine (l.isZero_cohomology_one_induced_parabolic.{u, u} hL (.of k _ k) ?_).of_iso
    ((cohomologyFunctor.{u, u, u} k H 1).mapIso (inducedFunctorObjGroupLikeIso.{u, u, u} _ χ).symm)
  exact (l.parabolicCocharacter.weightFiltration_groupLike k χ hχ _).trans
    (ite_eq_right (by omega))

section Reversal

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] {g : WithConv (H →ₐ[k] k)}
  (hg : l.conjCocharacter g = l.oppositeCocharacter)
include hg

/-- **First cohomology of an induced representation, for every character.** Let `G` be smooth and
connected over a field, let `Z(l)` be linearly reductive, and suppose that a rational point of `G`
conjugates `l` to its opposite. Then `H¹(G, Ind_{P(l)}^G χ) = 0` for every character `χ` of
`P(l)`. -/
theorem isZero_cohomology_one_leftWeightSubcomodule_parabolic_of_conjCocharacter
    (χ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    IsZero ((cohomologyFunctor.{u, u, u} k H 1).obj (.of k H (χ.leftWeightSubcomodule
      (Bialgebra.Quotient.mkBialgHom (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom))) := by
  obtain ⟨n, hn⟩ := LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.mp
    (χ.isGroupLikeElem_val.map l.parabolicCocharacter)
  have hχ := hn.symm
  rcases le_or_gt n 0 with hn | hn
  · exact l.isZero_cohomology_one_leftWeightSubcomodule_parabolic hL hχ hn
  -- If `n` is positive, then every weight is at least `n` and at most `-n`, so `Ind χ` is zero.
  · have htop := l.weightFiltration_leftWeightSubcomodule_parabolic_eq_top hχ
    have hbot := l.weightFiltration_eq_bot_of_conjCocharacter_eq_oppositeCocharacter hg htop
      (b := n) (by omega)
    have : Subsingleton (χ.leftWeightSubcomodule (Bialgebra.Quotient.mkBialgHom
        (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom) :=
      (Submodule.subsingleton_iff k).mp (subsingleton_of_bot_eq_top (hbot.symm.trans htop))
    exact (cohomologyFunctor.{u, u, u} k H 1).map_isZero (ComoduleCat.isZero_of_subsingleton _ _ _)

/-- **First cohomology of a tensor product of induced representations.** Let `G` be smooth and
connected over a field, let `Z(l)` be linearly reductive, and suppose that a rational point of `G`
conjugates `l` to its opposite. Then `H¹(G, Ind_{P(l)}^G χ ⊗ Ind_{P(l)}^G ψ) = 0` for all
characters `χ` and `ψ` of `P(l)`. -/
theorem isZero_cohomology_one_tensor_leftWeightSubcomodule_parabolic
    (χ ψ : GroupLike k (H ⧸ (parabolicDefiningHopfIdeal l).toIdeal)) :
    IsZero ((cohomologyFunctor.{u, u, u} k H 1).obj ((ComoduleCat.tensorLeftFunctor
      (.of k H (χ.leftWeightSubcomodule (Bialgebra.Quotient.mkBialgHom
        (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom))).obj
      (.of k H (ψ.leftWeightSubcomodule (Bialgebra.Quotient.mkBialgHom
        (parabolicDefiningHopfIdeal l).toIdeal).toCoalgHom)))) := by
  obtain ⟨n, hχ⟩ := LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.mp
    (χ.isGroupLikeElem_val.map l.parabolicCocharacter)
  obtain ⟨m, hψ⟩ := LaurentPolynomial.isGroupLikeElem_iff_mem_range_T.mp
    (ψ.isGroupLikeElem_val.map l.parabolicCocharacter)
  wlog h : m ≤ n generalizing χ ψ n m
  · exact (this ψ χ m hψ n hχ (le_of_not_ge h)).of_iso ((cohomologyFunctor.{u, u, u} k H 1).mapIso
      (ComoduleCat.tensorLeftFunctorObjComm _ _))
  exact l.isZero_cohomology_one_tensor_leftWeightSubcomodule_parabolic_of_weightFiltration_eq_bot
    hL _ hψ.symm (l.weightFiltration_eq_bot_of_conjCocharacter_eq_oppositeCocharacter hg
      (l.weightFiltration_leftWeightSubcomodule_parabolic_eq_top hχ.symm) (by omega))

end Reversal

end BialgHom
