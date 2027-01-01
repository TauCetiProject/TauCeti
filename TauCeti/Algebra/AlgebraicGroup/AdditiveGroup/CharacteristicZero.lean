/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Distribution
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Exponential
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Values
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# Homomorphisms from the additive group in characteristic zero

Let `G` be an affine group over a field of characteristic zero. A homomorphism `x : 𝔾ₐ → G` is
determined by its tangent vector, the image of the unit tangent vector of `𝔾ₐ` under the
differential of `x` (`BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one`). Conversely,
let a diagonalizable group act on `G`, and let `α` be a character of it that has infinite order at
some rational point. Then a vector `X` of `Lie G` of weight `α` acts locally nilpotently on the
coordinate ring, so it is the tangent vector of the homomorphism `x(a) = exp(a X)`.

A nontrivial homomorphism `x : 𝔾ₐ → G` is a closed immersion. Indeed, let `f = a ∘ x` be a
nonconstant polynomial, of degree `d + 1`. The functions `a' ∘ x` are stable under the divided
derivatives, and the divided derivative of `f` of order `d` is a polynomial of degree one.

In characteristic `p` a homomorphism `𝔾ₐ → G` is in general not determined by its tangent vector,
and a nontrivial one need not be a closed immersion: the Frobenius endomorphism of `𝔾ₐ` is
nontrivial with differential zero, and its kernel is not trivial.

## Main results

* `BialgHom.surjective_of_ne_unitBialgHom_comp_counitBialgHom`: a nontrivial homomorphism
  `𝔾ₐ → G` is a closed immersion, over a field of characteristic zero.
* `BialgHom.existsUnique_hasConjugationWeight`: over a field of characteristic zero, a vector of
  `Lie G` of weight `α` for a diagonalizable group is the tangent vector of a unique homomorphism
  `𝔾ₐ → G` of weight `α`, if `α` has infinite order at some rational point.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.7.8 (the distributions of
  `𝔾ₐ`).
* J. S. Milne, *Algebraic Groups* (2017), Chapter 14.
-/

public section

open SymmetricAlgebra TauCeti TauCeti.AdditiveGroup WithConv

namespace BialgHom

section Field

variable {k H : Type*} [Field k] [CharZero k]

/-- If some function on `G` restricts to a nonconstant polynomial along a homomorphism
`x : 𝔾ₐ → G`, then `x` is a closed immersion, over a field of characteristic zero. -/
theorem surjective_of_coeff_ne_zero [Semiring H] [Bialgebra k H]
    (x : H →ₐc[k] SymmetricAlgebra k k) {n : ℕ} (hn : n ≠ 0) {a : H} (ha : coeff k n (x a) ≠ 0) :
    Function.Surjective x := by
  have hn' : (equivPolynomial (x a)).natDegree ≠ 0 := fun h ↦
    (Polynomial.le_natDegree_of_ne_zero ((coeff_equivPolynomial k n _).trans_ne ha)).not_gt
      (h ▸ hn.bot_lt)
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hn'
  -- The divided derivative of order `d` of the polynomial `a ∘ x` of degree `d + 1` is linear.
  obtain ⟨b, hb⟩ := x.exists_equivPolynomial_eq_hasseDeriv a d
  have hdeg : (equivPolynomial (x b)).natDegree = 1 := by
    rw [hb, Polynomial.natDegree_hasseDeriv]
    omega
  obtain ⟨c, hc, e, he⟩ := Polynomial.natDegree_eq_one.mp hdeg
  have hx : x b = c • ι k k 1 + algebraMap k _ e := by
    refine equivPolynomial.injective (he.symm.trans ?_)
    simp [Polynomial.smul_eq_C_mul]
  refine x.toAlgHom.surjective_of_ι_one_mem_range ?_
  have h : c • ι k k 1 ∈ x.toAlgHom.range :=
    eq_sub_of_add_eq hx.symm ▸ sub_mem ⟨b, rfl⟩ (algebraMap_mem _ _)
  simpa [hc] using Subalgebra.smul_mem _ h c⁻¹

/-- **A nontrivial homomorphism from `𝔾ₐ` is a closed immersion** over a field of characteristic
zero. -/
theorem surjective_of_ne_unitBialgHom_comp_counitBialgHom [Semiring H] [Bialgebra k H]
    {x : H →ₐc[k] SymmetricAlgebra k k}
    (hx : x ≠ (Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)) :
    Function.Surjective x := by
  simp only [ne_eq, eq_unitBialgHom_comp_counitBialgHom_iff_coeff_eq_zero, not_forall] at hx
  obtain ⟨n, hn, a, ha⟩ := hx
  exact x.surjective_of_coeff_ne_zero hn ha

/-- A homomorphism from `𝔾ₐ` with a nonzero tangent vector is a closed immersion over a field of
characteristic zero. -/
theorem surjective_of_derivationComp_ne_zero [CommSemiring H] [Bialgebra k H]
    {x : H →ₐc[k] SymmetricAlgebra k k}
    (hx : derivationComp (B := k) x (gaTangentLinearEquiv.symm 1) ≠ 0) :
    Function.Surjective x := by
  refine surjective_of_ne_unitBialgHom_comp_counitBialgHom fun h ↦ hx ?_
  rw [h, derivationComp_unitBialgHom_comp_counitBialgHom, LinearMap.zero_apply]

/-- **Integration of weight vectors.** Let `G` be an affine group with finite-dimensional cotangent
space over a field of characteristic zero, and let `D(M) → G` be a homomorphism from a
diagonalizable group. Let `α` be a character whose value at some rational point `χ` of `D(M)` has
infinite order. Then a vector `X` of `Lie G` of weight `α` is the tangent vector of exactly one
homomorphism `x : 𝔾ₐ → G` of weight `α`, namely `x(a) = exp(a X)`. -/
theorem existsUnique_hasConjugationWeight [CommRing H] [HopfAlgebra k H]
    [Module.Finite k (Bialgebra.CotangentSpace k H)] {M : Type*} [CommGroup M]
    {π : H →ₐc[k] MonoidAlgebra k M} {α : M} (χ : M →* kˣ) (hχ : ¬IsOfFinOrder (χ α))
    {X : Derivation k H (Bialgebra.CounitAlgebra k H k)}
    (hX : Derivation.cotangentLinearEquiv.symm X ∈ Derivation.adjointWeightSpace π α) :
    ∃! x : H →ₐc[k] SymmetricAlgebra k k, x.HasConjugationWeight π α ∧
      derivationComp (B := k) x (gaTangentLinearEquiv.symm 1) = X := by
  have hAd := Derivation.adDerivation_mapDomain_eq_smul_of_mem_adjointWeightSpace π
    (toConv (DiagonalizableGroup.point χ)) hX
  rw [ofConv_toConv, DiagonalizableGroup.point_single_one] at hAd
  let : Algebra ℚ H := ((algebraMap k H).comp (algebraMap ℚ k)).toAlgebra
  have hx := Bialgebra.derivationComp_expPointBialgHom X
    (Derivation.exists_iterate_leftInvariantDerivation_eq_zero_of_adDerivation_eq_smul
      (Units.isOfFinOrder_val.not.mpr hχ) hAd)
  exact ⟨_, ⟨hasConjugationWeight_iff_mem_adjointWeightSpace.mpr (hx.symm ▸ hX), hx⟩, fun y hy ↦
    eq_iff_derivationComp_gaTangentLinearEquiv_symm_one.mpr (hy.2.trans hx.symm)⟩

end Field

end BialgHom
