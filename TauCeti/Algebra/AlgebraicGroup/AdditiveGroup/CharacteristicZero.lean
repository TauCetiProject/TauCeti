/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Differential
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Distribution
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.AdjointWeight
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Unipotent
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs
import TauCeti.Algebra.AlgebraicGroup.OneParameter.Exponential
import TauCeti.Algebra.AlgebraicGroup.Representation.Tangent
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Convolution
import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace.Values
import TauCeti.LinearAlgebra.SymmetricAlgebra.RankOne

/-!
# Homomorphisms from the additive group in characteristic zero

Let `G` be an affine group over a commutative ring `R` with coordinate Hopf algebra `H`, and let
`x : 𝔾ₐ → G` be a homomorphism. Write `γₙ ∘ x` for the functional on `H` which sends a function `a`
to the coefficient of degree `n` of `a ∘ x`. In the convolution algebra of `H` one has
`n! (γₙ ∘ x) = (γ₁ ∘ x) ^ n`, and `γ₁ ∘ x` is the differential of `x` at the unit tangent vector of
`𝔾ₐ`. So if the additive group of `R` has no torsion, then `x` is determined by this tangent vector,
and properties of `x` can be read off from it. This file does so for the action of a diagonalizable
group on `x`: if the tangent vector has weight `α`, then `t x(a) t⁻¹ = x(α(t) a)`.

Over a field of characteristic zero, a nontrivial homomorphism `x : 𝔾ₐ → G` is a closed immersion.
Indeed, let `f = a ∘ x` be a nonconstant polynomial, of degree `d + 1`. The functions `a' ∘ x` are
stable under the divided derivatives, and the divided derivative of `f` of order `d` is a
polynomial of degree one.

Both statements fail in characteristic `p`: the Frobenius endomorphism of `𝔾ₐ` is nontrivial with
differential zero, and its kernel is not trivial.

## Main results

* `BialgHom.eq_iff_derivationComp_gaTangentLinearEquiv_symm_one`: a homomorphism `𝔾ₐ → G` is
  determined by its tangent vector, over a base ring without additive torsion.
* `BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace`: a diagonalizable group acts on
  `x : 𝔾ₐ → G` through the character `α` exactly when the tangent vector of `x` has weight `α`.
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

section Semiring

variable {R H : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H]

/-- A homomorphism `𝔾ₐ → G` is determined by its linear coefficient, if the additive group of the
base ring has no torsion. -/
theorem eq_iff_forall_coeff_one_eq [HasUniqueDiv R] {x y : H →ₐc[R] SymmetricAlgebra R R} :
    x = y ↔ ∀ a, coeff R 1 (x a) = coeff R 1 (y a) := by
  refine ⟨fun h a ↦ h ▸ rfl, fun h ↦ BialgHom.ext fun a ↦ (monomialBasis R).ext_elem fun n ↦ ?_⟩
  have h₁ : x.toCoalgHom.convPrecomp (toConv (coeff R 1)) =
      y.toCoalgHom.convPrecomp (toConv (coeff R 1)) := by
    ext a
    simpa using h a
  have h₂ := x.factorial_smul_convPrecomp_coeff n
  rw [h₁, ← y.factorial_smul_convPrecomp_coeff n] at h₂
  have h₃ := congrArg (fun z ↦ z.ofConv a) h₂
  simp only [ofConv_smul, LinearMap.smul_apply] at h₃
  simpa [coeff_eq_coord] using nsmul_right_injective n.factorial_ne_zero h₃

end Semiring

section Tangent

variable {R H : Type*} [CommRing R] [HasUniqueDiv R] [CommRing H]

/-- **A homomorphism from `𝔾ₐ` is determined by its tangent vector**, the image of the unit tangent
vector of `𝔾ₐ`, if the additive group of the base ring has no torsion. -/
theorem eq_iff_derivationComp_gaTangentLinearEquiv_symm_one [Bialgebra R H]
    {x y : H →ₐc[R] SymmetricAlgebra R R} :
    x = y ↔ derivationComp (B := R) x (gaTangentLinearEquiv.symm 1) =
      derivationComp (B := R) y (gaTangentLinearEquiv.symm 1) := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ eq_iff_forall_coeff_one_eq.mpr fun a ↦ ?_⟩
  rw [← cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap, h,
    cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap]

/-- **The weight of a homomorphism from `𝔾ₐ` is the weight of its tangent vector**, if the additive
group of the base ring has no torsion. Let `D(X) → G` be a homomorphism from a diagonalizable
group. Then `t x(a) t⁻¹ = x(α(t) a)` for the points `t` of `D(X)` and `a` of `𝔾ₐ` exactly when the
image of the unit tangent vector of `𝔾ₐ` under the differential of `x` has weight `α`. -/
theorem hasConjugationWeight_iff_mem_adjointWeightSpace {X : Type*} [HopfAlgebra R H] [CommGroup X]
    [Module.Finite R (Bialgebra.CotangentSpace R H)]
    [Module.Projective R (Bialgebra.CotangentSpace R H)]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X} :
    x.HasConjugationWeight π α ↔ Derivation.cotangentLinearEquiv.symm
      (derivationComp (B := R) x (gaTangentLinearEquiv.symm 1)) ∈
        Derivation.adjointWeightSpace π α := by
  set D := Derivation.cotangentLinearEquiv.symm
    (derivationComp (B := R) x (gaTangentLinearEquiv.symm 1))
  have hD : toConv (D ∘ₗ Bialgebra.cotangentMap R H) =
      x.toCoalgHom.convPrecomp (toConv (coeff R 1)) := by
    ext a
    simp [D]
  refine ⟨fun h ↦ pow_one α ▸ h.mem_adjointWeightSpace_pow
    (cotangentLinearEquiv_symm_derivationComp_apply_cotangentMap x), fun h ↦ ?_⟩
  rw [π.mem_adjointWeightSpace_iff_forall_convPrecomp, hD] at h
  -- Iterate the commutation relation of `γ₁ ∘ x`, and divide by `n!`.
  have hpow (n : ℕ) (φ : MonoidAlgebra R X →ₗ[R] R) :
      π.toCoalgHom.convPrecomp (toConv φ) * x.toCoalgHom.convPrecomp (toConv (coeff R 1)) ^ n =
        x.toCoalgHom.convPrecomp (toConv (coeff R 1)) ^ n * π.toCoalgHom.convPrecomp
          (toConv (φ ∘ₗ LinearMap.mulLeft R (MonoidAlgebra.single (α ^ n) (1 : R)))) := by
    induction n generalizing φ with
    | zero => simp [← MonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, h, mul_assoc, ih, ← mul_assoc, LinearMap.comp_assoc,
        ← LinearMap.mulLeft_mul, MonoidAlgebra.single_mul_single, one_mul, ← pow_succ', ← pow_succ']
  refine hasConjugationWeight_iff_forall_convPrecomp_coeff.mpr fun φ n ↦ ?_
  have hn := hpow n φ
  rw [← factorial_smul_convPrecomp_coeff, mul_smul_comm, smul_mul_assoc] at hn
  refine ofConv_injective (LinearMap.ext fun a ↦ ?_)
  have ha := congrArg (fun z ↦ z.ofConv a) hn
  simp only [ofConv_smul, LinearMap.smul_apply] at ha
  exact nsmul_right_injective n.factorial_ne_zero ha

end Tangent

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
  -- The `d`-th divided derivative `p` of the polynomial `a ∘ x` of degree `d + 1` is linear.
  obtain ⟨b, hb⟩ := x.exists_coeff_eq_choose_smul a d
  have hp (m : ℕ) : (equivPolynomial (x b)).coeff m =
      (m + d).choose m • (equivPolynomial (x a)).coeff (m + d) := by
    simp only [coeff_equivPolynomial, hb]
  have h₁ : coeff k 1 (x b) ≠ 0 := by
    rw [← coeff_equivPolynomial, hp, add_comm 1 d, Nat.choose_one_right, nsmul_eq_mul,
      ← Nat.succ_eq_add_one, ← hd]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn')
      (Polynomial.leadingCoeff_ne_zero.mpr fun h ↦ hn' (by simp [h]))
  have hx : x b = coeff k 1 (x b) • ι k k 1 + algebraMap k _ (coeff k 0 (x b)) := by
    refine equivPolynomial.injective ((Polynomial.eq_X_add_C_of_natDegree_le_one
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_)).trans ?_)
    · rw [hp, Polynomial.coeff_eq_zero_of_natDegree_lt (by lia), smul_zero]
    · simp [coeff_equivPolynomial, Polynomial.smul_eq_C_mul]
  refine x.toAlgHom.surjective_of_ι_one_mem_range ?_
  have h : coeff k 1 (x b) • ι k k 1 ∈ x.toAlgHom.range :=
    eq_sub_of_add_eq hx.symm ▸ sub_mem ⟨b, rfl⟩ (algebraMap_mem _ _)
  simpa [h₁] using Subalgebra.smul_mem _ h (coeff k 1 (x b))⁻¹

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
theorem surjective_of_derivationComp_ne_zero [CommRing H] [Bialgebra k H]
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
  have hAd := Derivation.adDerivation_mapDomain_of_mem_adjointWeightSpace π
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
