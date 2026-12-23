/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Tangent.RootSpace
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Distribution

/-!
# One-parameter subgroups tangent to a weight space

Let `π : H → R[X]` be the coordinate morphism of a homomorphism `D(X) → G = Spec H` from a
diagonalizable group, and let `x : 𝔾ₐ → G` be a homomorphism. Suppose that `D(X)` normalizes `x`
through a character `α`, so that `t · x(a) = x(α(t) a) · t` for all points `t` and `a`
(`BialgHom.HasConjugationWeight`). Then the differential `dx(1)` is a vector of weight `α` for the
adjoint action of `D(X)` on the Lie algebra of `G`.

Over a commutative `ℚ`-algebra the converse holds as well
(`BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace`). In the convolution algebra of linear
maps `H → R[X]`, the coefficient of `aⁿ` in `x(a)` is `dx(1)ⁿ / n!`, and conjugation by the
universal point of `D(X)` is multiplicative, so the relation for `n = 1` gives the relation for
every `n`. No connectedness, smoothness or finite generation is used, and the relation holds for
points with values in every commutative algebra.

In characteristic `p` the converse fails: `a ↦ x(a + aᵖ)` has the same differential as `x`.

## Main results

* `Derivation.mem_adjointWeightSpace_iff_adDerivation`: a tangent vector has weight `α` exactly
  when the universal point of `D(X)` multiplies it by `α` under the adjoint action.
* `Derivation.cotangentLinearEquiv_symm_derivationComp_mem_adjointWeightSpace_one`: tangent vectors
  that come from `D(X)` have weight zero.
* `BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace`: over a `ℚ`-algebra, `D(X)` normalizes
  `x` through `α` exactly when `dx(1)` has weight `α`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), I.7.8 and II.1.2.
* J. S. Milne, *Algebraic Groups* (2017), §21.b.
-/

public section

open TauCeti TauCeti.AdditiveGroup WithConv
open scoped TensorProduct

attribute [local instance] Derivation.adjointComodule

universe u v w

variable {R : Type u} {H : Type v} {X : Type w} [CommRing R] [CommRing H] [HopfAlgebra R H]
  [CommGroup X]

namespace Derivation

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **Weight vectors through the universal point.** A tangent vector of `G` has weight `α` under
`D(X) → G` exactly when the adjoint action of the universal point of `D(X)`, whose values lie in
`R[X]`, multiplies it by `α`. -/
theorem mem_adjointWeightSpace_iff_adDerivation (π : H →ₐc[R] MonoidAlgebra R X) (α : X)
    (x : Module.Dual R (Bialgebra.CotangentSpace R H)) :
    x ∈ adjointWeightSpace π α ↔
      adDerivation (MonoidAlgebra R X)
          (pointInCounitAlgebra (MonoidAlgebra R X) (toConv π.toAlgHom))
          (mapValue (Algebra.ofId R (MonoidAlgebra R X)) (cotangentLinearEquiv (B := R) x)) =
        MonoidAlgebra.single α (1 : R) •
          mapValue (Algebra.ofId R (MonoidAlgebra R X)) (cotangentLinearEquiv (B := R) x) := by
  rw [adjointWeightSpace_eq_weightSpace, DiagonalizableGroup.mem_weightSpace_iff_endOfPoint,
    ← (tangentScalarExtensionEquiv (R := R) (A := H)
      (B := MonoidAlgebra R X)).injective.eq_iff,
    tangentScalarExtensionEquiv_adjointComodule_endOfPoint (CommAlgCat.of R (MonoidAlgebra R X))
      (toConv π.toAlgHom),
    tangentScalarExtensionEquiv_tmul, tangentScalarExtensionEquiv_tmul, one_smul]

/-- A tangent vector of `G` that comes from a diagonalizable group `D(X) → G` has weight zero
under `D(X)`, because `D(X)` is commutative. -/
theorem cotangentLinearEquiv_symm_derivationComp_mem_adjointWeightSpace_one
    (π : H →ₐc[R] MonoidAlgebra R X)
    (d : Derivation R (MonoidAlgebra R X) (Bialgebra.CounitAlgebra R (MonoidAlgebra R X) R)) :
    (cotangentLinearEquiv (B := R)).symm (derivationComp (B := R) π d) ∈
      adjointWeightSpace π 1 := by
  rw [mem_adjointWeightSpace_iff_adDerivation, LinearEquiv.apply_symm_apply,
    ← MonoidAlgebra.one_def, one_smul]
  have hg : pointInCounitAlgebra (MonoidAlgebra R X) (toConv π.toAlgHom) =
      π.mapDomain (A := Bialgebra.CounitAlgebra R H (MonoidAlgebra R X))
        (pointInCounitAlgebra (MonoidAlgebra R X)
          (toConv (AlgHom.id R (MonoidAlgebra R X)))) := by
    refine WithConv.ext (AlgHom.ext fun a ↦ ?_)
    exact (pointInCounitAlgebra_apply _ _ a).trans <|
      (pointInCounitAlgebra_apply _ (toConv (AlgHom.id R (MonoidAlgebra R X))) (π a)).symm.trans
        (BialgHom.mapDomain_apply_apply (A := Bialgebra.CounitAlgebra R H (MonoidAlgebra R X)) π _
          a).symm
  have hd : mapValue (Algebra.ofId R (MonoidAlgebra R X)) (derivationComp (B := R) π d) =
      derivationComp π (mapValue (Algebra.ofId R (MonoidAlgebra R X)) d) := by
    refine Derivation.ext fun a ↦ (Bialgebra.CounitAlgebra.algEquivSelf R H _).injective ?_
    rw [algEquivSelf_derivationComp_apply, mapValue_apply, mapValue_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_map, Bialgebra.CounitAlgebra.algEquivSelf_map,
      algEquivSelf_derivationComp_apply]
  rw [hg, hd]
  exact (derivationComp_adDerivation π _ _).symm.trans
    (congrArg _ (adDerivation_eq_self_of_isCocomm _ _))

end Derivation

namespace BialgHom

variable {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X}

/-- The `n`-th coefficient of a homomorphism `x : 𝔾ₐ → G` in the additive parameter, as an element
of the convolution algebra of linear maps from the coordinate algebra of `G` to `R[X]`. -/
private noncomputable def coeffConv (X : Type w) [CommGroup X] (x : H →ₐc[R] SymmetricAlgebra R R)
    (n : ℕ) : WithConv (H →ₗ[R] MonoidAlgebra R X) :=
  (Algebra.ofId R (MonoidAlgebra R X)).convPostcomp
    (x.toCoalgHom.convPrecomp (toConv (coeff R n)))

private theorem coeffConv_apply (n : ℕ) (a : H) :
    (coeffConv X x n).ofConv a = algebraMap R (MonoidAlgebra R X) (coeff R n (x a)) := by
  simp [coeffConv]

private theorem coeffConv_one_pow (n : ℕ) :
    coeffConv X x 1 ^ n = n.factorial • coeffConv X x n := by
  simp only [coeffConv, ← map_pow, toConv_coeff_one_pow, map_nsmul]

/-- The `n`-th coefficient of a polynomial in the additive parameter with coefficients in `S`. -/
private noncomputable def coeffLeft (S : Type*) [CommRing S] [Algebra R S] (n : ℕ) :
    S ⊗[R] SymmetricAlgebra R R →ₗ[S] S :=
  ((monomialBasis R).baseChange S).coord n

private theorem coeffLeft_tmul {S : Type*} [CommRing S] [Algebra R S] (n : ℕ) (s : S)
    (p : SymmetricAlgebra R R) : coeffLeft S n (s ⊗ₜ[R] p) = s * algebraMap R S (coeff R n p) := by
  rw [coeffLeft, Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul, coeff_eq_coord,
    Module.Basis.coord_apply, Algebra.smul_def, mul_comm]

private theorem coeffLeft_mul_tmul_one {S : Type*} [CommRing S] [Algebra R S] (n : ℕ)
    (z : S ⊗[R] SymmetricAlgebra R R) (s : S) :
    coeffLeft S n (z * s ⊗ₜ[R] 1) = coeffLeft S n z * s := by
  induction z using TensorProduct.inductionOn with
  | add y z hy hz => rw [add_mul, map_add, hy, hz, map_add, add_mul]
  | tmul t p =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, coeffLeft_tmul, coeffLeft_tmul,
      mul_right_comm]

/-- Rescaling the additive parameter by `s` multiplies the `n`-th coefficient by `s ^ n`. -/
private theorem coeffLeft_gaPointsMulEquiv_symm {S : Type*} [CommRing S] [Algebra R S] (n : ℕ)
    (s : S) (p : SymmetricAlgebra R R) :
    coeffLeft S n (((gaPointsMulEquiv (R := R)).symm
        (Multiplicative.ofAdd (s ⊗ₜ[R] SymmetricAlgebra.ι R R 1))).ofConv p) =
      s ^ n * algebraMap R S (coeff R n p) := by
  set τ := ((gaPointsMulEquiv (R := R)).symm
    (Multiplicative.ofAdd (s ⊗ₜ[R] SymmetricAlgebra.ι R R 1))).ofConv with hτ
  refine DFunLike.congr_fun (f := (coeffLeft S n).restrictScalars R ∘ₗ τ.toLinearMap)
    (g := LinearMap.mulLeft R (s ^ n) ∘ₗ Algebra.linearMap R S ∘ₗ coeff R n)
    ((monomialBasis R).ext fun k ↦ ?_) p
  have hk : τ (SymmetricAlgebra.ι R R 1 ^ k) = (s ^ k) ⊗ₜ[R] (SymmetricAlgebra.ι R R 1 ^ k) := by
    rw [map_pow, hτ, gaPointsMulEquiv_symm_apply_ι, toAdd_ofAdd, Algebra.TensorProduct.tmul_pow]
  rw [monomialBasis_apply]
  -- Both composites are evaluated on the monomial, where `hk` applies.
  suffices h : coeffLeft S n (τ (SymmetricAlgebra.ι R R 1 ^ k)) =
      s ^ n * algebraMap R S (coeff R n (SymmetricAlgebra.ι R R 1 ^ k)) from h
  rw [hk, coeffLeft_tmul, coeff_pow]
  split_ifs with h
  · rw [h]
  · rw [map_zero, mul_zero, mul_zero]

/-- Normalization through a character, coefficient by coefficient in the additive parameter. -/
private theorem hasConjugationWeight_iff_coeffConv :
    x.HasConjugationWeight π α ↔ ∀ n,
      toConv π.toAlgHom.toLinearMap * coeffConv X x n =
        (MonoidAlgebra.single (α ^ n) (1 : R) • coeffConv X x n) *
          toConv π.toAlgHom.toLinearMap := by
  rw [hasConjugationWeight_iff, ← ofConv_injective.eq_iff, ← AlgHom.toLinearMap_injective.eq_iff,
    ← toConv_injective.eq_iff, AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
  -- Compare the two sides coefficient by coefficient, on every element of the coordinate algebra.
  have hinj {f g : H →ₗ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R} :
      f = g ↔ ∀ n a, coeffLeft (MonoidAlgebra R X) n (f a) =
        coeffLeft (MonoidAlgebra R X) n (g a) := by
    rw [LinearMap.ext_iff, forall_comm]
    exact forall_congr' fun a ↦
      ((monomialBasis R).baseChange (MonoidAlgebra R X)).ext_elem_iff
  rw [← ofConv_injective.eq_iff, hinj]
  refine forall_congr' fun n ↦ ?_
  rw [← ofConv_injective.eq_iff, LinearMap.ext_iff]
  refine forall_congr' fun a ↦ ?_
  let 𝓡 := Coalgebra.Repr.arbitrary R a
  have hl := 𝓡.convMul_apply (toConv π.toAlgHom.toLinearMap) (coeffConv X x n)
  have hr := 𝓡.convMul_apply
    (MonoidAlgebra.single (α ^ n) (1 : R) • coeffConv X x n) (toConv π.toAlgHom.toLinearMap)
  rw [hl, hr, 𝓡.convMul_apply, 𝓡.convMul_apply, map_sum, map_sum]
  simp only [ofConv_toConv, mapDomain_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    coeffLeft_mul_tmul_one, coeffLeft_gaPointsMulEquiv_symm, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, coeffLeft_tmul, coeffConv_apply, ofConv_smul, LinearMap.smul_apply,
    MonoidAlgebra.single_pow, one_pow, smul_eq_mul, coe_toAlgHom]

private theorem hasConjugationWeight_iff_coeffConv_one [Algebra ℚ R] :
    x.HasConjugationWeight π α ↔
      toConv π.toAlgHom.toLinearMap * coeffConv X x 1 =
        (MonoidAlgebra.single α (1 : R) • coeffConv X x 1) * toConv π.toAlgHom.toLinearMap := by
  refine ⟨fun h ↦ by simpa using hasConjugationWeight_iff_coeffConv.mp h 1, fun h ↦ ?_⟩
  refine hasConjugationWeight_iff_coeffConv.mpr fun n ↦ ?_
  have hs := (SemiconjBy.pow_right (show SemiconjBy _ _ _ from h) n).eq
  rw [smul_pow, coeffConv_one_pow, MonoidAlgebra.single_pow, one_pow, mul_smul_comm, smul_comm,
    smul_mul_assoc] at hs
  have hu : IsUnit (n.factorial : R) := by
    simpa using (IsUnit.mk0 (n.factorial : ℚ) (by positivity)).map (algebraMap ℚ R)
  rw [← Nat.cast_smul_eq_nsmul R, ← Nat.cast_smul_eq_nsmul R] at hs
  exact hu.smul_left_cancel.mp hs

/-- The unit tangent vector of `𝔾ₐ` is the first coefficient functional. -/
private theorem algEquivSelf_gaTangentLinearEquiv_symm_one (p : SymmetricAlgebra R R) :
    Bialgebra.CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) R
      ((gaTangentLinearEquiv (R := R) (B := R)).symm 1 p) = coeff R 1 p := by
  refine DFunLike.congr_fun
    (f := (Bialgebra.CounitAlgebra.algEquivSelf R (SymmetricAlgebra R R) R).toLinearMap ∘ₗ
      ((gaTangentLinearEquiv (R := R) (B := R)).symm 1).toLinearMap)
    ((monomialBasis R).ext fun k ↦ ?_) p
  rw [monomialBasis_apply, coeff_pow, LinearMap.comp_apply]
  obtain rfl | hk := eq_or_ne k 1
  · have h := gaTangentLinearEquiv_apply ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)
    rw [LinearEquiv.apply_symm_apply] at h
    simpa using h.symm
  · rw [ite_eq_right hk]
    exact (congrArg _ (tangent_ι_pow_eq_zero _ 1 hk)).trans (map_zero _)

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- **Normalization through a character is a condition on the differential.** Over a commutative
`ℚ`-algebra, a homomorphism `D(X) → G` normalizes a homomorphism `x : 𝔾ₐ → G` through the character
`α` exactly when the tangent vector `dx(1)` has weight `α` under the adjoint action of `D(X)`. -/
theorem hasConjugationWeight_iff_mem_adjointWeightSpace [Algebra ℚ R] :
    x.HasConjugationWeight π α ↔
      (Derivation.cotangentLinearEquiv (B := R)).symm
          (derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)) ∈
        Derivation.adjointWeightSpace π α := by
  rw [hasConjugationWeight_iff_coeffConv_one, Derivation.mem_adjointWeightSpace_iff_adDerivation,
    LinearEquiv.apply_symm_apply]
  set S := MonoidAlgebra R X
  set d := derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1) with hd
  set D := Derivation.mapValue (Algebra.ofId R S) d with hD
  set g := Derivation.pointInCounitAlgebra S (toConv π.toAlgHom)
  let E := (Bialgebra.CounitAlgebra.algEquivSelf R H S).toAlgHom.convPostcomp (C := H)
  have hE : Function.Injective E :=
    AlgHom.convPostcomp_injective (Bialgebra.CounitAlgebra.algEquivSelf R H S).injective
  have hinv : toConv (g⁻¹).ofConv.toLinearMap * toConv g.ofConv.toLinearMap = 1 := by
    rw [← AlgHom.toLinearMap_convMul, inv_mul_cancel, AlgHom.toLinearMap_convOne]
  have hEa (f : WithConv (H →ₗ[R] Bialgebra.CounitAlgebra R H S)) (a : H) :
      (E f).ofConv a = Bialgebra.CounitAlgebra.algEquivSelf R H S (f.ofConv a) := rfl
  have h1 : E (toConv g.ofConv.toLinearMap) = toConv π.toAlgHom.toLinearMap :=
    WithConv.ext <| LinearMap.ext fun a ↦ (hEa _ a).trans <|
      (Bialgebra.CounitAlgebra.algEquivSelf_apply R H S _).trans
        (Derivation.pointInCounitAlgebra_apply S _ a)
  have h2 : E (toConv D.toLinearMap) = coeffConv X x 1 := by
    refine WithConv.ext <| LinearMap.ext fun a ↦ (hEa _ a).trans ?_
    rw [coeffConv_apply, ← algEquivSelf_gaTangentLinearEquiv_symm_one, ofConv_toConv,
      Derivation.coeFn_coe, hD, Derivation.mapValue_apply,
      Bialgebra.CounitAlgebra.algEquivSelf_map, hd, algEquivSelf_derivationComp_apply,
      Algebra.ofId_apply, coe_toAlgHom]
  have h3 : E (toConv (MonoidAlgebra.single α (1 : R) • D).toLinearMap) =
      MonoidAlgebra.single α (1 : R) • coeffConv X x 1 := by
    rw [← h2]
    exact WithConv.ext <| LinearMap.ext fun a ↦ (hEa _ a).trans <|
      algEquivSelf_derivation_smul_apply _ D a
  rw [← h1, ← h3, ← h2, ← map_mul, ← map_mul, hE.eq_iff]
  constructor
  · intro h
    have had := Derivation.toConv_coe_adDerivation g D
    rw [h, mul_assoc, WithConv.algHom_toConv_mul_toConv_inv, mul_one] at had
    exact Derivation.ext fun a ↦ LinearMap.congr_fun (toConv_injective had) a
  · intro h
    rw [← h, Derivation.toConv_coe_adDerivation, mul_assoc, mul_assoc, hinv, mul_one]

end BialgHom
