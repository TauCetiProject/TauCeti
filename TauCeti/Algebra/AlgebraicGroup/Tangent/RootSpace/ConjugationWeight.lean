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
import TauCeti.Algebra.AlgebraicGroup.Tangent.Gauge.Basic
import TauCeti.RingTheory.TensorProduct.MulRight

/-!
# One-parameter subgroups tangent to a weight space

Let `π : H → R[X]` be the coordinate morphism of a homomorphism `D(X) → G = Spec H` from a
diagonalizable group, and let `x : 𝔾ₐ → G` be a homomorphism. Suppose that `D(X)` normalizes `x`
through a character `α`, so that `t · x(a) = x(α(t) a) · t` for all points `t` and `a`
(`BialgHom.HasConjugationWeight`). Then the differential `dx(1)` is a vector of weight `α` for the
adjoint action of `D(X)` on the Lie algebra of `G`
(`BialgHom.HasConjugationWeight.mem_adjointWeightSpace`). Throughout, the cotangent space of `G` at
the identity is assumed to be a finite projective `R`-module, so that the Lie algebra carries the
adjoint representation.

If `R` has no additive torsion (`HasUniqueDiv R`), for instance if `R` is `ℤ` or a `ℚ`-algebra, the
converse holds as well (`BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace`). In the
convolution algebra of linear maps `H → R[X]`, the `n`-th power of `dx(1)` is `n!` times the
coefficient of `aⁿ` in `x(a)`, and conjugation by the universal point of `D(X)` is multiplicative,
so the relation for `n = 1` gives `n!` times the relation for `n`, and `n!` can be cancelled. The
group `G` need not be connected or smooth, `H` itself need not be finitely generated, and the
relation holds for points with values in every commutative algebra.

In characteristic `p` the converse fails: `a ↦ x(a + aᵖ)` has the same differential as `x`.

## Main results

* `BialgHom.HasConjugationWeight.mem_adjointWeightSpace`: if `D(X)` normalizes `x` through `α`, then
  `dx(1)` has weight `α`, over every commutative ring.
* `BialgHom.hasConjugationWeight_iff_mem_adjointWeightSpace`: if `R` has no additive torsion, `D(X)`
  normalizes `x` through `α` exactly when `dx(1)` has weight `α`.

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

/-- Normalization through a character, coefficient by coefficient in the additive parameter. -/
private theorem hasConjugationWeight_iff_coeffConv :
    x.HasConjugationWeight π α ↔ ∀ n, SemiconjBy (toConv π.toAlgHom.toLinearMap)
      (coeffConv X x n) (MonoidAlgebra.single (α ^ n) (1 : R) • coeffConv X x n) := by
  rw [hasConjugationWeight_iff, ← ofConv_injective.eq_iff, ← AlgHom.toLinearMap_injective.eq_iff,
    ← toConv_injective.eq_iff, AlgHom.toLinearMap_convMul, AlgHom.toLinearMap_convMul]
  -- Compare the two sides coefficient by coefficient, on every element of the coordinate algebra.
  have hinj {f g : H →ₗ[R] MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R} :
      f = g ↔ ∀ n a, LinearMap.tensorComponent (coeff R n) (f a) =
        LinearMap.tensorComponent (coeff R n) (g a) :=
    ⟨fun h _ _ ↦ by rw [h], fun h ↦ LinearMap.ext fun a ↦
      tensor_eq_of_forall_tensorComponent_coeff_eq fun n ↦ h n a⟩
  have hmul (n : ℕ) (z : MonoidAlgebra R X ⊗[R] SymmetricAlgebra R R) (s : MonoidAlgebra R X) :
      LinearMap.tensorComponent (coeff R n) (z * s ⊗ₜ[R] 1) =
        LinearMap.tensorComponent (coeff R n) z * s := by
    rw [← LinearMap.rTensor_mulRight_apply, LinearMap.tensorComponent_rTensor,
      LinearMap.mulRight_apply]
  rw [← ofConv_injective.eq_iff, hinj]
  refine forall_congr' fun n ↦ ?_
  rw [SemiconjBy, ← ofConv_injective.eq_iff, LinearMap.ext_iff]
  refine forall_congr' fun a ↦ ?_
  let 𝓡 := Coalgebra.Repr.arbitrary R a
  have hl := 𝓡.convMul_apply (toConv π.toAlgHom.toLinearMap) (coeffConv X x n)
  have hr := 𝓡.convMul_apply
    (MonoidAlgebra.single (α ^ n) (1 : R) • coeffConv X x n) (toConv π.toAlgHom.toLinearMap)
  rw [hl, hr, 𝓡.convMul_apply, 𝓡.convMul_apply, map_sum, map_sum]
  simp only [ofConv_toConv, mapDomain_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
    Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply, hmul,
    tensorComponent_coeff_gaPointsMulEquiv_symm_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, LinearMap.tensorComponent_tmul, coeffConv_apply, ofConv_smul,
    LinearMap.smul_apply, MonoidAlgebra.single_pow, one_pow, smul_eq_mul, coe_toAlgHom,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm]

/-- If `R` has no additive torsion, the relation for the first coefficient implies the relation for
all. -/
private theorem hasConjugationWeight_of_coeffConv_one [HasUniqueDiv R]
    (h : SemiconjBy (toConv π.toAlgHom.toLinearMap) (coeffConv X x 1)
      (MonoidAlgebra.single α (1 : R) • coeffConv X x 1)) : x.HasConjugationWeight π α := by
  refine hasConjugationWeight_iff_coeffConv.mpr fun n ↦ ?_
  have hs := (h.pow_right n).eq
  rw [smul_pow, coeffConv_one_pow, MonoidAlgebra.single_pow, one_pow, mul_smul_comm, smul_comm,
    smul_mul_assoc] at hs
  rw [SemiconjBy]
  -- Cancel `n!` in every coefficient of the values in `R[X]`.
  refine WithConv.ext <| LinearMap.ext fun a ↦ MonoidAlgebra.ext <| Finsupp.ext fun χ ↦
    nsmul_right_injective n.factorial_ne_zero ?_
  simpa only [ofConv_smul, LinearMap.smul_apply, MonoidAlgebra.coeff_smul, smul_apply]
    using congr((($hs).ofConv a).coeff χ)

variable [Module.Finite R (Bialgebra.CotangentSpace R H)]
  [Module.Projective R (Bialgebra.CotangentSpace R H)]

/-- The relation for the first coefficient in the additive parameter says that `dx(1)` has weight
`α`. -/
private theorem coeffConv_one_iff_mem_adjointWeightSpace :
    SemiconjBy (toConv π.toAlgHom.toLinearMap) (coeffConv X x 1)
        (MonoidAlgebra.single α (1 : R) • coeffConv X x 1) ↔
      (Derivation.cotangentLinearEquiv (B := R)).symm
          (derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)) ∈
        Derivation.adjointWeightSpace π α := by
  rw [π.mem_adjointWeightSpace_iff_adDerivation, LinearEquiv.apply_symm_apply,
    Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm,
    ← Derivation.toConv_algEquivSelf_comp_injective.eq_iff,
    Derivation.toConv_algEquivSelf_comp_adDerivation]
  set S := MonoidAlgebra R X
  set D := Derivation.mapValue (Algebra.ofId R S)
    (derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)) with hD
  have hDa (a : H) : Bialgebra.CounitAlgebra.algEquivSelf R H S (D a) =
      algebraMap R S (coeff R 1 (x a)) := by
    rw [hD, Derivation.mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map,
      algEquivSelf_derivationComp_apply, algEquivSelf_gaTangentLinearEquiv_symm_apply, smul_eq_mul,
      mul_one, Algebra.ofId_apply, coe_toAlgHom]
  have h1 : toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H S).toLinearMap ∘ₗ
      (D : H →ₗ[R] Bialgebra.CounitAlgebra R H S)) = coeffConv X x 1 :=
    WithConv.ext <| LinearMap.ext fun a ↦ (hDa a).trans (coeffConv_apply 1 a).symm
  have h2 : toConv ((Bialgebra.CounitAlgebra.algEquivSelf R H S).toLinearMap ∘ₗ
      ((MonoidAlgebra.single α (1 : R) • D : Derivation R H (Bialgebra.CounitAlgebra R H S)) :
        H →ₗ[R] Bialgebra.CounitAlgebra R H S)) =
      MonoidAlgebra.single α (1 : R) • coeffConv X x 1 := by
    rw [← h1]
    exact WithConv.ext <| LinearMap.ext fun a ↦ algEquivSelf_derivation_smul_apply _ D a
  rw [h1, h2, SemiconjBy]
  constructor
  · intro h
    rw [ofConv_toConv, h, mul_assoc]
    simpa using congrArg (MonoidAlgebra.single α (1 : R) • coeffConv X x 1 * ·)
      (WithConv.algHom_toConv_mul_toConv_inv (toConv π.toAlgHom))
  · intro h
    rw [← h, mul_assoc]
    simpa using (congrArg (toConv π.toAlgHom.toLinearMap * coeffConv X x 1 * ·)
      (WithConv.algHom_toConv_inv_mul_toConv (toConv π.toAlgHom))).symm

/-- **Normalization through a character determines the weight of the differential.** If a
homomorphism `D(X) → G` normalizes a homomorphism `x : 𝔾ₐ → G` through the character `α`, then the
tangent vector `dx(1)` has weight `α` under the adjoint action of `D(X)`. This holds over every
commutative ring, if the cotangent space of `G` at the identity is a finite projective module. -/
theorem HasConjugationWeight.mem_adjointWeightSpace (h : x.HasConjugationWeight π α) :
    (Derivation.cotangentLinearEquiv (B := R)).symm
        (derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)) ∈
      Derivation.adjointWeightSpace π α :=
  coeffConv_one_iff_mem_adjointWeightSpace.mp <| by
    simpa using hasConjugationWeight_iff_coeffConv.mp h 1

/-- **Normalization through a character is a condition on the differential.** Let `R` be a
commutative ring without additive torsion, for instance a domain of characteristic zero, and assume
that the cotangent space of `G` at the identity is a finite projective `R`-module. Then a
homomorphism `D(X) → G` normalizes a homomorphism `x : 𝔾ₐ → G` through the character `α` exactly
when the tangent vector `dx(1)` has weight `α` under the adjoint action of `D(X)`. For a
`ℚ`-algebra `R` the hypothesis is `HasUniqueDiv.of_module_rat`. -/
theorem hasConjugationWeight_iff_mem_adjointWeightSpace [HasUniqueDiv R] :
    x.HasConjugationWeight π α ↔
      (Derivation.cotangentLinearEquiv (B := R)).symm
          (derivationComp (B := R) x ((gaTangentLinearEquiv (R := R) (B := R)).symm 1)) ∈
        Derivation.adjointWeightSpace π α :=
  ⟨HasConjugationWeight.mem_adjointWeightSpace, fun h ↦ hasConjugationWeight_of_coeffConv_one
    (coeffConv_one_iff_mem_adjointWeightSpace.mpr h)⟩

end BialgHom
