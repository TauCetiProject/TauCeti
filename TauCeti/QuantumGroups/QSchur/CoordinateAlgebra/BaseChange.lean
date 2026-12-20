/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.Homogeneous

/-!
# Base change of Manin's quantized coordinate algebra `O_q(ι)`

For a commutative ring `R`, a unit `q : Rˣ`, a commutative `R`-algebra `S`, and a linearly ordered
type `ι`, this file establishes compatibility of Manin's quantized coordinate algebra
`TauCeti.QuantizedCoordinateAlgebra q ι`, its normally ordered monomial basis, and its degree-`r`
homogeneous components `O_q(ι, r)` with arbitrary base change along `algebraMap R S`.

Let `q' := Units.map (algebraMap R S : R →* S) q`. Using the scalar-tower invariance lemma
`Matrix.isQuantum_unitsMap_iff` together with `Matrix.IsQuantum.map`, the universal properties of
`O_q(ι)` and `O_{q'}(ι)` yield an `S`-algebra equivalence `baseChangeEquiv q S :
S ⊗[R] O_q(ι) ≃ₐ[S] O_{q'}(ι)` sending `s ⊗ₜ x_M` to `s • x_M`. When `ι` is finite, this sends
the base-changed normally ordered monomial basis to the normally ordered monomial basis over `S`,
and restricts in each total degree `r` to the `S`-linear equivalence
`homogeneousBaseChangeEquiv q S ι r : S ⊗[R] O_q(ι, r) ≃ₗ[S] O_{q'}(ι, r)`.

## Main definitions

* `TauCeti.QuantizedCoordinateAlgebra.baseChangeEquiv`: the `S`-algebra equivalence
  `S ⊗[R] O_q(ι) ≃ₐ[S] O_{q'}(ι)`.
* `TauCeti.QuantizedCoordinateAlgebra.homogeneousBaseChangeEquiv`: the `S`-linear equivalence
  `S ⊗[R] O_q(ι, r) ≃ₗ[S] O_{q'}(ι, r)`.

## Main results

* `TauCeti.QuantizedCoordinateAlgebra.baseChangeEquiv_tmul_fundamentalMatrix` and
  `TauCeti.QuantizedCoordinateAlgebra.baseChangeEquiv_symm_fundamentalMatrix`: action on the
  generators `x_(i, j)`.
* `TauCeti.QuantizedCoordinateAlgebra.baseChangeEquiv_tmul_normalMonomial` and
  `TauCeti.QuantizedCoordinateAlgebra.baseChangeEquiv_symm_normalMonomial`: action on the
  normally ordered monomials `x_M`.
* `TauCeti.QuantizedCoordinateAlgebra.map_baseChange_normalMonomialBasis`: compatibility with the
  normally ordered monomial basis.
* `TauCeti.QuantizedCoordinateAlgebra.coe_homogeneousBaseChangeEquiv_tmul`: compatibility between
  `homogeneousBaseChangeEquiv` and `baseChangeEquiv`.

## References

* J. Brundan, *The q-Schur category and polynomial tilting modules for quantum `GL_n`*,
  Pacific J. Math. 336 (2025), 63–112, §3.
-/

public section

open scoped TensorProduct

namespace TauCeti.QuantizedCoordinateAlgebra

section BaseChange

variable {R : Type*} [CommRing R] (q : Rˣ) (S : Type*) [CommRing S] [Algebra R S]
variable {ι : Type*} [LinearOrder ι]

/-- Base change of `O_q(ι)` along any commutative `R`-algebra `S`:
`S ⊗[R] O_q(ι) ≃ₐ[S] O_{q'}(ι)` where `q'` is the image of `q` in `Sˣ`. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] QuantizedCoordinateAlgebra q ι ≃ₐ[S]
      QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι := by
  let q' : Sˣ := Units.map (algebraMap R S : R →* S) q
  let : Algebra R (QuantizedCoordinateAlgebra q' ι) :=
    Algebra.compHom (QuantizedCoordinateAlgebra q' ι) (algebraMap R S)
  have : IsScalarTower R S (QuantizedCoordinateAlgebra q' ι) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let toFun : S ⊗[R] QuantizedCoordinateAlgebra q ι →ₐ[S] QuantizedCoordinateAlgebra q' ι :=
    AlgHom.liftEquiv R S _ _
      (lift (fundamentalMatrix q')
        (Matrix.isQuantum_unitsMap_iff.mp (isQuantum_fundamentalMatrix q')))
  let invFun : QuantizedCoordinateAlgebra q' ι →ₐ[S] S ⊗[R] QuantizedCoordinateAlgebra q ι :=
    lift _ (Matrix.isQuantum_unitsMap_iff.mpr
      ((isQuantum_fundamentalMatrix q).map
        (Algebra.TensorProduct.includeRight (R := R) (A := S))))
  exact AlgEquiv.ofAlgHom toFun invFun
    (hom_ext fun i j => by
      simp [toFun, invFun, q', Algebra.TensorProduct.includeRight_apply])
    (Algebra.TensorProduct.ext_ring <| hom_ext fun i j => by
      simp [toFun, invFun, q'])

/-- `baseChangeEquiv` sends `s ⊗ₜ x_(i, j)` to `s • x_(i, j)`. -/
@[simp]
theorem baseChangeEquiv_tmul_fundamentalMatrix (s : S) (i j : ι) :
    baseChangeEquiv q S (s ⊗ₜ[R] fundamentalMatrix q i j) =
      s • fundamentalMatrix (Units.map (algebraMap R S : R →* S) q) i j := by
  simp [baseChangeEquiv]

/-- The inverse of `baseChangeEquiv` sends `x_(i, j)` to `1 ⊗ₜ x_(i, j)`. -/
@[simp]
theorem baseChangeEquiv_symm_fundamentalMatrix (i j : ι) :
    (baseChangeEquiv q S).symm
        (fundamentalMatrix (Units.map (algebraMap R S : R →* S) q) i j) =
      1 ⊗ₜ[R] fundamentalMatrix q i j := by
  simp [baseChangeEquiv]

variable [Fintype ι]

/-- Base change sends a normally ordered monomial `s ⊗ₜ x_M` to `s • x_M`. -/
@[simp]
theorem baseChangeEquiv_tmul_normalMonomial (s : S) (M : Matrix ι ι ℕ) :
    baseChangeEquiv q S (s ⊗ₜ[R] normalMonomial q M) =
      s • normalMonomial (Units.map (algebraMap R S : R →* S) q) M := by
  have h1 : baseChangeEquiv q S (1 ⊗ₜ[R] normalMonomial q M) =
      normalMonomial (Units.map (algebraMap R S : R →* S) q) M := by
    have hcomp : baseChangeEquiv q S (1 ⊗ₜ[R] normalMonomial q M) =
        baseChangeEquiv q S
          (Algebra.TensorProduct.includeRight (R := R) (A := S) (normalMonomial q M)) := rfl
    rw [hcomp, normalMonomial_eq_prod_map, normalMonomial_eq_prod_map,
      map_list_prod (Algebra.TensorProduct.includeRight (R := R) (A := S)),
      map_list_prod (baseChangeEquiv q S), List.map_map, List.map_map]
    simp only [Function.comp_def]
    congr 1
    refine List.map_congr_left fun p _ => ?_
    rw [map_pow, map_pow, Algebra.TensorProduct.includeRight_apply,
      baseChangeEquiv_tmul_fundamentalMatrix, one_smul]
  have hs : s ⊗ₜ[R] normalMonomial q M = s • (1 ⊗ₜ[R] normalMonomial q M) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, h1]

/-- The inverse of `baseChangeEquiv` sends a normally ordered monomial `x_M` to `1 ⊗ₜ x_M`. -/
@[simp]
theorem baseChangeEquiv_symm_normalMonomial (M : Matrix ι ι ℕ) :
    (baseChangeEquiv q S).symm (normalMonomial (Units.map (algebraMap R S : R →* S) q) M) =
      1 ⊗ₜ[R] normalMonomial q M := by
  apply (baseChangeEquiv q S).injective
  rw [AlgEquiv.apply_symm_apply, baseChangeEquiv_tmul_normalMonomial, one_smul]

/-- Base change maps the base-changed normally ordered monomial basis of `O_q(ι)` to the normally
ordered monomial basis over `S`. -/
theorem map_baseChange_normalMonomialBasis :
    ((normalMonomialBasis q (ι := ι)).baseChange S).map (baseChangeEquiv q S).toLinearEquiv =
      normalMonomialBasis (Units.map (algebraMap R S : R →* S) q) := by
  ext M
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, AlgEquiv.toLinearEquiv_apply,
    normalMonomialBasis_apply]
  rw [baseChangeEquiv_tmul_normalMonomial, one_smul]

/-- Base change of the degree-`r` homogeneous component `O_q(ι, r)`:
`S ⊗[R] O_q(ι, r) ≃ₗ[S] O_{q'}(ι, r)`. -/
noncomputable def homogeneousBaseChangeEquiv (ι : Type*) [LinearOrder ι] [Fintype ι] (r : ℕ) :
    S ⊗[R] homogeneousSubmodule q ι r ≃ₗ[S]
      homogeneousSubmodule (Units.map (algebraMap R S : R →* S) q) ι r :=
  ((homogeneousBasis q ι r).baseChange S).equiv
    (homogeneousBasis (Units.map (algebraMap R S : R →* S) q) ι r) (Equiv.refl _)

/-- `homogeneousBaseChangeEquiv` agrees with `baseChangeEquiv` on the ambient algebras. -/
@[simp]
theorem coe_homogeneousBaseChangeEquiv_tmul (r : ℕ) (s : S)
    (a : homogeneousSubmodule q ι r) :
    (homogeneousBaseChangeEquiv q S ι r (s ⊗ₜ[R] a) :
        QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι) =
      baseChangeEquiv q S (s ⊗ₜ[R] (a : QuantizedCoordinateAlgebra q ι)) := by
  let f₁ : S ⊗[R] homogeneousSubmodule q ι r →ₗ[S]
      QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι :=
    (homogeneousSubmodule _ ι r).subtype ∘ₗ (homogeneousBaseChangeEquiv q S ι r).toLinearMap
  let f₂ : S ⊗[R] homogeneousSubmodule q ι r →ₗ[S]
      QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι :=
    (baseChangeEquiv q S).toLinearMap ∘ₗ
      (homogeneousSubmodule q ι r).subtype.baseChange S
  suffices h : f₁ = f₂ from LinearMap.congr_fun h (s ⊗ₜ[R] a)
  refine ((homogeneousBasis q ι r).baseChange S).ext fun M => ?_
  simp only [f₁, f₂, homogeneousBaseChangeEquiv, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Module.Basis.equiv_apply, Equiv.refl_apply, Submodule.coe_subtype, coe_homogeneousBasis]
  simp only [Module.Basis.baseChange_apply, LinearMap.baseChange_tmul, Submodule.coe_subtype,
    coe_homogeneousBasis]
  -- Coerce `(baseChangeEquiv q S).toLinearMap` to `baseChangeEquiv q S` on the pure tensor.
  change normalMonomial (Units.map (algebraMap R S : R →* S) q) M.val =
    baseChangeEquiv q S (1 ⊗ₜ[R] normalMonomial q M.val)
  rw [baseChangeEquiv_tmul_normalMonomial, one_smul]

/-- `homogeneousBaseChangeEquiv` sends `1 ⊗ₜ x_M` to `x_M` in the degree-`r` basis. -/
@[simp]
theorem homogeneousBaseChangeEquiv_one_tmul_basis (r : ℕ)
    (M : {M : Matrix ι ι ℕ // M.degree = r}) :
    homogeneousBaseChangeEquiv q S ι r (1 ⊗ₜ[R] homogeneousBasis q ι r M) =
      homogeneousBasis (Units.map (algebraMap R S : R →* S) q) ι r M := by
  rw [← Module.Basis.baseChange_apply (S := S) (homogeneousBasis q ι r) M,
    homogeneousBaseChangeEquiv, Module.Basis.equiv_apply, Equiv.refl_apply]

/-- The inverse of `homogeneousBaseChangeEquiv` sends `x_M` to `1 ⊗ₜ x_M`. -/
@[simp]
theorem homogeneousBaseChangeEquiv_symm_basis (r : ℕ)
    (M : {M : Matrix ι ι ℕ // M.degree = r}) :
    (homogeneousBaseChangeEquiv q S ι r).symm
        (homogeneousBasis (Units.map (algebraMap R S : R →* S) q) ι r M) =
      1 ⊗ₜ[R] homogeneousBasis q ι r M := by
  apply (homogeneousBaseChangeEquiv q S ι r).injective
  rw [LinearEquiv.apply_symm_apply, homogeneousBaseChangeEquiv_one_tmul_basis]

end BaseChange

end TauCeti.QuantizedCoordinateAlgebra

end
