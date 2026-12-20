/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.QuantumGroups.QSchur.CoordinateAlgebra.Homogeneous
import TauCeti.Algebra.Coalgebra.Hom

/-!
# Base change of Manin's quantized coordinate algebra `O_q(ι)`

For a commutative ring `R`, a unit `q : Rˣ`, a commutative `R`-algebra `S`, and a finite linearly
ordered type `ι`, this file establishes compatibility of Manin's quantized coordinate algebra
`TauCeti.QuantizedCoordinateAlgebra q ι`, its normally ordered monomial basis, and its degree-`r`
homogeneous subcoalgebras `O_q(ι, r)` with arbitrary base change along `algebraMap R S`.

Let `q' := Units.map (algebraMap R S : R →* S) q`. Using the scalar-tower invariance lemma
`Matrix.isQuantum_unitsMap_iff` together with `Matrix.IsQuantum.map`, the universal properties of
`O_q(ι)` and `O_{q'}(ι)` yield an `S`-bialgebra equivalence `baseChangeEquiv q S :
S ⊗[R] O_q(ι) ≃ₐc[S] O_{q'}(ι)` sending `s ⊗ₜ x_M` to `s • x_M`. This sends the base-changed
normally ordered monomial basis to the normally ordered monomial basis over `S`, and restricts in
each total degree `r` to the `S`-coalgebra equivalence
`homogeneousBaseChangeEquiv q S ι r : S ⊗[R] O_q(ι, r) ≃ₗc[S] O_{q'}(ι, r)`.

## Main definitions

* `TauCeti.QuantizedCoordinateAlgebra.baseChangeEquiv`: the `S`-bialgebra equivalence
  `S ⊗[R] O_q(ι) ≃ₐc[S] O_{q'}(ι)`.
* `TauCeti.QuantizedCoordinateAlgebra.homogeneousBaseChangeEquiv`: the `S`-coalgebra equivalence
  `S ⊗[R] O_q(ι, r) ≃ₗc[S] O_{q'}(ι, r)`.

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
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

private noncomputable def baseChangeAlgEquiv :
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

omit [Fintype ι] in
private theorem baseChangeAlgEquiv_tmul_fundamentalMatrix (s : S) (i j : ι) :
    baseChangeAlgEquiv q S (s ⊗ₜ[R] fundamentalMatrix q i j) =
      s • fundamentalMatrix (Units.map (algebraMap R S : R →* S) q) i j := by
  simp [baseChangeAlgEquiv]

private theorem baseChangeAlgEquiv_counit :
    (Bialgebra.counitAlgHom S
        (QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι)).comp
      (baseChangeAlgEquiv q S).toAlgHom =
    Bialgebra.counitAlgHom S (S ⊗[R] QuantizedCoordinateAlgebra q ι) := by
  apply Algebra.TensorProduct.ext_ring
  apply hom_ext
  intro i j
  simp [baseChangeAlgEquiv_tmul_fundamentalMatrix]

private theorem baseChangeAlgEquiv_comul :
    (Algebra.TensorProduct.map (baseChangeAlgEquiv q S).toAlgHom
        (baseChangeAlgEquiv q S).toAlgHom).comp
      (Bialgebra.comulAlgHom S (S ⊗[R] QuantizedCoordinateAlgebra q ι)) =
    (Bialgebra.comulAlgHom S
        (QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι)).comp
      (baseChangeAlgEquiv q S).toAlgHom := by
  let q' : Sˣ := Units.map (algebraMap R S : R →* S) q
  let : Algebra R (QuantizedCoordinateAlgebra q' ι) :=
    Algebra.compHom (QuantizedCoordinateAlgebra q' ι) (algebraMap R S)
  let : IsScalarTower R S (QuantizedCoordinateAlgebra q' ι) := .of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext_ring
  apply hom_ext
  intro i j
  simp [baseChangeAlgEquiv_tmul_fundamentalMatrix, TensorProduct.comul_tmul,
    CommSemiring.comul_apply, TensorProduct.tmul_sum]

/-- Base change of `O_q(ι)` along any commutative `R`-algebra `S`:
`S ⊗[R] O_q(ι) ≃ₐc[S] O_{q'}(ι)` where `q'` is the image of `q` in `Sˣ`. -/
noncomputable def baseChangeEquiv :
    S ⊗[R] QuantizedCoordinateAlgebra q ι ≃ₐc[S]
      QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι :=
  BialgEquiv.ofAlgEquiv (baseChangeAlgEquiv q S)
    (baseChangeAlgEquiv_counit q S) (baseChangeAlgEquiv_comul q S)

/-- `baseChangeEquiv` sends `s ⊗ₜ x_(i, j)` to `s • x_(i, j)`. -/
@[simp]
theorem baseChangeEquiv_tmul_fundamentalMatrix (s : S) (i j : ι) :
    baseChangeEquiv q S (s ⊗ₜ[R] fundamentalMatrix q i j) =
      s • fundamentalMatrix (Units.map (algebraMap R S : R →* S) q) i j := by
  simpa [baseChangeEquiv] using baseChangeAlgEquiv_tmul_fundamentalMatrix q S s i j

/-- The inverse of `baseChangeEquiv` sends `x_(i, j)` to `1 ⊗ₜ x_(i, j)`. -/
@[simp]
theorem baseChangeEquiv_symm_fundamentalMatrix (i j : ι) :
    (baseChangeEquiv q S).symm
        (fundamentalMatrix (Units.map (algebraMap R S : R →* S) q) i j) =
      1 ⊗ₜ[R] fundamentalMatrix q i j := by
  apply EquivLike.injective (baseChangeEquiv q S)
  rw [BialgEquiv.apply_symm_apply, baseChangeEquiv_tmul_fundamentalMatrix, one_smul]

/-- Base change sends a normally ordered monomial `s ⊗ₜ x_M` to `s • x_M`. -/
@[simp]
theorem baseChangeEquiv_tmul_normalMonomial (s : S) (M : Matrix ι ι ℕ) :
    baseChangeEquiv q S (s ⊗ₜ[R] normalMonomial q M) =
      s • normalMonomial (Units.map (algebraMap R S : R →* S) q) M := by
  have h1 : baseChangeEquiv q S (1 ⊗ₜ[R] normalMonomial q M) =
      normalMonomial (Units.map (algebraMap R S : R →* S) q) M := by
    rw [← Algebra.TensorProduct.includeRight_apply (R := R) (A := S),
      normalMonomial_eq_prod_map, normalMonomial_eq_prod_map,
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
  apply EquivLike.injective (baseChangeEquiv q S)
  rw [BialgEquiv.apply_symm_apply, baseChangeEquiv_tmul_normalMonomial, one_smul]

/-- Base change maps the base-changed normally ordered monomial basis of `O_q(ι)` to the normally
ordered monomial basis over `S`. -/
theorem map_baseChange_normalMonomialBasis :
    ((normalMonomialBasis q (ι := ι)).baseChange S).map (baseChangeEquiv q S).toLinearEquiv =
      normalMonomialBasis (Units.map (algebraMap R S : R →* S) q) := by
  ext M
  simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    normalMonomialBasis_apply]
  change baseChangeEquiv q S (1 ⊗ₜ[R] normalMonomial q M) = _
  rw [baseChangeEquiv_tmul_normalMonomial, one_smul]

private noncomputable def homogeneousBaseChangeLinearEquiv (ι : Type*) [LinearOrder ι]
    [Fintype ι] (r : ℕ) :
    S ⊗[R] (homogeneousSubcoalgebra q ι r).toSubmodule ≃ₗ[S]
      (homogeneousSubcoalgebra (Units.map (algebraMap R S : R →* S) q) ι r).toSubmodule :=
  ((homogeneousSubcoalgebraBasis q ι r).baseChange S).equiv
    (homogeneousSubcoalgebraBasis (Units.map (algebraMap R S : R →* S) q) ι r) (Equiv.refl _)

private theorem subtype_homogeneousBaseChangeLinearEquiv (r : ℕ) :
    (homogeneousSubcoalgebra (Units.map (algebraMap R S : R →* S) q) ι r).toSubmodule.subtype ∘ₗ
        (homogeneousBaseChangeLinearEquiv q S ι r).toLinearMap =
      (baseChangeEquiv q S (ι := ι)).toLinearMap ∘ₗ
        (homogeneousSubcoalgebra q ι r).toSubmodule.subtype.baseChange S := by
  refine ((homogeneousSubcoalgebraBasis q ι r).baseChange S).ext fun M => ?_
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, homogeneousBaseChangeLinearEquiv]
  rw [Module.Basis.equiv_apply]
  simp

private noncomputable def homogeneousBaseChangeCoalgHom (ι : Type*) [LinearOrder ι] [Fintype ι]
    (r : ℕ) :
    S ⊗[R] (homogeneousSubcoalgebra q ι r).toSubmodule →ₗc[S]
      (homogeneousSubcoalgebra (Units.map (algebraMap R S : R →* S) q) ι r).toSubmodule := by
  let q' : Sˣ := Units.map (algebraMap R S : R →* S) q
  let jR := (homogeneousSubcoalgebra q ι r).subtypeCoalgHom
  let jS := (homogeneousSubcoalgebra q' ι r).subtypeCoalgHom
  let J := Coalgebra.TensorProduct.map (CoalgHom.id S S) jR
  have hJ : J.toLinearMap =
      (homogeneousSubcoalgebra q ι r).toSubmodule.subtype.baseChange S := by
    ext p
    simp [J, jR]
  have hjS : Function.Injective jS.toLinearMap := fun _ _ h =>
    Subtype.ext (by simpa [jS] using h)
  refine jS.ofComp (homogeneousBaseChangeLinearEquiv q S ι r).toLinearMap
    ((baseChangeEquiv q S (ι := ι)).toCoalgEquiv.toCoalgHom.comp J)
    (TensorProduct.map_injective_of_flat_flat _ _ hjS hjS) ?_
  apply LinearMap.ext
  intro z
  simpa [jS, ← hJ] using
    DFunLike.congr_fun (subtype_homogeneousBaseChangeLinearEquiv q S r) z

private theorem homogeneousBaseChangeCoalgHom_toLinearMap (r : ℕ) :
    (homogeneousBaseChangeCoalgHom q S ι r).toLinearMap =
      (homogeneousBaseChangeLinearEquiv q S ι r).toLinearMap := by
  simp only [homogeneousBaseChangeCoalgHom, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.ofComp_toLinearMap]

/-- Base change of the degree-`r` homogeneous subcoalgebra `O_q(ι, r)`:
`S ⊗[R] O_q(ι, r) ≃ₗc[S] O_{q'}(ι, r)`. -/
noncomputable def homogeneousBaseChangeEquiv (ι : Type*) [LinearOrder ι] [Fintype ι] (r : ℕ) :
    S ⊗[R] (homogeneousSubcoalgebra q ι r).toSubmodule ≃ₗc[S]
      (homogeneousSubcoalgebra (Units.map (algebraMap R S : R →* S) q) ι r).toSubmodule :=
  CoalgEquiv.ofBijective (f := homogeneousBaseChangeCoalgHom q S ι r)
    (by simpa only [← CoalgHom.coe_toLinearMap, homogeneousBaseChangeCoalgHom_toLinearMap,
      LinearEquiv.coe_toLinearMap] using (homogeneousBaseChangeLinearEquiv q S ι r).bijective)

private theorem homogeneousBaseChangeEquiv_toLinearEquiv (r : ℕ) :
    (homogeneousBaseChangeEquiv q S ι r).toLinearEquiv =
      homogeneousBaseChangeLinearEquiv q S ι r :=
  LinearEquiv.ext fun z =>
    LinearMap.congr_fun (homogeneousBaseChangeCoalgHom_toLinearMap q S r) z

/-- `homogeneousBaseChangeEquiv` agrees with `baseChangeEquiv` on the ambient algebras. -/
@[simp]
theorem coe_homogeneousBaseChangeEquiv_tmul (r : ℕ) (s : S)
    (a : (homogeneousSubcoalgebra q ι r).toSubmodule) :
    (homogeneousBaseChangeEquiv q S ι r (s ⊗ₜ[R] a) :
        QuantizedCoordinateAlgebra (Units.map (algebraMap R S : R →* S) q) ι) =
      baseChangeEquiv q S (s ⊗ₜ[R] (a : QuantizedCoordinateAlgebra q ι)) := by
  simpa [← homogeneousBaseChangeEquiv_toLinearEquiv] using
    DFunLike.congr_fun (subtype_homogeneousBaseChangeLinearEquiv q S r) (s ⊗ₜ[R] a)

/-- `homogeneousBaseChangeEquiv` sends `1 ⊗ₜ x_M` to `x_M` in the degree-`r` basis. -/
@[simp]
theorem homogeneousBaseChangeEquiv_one_tmul_basis (r : ℕ)
    (M : {M : Matrix ι ι ℕ // M.degree = r}) :
    homogeneousBaseChangeEquiv q S ι r (1 ⊗ₜ[R] homogeneousSubcoalgebraBasis q ι r M) =
      homogeneousSubcoalgebraBasis (Units.map (algebraMap R S : R →* S) q) ι r M := by
  apply Subtype.ext
  rw [coe_homogeneousBaseChangeEquiv_tmul, coe_homogeneousSubcoalgebraBasis,
    coe_homogeneousSubcoalgebraBasis, baseChangeEquiv_tmul_normalMonomial, one_smul]

/-- The inverse of `homogeneousBaseChangeEquiv` sends `x_M` to `1 ⊗ₜ x_M`. -/
@[simp]
theorem homogeneousBaseChangeEquiv_symm_basis (r : ℕ)
    (M : {M : Matrix ι ι ℕ // M.degree = r}) :
    (homogeneousBaseChangeEquiv q S ι r).symm
        (homogeneousSubcoalgebraBasis (Units.map (algebraMap R S : R →* S) q) ι r M) =
      1 ⊗ₜ[R] homogeneousSubcoalgebraBasis q ι r M := by
  apply EquivLike.injective (homogeneousBaseChangeEquiv q S ι r)
  rw [CoalgEquiv.apply_symm_apply, homogeneousBaseChangeEquiv_one_tmul_basis]

end BaseChange

end TauCeti.QuantizedCoordinateAlgebra

end
