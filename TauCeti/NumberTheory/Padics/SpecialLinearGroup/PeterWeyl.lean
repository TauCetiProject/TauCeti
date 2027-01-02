/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.ContinuousLift
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.NumberTheory.Padics.SpecialLinearGroup.SymmetricPower
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.MatrixCoefficient
import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup
import TauCeti.Topology.Instances.Matrix.SymmetricPower

/-!
# The algebraic Peter–Weyl theorem on open subgroups of `SL₂(ℤ_p)^ι`

Let `H` be a compact subgroup of `SL_n(ℤ_p)^ι`, `ι` finite, and `W_k = ⨂ᵢ Sym^{kᵢ}(Kⁿ)` for a
commutative `ℤ_p`-algebra `K`, on which `h ∈ H` acts by `⨂ᵢ Sym^{kᵢ}(hᵢ)`. This file extends the
action to the rational Iwasawa algebra: it constructs the `K`-algebra homomorphism
`symPowerIwasawaAlgHom : K ⊗_{ℤ_p} ℤ_p[[H]] → End_K(W_k)`. For `n = 2`, an open subgroup `H` of
`SL₂(ℤ_p)^ι`, for instance
the product `G₁^ι` of first congruence subgroups, and a field `K` of characteristic zero, it is
surjective, so `K[[H]] / Ann(W_k) ≅ End_K(W_k)`: the maximal `W_k`-quotient of `K[[H]]` is the
full matrix algebra. This is the algebraic Peter–Weyl theorem of Fu and of Ardakov–Wadsley, which
turns statements about Iwasawa modules into multiplicities of the algebraic representations `W_k`.

The action is integral: in the bases of pure symmetric tensors of standard basis vectors, the
matrix of `Sym^{kᵢ}(hᵢ)` has entries in `ℤ_p` that are polynomials in the entries of `hᵢ`
(`Matrix.symmetricPower_map`, `Continuous.matrix_symmetricPower`). So `H` acts on
the lattice `⨂ᵢ Sym^{kᵢ}(ℤ_pⁿ)` through a continuous homomorphism into the compact ring of
`ℤ_p`-matrices, which extends to `ℤ_p[[H]]` by the universal property of the completed group
algebra (`TauCeti.completedGroupAlgebra.continuousLift`). Surjectivity is the absolute
irreducibility of `W_k = ⨂ᵢ Sym^{kᵢ}(K²)` on open subgroups of `SL₂(ℤ_p)^ι`
(`TauCeti.surjective_of_apply_one_tmul_of_eq_piTensorProduct_map`).

## Main definitions

* `TauCeti.symPowerMatrix`: the integral form `H →* Matrix _ _ ℤ_p` of the action, the Kronecker
  product of the matrices of `Sym^{kᵢ}(hᵢ)` on `Sym^{kᵢ}(ℤ_pⁿ)`.
* `TauCeti.symPowerIwasawaAlgHom`: the `K`-algebra homomorphism
  `K ⊗_{ℤ_p} ℤ_p[[H]] → End_K(⨂ᵢ Sym^{kᵢ}(Kⁿ))` extending the action of `H ≤ SL_n(ℤ_p)^ι`.

## Main results

* `TauCeti.toMatrix_symPowerIwasawaAlgHom_one_tmul`: `μ ∈ ℤ_p[[H]]` acts by the image in `K` of
  the continuous extension of `symPowerMatrix`, evaluated at `μ`.
* `TauCeti.symPowerIwasawaAlgHom_one_tmul_of`: each `h ∈ H` acts by `⨂ᵢ Sym^{kᵢ}(hᵢ)`.
* `TauCeti.symPowerIwasawaAlgHom_surjective`: for `n = 2`, open `H` and `K` a field of
  characteristic zero, the homomorphism is surjective.
* `TauCeti.exists_surjective_algHom_end_symPower`: the algebraic Peter–Weyl theorem, as the
  existence of a surjective `K`-algebra homomorphism extending the action.

## References

* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), 123–152, §6, (32).
* K. Ardakov and S. Wadsley, *On irreducible representations of compact `p`-adic analytic
  groups*, Ann. of Math. (2) 178 (2013), 453–557, §§9.2, 11.2–11.3.
-/

public section

open Matrix
open scoped TensorProduct

namespace TauCeti

variable {p : ℕ} [Fact p.Prime]

section AlgHom

variable {n : ℕ} {ι : Type*} (H : Subgroup (ι → SpecialLinearGroup (Fin n) ℤ_[p])) (k : ι → ℕ)

/-- The integral form of the action of `H` on `W_k = ⨂ᵢ Sym^{kᵢ}`: the Kronecker product of the
matrices of `Sym^{kᵢ}(hᵢ)` on `Sym^{kᵢ}(ℤ_pⁿ)`, in the bases of pure symmetric tensors of
standard basis vectors. Its entries lie in `ℤ_p`, the compact ring over which the completed
group algebra has its universal property. -/
noncomputable def symPowerMatrix [Fintype ι] [DecidableEq ι] :
    H →* Matrix (∀ i, Sym (Fin n) (k i)) (∀ i, Sym (Fin n) (k i)) ℤ_[p] where
  toFun h := Matrix.kroneckerPi fun i ↦ LinearMap.toMatrix
    ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
    ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
    (symPowerRep ℤ_[p] n (k i) (SpecialLinearGroup.toGL (h.val i)))
  map_one' := by
    simp only [OneMemClass.coe_one, Pi.one_apply, map_one, LinearMap.toMatrix_one, kroneckerPi_one]
  map_mul' g h := by
    simp only [Subgroup.coe_mul, Pi.mul_apply, map_mul, LinearMap.toMatrix_mul]
    exact kroneckerPi_mul _ _

/-- The value of `symPowerMatrix` at `h ∈ H`: the Kronecker product of the matrices of
`Sym^{kᵢ}(hᵢ)` on `Sym^{kᵢ}(ℤ_pⁿ)`. -/
@[simp]
theorem symPowerMatrix_apply [Fintype ι] [DecidableEq ι] (h : H) :
    symPowerMatrix H k h = Matrix.kroneckerPi fun i ↦ LinearMap.toMatrix
      ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
      ((Pi.basisFun ℤ_[p] (Fin n)).symmetricPower (k i))
      (symPowerRep ℤ_[p] n (k i) (SpecialLinearGroup.toGL (h.val i))) :=
  (rfl)

/-- The integral form `symPowerMatrix` of the action is continuous, so it extends to `ℤ_p[[H]]`
for compact `H`. -/
theorem continuous_symPowerMatrix [Fintype ι] [DecidableEq ι] :
    Continuous (symPowerMatrix H k) := by
  refine continuous_pi fun β ↦ continuous_pi fun α ↦ ?_
  simp only [symPowerMatrix_apply, toMatrix_symPowerRep, kroneckerPi_apply]
  refine continuous_finsetProd _ fun i _ ↦ ?_
  exact ((Units.continuous_val.comp (SpecialLinearGroup.continuous_toGL.comp
    ((continuous_apply i).comp continuous_subtypeVal))).matrix_symmetricPower (k i)).matrix_elem _ _

/-- Over `K`, the integral form of the action becomes the matrix of `⨂ᵢ Sym^{kᵢ}(hᵢ)` acting on
`⨂ᵢ Sym^{kᵢ}(Kⁿ)`. -/
theorem map_symPowerMatrix [Fintype ι] [DecidableEq ι] (K : Type*) [CommRing K]
    [Algebra ℤ_[p] K] (h : H) :
    (symPowerMatrix H k h).map (algebraMap ℤ_[p] K) =
      LinearMap.toMatrix (Basis.piTensorProduct fun i ↦
          (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (PiTensorProduct.map fun i ↦ symPowerRep K n (k i)
          (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i)))) := by
  simp only [symPowerMatrix_apply, map_kroneckerPi,
    PiTensorProduct.toMatrix_map, SpecialLinearGroup.toGL_map, toMatrix_symPowerRep,
    GeneralLinearGroup.val_map_apply, symmetricPower_map]

variable [CompactSpace H] (K : Type*) [CommRing K] [Algebra ℤ_[p] K]

/-- **The Iwasawa algebra acts on `W_k = ⨂ᵢ Sym^{kᵢ}(Kⁿ)`.** For a compact subgroup `H` of
`SL_n(ℤ_p)^ι`, `ι` finite, and a commutative `ℤ_p`-algebra `K`, the action of `h ∈ H` on `W_k` by
`⨂ᵢ Sym^{kᵢ}(hᵢ)` extends to a `K`-algebra homomorphism `K ⊗_{ℤ_p} ℤ_p[[H]] → End_K(W_k)`
(`symPowerIwasawaAlgHom_one_tmul_of`).

On `ℤ_p[[H]]` it is the continuous extension (`TauCeti.completedGroupAlgebra.continuousLift`)
of the action of `H` on the `ℤ_p`-lattice `⨂ᵢ Sym^{kᵢ}(ℤ_pⁿ)`, written in the bases of pure
symmetric tensors of standard basis vectors, with scalars then extended to `K`. -/
noncomputable def symPowerIwasawaAlgHom [Fintype ι] [DecidableEq ι] :
    K ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] H →ₐ[K]
      Module.End K (⨂[K] i, Sym[K]^(k i)(Fin n → K)) :=
  (Matrix.toLinAlgEquiv (Basis.piTensorProduct fun i ↦
      (Pi.basisFun K (Fin n)).symmetricPower (k i))).toAlgHom.comp
    (Algebra.TensorProduct.lift (Algebra.ofId K _)
      ((Algebra.ofId ℤ_[p] K).mapMatrix.comp
        (completedGroupAlgebra.continuousLift IsCompactModule.of_finite
          (symPowerMatrix H k) (continuous_symPowerMatrix H k)))
      fun x _ ↦ by
        rw [Algebra.ofId_apply]
        exact Algebra.commute_algebraMap_left x _)

/-- **The value of `symPowerIwasawaAlgHom` on a measure.** In the basis of pure tensors of pure
symmetric tensors of standard basis vectors, `μ ∈ ℤ_p[[H]]` acts on `⨂ᵢ Sym^{kᵢ}(Kⁿ)` by the image
in `K` of the continuous extension of `symPowerMatrix` to `ℤ_p[[H]]`, evaluated at `μ`. -/
theorem toMatrix_symPowerIwasawaAlgHom_one_tmul [Fintype ι] [DecidableEq ι]
    (μ : completedGroupAlgebra ℤ_[p] H) :
    LinearMap.toMatrix (Basis.piTensorProduct fun i ↦
          (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))
        (symPowerIwasawaAlgHom H k K (1 ⊗ₜ μ)) =
      (completedGroupAlgebra.continuousLift IsCompactModule.of_finite (symPowerMatrix H k)
        (continuous_symPowerMatrix H k) μ).map (algebraMap ℤ_[p] K) := by
  rw [symPowerIwasawaAlgHom, AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    AlgHom.comp_apply, AlgHom.mapMatrix_apply, AlgEquiv.coe_toAlgHom]
  -- `LinearMap.toMatrix b b` is `LinearMap.toMatrixAlgEquiv b` as a function.
  exact LinearMap.toMatrixAlgEquiv_toLinAlgEquiv _ _

/-- Through `symPowerIwasawaAlgHom`, the group element `h ∈ H` acts on `⨂ᵢ Sym^{kᵢ}(Kⁿ)` by
`⨂ᵢ Sym^{kᵢ}(hᵢ)`. -/
@[simp]
theorem symPowerIwasawaAlgHom_one_tmul_of [Fintype ι] [DecidableEq ι] (h : H) :
    symPowerIwasawaAlgHom H k K (1 ⊗ₜ completedGroupAlgebra.of ℤ_[p] H h) =
      PiTensorProduct.map fun i ↦ symPowerRep K n (k i)
        (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i))) := by
  apply (LinearMap.toMatrix
    (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))
    (Basis.piTensorProduct fun i ↦ (Pi.basisFun K (Fin n)).symmetricPower (k i))).injective
  rw [toMatrix_symPowerIwasawaAlgHom_one_tmul, completedGroupAlgebra.continuousLift_of,
    map_symPowerMatrix]

end AlgHom

/-- **The Iwasawa algebra of an open subgroup maps onto `End_K(W_k)`.** For an open subgroup `H`
of `SL₂(ℤ_p)^ι` and a field `K` of characteristic zero, `symPowerIwasawaAlgHom` is surjective. -/
theorem symPowerIwasawaAlgHom_surjective {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Subgroup (ι → SpecialLinearGroup (Fin 2) ℤ_[p])} [CompactSpace H]
    (hH : IsOpen (H : Set (ι → SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ι → ℕ)
    {K : Type*} [Field K] [CharZero K] [Algebra ℤ_[p] K] :
    Function.Surjective (symPowerIwasawaAlgHom H k K) :=
  surjective_of_apply_one_tmul_of_eq_piTensorProduct_map hH k _
    (symPowerIwasawaAlgHom_one_tmul_of H k K)

/-- **The algebraic Peter–Weyl theorem on an open subgroup of `SL₂(ℤ_p)^ι`.** Let `H` be an open
subgroup of `SL₂(ℤ_p)^ι`, `ι` finite, for instance the product `G₁^ι` of first congruence
subgroups, and let `W_k = ⨂ᵢ Sym^{kᵢ}(K²)` for a field `K` of characteristic zero with a ring
homomorphism `ℤ_p → K`. There is a surjective `K`-algebra homomorphism
`Φ : K ⊗_{ℤ_p} ℤ_p[[H]] → End_K(W_k)` through which each `h ∈ H` acts by `⨂ᵢ Sym^{kᵢ}(hᵢ)`; so
`K[[H]] / Ann(W_k) ≅ End_K(W_k)`, where `Ann(W_k) = ker Φ`. Such a `Φ` is `symPowerIwasawaAlgHom`,
and by `TauCeti.surjective_of_apply_one_tmul_of_eq_piTensorProduct_map` every `K`-algebra
homomorphism extending the action is surjective. -/
theorem exists_surjective_algHom_end_symPower {ι : Type*} [Finite ι]
    {H : Subgroup (ι → SpecialLinearGroup (Fin 2) ℤ_[p])}
    (hH : IsOpen (H : Set (ι → SpecialLinearGroup (Fin 2) ℤ_[p]))) (k : ι → ℕ)
    (K : Type*) [Field K] [CharZero K] [Algebra ℤ_[p] K] :
    ∃ Φ : K ⊗[ℤ_[p]] completedGroupAlgebra ℤ_[p] H →ₐ[K]
        Module.End K (⨂[K] i, Sym[K]^(k i)(Fin 2 → K)),
      (∀ h : H, Φ (1 ⊗ₜ completedGroupAlgebra.of ℤ_[p] H h) =
        PiTensorProduct.map fun i ↦ symPowerRep K 2 (k i)
          (SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℤ_[p] K) (h.val i)))) ∧
      Function.Surjective Φ := by
  have := Fintype.ofFinite ι
  classical
  -- An open subgroup is closed, hence compact in the compact group `SL₂(ℤ_p)^ι`.
  have : CompactSpace H := isCompact_iff_compactSpace.mp (H.isClosed_of_isOpen hH).isCompact
  exact ⟨symPowerIwasawaAlgHom H k K, symPowerIwasawaAlgHom_one_tmul_of H k K,
    symPowerIwasawaAlgHom_surjective hH k⟩

end TauCeti
