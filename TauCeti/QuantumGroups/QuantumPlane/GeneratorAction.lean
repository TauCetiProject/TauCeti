/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.WeylComparison
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IntegralForm

/-!
# The generators of the integral form on the monomial lattice

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an injective map `A → K`, and let `D` be a Cartan datum
with one simple root `αᵢ`, `ω` a weight with `⟨ω, hᵢ⟩ = 1`, and `vᵢ = v^(dᵢ)`. For a commutative
`A`-algebra `R`, this file computes the generators of `U_A` on the basis `1 ⊗ w_j`, `0 ≤ j ≤ n`, of
`R ⊗_A M_A(n)` (`TauCeti.QuantumPlane.baseChangeMonomialLatticeBasis`), where `M_A(n)` is the
monomial lattice and `w_j = y^j x^(n - j)`:

* `Eᵢ^(r) w_j = [j choose r]_(vᵢ) w_(j - r)`, which is `0` for `j < r`;
* `Fᵢ^(r) w_j = [n - j choose r]_(vᵢ) w_(j + r)`, which is `0` for `n < j + r`;
* `Kᵢ w_j = vᵢ^(n - 2j) w_j`, and `K_y`, `[Kᵢ; 0 choose m]` and `[K_y; c choose m]` act on
  `w_j` by the scalars for the weight `nω - j αᵢ`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, Proposition 3.3.
-/

public section

open LaurentPolynomial
open _root_.Module
open scoped TensorProduct

namespace TauCeti.QuantumPlane

open QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Subsingleton ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K] {i : ι} {ω : X}
  (hω : D.coweight ω i = 1) {n : ℕ} (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

attribute [local instance low] CentralBaseChange.module

/-- An identity `x w_j = a w_l` in the quantum plane over `K` gives `(1 ⊗ x) (1 ⊗ w_j) =
a (1 ⊗ w_l)`. -/
private theorem one_tmul_smul_basis_eq {x : integralForm D K} {j l : Fin (n + 1)} {a : ℤ[T;T⁻¹]}
    (h : homogeneousAction (laurentParameter_ne_zero K) hω n x (homogeneousBasis _ n j) =
      algebraMap ℤ[T;T⁻¹] K a • homogeneousBasis _ n l) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] x) • baseChangeMonomialLatticeBasis K hω n R j =
      algebraMap ℤ[T;T⁻¹] R a • baseChangeMonomialLatticeBasis K hω n R l := by
  intro _ _
  rw [baseChangeMonomialLatticeBasis_apply, baseChangeMonomialLatticeBasis_apply,
    CentralBaseChange.tmul_smul_tmul, one_mul, algebraMap_smul, ← TensorProduct.tmul_smul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Submodule.coe_smul, Submodule.coe_smul_of_tower, Subalgebra.smul_def, homogeneousModule_smul,
    h, algebraMap_smul]

/-- `Eᵢ^(r) w_j = [j choose r]_(vᵢ) w_(j - r)`; this vanishes when `j < r`. -/
theorem one_tmul_quantumDividedPower_e_smul_baseChangeMonomialLatticeBasis (r : ℕ)
    (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) • baseChangeMonomialLatticeBasis K hω n R j =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i j r) •
        baseChangeMonomialLatticeBasis K hω n R ⟨j - r, by omega⟩ :=
  one_tmul_smul_basis_eq hω R <| by
    rw [algebraMap_laurentQuantumBinomialAt]
    exact homogeneousAction_quantumDividedPower_e_basis _ hω i
      (quantumFactorial_ne_zero
        ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) r) j

/-- `Eᵢ^(r) w_j = 0` for `j < r`. -/
theorem one_tmul_quantumDividedPower_e_smul_baseChangeMonomialLatticeBasis_of_lt {r : ℕ}
    {j : Fin (n + 1)} (h : j < r) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_e_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) • baseChangeMonomialLatticeBasis K hω n R j = 0 := by
  intro _ _
  rw [one_tmul_quantumDividedPower_e_smul_baseChangeMonomialLatticeBasis,
    laurentQuantumBinomialAt_eq_zero_of_lt _ _ h, map_zero, zero_smul]

/-- `Fᵢ^(r) w_j = [n - j choose r]_(vᵢ) w_(j + r)` for `j + r ≤ n`. -/
theorem one_tmul_quantumDividedPower_f_smul_baseChangeMonomialLatticeBasis {j r : ℕ}
    (h : j + r ≤ n) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) • baseChangeMonomialLatticeBasis K hω n R ⟨j, by omega⟩ =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i (n - j) r) •
        baseChangeMonomialLatticeBasis K hω n R ⟨j + r, by omega⟩ :=
  one_tmul_smul_basis_eq hω R <| by
    rw [algebraMap_laurentQuantumBinomialAt]
    exact homogeneousAction_quantumDividedPower_f_basis _ hω i
      (quantumFactorial_ne_zero
        ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) r) h

/-- `Fᵢ^(r) w_j = 0` for `n < j + r`. -/
theorem one_tmul_quantumDividedPower_f_smul_baseChangeMonomialLatticeBasis_of_lt {r : ℕ}
    {j : Fin (n + 1)} (h : n < j + r) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, quantumDividedPower_f_mem_integralForm (D := D) (K := K) i r⟩ :
        integralForm D K)) • baseChangeMonomialLatticeBasis K hω n R j = 0 := by
  intro _ _
  rw [one_tmul_smul_basis_eq hω R (l := j) (a := 0), map_zero, zero_smul]
  rw [map_zero, zero_smul]
  exact homogeneousAction_quantumDividedPower_f_basis_of_lt _ hω i h

section Torus

variable (j : Fin (n + 1))

/-- `K_y` acts on `1 ⊗ w_j` by the image of `v^⟨nω - j αᵢ, y⟩`. -/
theorem one_tmul_k_smul_baseChangeMonomialLatticeBasis (y : Y) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, k_mem_integralForm y⟩ : integralForm D K)) •
        baseChangeMonomialLatticeBasis K hω n R j =
      algebraMap ℤ[T;T⁻¹] R (T (D.pairing (n • ω - (j : ℕ) • D.root i) y)) •
        baseChangeMonomialLatticeBasis K hω n R j :=
  one_tmul_smul_basis_eq hω R <| by
    rw [homogeneousAction_k_basis, algebraMap_T_eq_laurentParameter_zpow]

/-- `Kᵢ` acts on `1 ⊗ w_j` by the image of `vᵢ^(n - 2j)`. -/
theorem one_tmul_simpleK_smul_baseChangeMonomialLatticeBasis :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleK_mem_integralForm i⟩ : integralForm D K)) •
        baseChangeMonomialLatticeBasis K hω n R j =
      algebraMap ℤ[T;T⁻¹] R (T (D.symmetrizer i * (n - 2 * (j : ℕ)))) •
        baseChangeMonomialLatticeBasis K hω n R j :=
  one_tmul_smul_basis_eq hω R <| by
    rw [homogeneousAction_simpleK_basis, algebraMap_T_eq_laurentParameter_zpow, zpow_mul,
      zpow_natCast]

/-- `[K_y; c choose m]` acts on `1 ⊗ w_j` by the image of `[⟨nω - j αᵢ, y⟩ + c choose m]_v`. -/
theorem one_tmul_toralBinomial_smul_baseChangeMonomialLatticeBasis (y : Y) (c : ℤ) (m : ℕ) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, toralBinomial_mem_integralForm y c m⟩ : integralForm D K)) •
        baseChangeMonomialLatticeBasis K hω n R j =
      algebraMap ℤ[T;T⁻¹] R
          (signedLaurentQuantumBinomial (D.pairing (n • ω - (j : ℕ) • D.root i) y + c) m) •
        baseChangeMonomialLatticeBasis K hω n R j :=
  one_tmul_smul_basis_eq hω R <| by
    rw [algebraMap_smul, ← toralBinomial_smul_homogeneousBasis hω y c
      (quantumFactorial_ne_zero (isGenericQuantumParameter_laurentParameter K) m) j,
      homogeneousModule_smul]

/-- `[Kᵢ; 0 choose m]` acts on `1 ⊗ w_j` by the image of `[⟨nω - j αᵢ, hᵢ⟩ choose m]_(vᵢ)`. -/
theorem one_tmul_simpleToralBinomial_smul_baseChangeMonomialLatticeBasis (l : ι) (m : ℕ) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((1 : R) ⊗ₜ[ℤ[T;T⁻¹]] (⟨_, simpleToralBinomial_mem_integralForm l m⟩ : integralForm D K)) •
        baseChangeMonomialLatticeBasis K hω n R j =
      algebraMap ℤ[T;T⁻¹] R
          (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight (D.symmetrizer l : ℤ))
            (signedLaurentQuantumBinomial
              (D.pairing (n • ω - (j : ℕ) • D.root i) (D.coroot l)) m)) •
        baseChangeMonomialLatticeBasis K hω n R j :=
  one_tmul_smul_basis_eq hω R <| by
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_homogeneousModule (laurentParameter_ne_zero K) hω (n := n)
    rw [← simpleToralBinomial_smul_of_mem_weightSpace
      (homogeneousBasis_mem_weightSpace (laurentParameter_ne_zero K) hω j) l
      (quantumFactorial_ne_zero ((isGenericQuantumParameter_laurentParameter K).pow
        (D.symmetrizer_pos l)) m), homogeneousModule_smul]

end Torus

end TauCeti.QuantumPlane
