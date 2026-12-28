/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.BaseChange
public import TauCeti.QuantumGroups.QuantumPlane.MonomialLattice
import Mathlib.RingTheory.TensorProduct.Free
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.LinearAlgebra.Basis.KernelRange

/-!
# The comparison of the Weyl lattice with the monomial lattice in rank one

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an injective map `A → K`, and let `D` be a Cartan datum
with one simple root `αᵢ`, `ω` a weight with `⟨ω, hᵢ⟩ = 1`, and `vᵢ = v^(dᵢ)`. The map

`C_n : V_A(nω) → M_A(n)`, `b_j = Fᵢ^(j) v_(nω) ↦ [n choose j]_(vᵢ) w_j`,

of `TauCeti.QuantumPlane.weylLatticeToMonomialLattice` goes from the Weyl lattice to the monomial
lattice in the degree-`n` part of the quantum plane. It is diagonal in the `A`-bases
`b_0, …, b_n` and `w_0, …, w_n`. This file draws the consequences.

## Main definitions

* `TauCeti.QuantumPlane.baseChangeMonomialLatticeBasis`: the basis `1 ⊗ w_j` of `R ⊗_A M_A(n)`, for
  a commutative `A`-algebra `R`.
* `TauCeti.QuantumPlane.baseChangeWeylLatticeToMonomialLattice`: the scalar extension of `C_n` to a
  commutative `A`-algebra `R`, as a map of `R ⊗_A U_A`-modules.
* `TauCeti.QuantumPlane.weylLatticeToMonomialLatticeCokernelEquiv`: the cokernel of `C_n` is
  `∏_j A ⧸ ([n choose j]_(vᵢ))`.

## Main results

* `TauCeti.QuantumPlane.weylLatticeToMonomialLattice_bijective_iff`: `C_n` is bijective exactly for
  `n ≤ 1`.
* `TauCeti.QuantumPlane.mem_range_weylLatticeToMonomialLattice_two_iff`: for `n = 2`, an element of
  `M_A(2)` is in the image of `C_2` exactly when `vᵢ + vᵢ⁻¹` divides its coefficient at `w_1 = yx`.
* `TauCeti.QuantumPlane.ker_baseChange_weylLatticeToMonomialLattice` and
  `TauCeti.QuantumPlane.range_baseChange_weylLatticeToMonomialLattice`: over a field `k` over `A`,
  the kernel of `k ⊗ C_n` is spanned by the `1 ⊗ b_j` for which `[n choose j]_(vᵢ)` vanishes in `k`,
  and its image by the `1 ⊗ w_j` for which it does not.

* `TauCeti.QuantumPlane.restrictScalars_ker_baseChangeWeylLatticeToMonomialLattice` and
  `TauCeti.QuantumPlane.restrictScalars_range_baseChangeWeylLatticeToMonomialLattice`: the same for
  the kernel and the image of the map of `R ⊗_A U_A`-modules.
* `TauCeti.QuantumPlane.ker_baseChangeWeylLatticeToMonomialLattice_eq_bot_iff`: over an integral
  domain `R` over `A`, this kernel is `0` if and only if no `[n choose j]_(vᵢ)` with `j ≤ n`
  vanishes in `R`.

## References

* H. H. Andersen, P. Polo, K. Wen, *Representations of quantum algebras*, Invent. Math. 104
  (1991), 1–59, Propositions 1.22 and 3.3.
-/

public section

noncomputable section

open LaurentPolynomial
open _root_.Module
open scoped TensorProduct

namespace TauCeti.QuantumPlane

open QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Subsingleton ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K] {i : ι} {ω : X}

local notation "v" => laurentParameter K

variable [FaithfulSMul ℤ[T;T⁻¹] K] (hω : D.coweight ω i = 1) {n : ℕ}

/-! ### The comparison map in the two bases -/

variable (K n) in
/-- The basis `w_j` of the monomial lattice, for its structure of `ℤ[v, v⁻¹]`-module as a module
over `U_A`. -/
private def monomialBasis :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    Basis (Fin (n + 1)) ℤ[T;T⁻¹] (monomialLattice K hω n) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  (monomialLatticeBasis K hω n).map
    ((Submodule.restrictScalarsEquiv ℤ[T;T⁻¹] _ _ (monomialLattice K hω n)).restrictScalars
      ℤ[T;T⁻¹])

private theorem coe_monomialBasis (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (monomialBasis K hω n j : homogeneousSubmodule (v ^ D.symmetrizer i) n) =
      homogeneousBasis (v ^ D.symmetrizer i) n j := by
  intro _ _
  rw [monomialBasis, Basis.map_apply, LinearEquiv.restrictScalars_apply]
  -- `Submodule.restrictScalarsEquiv` does not change the underlying vector.
  exact coe_monomialLatticeBasis_apply hω j

/-- The coordinates in `monomialBasis` are those in `monomialLatticeBasis`. -/
private theorem monomialBasis_repr :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ w : monomialLattice K hω n,
      (monomialBasis K hω n).repr w = (monomialLatticeBasis K hω n).repr ⟨w, w.property⟩ := by
  intro _ _ w
  rw [monomialBasis, Basis.map_repr, LinearEquiv.trans_apply]
  -- `Submodule.restrictScalarsEquiv` does not change the underlying vector.
  rfl

/-- `C_n b_j = [n choose j]_(vᵢ) w_j`. -/
private theorem weylLatticeToMonomialLattice_basis (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (weylLatticeToMonomialLattice K hω n).restrictScalars ℤ[T;T⁻¹]
        (weylLatticeModuleBasisOfSubsingleton i (D.coweight_nsmul_of_coweight_eq_one hω n) j) =
      laurentQuantumBinomialAt D i n j • monomialBasis K hω n j := by
  intro _ _
  refine Subtype.ext ?_
  have hj := quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) j
  rw [LinearMap.restrictScalars_apply, coe_weylLatticeToMonomialLattice_apply,
    coe_weylLatticeModuleBasisOfSubsingleton_apply,
    ofIrreducibleIntegrable_quantumDividedPower_f_smul_highestVector _ hω i hj,
    Submodule.coe_smul_of_tower, coe_monomialBasis, ← algebraMap_laurentQuantumBinomialAt,
    algebraMap_smul]

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

variable (K n) in
/-- The basis `1 ⊗ w_j`, `0 ≤ j ≤ n`, of the scalar extension `R ⊗_A M_A(n)` of the monomial lattice
to a commutative `A`-algebra `R`. -/
def baseChangeMonomialLatticeBasis :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    Basis (Fin (n + 1)) R (R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  Algebra.TensorProduct.basis R (monomialBasis K hω n)

@[simp]
theorem baseChangeMonomialLatticeBasis_apply (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    baseChangeMonomialLatticeBasis K hω n R j = (1 : R) ⊗ₜ[ℤ[T;T⁻¹]]
      (⟨homogeneousBasis (v ^ D.symmetrizer i) n j, homogeneousBasis_mem_monomialLattice hω j⟩ :
        monomialLattice K hω n) := by
  intro _ _
  rw [baseChangeMonomialLatticeBasis, Algebra.TensorProduct.basis_apply]
  exact congrArg _ (Subtype.ext (coe_monomialBasis hω j))

/-- The scalar extension of `C_n` to `R` maps `1 ⊗ b_j` to the image of `[n choose j]_(vᵢ)` in `R`
times `1 ⊗ w_j`. -/
theorem baseChange_weylLatticeToMonomialLattice_basis (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ((weylLatticeToMonomialLattice K hω n).restrictScalars ℤ[T;T⁻¹]).baseChange R
        (baseChangeWeylLatticeBasisOfSubsingleton R i
          (D.coweight_nsmul_of_coweight_eq_one hω n) j) =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) •
        baseChangeMonomialLatticeBasis K hω n R j := by
  intro _ _
  rw [baseChangeWeylLatticeBasisOfSubsingleton_eq_one_tmul, LinearMap.baseChange_tmul,
    weylLatticeToMonomialLattice_basis, TensorProduct.tmul_smul, baseChangeMonomialLatticeBasis,
    Algebra.TensorProduct.basis_apply, algebraMap_smul]

/-! ### Image, bijectivity and cokernel over `ℤ[v, v⁻¹]` -/

/-- An element of `M_A(n)` is in the image of `C_n` exactly when `[n choose j]_(vᵢ)` divides its
coefficient at `w_j`, for every `j`. -/
theorem mem_range_weylLatticeToMonomialLattice_iff :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ w : monomialLattice K hω n,
      w ∈ LinearMap.range (weylLatticeToMonomialLattice K hω n) ↔
        ∀ j : Fin (n + 1),
          laurentQuantumBinomialAt D i n j ∣
            (monomialLatticeBasis K hω n).repr ⟨w, w.property⟩ j := by
  intro _ _ w
  rw [← monomialBasis_repr hω w, ← (weylLatticeModuleBasisOfSubsingleton (K := K) i
    (D.coweight_nsmul_of_coweight_eq_one hω n)).mem_range_iff_of_apply_eq_smul
    (monomialBasis K hω n) (weylLatticeToMonomialLattice_basis hω),
    LinearMap.range_restrictScalars, Submodule.restrictScalars_mem]

/-- For `n = 2`, an element of `M_A(2)` is in the image of `C_2` exactly when `vᵢ + vᵢ⁻¹` divides
its coefficient at `w_1 = yx`. -/
theorem mem_range_weylLatticeToMonomialLattice_two_iff :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω 2
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := 2)
    ∀ w : monomialLattice K hω 2,
      w ∈ LinearMap.range (weylLatticeToMonomialLattice K hω 2) ↔
        (T (D.symmetrizer i) + T (-D.symmetrizer i) : ℤ[T;T⁻¹]) ∣
          (monomialLatticeBasis K hω 2).repr ⟨w, w.property⟩ 1 := by
  intro _ _ w
  rw [mem_range_weylLatticeToMonomialLattice_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp [← laurentQuantumBinomialAt_two_one]

/-- **`C_n` is an isomorphism of the two lattices exactly for `n = 0` and `n = 1`.** -/
theorem weylLatticeToMonomialLattice_bijective_iff :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    Function.Bijective (weylLatticeToMonomialLattice K hω n) ↔ n ≤ 1 := by
  intro _
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  have hinj := weylLatticeToMonomialLattice_injective (K := K) hω (n := n)
    (quantumFactorial_ne_zero
      ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) n)
  have hsurj := (weylLatticeModuleBasisOfSubsingleton (K := K) i
    (D.coweight_nsmul_of_coweight_eq_one hω n)).surjective_iff_forall_isUnit_of_apply_eq_smul
    (monomialBasis K hω n) (weylLatticeToMonomialLattice_basis hω)
  rw [LinearMap.coe_restrictScalars] at hsurj
  rw [Function.Bijective, and_iff_right hinj, hsurj]
  simp_rw [isUnit_laurentQuantumBinomialAt_iff]
  refine ⟨fun h => ?_, fun h j => by omega⟩
  by_contra! hn
  have := h ⟨1, by omega⟩
  simp at this
  omega

variable (K n) in
/-- **The cokernel of `C_n`** is `∏_j A ⧸ ([n choose j]_(vᵢ))`, for `0 ≤ j ≤ n`: the class of
`∑_j a_j w_j` corresponds to the classes of the `a_j`. -/
def weylLatticeToMonomialLatticeCokernelEquiv :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (monomialLattice K hω n ⧸ LinearMap.range (weylLatticeToMonomialLattice K hω n))
      ≃ₗ[ℤ[T;T⁻¹]]
        ∀ j : Fin (n + 1), ℤ[T;T⁻¹] ⧸ Ideal.span {laurentQuantumBinomialAt D i n j} :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  (Submodule.Quotient.restrictScalarsEquiv ℤ[T;T⁻¹] _).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (LinearMap.range_restrictScalars _).symm).trans <|
      (weylLatticeModuleBasisOfSubsingleton (K := K) i
        (D.coweight_nsmul_of_coweight_eq_one hω n)).quotientRangeEquivPiSpan (monomialBasis K hω n)
        (weylLatticeToMonomialLattice_basis hω)

/-- The `j`-th component of the class of `w` is the class of its coefficient at `w_j`. -/
@[simp]
theorem weylLatticeToMonomialLatticeCokernelEquiv_mk :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (w : monomialLattice K hω n) (j : Fin (n + 1)),
      weylLatticeToMonomialLatticeCokernelEquiv K hω n (Submodule.Quotient.mk w) j =
        Ideal.Quotient.mk (Ideal.span {laurentQuantumBinomialAt D i n j})
          ((monomialLatticeBasis K hω n).repr ⟨w, w.property⟩ j) := by
  intro _ _ w j
  rw [weylLatticeToMonomialLatticeCokernelEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Submodule.Quotient.restrictScalarsEquiv_symm_mk, Submodule.quotEquivOfEq_mk,
    Basis.quotientRangeEquivPiSpan_mk_apply, monomialBasis_repr]

/-! ### Kernel and image after a specialization -/

/-- **The kernel of a specialization of `C_n`**, over a commutative `A`-algebra `R` without zero
divisors: it is spanned by the `1 ⊗ b_j` for which `[n choose j]_(vᵢ)` vanishes in `R`. -/
theorem ker_baseChange_weylLatticeToMonomialLattice [NoZeroDivisors R] :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker
        (((weylLatticeToMonomialLattice K hω n).restrictScalars ℤ[T;T⁻¹]).baseChange R) =
      Submodule.span R
        (baseChangeWeylLatticeBasisOfSubsingleton R i (D.coweight_nsmul_of_coweight_eq_one hω n) ''
          {j | algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) = 0}) := by
  intro _ _
  exact Basis.ker_eq_span_image_of_apply_eq_smul _ (baseChangeMonomialLatticeBasis K hω n R)
    (baseChange_weylLatticeToMonomialLattice_basis hω R)
    fun _ => mem_nonZeroDivisors_of_ne_zero

/-- **The image of a specialization of `C_n`** over a field `k`: it is spanned by the `1 ⊗ w_j` for
which `[n choose j]_(vᵢ)` does not vanish in `k`. -/
theorem range_baseChange_weylLatticeToMonomialLattice (k : Type*) [Field k]
    [Algebra ℤ[T;T⁻¹] k] :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.range
        (((weylLatticeToMonomialLattice K hω n).restrictScalars ℤ[T;T⁻¹]).baseChange k) =
      Submodule.span k (baseChangeMonomialLatticeBasis K hω n k ''
        {j | algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0}) := by
  intro _ _
  exact Basis.range_eq_span_image_of_apply_eq_smul _
    (baseChange_weylLatticeToMonomialLattice_basis hω k) fun _ => Ne.isUnit

/-! ### The scalar extension as a map of `R ⊗_A U_A`-modules -/

attribute [local instance low] CentralBaseChange.module

variable (K n) in
/-- The scalar extension of the comparison map `C_n : V_A(nω) → M_A(n)` to a commutative `A`-algebra
`R`, as a map of `R ⊗_A U_A`-modules. -/
def baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    R ⊗[ℤ[T;T⁻¹]] weylLattice D K (n • ω) →ₗ[R ⊗[ℤ[T;T⁻¹]] integralForm D K]
      R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  CentralBaseChange.map (A := ℤ[T;T⁻¹]) R (weylLatticeToMonomialLattice K hω n)

omit [FaithfulSMul ℤ[T;T⁻¹] K] in
@[simp]
theorem baseChangeWeylLatticeToMonomialLattice_tmul (r : R) (z : weylLattice D K (n • ω)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    baseChangeWeylLatticeToMonomialLattice K hω n R (r ⊗ₜ z) =
      r ⊗ₜ weylLatticeToMonomialLattice K hω n z := by
  intro _ _
  rw [baseChangeWeylLatticeToMonomialLattice, CentralBaseChange.map_tmul]

omit [FaithfulSMul ℤ[T;T⁻¹] K] in
/-- Over `R`, `baseChangeWeylLatticeToMonomialLattice` is `LinearMap.baseChange` of `C_n`. -/
theorem restrictScalars_baseChangeWeylLatticeToMonomialLattice :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (baseChangeWeylLatticeToMonomialLattice K hω n R).restrictScalars R =
      ((weylLatticeToMonomialLattice K hω n).restrictScalars ℤ[T;T⁻¹]).baseChange R := by
  intro _ _
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.restrictScalars_apply, baseChangeWeylLatticeToMonomialLattice,
    CentralBaseChange.coe_map, LinearMap.baseChange_eq_lTensor]

/-- `baseChangeWeylLatticeToMonomialLattice` maps `1 ⊗ b_j` to `[n choose j]_(vᵢ) (1 ⊗ w_j)`. -/
theorem baseChangeWeylLatticeToMonomialLattice_basis (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    baseChangeWeylLatticeToMonomialLattice K hω n R
        (baseChangeWeylLatticeBasisOfSubsingleton R i
          (D.coweight_nsmul_of_coweight_eq_one hω n) j) =
      algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) •
        baseChangeMonomialLatticeBasis K hω n R j := by
  intro _ _
  rw [← LinearMap.restrictScalars_apply R, restrictScalars_baseChangeWeylLatticeToMonomialLattice]
  exact baseChange_weylLatticeToMonomialLattice_basis hω R j

/-- **The kernel of the scalar extension of `C_n`**, over a commutative `A`-algebra `R` without zero
divisors: it is spanned over `R` by the `1 ⊗ b_j` for which `[n choose j]_(vᵢ)` vanishes in `R`. -/
theorem restrictScalars_ker_baseChangeWeylLatticeToMonomialLattice [NoZeroDivisors R] :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n R)).restrictScalars R =
      Submodule.span R
        (baseChangeWeylLatticeBasisOfSubsingleton R i (D.coweight_nsmul_of_coweight_eq_one hω n) ''
          {j | algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) = 0}) := by
  intro _ _
  rw [← LinearMap.ker_restrictScalars, restrictScalars_baseChangeWeylLatticeToMonomialLattice]
  exact ker_baseChange_weylLatticeToMonomialLattice hω R

/-- **The image of the scalar extension of `C_n`** to a field `k`: it is spanned over `k` by the
`1 ⊗ w_j` for which `[n choose j]_(vᵢ)` does not vanish in `k`. -/
theorem restrictScalars_range_baseChangeWeylLatticeToMonomialLattice (k : Type*) [Field k]
    [Algebra ℤ[T;T⁻¹] k] :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (LinearMap.range (baseChangeWeylLatticeToMonomialLattice K hω n k)).restrictScalars k =
      Submodule.span k (baseChangeMonomialLatticeBasis K hω n k ''
        {j | algebraMap ℤ[T;T⁻¹] k (laurentQuantumBinomialAt D i n j) ≠ 0}) := by
  intro _ _
  rw [← LinearMap.range_restrictScalars, restrictScalars_baseChangeWeylLatticeToMonomialLattice]
  exact range_baseChange_weylLatticeToMonomialLattice hω k

/-- Over an integral domain `R`, the kernel of the scalar extension of `C_n` is `0` if and only if
no `[n choose j]_(vᵢ)` with `j ≤ n` vanishes in `R`. -/
theorem ker_baseChangeWeylLatticeToMonomialLattice_eq_bot_iff [IsDomain R] :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    LinearMap.ker (baseChangeWeylLatticeToMonomialLattice K hω n R) = ⊥ ↔
      ∀ j ≤ n, algebraMap ℤ[T;T⁻¹] R (laurentQuantumBinomialAt D i n j) ≠ 0 := by
  intro _ _
  rw [LinearMap.ker_eq_bot, ← LinearMap.coe_restrictScalars R,
    Basis.injective_iff_forall_isLeftRegular_of_apply_eq_smul
      (baseChangeWeylLatticeBasisOfSubsingleton R i (D.coweight_nsmul_of_coweight_eq_one hω n))
      (baseChangeMonomialLatticeBasis K hω n R)
      (g := (baseChangeWeylLatticeToMonomialLattice K hω n R).restrictScalars R)
      (baseChangeWeylLatticeToMonomialLattice_basis hω R)]
  simp only [isLeftRegular_iff_isRegular, isRegular_iff_ne_zero]
  exact ⟨fun h j hj => h ⟨j, by omega⟩, fun h j => h j j.is_le⟩

end TauCeti.QuantumPlane
