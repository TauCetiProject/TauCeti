/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.BaseChange
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Coproduct
public import TauCeti.QuantumGroups.QuantumPlane.WeylComparison
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Dual.Basis
import TauCeti.QuantumGroups.QuantumPlane.InvariantForm
import Mathlib.Tactic.Ring

/-!
# The duality between the monomial lattice and the Weyl lattice in rank one

Let `A = ℤ[v, v⁻¹]`, let `K` be a field with an injective map `A → K`, and let `D` be a Cartan datum
with one simple root `αᵢ`, `ω` a weight with `⟨ω, hᵢ⟩ = 1`, and `vᵢ = v^(dᵢ)`. Let `M_A(n)` be the
monomial lattice in the degree-`n` part of the quantum plane, with basis `w_j = y^j x^(n - j)`, and
`V_A(nω)` the Weyl lattice, with basis `b_j = Fᵢ^(j) v_(nω)` and dual basis `φ_0, …, φ_n`. This file
constructs the isomorphism of `A`-modules

`T_n : M_A(n) ≃ Hom_A(V_A(nω), A)`, `T_n w_j = (-1)^j vᵢ^(j (j + 1 - n)) φ_(n - j)`,

its inverse and its scalar extensions. Let the integral form `U_A` act on the dual by
`(x φ)(z) = φ(S(x) z)`, with `S` the antipode. When `αᵢ = 2ω`, as for the simply connected datum,
`T_n` is a map of `U_A`-modules. In general it need not commute with `K_y`: the weights of `w_j` and
`φ_(n - j)` differ by `n (2ω - αᵢ)`.

The equivariance is proved over `K`. There `[n]_(vᵢ)! T_n` is the invariant form of
`TauCeti.QuantumPlane.homogeneousForm`, through the map from `V(nω)` to the degree-`n` part.

## Main definitions

* `TauCeti.QuantumPlane.weylDualityScalar`: the unit `(-1)^j u^(j (j + 1 - n))`.
* `TauCeti.QuantumPlane.monomialLatticeEquivDual`: the isomorphism `T_n`.
* `TauCeti.QuantumPlane.baseChangeMonomialLatticeEquivDual`: its scalar extension
  `R ⊗_A M_A(n) ≃ Hom_R(R ⊗_A V_A(nω), R)` to a commutative `A`-algebra `R`.

## Main results

* `TauCeti.QuantumPlane.monomialLatticeEquivDual_homogeneousBasis`: the values of `T_n w_j` on the
  `b_m`.
* `TauCeti.QuantumPlane.monomialLatticeBasis_repr_monomialLatticeEquivDual_symm`: the coefficients
  of `T_n⁻¹ φ`.
* `TauCeti.QuantumPlane.monomialLatticeEquivDual_smul`: `T_n` is a map of `U_A`-modules, when
  `αᵢ = 2ω`.
* `TauCeti.QuantumPlane.baseChangeMonomialLatticeEquivDual_homogeneousBasis`: the values of the
  scalar extension of `T_n` on the bases `1 ⊗ w_j` and `1 ⊗ b_m`.
* `TauCeti.QuantumPlane.baseChangeMonomialLatticeEquivDual_apply_basis`: the value of the scalar
  extension of `T_n` at `1 ⊗ b_m`, for an arbitrary argument.
* `TauCeti.QuantumPlane.baseChangeMonomialLatticeEquivDual_tmul_smul`: the scalar extension of `T_n`
  is a map of `R ⊗_A U_A`-modules, when `αᵢ = 2ω`.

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

/-! ### The scalars -/

section Scalar

variable {R S : Type*} [Ring R] [Ring S]

/-- The unit `(-1)^j u^(j (j + 1 - n))`, by which the duality `T_n` multiplies a dual basis
vector. -/
def weylDualityScalar (u : Rˣ) (n j : ℕ) : Rˣ := (-1) ^ j * u ^ ((j : ℤ) * (j + 1 - n))

theorem weylDualityScalar_def (u : Rˣ) (n j : ℕ) :
    weylDualityScalar u n j = (-1) ^ j * u ^ ((j : ℤ) * (j + 1 - n)) := (rfl)

/-- The scalars are compatible with ring homomorphisms. -/
theorem map_weylDualityScalar (φ : R →+* S) (u : Rˣ) (n j : ℕ) :
    Units.map (φ : R →* S) (weylDualityScalar u n j) =
      weylDualityScalar (Units.map (φ : R →* S) u) n j := by
  have h : Units.map (φ : R →* S) (-1) = -1 := Units.ext (by simp)
  rw [weylDualityScalar_def, weylDualityScalar_def, map_mul, map_pow, map_zpow, h]

/-- For `n = 3` the scalars are `1, -u⁻¹, 1, -u³`. -/
example (u : Rˣ) : weylDualityScalar u 3 0 = 1 ∧ weylDualityScalar u 3 1 = -u⁻¹ ∧
    weylDualityScalar u 3 2 = 1 ∧ weylDualityScalar u 3 3 = -u ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [weylDualityScalar_def, pow_succ, zpow_ofNat]

end Scalar

/-- If a bilinear map `B` pairs the basis vector `b_j` with `z` to `a j` for `j + m = n` and to `0`
otherwise, then `y ↦ B y z` is `a (n - m)` times the coordinate function of `b_(n - m)`. -/
private theorem flip_eq_smul_coord_rev {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {n : ℕ} (b : Basis (Fin (n + 1)) R M)
    (B : M →ₗ[R] Dual R N) {z : N} {m : Fin (n + 1)} (a : ℕ → R)
    (h : ∀ j, B (b j) z = if (j : ℕ) + m = n then a j else 0) :
    B.flip z = a m.rev • b.coord m.rev := by
  refine b.ext fun j => ?_
  have hj : j = m.rev ↔ (j : ℕ) + m = n := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  rw [LinearMap.flip_apply, h, LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self]
  by_cases hjm : j = m.rev
  · simp [← hjm, hj.mp hjm]
  · simp [hjm, mt hj.mpr hjm]

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq ι] [Subsingleton ι]
  {D : CartanDatum ι X Y} [Field K] [Algebra ℤ[T;T⁻¹] K] [FaithfulSMul ℤ[T;T⁻¹] K] {i : ι} {ω : X}
  (hω : D.coweight ω i = 1) {n : ℕ}

local notation "v" => laurentParameter K
local notation "u" => (genericUnit ℤ ^ D.symmetrizer i : ℤ[T;T⁻¹]ˣ)

omit [DecidableEq ι] [Subsingleton ι] [FaithfulSMul ℤ[T;T⁻¹] K] in
private theorem algebraMap_weylDualityScalar (n j : ℕ) :
    algebraMap ℤ[T;T⁻¹] K (weylDualityScalar u n j) =
      (-1) ^ j * (v ^ D.symmetrizer i) ^ ((j : ℤ) * (j + 1 - n)) := by
  have h := congrArg Units.val (map_weylDualityScalar (algebraMap ℤ[T;T⁻¹] K) u n j)
  rw [Units.coe_map, MonoidHom.coe_ofClass] at h
  rw [h, weylDualityScalar_def]
  simp [genericUnit_val]

variable (K n) in
/-- The basis `b_j` for `⟨nω, hᵢ⟩ = n`. -/
private def weylBasis :
    Basis (Fin (n + 1)) ℤ[T;T⁻¹] ((weylLattice D K (n • ω)).restrictScalars ℤ[T;T⁻¹]) :=
  weylLatticeBasisOfSubsingleton i (by rw [D.coweight_nsmul, hω, nsmul_one])

variable (K n) in
/-- `T_n` on the lattices as `A`-submodules of the ambient modules. -/
private def dualityAux :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹] ≃ₗ[ℤ[T;T⁻¹]]
      Dual ℤ[T;T⁻¹] ((weylLattice D K (n • ω)).restrictScalars ℤ[T;T⁻¹]) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  (monomialLatticeBasis K hω n).equiv
    (((weylBasis K hω n).dualBasis.reindex Fin.revPerm).unitsSMul
      fun j => weylDualityScalar u n j) (Equiv.refl _)

private theorem dualityAux_basis (j m : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    dualityAux K hω n (monomialLatticeBasis K hω n j) (weylBasis K hω n m) =
      if (j : ℕ) + m = n then (weylDualityScalar u n j : ℤ[T;T⁻¹]) else 0 := by
  intro _ _
  have h : j.rev = m ↔ (j : ℕ) + m = n := by
    rw [Fin.ext_iff, Fin.val_rev]
    omega
  simp [dualityAux, Basis.unitsSMul_apply, Units.smul_def, Finsupp.single_apply, h]

/-- `T_n` is a multiple of the invariant form. -/
private theorem algebraMap_dualityAux :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (w : (monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹])
      (z : (weylLattice D K (n • ω)).restrictScalars ℤ[T;T⁻¹]),
      algebraMap ℤ[T;T⁻¹] K (dualityAux K hω n w z) * quantumFactorial (v ^ D.symmetrizer i) n =
        homogeneousForm _ n w (ofIrreducibleIntegrable (laurentParameter_ne_zero K) hω n z) := by
  intro _ _ w z
  have _ := isScalarTower_homogeneousModule (laurentParameter_ne_zero K) hω (n := n)
  let g₁ := LinearMap.mk₂ ℤ[T;T⁻¹]
    (fun (w : (monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹])
      (z : (weylLattice D K (n • ω)).restrictScalars ℤ[T;T⁻¹]) =>
      algebraMap ℤ[T;T⁻¹] K (dualityAux K hω n w z) * quantumFactorial (v ^ D.symmetrizer i) n)
    (by intros; simp [add_mul]) (by intros; simp [Algebra.smul_def, mul_assoc])
    (by intros; simp [add_mul]) (by intros; simp [Algebra.smul_def, mul_assoc])
  let g₂ := LinearMap.mk₂ ℤ[T;T⁻¹]
    (fun (w : (monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹])
      (z : (weylLattice D K (n • ω)).restrictScalars ℤ[T;T⁻¹]) =>
      homogeneousForm _ n (w : homogeneousSubmodule (v ^ D.symmetrizer i) n)
        (ofIrreducibleIntegrable (laurentParameter_ne_zero K) hω n z))
    (by intros; simp) (by intros; simp [← algebraMap_smul K])
    (by intros; simp) (by intros; simp [← algebraMap_smul K])
  suffices h : g₁ = g₂ from LinearMap.congr_fun (LinearMap.congr_fun h w) z
  refine LinearMap.ext_basis (monomialLatticeBasis K hω n) (weylBasis K hω n) fun j m => ?_
  have hfac := quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i))
  simp only [g₁, g₂, LinearMap.mk₂_apply]
  rw [dualityAux_basis, coe_monomialLatticeBasis_apply, weylBasis,
    coe_weylLatticeBasisOfSubsingleton_apply,
    ofIrreducibleIntegrable_quantumDividedPower_f_smul_highestVector _ hω i (hfac m), map_smul,
    homogeneousForm_basis]
  have hm := m.is_le
  split_ifs with h
  · rw [algebraMap_weylDualityScalar,
      ← quantumBinomial_mul_quantumFactorial_mul_quantumFactorial (v ^ D.symmetrizer i) hm,
      show n - (m : ℕ) = j by omega, show n - (j : ℕ) = m by omega, smul_eq_mul]
    ring
  · simp

/-! ### The duality -/

variable (K n) in
/-- **The duality** `T_n : M_A(n) ≃ Hom_A(V_A(nω), A)` from the monomial lattice to the dual of the
Weyl lattice, with `T_n w_j = (-1)^j vᵢ^(j (j + 1 - n)) φ_(n - j)`, where `φ_0, …, φ_n` is the basis
dual to `b_j = Fᵢ^(j) v_(nω)`. -/
def monomialLatticeEquivDual :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    monomialLattice K hω n ≃ₗ[ℤ[T;T⁻¹]] Dual ℤ[T;T⁻¹] (weylLattice D K (n • ω)) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  ((Submodule.restrictScalarsEquiv ℤ[T;T⁻¹] _ _ (monomialLattice K hω n)).restrictScalars
    ℤ[T;T⁻¹]).symm.trans <| (dualityAux K hω n).trans <| Dual.congr <|
      (Submodule.restrictScalarsEquiv ℤ[T;T⁻¹] _ _ (weylLattice D K (n • ω))).restrictScalars
        ℤ[T;T⁻¹]

private theorem monomialLatticeEquivDual_eq_dualityAux :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (w : monomialLattice K hω n) (z : weylLattice D K (n • ω)),
      monomialLatticeEquivDual K hω n w z =
        dualityAux K hω n ⟨w, w.property⟩ ⟨z, z.property⟩ := by
  intro _ _ w z
  rw [monomialLatticeEquivDual, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    Dual.congr_apply_apply]
  -- `Submodule.restrictScalarsEquiv` does not change the underlying vectors.
  rfl

/-- The vector `b_m` of the Weyl lattice is the basis vector `weylBasis K hω n m`. -/
private theorem mk_quantumDividedPower_f_smul_highestVector (m : Fin (n + 1)) :
    (⟨quantumDividedPower (v ^ D.symmetrizer i) (f D v i) m • highestVector D v (n • ω),
      smul_mem_weylLattice (quantumDividedPower_f_mem_integralForm i m)
        highestVector_mem_weylLattice⟩ : weylLattice D K (n • ω)) =
      ⟨weylBasis K hω n m, (weylBasis K hω n m).property⟩ :=
  Subtype.ext (coe_weylLatticeBasisOfSubsingleton_apply i _ m).symm

/-- `[n]! T_n` is the invariant form on the degree-`n` part, through the map from `V(nω)`. -/
private theorem algebraMap_monomialLatticeEquivDual :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (w : monomialLattice K hω n) (z : weylLattice D K (n • ω)),
      algebraMap ℤ[T;T⁻¹] K (monomialLatticeEquivDual K hω n w z) *
          quantumFactorial (v ^ D.symmetrizer i) n =
        homogeneousForm _ n (w : homogeneousSubmodule (v ^ D.symmetrizer i) n)
          (ofIrreducibleIntegrable (laurentParameter_ne_zero K) hω n z) := by
  intro _ _ w z
  rw [monomialLatticeEquivDual_eq_dualityAux, algebraMap_dualityAux]

/-- `T_n w` takes the value `(-1)^(n - m) vᵢ^((n - m) (1 - m)) a_(n - m)` at `b_m`, where `a_j` is
the coefficient of `w` at `w_j`. -/
theorem monomialLatticeEquivDual_quantumDividedPower_f :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (w : monomialLattice K hω n) (m : Fin (n + 1)),
      monomialLatticeEquivDual K hω n w
          ⟨quantumDividedPower (v ^ D.symmetrizer i) (f D v i) m • highestVector D v (n • ω),
            smul_mem_weylLattice (quantumDividedPower_f_mem_integralForm i m)
              highestVector_mem_weylLattice⟩ =
        weylDualityScalar u n m.rev * (monomialLatticeBasis K hω n).repr ⟨w, w.property⟩ m.rev := by
  intro _ _ w m
  rw [mk_quantumDividedPower_f_smul_highestVector hω, monomialLatticeEquivDual_eq_dualityAux]
  have h : (dualityAux K hω n).toLinearMap.flip (weylBasis K hω n m) =
      (weylDualityScalar u n m.rev : ℤ[T;T⁻¹]) • (monomialLatticeBasis K hω n).coord m.rev :=
    flip_eq_smul_coord_rev (monomialLatticeBasis K hω n) (dualityAux K hω n).toLinearMap
      (fun j => (weylDualityScalar u n j : ℤ[T;T⁻¹])) fun j => by
        rw [LinearEquiv.coe_toLinearMap, dualityAux_basis]
  exact LinearMap.congr_fun h ⟨w, w.property⟩

/-- `T_n w_j` takes the value `(-1)^j vᵢ^(j (j + 1 - n))` at `b_(n - j)` and `0` at the other
`b_m`. -/
@[simp]
theorem monomialLatticeEquivDual_homogeneousBasis (j m : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    monomialLatticeEquivDual K hω n
        ⟨homogeneousBasis _ n j, homogeneousBasis_mem_monomialLattice hω j⟩
        ⟨quantumDividedPower (v ^ D.symmetrizer i) (f D v i) m • highestVector D v (n • ω),
          smul_mem_weylLattice (quantumDividedPower_f_mem_integralForm i m)
            highestVector_mem_weylLattice⟩ =
      if (j : ℕ) + m = n then (weylDualityScalar u n j : ℤ[T;T⁻¹]) else 0 := by
  intro _ _
  have hw : (⟨homogeneousBasis _ n j, homogeneousBasis_mem_monomialLattice hω j⟩ :
      (monomialLattice K hω n).restrictScalars ℤ[T;T⁻¹]) = monomialLatticeBasis K hω n j :=
    Subtype.ext (coe_monomialLatticeBasis_apply hω j).symm
  rw [mk_quantumDividedPower_f_smul_highestVector hω, monomialLatticeEquivDual_eq_dualityAux, hw]
  exact dualityAux_basis hω j m

/-- The coefficients of `T_n⁻¹ φ`: at `w_j` it is `(-1)^j vᵢ^(-j (j + 1 - n)) φ(b_(n - j))`. -/
theorem monomialLatticeBasis_repr_monomialLatticeEquivDual_symm
    (φ : Dual ℤ[T;T⁻¹] (weylLattice D K (n • ω))) (j : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    (monomialLatticeBasis K hω n).repr ⟨(monomialLatticeEquivDual K hω n).symm φ,
        ((monomialLatticeEquivDual K hω n).symm φ).property⟩ j =
      ((weylDualityScalar u n j)⁻¹ : ℤ[T;T⁻¹]ˣ) *
        φ ⟨quantumDividedPower (v ^ D.symmetrizer i) (f D v i) j.rev • highestVector D v (n • ω),
          smul_mem_weylLattice (quantumDividedPower_f_mem_integralForm i j.rev)
            highestVector_mem_weylLattice⟩ := by
  intro _ _
  have h := monomialLatticeEquivDual_quantumDividedPower_f hω
    ((monomialLatticeEquivDual K hω n).symm φ) j.rev
  rw [LinearEquiv.apply_symm_apply, Fin.rev_rev] at h
  rw [h, Units.inv_mul_cancel_left]

/-- **`T_n` is a map of `U_A`-modules** for the action `(x φ)(z) = φ(S(x) z)` of `U_A` on the dual,
with `S` the antipode, when `αᵢ = 2ω`. -/
theorem monomialLatticeEquivDual_smul (hα : D.root i = 2 • ω) (x : integralForm D K) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (w : monomialLattice K hω n) (z : weylLattice D K (n • ω)),
      monomialLatticeEquivDual K hω n (x • w) z =
        monomialLatticeEquivDual K hω n w
          (isStableUnderHopfOps_integralForm.antipode x • z) := by
  intro _ _ w z
  have hn := quantumFactorial_ne_zero
    ((isGenericQuantumParameter_laurentParameter K).pow (D.symmetrizer_pos i)) n
  refine FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] K (mul_right_cancel₀ hn ?_)
  rw [algebraMap_monomialLatticeEquivDual, algebraMap_monomialLatticeEquivDual,
    Submodule.coe_smul, Submodule.coe_smul, Subalgebra.smul_def, Subalgebra.smul_def,
    Subalgebra.IsStableUnderHopfOps.coe_antipode, hopfAlgebra_antipode, LinearEquiv.coe_toLinearMap,
    homogeneousModule_smul, homogeneousForm_homogeneousAction_left _ hω hα, map_smul,
    homogeneousModule_smul]

/-! ### Scalar extension -/

variable (R : Type*) [CommRing R] [Algebra ℤ[T;T⁻¹] R]

variable (K n) in
/-- The scalar extension of the duality `T_n` to a commutative `A`-algebra `R`:
`R ⊗_A M_A(n) ≃ Hom_R(R ⊗_A V_A(nω), R)`. -/
def baseChangeMonomialLatticeEquivDual :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n ≃ₗ[R]
      Dual R (R ⊗[ℤ[T;T⁻¹]] weylLattice D K (n • ω)) :=
  let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
  have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
  have _ := Module.Free.of_basis (weylBasis K hω n)
  have _ := Module.Finite.of_basis (weylBasis K hω n)
  let e := (Submodule.restrictScalarsEquiv ℤ[T;T⁻¹] _ _
    (weylLattice D K (n • ω))).restrictScalars ℤ[T;T⁻¹]
  have _ := Module.Free.of_equiv e
  have _ := Module.Finite.equiv e
  ((monomialLatticeEquivDual K hω n).baseChange ℤ[T;T⁻¹] R _ _).trans
    (TensorProduct.isBaseChange ℤ[T;T⁻¹] (weylLattice D K (n • ω)) R).toDualBaseChange

@[simp]
theorem baseChangeMonomialLatticeEquivDual_tmul_tmul (r s : R) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (w : monomialLattice K hω n) (z : weylLattice D K (n • ω)),
      baseChangeMonomialLatticeEquivDual K hω n R (r ⊗ₜ w) (s ⊗ₜ z) =
        r * s * algebraMap ℤ[T;T⁻¹] R (monomialLatticeEquivDual K hω n w z) := by
  intro _ _ w z
  rw [baseChangeMonomialLatticeEquivDual, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul]
  have hs : s ⊗ₜ[ℤ[T;T⁻¹]] z = s • TensorProduct.mk ℤ[T;T⁻¹] R (weylLattice D K (n • ω)) 1 z := by
    rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hs, map_smul, IsBaseChange.toDualBaseChange_tmul, smul_eq_mul]
  ring

/-- The scalar extension of `T_n` takes `1 ⊗ w_j` to the functional with value
`(-1)^j uᵢ^(j (j + 1 - n))` at `1 ⊗ b_(n - j)` and `0` at the other `1 ⊗ b_m`, for the image `uᵢ` of
`vᵢ` in `R`. -/
theorem baseChangeMonomialLatticeEquivDual_homogeneousBasis (hn : D.coweight (n • ω) i = n)
    (j m : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    baseChangeMonomialLatticeEquivDual K hω n R
        (1 ⊗ₜ ⟨homogeneousBasis _ n j, homogeneousBasis_mem_monomialLattice hω j⟩)
        (baseChangeWeylLatticeBasisOfSubsingleton R i hn m) =
      if (j : ℕ) + m = n then
        (weylDualityScalar (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) u) n j : R)
      else 0 := by
  intro _ _
  have hb : (⟨_, quantumDividedPower_f_mem_integralForm i m⟩ : integralForm D K) •
      weylLatticeHighestVector D K (n • ω) =
        ⟨quantumDividedPower (v ^ D.symmetrizer i) (f D v i) m • highestVector D v (n • ω),
          smul_mem_weylLattice (quantumDividedPower_f_mem_integralForm i m)
            highestVector_mem_weylLattice⟩ :=
    Subtype.ext (by rw [Submodule.coe_smul, coe_weylLatticeHighestVector, Subalgebra.smul_def])
  rw [baseChangeWeylLatticeBasisOfSubsingleton_apply, baseChangeMonomialLatticeEquivDual_tmul_tmul,
    hb, monomialLatticeEquivDual_homogeneousBasis, ← map_weylDualityScalar]
  split_ifs <;> simp

/-- The value of the scalar extension of `T_n` at `1 ⊗ b_m`, for an arbitrary argument. -/
theorem baseChangeMonomialLatticeEquivDual_apply_basis (m : Fin (n + 1)) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ y : R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n,
      baseChangeMonomialLatticeEquivDual K hω n R y
          (baseChangeWeylLatticeBasisOfSubsingleton R i
            (D.coweight_nsmul_of_coweight_eq_one hω n) m) =
        (weylDualityScalar (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) u) n m.rev : R) *
          (baseChangeMonomialLatticeBasis K hω n R).repr y m.rev := by
  intro _ _ y
  refine LinearMap.congr_fun (flip_eq_smul_coord_rev (baseChangeMonomialLatticeBasis K hω n R)
    (baseChangeMonomialLatticeEquivDual K hω n R).toLinearMap
    (fun j => (weylDualityScalar (Units.map (algebraMap ℤ[T;T⁻¹] R : ℤ[T;T⁻¹] →* R) u) n j : R))
    fun j => ?_) y
  rw [LinearEquiv.coe_toLinearMap, baseChangeMonomialLatticeBasis_apply,
    baseChangeMonomialLatticeEquivDual_homogeneousBasis]

attribute [local instance low] CentralBaseChange.module

/-- The scalar extension of `T_n` is a map of `R ⊗_A U_A`-modules, for the action on the dual
through `r ⊗ x ↦ r ⊗ S(x)`, when `αᵢ = 2ω`. -/
theorem baseChangeMonomialLatticeEquivDual_tmul_smul (hα : D.root i = 2 • ω) (r : R)
    (x : integralForm D K) :
    let _ := homogeneousModule (laurentParameter_ne_zero K) hω n
    have _ := isScalarTower_laurentPolynomial_homogeneousModule (K := K) hω (n := n)
    ∀ (m : R ⊗[ℤ[T;T⁻¹]] monomialLattice K hω n) (y : R ⊗[ℤ[T;T⁻¹]] weylLattice D K (n • ω)),
      baseChangeMonomialLatticeEquivDual K hω n R ((r ⊗ₜ[ℤ[T;T⁻¹]] x) • m) y =
        baseChangeMonomialLatticeEquivDual K hω n R m
          ((r ⊗ₜ[ℤ[T;T⁻¹]] isStableUnderHopfOps_integralForm.antipode x) • y) := by
  intro _ _ m y
  induction m using TensorProduct.inductionOn with
  | add m m' h h' => simp only [smul_add, map_add, LinearMap.add_apply, h, h']
  | tmul s w =>
    induction y using TensorProduct.inductionOn with
    | add y y' h h' => simp only [smul_add, map_add, h, h']
    | tmul s' z =>
      rw [CentralBaseChange.tmul_smul_tmul, CentralBaseChange.tmul_smul_tmul,
        baseChangeMonomialLatticeEquivDual_tmul_tmul, baseChangeMonomialLatticeEquivDual_tmul_tmul,
        monomialLatticeEquivDual_smul hω hα]
      ring

end TauCeti.QuantumPlane
