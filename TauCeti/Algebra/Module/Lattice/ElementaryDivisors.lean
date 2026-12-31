/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.Algebra.Module.Lattice.BaseChange
public import TauCeti.Algebra.Module.Lattice.LengthIndex
public import TauCeti.Algebra.Module.Lattice.ZPowLattice
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.LinearAlgebra.TensorProduct.Lattice.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.OrderOfVanishing.Basic
import TauCeti.RingTheory.RamificationInertia.DiscreteValuationRing

/-!
# Elementary divisors of two full lattices

Let `R` be a discrete valuation ring with fraction field `K`. Two full lattices `L` and `M`
in a `K`-vector space have a relative position given by a multiset of integers. For every
uniformizer `t`, there is a basis `b` of `L` and an integer vector `a` such that the vectors
`t ^ (a i) • b i` form a basis of `M`. A negative exponent allows `M` to extend outside `L`.

In terms of the ambient space, some basis `B` of `V` spans `L` while the rescaled vectors
`t ^ (a i) • B i` span `M` (`Submodule.exists_eq_zpowLattice`).

`Submodule.latticeElementaryDivisors` is the multiset of these exponents. It determines
the relative position without choosing a uniformizer or keeping particular bases. Swapping
the lattices negates the exponents, and so does replacing both lattices by their integral duals
(`Submodule.latticeElementaryDivisors_dualLattice`). The elementary divisors of a tensor product
of two pairs of lattices are the pairwise sums of those of the factors
(`Submodule.latticeElementaryDivisors_map₂_tensorProductMk`). Rescaling `M` by `t ^ j` adds `j` to
every elementary divisor (`Submodule.latticeElementaryDivisors_zpow_smul`). Scalar extension
multiplies them by the ramification index. If every elementary divisor is at most `-i`, then `L` is
contained in the translate `t ^ i M` (`Submodule.le_zpow_smul_of_forall_le`).

Two pairs of full lattices, possibly in different `K`-vector spaces, have the same elementary
divisors exactly when a linear equivalence carries the first pair to the second
(`Submodule.latticeElementaryDivisors_eq_iff_exists_map_eq`).

The elementary divisors of `(L, M)` are nonnegative exactly when `M ≤ L`
(`Submodule.forall_latticeElementaryDivisors_nonneg_iff`), they are at most `1` exactly when
`𝔪 L ≤ M` (`Submodule.forall_latticeElementaryDivisors_le_one_iff`), and they are all `n` exactly
when `M = t ^ n L` for a uniformizer `t` (`Submodule.latticeElementaryDivisors_eq_replicate_iff`).
Their sum is the index `Submodule.lengthIndex L M`
(`Submodule.lengthIndex_eq_sum_latticeElementaryDivisors`). Bounds for the elementary divisors bound
the growth of the index of `L ⊓ W` and `M ⊓ W` with the subspace `W`
(`Submodule.lengthIndex_inf_sub_lengthIndex_inf_le_mul`,
`Submodule.mul_le_lengthIndex_inf_sub_lengthIndex_inf`).

The elementary divisors are the uniformizer-independent
`Matrix.GeneralLinearGroup.cartanExponents` of the change-of-basis matrix between lattice bases.
The bilattice convention follows
S. Howe and C. Klevdal, *Admissible pairs and p-adic Hodge structures I*, §§3.1–3.2,
<https://arxiv.org/abs/2308.11065>.
-/

public section

open Matrix Module DoubleCoset TauCeti
open scoped Pointwise

namespace Module.Basis

variable {R K V ι : Type*} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  {L M : Submodule R V} [L.IsFullLattice K] [M.IsFullLattice K]

variable [Fintype ι] [DecidableEq ι]

/-- The transition matrix between full lattice bases lies in the integral double coset of
`diag(d)` precisely when independent integral basis changes make the second basis `d` times
the first, vector by vector. -/
theorem mem_doubleCoset_diagGL_iff (b : Basis ι R L) (c : Basis ι R M)
    {g : GL ι K} (hg : (g : Matrix ι ι K) =
      (b.extendOfIsFullLattice K).toMatrix (c.extendOfIsFullLattice K)) (d : ι → Kˣ) :
    g ∈ doubleCoset (GeneralLinearGroup.diagonal d) (GeneralLinearGroup.map (n := ι) (algebraMap
        R K)).range
        (GeneralLinearGroup.map (n := ι) (algebraMap R K)).range ↔
      ∃ (b' : Basis ι R L) (c' : Basis ι R M), ∀ i, (c' i : V) = d i • (b' i : V) := by
  let φ := GeneralLinearGroup.map (n := ι) (algebraMap R K)
  constructor
  · intro h
    obtain ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, h⟩ := mem_doubleCoset.mp h
    -- Realize the two integral factors as basis changes on their respective lattices.
    have lift (N : Submodule R V) [N.IsFullLattice K] (x : Basis ι R N) (u : GL ι R) :
        ∃ y : Basis ι R N, (x.extendOfIsFullLattice K).toMatrix (y.extendOfIsFullLattice K) =
          (φ u : Matrix ι ι K) := by
      obtain ⟨e, rfl⟩ := x.toGL.surjective u
      exact ⟨x.map e, by ext; simp [φ, Basis.toMatrix_apply, LinearMap.toMatrix_apply]⟩
    obtain ⟨b', hb'⟩ := lift L b p
    obtain ⟨c', hc'⟩ := lift M c q⁻¹
    have hmul : g * φ q⁻¹ = φ p * GeneralLinearGroup.diagonal d := by simp [h, φ, mul_assoc]
    have heq : (c'.extendOfIsFullLattice K : ι → V) =
        (b'.extendOfIsFullLattice K).unitsSMul d := by
      apply (b.extendOfIsFullLattice K).toMatrixEquiv.injective
      calc
        (b.extendOfIsFullLattice K).toMatrix (c'.extendOfIsFullLattice K)
            = (g : Matrix ι ι K) * (φ q⁻¹ : GL ι K) := by
          rw [hg, ← hc', toMatrix_mul_toMatrix]
        _ = (φ p : GL ι K) * (GeneralLinearGroup.diagonal d : Matrix ι ι K) :=
            congrArg Units.val hmul
        _ = (b.extendOfIsFullLattice K).toMatrix ((b'.extendOfIsFullLattice K).unitsSMul d) := by
          rw [← hb', ← toMatrix_mul_toMatrix _ (b'.extendOfIsFullLattice K)
            ((b'.extendOfIsFullLattice K).unitsSMul d), toMatrix_unitsSMul,
                GeneralLinearGroup.coe_diagonal_apply,
            Function.comp_def]
    exact ⟨b', c', fun i ↦ by simpa [unitsSMul_apply] using congrFun heq i⟩
  · rintro ⟨b', c', hd⟩
    let := b.invertibleToMatrix b'
    let := c'.invertibleToMatrix c
    let p := unitOfInvertible (b.toMatrix b')
    let q := unitOfInvertible (c'.toMatrix c)
    refine mem_doubleCoset.mpr ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, Units.ext ?_⟩
    have heq : (c'.extendOfIsFullLattice K : ι → V) =
        (b'.extendOfIsFullLattice K).unitsSMul d :=
      funext fun i ↦ by simpa [unitsSMul_apply] using hd i
    rw [hg, ← toMatrix_mul_toMatrix _ (c'.extendOfIsFullLattice K),
      ← toMatrix_mul_toMatrix _ (b'.extendOfIsFullLattice K) (c'.extendOfIsFullLattice K),
      toMatrix_extendOfIsFullLattice, toMatrix_extendOfIsFullLattice, heq, toMatrix_unitsSMul]
    simp only [Units.val_mul, GeneralLinearGroup.val_map_apply,
        GeneralLinearGroup.coe_diagonal_apply, Function.comp_def,
      p, q, unitOfInvertible]

end Module.Basis

namespace Submodule

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  {V : Type*} [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  (L M : Submodule R V) [L.IsFullLattice K] [M.IsFullLattice K]

private noncomputable def elementaryDivisorBasis (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] [Module K V] [IsScalarTower R K V] (N : Submodule R V)
    [N.IsFullLattice K] : Basis (Fin (finrank K V)) R N :=
  have := IsLattice.free K N
  have := IsLattice.finite K N
  finBasisOfFinrankEq R N (IsFullLattice.finrank_eq K N)

variable (K) in
private noncomputable def elementaryDivisorTransition : GL (Fin (finrank K V)) K :=
  let B := (elementaryDivisorBasis K L).extendOfIsFullLattice K
  let C := (elementaryDivisorBasis K M).extendOfIsFullLattice K
  let := B.invertibleToMatrix C
  unitOfInvertible (B.toMatrix C)

variable (K) in
private noncomputable def elementaryDivisorUniformizer {t : R} (ht : Irreducible t) : Kˣ :=
  Units.mk0 (algebraMap R K t) ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero)

private theorem elementaryDivisorTransition_cartanExponents_eq_iff {t : R} (ht : Irreducible t)
    (a : Fin (finrank K V) → ℤ) :
    (elementaryDivisorTransition K L M).cartanExponents R = a ↔ Monotone a ∧
      ∃ (b : Basis _ R L) (c : Basis _ R M),
        ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V) := by
  let b := elementaryDivisorBasis K L
  let c := elementaryDivisorBasis K M
  let g := elementaryDivisorTransition K L M
  let π := elementaryDivisorUniformizer K ht
  have hπ : algebraMap R K t = (π : K) := by
    dsimp only [π, elementaryDivisorUniformizer]
    rw [Units.val_mk0]
  let := (b.extendOfIsFullLattice K).invertibleToMatrix (c.extendOfIsFullLattice K)
  have hg : g.val = (b.extendOfIsFullLattice K).toMatrix (c.extendOfIsFullLattice K) :=
    val_unitOfInvertible _
  have h := GeneralLinearGroup.cartanExponents_eq_iff ht hπ g a
  simpa only [b.mem_doubleCoset_diagGL_iff c hg, Units.smul_def,
    Units.val_zpow_eq_zpow_val, ← hπ] using h

/-- For a fixed uniformizer, there is exactly one nondecreasing exponent vector relating
a basis of the first full lattice to a basis of the second. -/
theorem existsUnique_monotone_basis_zpow_smul {t : R} (ht : Irreducible t) :
    ∃! a : Fin (finrank K V) → ℤ, Monotone a ∧
      ∃ (b : Basis _ R L) (c : Basis _ R M),
        ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V) := by
  simp only [← elementaryDivisorTransition_cartanExponents_eq_iff L M ht]
  exact existsUnique_eq'

variable (K) in
/-- The multiset of integers `aᵢ` for which the second lattice has basis `t ^ aᵢ • bᵢ`,
where `b` is a basis of the first lattice and `t` is any uniformizer. -/
noncomputable def latticeElementaryDivisors : Multiset ℤ :=
  Finset.univ.val.map ((elementaryDivisorTransition K L M).cartanExponents R)

private theorem latticeElementaryDivisors_eq :
    L.latticeElementaryDivisors K M =
      Finset.univ.val.map ((elementaryDivisorTransition K L M).cartanExponents R) := rfl

/-- Every uniformizer realizes the elementary divisors on a pair of adapted bases,
with exponents in nondecreasing order. -/
theorem exists_basis_latticeElementaryDivisors {t : R} (ht : Irreducible t) :
    ∃ (a : Fin (finrank K V) → ℤ) (b : Basis _ R L) (c : Basis _ R M),
      Monotone a ∧ L.latticeElementaryDivisors K M = Finset.univ.val.map a ∧
        ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V) := by
  obtain ⟨ha, b, c, he⟩ :=
    (elementaryDivisorTransition_cartanExponents_eq_iff (K := K) L M ht _).mp rfl
  exact ⟨_, b, c, ha, latticeElementaryDivisors_eq L M, he⟩

/-- Any pair of adapted bases computes the same elementary divisors, in any order. -/
theorem latticeElementaryDivisors_eq_of_basis {ι : Type*} [Fintype ι] {t : R}
    (ht : Irreducible t) (b : Basis ι R L) (c : Basis ι R M) (a : ι → ℤ)
    (h : ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V)) :
    L.latticeElementaryDivisors K M = Finset.univ.val.map a := by
  classical
  let e : Fin (finrank K V) ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis (b.extendOfIsFullLattice K)])
  -- Sort the proposed exponents to invoke uniqueness, then forget the permutation.
  let σ := (Tuple.sort (a ∘ e)).trans e
  obtain ⟨a₀, b₀, c₀, ha₀, hD, h₀⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  have heq : a₀ = a ∘ σ := (existsUnique_monotone_basis_zpow_smul (K := K) L M ht).unique
    ⟨ha₀, b₀, c₀, h₀⟩ ⟨Tuple.monotone_sort (a ∘ e),
      b.reindex σ.symm, c.reindex σ.symm, fun i ↦ by simpa using h (σ i)⟩
  rw [hD, heq, ← Multiset.map_map, Multiset.map_univ_val_equiv]

variable {L M} in
/-- Every enumeration `a` of the elementary divisors, by any finite type, is realized by a pair of
adapted bases. This is the converse of `Submodule.latticeElementaryDivisors_eq_of_basis`. -/
theorem exists_basis_of_latticeElementaryDivisors_eq {ι : Type*} [Fintype ι] {t : R}
    (ht : Irreducible t) {a : ι → ℤ} (h : L.latticeElementaryDivisors K M = Finset.univ.val.map a) :
    ∃ (b : Basis ι R L) (c : Basis ι R M), ∀ i, (c i : V) = algebraMap R K t ^ a i • (b i : V) := by
  obtain ⟨a₀, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  obtain ⟨e, he⟩ := Function.exists_equiv_of_map_univ_eq (h.symm.trans hD)
  exact ⟨b.reindex e.symm, c.reindex e.symm, fun i ↦ by simp [hbc, ← he]⟩

/-- The elementary divisors are the Cartan exponents of the transition matrix
between any two full lattice bases. -/
theorem latticeElementaryDivisors_eq_cartanExponents
    (b : Basis (Fin (finrank K V)) R L) (c : Basis (Fin (finrank K V)) R M)
    {g : GL (Fin (finrank K V)) K}
    (hg : g.val = (b.extendOfIsFullLattice K).toMatrix (c.extendOfIsFullLattice K)) :
    L.latticeElementaryDivisors K M = Finset.univ.val.map (g.cartanExponents R) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨b', c', h⟩ := (b.mem_doubleCoset_diagGL_iff c hg _).mp
    (GeneralLinearGroup.mem_doubleCoset_diagGL_zpow_cartanExponents hϖ hπ g)
  apply L.latticeElementaryDivisors_eq_of_basis M hϖ b' c' (g.cartanExponents R)
  simpa only [Units.smul_def, Units.val_zpow_eq_zpow_val, ← hπ] using h

variable {L M} in
/-- If the first lattice is spanned by a `K`-linearly independent family `v` and the second by the
rescaled family `t ^ aᵢ • vᵢ`, then the elementary divisors are the exponents `aᵢ`. -/
theorem latticeElementaryDivisors_eq_of_linearIndependent {ι : Type*} [Fintype ι] {v : ι → V}
    (hv : LinearIndependent K v) (hL : span R (Set.range v) = L) {t : R} (ht : Irreducible t)
    (a : ι → ℤ) (hM : span R (Set.range fun i ↦ algebraMap R K t ^ a i • v i) = M) :
    L.latticeElementaryDivisors K M = Finset.univ.val.map a := by
  subst hL hM
  have ht₀ : algebraMap R K t ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  have hw : LinearIndependent K fun i ↦ algebraMap R K t ^ a i • v i := by
    convert hv.units_smul (fun i ↦ Units.mk0 _ ht₀ ^ a i) using 1
    ext i
    simp [Units.smul_def]
  exact latticeElementaryDivisors_eq_of_basis _ _ ht (.span (hv.restrict_scalars' R))
    (.span (hw.restrict_scalars' R)) a fun i ↦ by simp [Basis.span_apply]

section Diagonal

variable {L M} {t : R} (ht : Irreducible t) {π : Kˣ} (hπ : (π : K) = algebraMap R K t)
include ht hπ

/-- **Simultaneous diagonal form of two lattices.** For every enumeration `a` of the elementary
divisors of `(L, M)`, there is a basis `B` of `V` in which `L` is spanned by the vectors `Bᵢ` and
`M` by the rescaled vectors `π ^ aᵢ • Bᵢ`. -/
theorem exists_eq_zpowLattice {ι : Type*} [Fintype ι] {a : ι → ℤ}
    (h : L.latticeElementaryDivisors K M = Finset.univ.val.map a) :
    ∃ B : Basis ι K V, L = B.zpowLattice R π 0 ∧ M = B.zpowLattice R π a := by
  obtain ⟨b, c, hbc⟩ := exists_basis_of_latticeElementaryDivisors_eq ht h
  refine ⟨b.extendOfIsFullLattice K, ?_, ?_⟩
  · rw [Basis.zpowLattice_zero, b.span_range_extendOfIsFullLattice (K := K)]
  · exact (b.zpowLattice_extendOfIsFullLattice c fun i ↦ by
      rw [hbc, Units.smul_def, Units.val_zpow_eq_zpow_val, hπ]).symm

/-- If `L` is spanned by the rescaled vectors `π ^ eᵢ • Bᵢ` and `M` by `π ^ fᵢ • Bᵢ`, the
elementary divisors of `(L, M)` are the `fᵢ - eᵢ`. The lattices are given by equations so that
their `Submodule.IsFullLattice` instances can be arbitrary. -/
theorem latticeElementaryDivisors_eq_of_eq_zpowLattice {ι : Type*} [Fintype ι]
    {B : Basis ι K V} {e f : ι → ℤ} (hL : L = B.zpowLattice R π e)
    (hM : M = B.zpowLattice R π f) :
    L.latticeElementaryDivisors K M = Finset.univ.val.map (f - e) := by
  refine latticeElementaryDivisors_eq_of_linearIndependent
    (B.unitsSMul fun i ↦ π ^ e i).linearIndependent (by rw [hL, Basis.zpowLattice_def]) ht
    (f - e) ?_
  rw [hM, Basis.zpowLattice_def]
  congr 2
  ext i
  have hπef : π ^ (f i - e i) * π ^ e i = π ^ f i := by rw [← _root_.zpow_add, sub_add_cancel]
  simp [Basis.unitsSMul_apply, Units.smul_def, smul_smul, ← hπ, ← hπef]

/-- Rescaling the second lattice by `π ^ j` adds `j` to every elementary divisor. -/
theorem latticeElementaryDivisors_zpow_smul (j : ℤ) :
    L.latticeElementaryDivisors K (π ^ j • M) = (L.latticeElementaryDivisors K M).map (· + j) := by
  obtain ⟨a, -, -, -, hD, -⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  obtain ⟨B, hL, hM⟩ := exists_eq_zpowLattice ht hπ hD
  rw [latticeElementaryDivisors_eq_of_eq_zpowLattice ht hπ hL
    (by rw [hM, Basis.zpow_smul_zpowLattice]), hD, Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by simp

end Diagonal

/-- Each basis vector contributes one elementary divisor, counted with multiplicity. -/
@[simp]
theorem card_latticeElementaryDivisors :
    (L.latticeElementaryDivisors K M).card = finrank K V := by
  simp [latticeElementaryDivisors]

/-- A lattice compared with itself has one zero exponent per dimension. -/
@[simp]
theorem latticeElementaryDivisors_self :
    L.latticeElementaryDivisors K L = Multiset.replicate (finrank K V) 0 := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨b, _⟩ := IsLattice.exists_basis_linearIndependent K L
  rw [L.latticeElementaryDivisors_eq_of_basis L ht b b (fun _ ↦ 0) (fun i ↦ by simp)]
  simp [IsFullLattice.finrank_eq K L]

variable {L M} in
/-- The first lattice is contained in `t ^ i M` when every elementary divisor is at most `-i`. -/
theorem le_zpow_smul_of_forall_le {ϖ : R} (hϖ : Irreducible ϖ) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K ϖ) {i : ℤ}
    (h : ∀ a ∈ L.latticeElementaryDivisors K M, a ≤ -i) : L ≤ π ^ i • M := by
  obtain ⟨a, b, c, -, hD, hc⟩ := L.exists_basis_latticeElementaryDivisors M hϖ (K := K)
  rw [← b.span_range_coe, span_le]
  rintro _ ⟨j, rfl⟩
  exact mem_zpow_smul_of_zpow_smul_mem hπ (hc j ▸ (c j).property)
    (h _ (hD ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)))

/-- Exchanging the lattices negates all elementary divisors. -/
theorem latticeElementaryDivisors_swap :
    M.latticeElementaryDivisors K L = (L.latticeElementaryDivisors K M).map Neg.neg := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, _, hD, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [M.latticeElementaryDivisors_eq_of_basis L ht c b (fun i ↦ -a i) ?_, hD, Multiset.map_map]
  · rfl
  · intro i
    rw [h, smul_smul, _root_.zpow_neg]
    rw [inv_mul_cancel₀ (zpow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2
      ht.ne_zero)), one_smul]

section Inclusion

open IsLocalRing
open scoped Pointwise

variable {L M}

/-- All elementary divisors of `(L, M)` are at least `n` exactly when `M` is contained in
`t ^ n L`, for a uniformizer `t` viewed as a unit `π` of `K`. -/
theorem forall_le_latticeElementaryDivisors_iff {t : R} (ht : Irreducible t) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K t) {n : ℤ} :
    (∀ a ∈ L.latticeElementaryDivisors K M, n ≤ a) ↔ M ≤ π ^ n • L := by
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  have hc (i) : (c i : V) ∈ π ^ n • L ↔ n ≤ a i := by
    have h : (π ^ n)⁻¹ • (c i : V) = algebraMap R K t ^ (a i - n) • (b i : V) := by
      rw [hbc, ← hπ, sub_eq_neg_add, zpow_add₀ π.ne_zero, mul_smul]
      simp [Units.smul_def]
    refine mem_pointwise_smul_iff_inv_smul_mem.trans ?_
    rw [h, b.zpow_smul_coe_mem_iff ht.ne_zero ht.not_isUnit, sub_nonneg]
  rw [hD]
  simp only [Multiset.mem_map, Finset.mem_univ_val, true_and, forall_exists_index,
    forall_apply_eq_imp_iff, ← hc]
  refine ⟨fun h ↦ ?_, fun h i ↦ h (c i).property⟩
  rw [← c.span_range_extendOfIsFullLattice (K := K), span_le]
  rintro _ ⟨i, rfl⟩
  simpa using h i

/-- All elementary divisors of `(L, M)` are at most `n` exactly when `M` contains `t ^ n L`, for a
uniformizer `t` viewed as a unit `π` of `K`. -/
theorem forall_latticeElementaryDivisors_le_iff {t : R} (ht : Irreducible t) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K t) {n : ℤ} :
    (∀ a ∈ L.latticeElementaryDivisors K M, a ≤ n) ↔ π ^ n • L ≤ M := by
  have h := forall_le_latticeElementaryDivisors_iff (L := M) (M := L) ht hπ (n := -n)
  rw [latticeElementaryDivisors_swap] at h
  refine Iff.trans ?_ (h.trans ?_)
  · simp
  · rw [_root_.zpow_neg]
    exact pointwise_smul_le_iff.symm

variable (K) in
/-- All elementary divisors of `(L, M)` are nonnegative exactly when `M ≤ L`. -/
theorem forall_latticeElementaryDivisors_nonneg_iff :
    (∀ a ∈ L.latticeElementaryDivisors K M, 0 ≤ a) ↔ M ≤ L := by
  obtain ⟨t, π, ht, hπ, -⟩ := exists_units_maximalIdeal_smul_eq R K V
  simpa using forall_le_latticeElementaryDivisors_iff (L := L) (M := M) ht hπ (n := 0)

variable (K) in
/-- All elementary divisors of `(L, M)` are at most `1` exactly when `M` contains `𝔪 L`. -/
theorem forall_latticeElementaryDivisors_le_one_iff :
    (∀ a ∈ L.latticeElementaryDivisors K M, a ≤ 1) ↔ maximalIdeal R • L ≤ M := by
  obtain ⟨t, π, ht, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  simpa [h𝔪] using forall_latticeElementaryDivisors_le_iff (L := L) (M := M) ht hπ (n := 1)

/-- If all elementary divisors of `(L, M)` are at most `n`, then for subspaces `P ≤ Q` the index of
the intersections with `Q` exceeds the index of the intersections with `P` by at most
`n · (dim Q - dim P)`. -/
theorem lengthIndex_inf_sub_lengthIndex_inf_le_mul {n : ℤ}
    (h : ∀ a ∈ L.latticeElementaryDivisors K M, a ≤ n) {P Q : Submodule K V} (hPQ : P ≤ Q) :
    lengthIndex (L ⊓ Q.restrictScalars R) (M ⊓ Q.restrictScalars R) -
        lengthIndex (L ⊓ P.restrictScalars R) (M ⊓ P.restrictScalars R) ≤
      n * (finrank K Q - finrank K P) := by
  obtain ⟨t, π, ht, hπ, -⟩ := exists_units_maximalIdeal_smul_eq R K V
  have hn := lengthIndex_inf_sub_lengthIndex_inf_le_log_ordFrac_mul K
    ((forall_latticeElementaryDivisors_le_iff ht hπ).1 h) hPQ
  rwa [Units.val_zpow_eq_zpow_val, hπ, Ring.log_ordFrac_zpow_of_prime ht.prime] at hn

/-- If all elementary divisors of `(L, M)` are at least `n`, then for subspaces `P ≤ Q` the index of
the intersections with `Q` exceeds the index of the intersections with `P` by at least
`n · (dim Q - dim P)`. -/
theorem mul_le_lengthIndex_inf_sub_lengthIndex_inf {n : ℤ}
    (h : ∀ a ∈ L.latticeElementaryDivisors K M, n ≤ a) {P Q : Submodule K V} (hPQ : P ≤ Q) :
    n * (finrank K Q - finrank K P) ≤
      lengthIndex (L ⊓ Q.restrictScalars R) (M ⊓ Q.restrictScalars R) -
        lengthIndex (L ⊓ P.restrictScalars R) (M ⊓ P.restrictScalars R) := by
  have hn := lengthIndex_inf_sub_lengthIndex_inf_le_mul (L := M) (M := L) (n := -n)
    (by simpa [latticeElementaryDivisors_swap L M] using h) hPQ
  simp only [← neg_lengthIndex (L ⊓ _)] at hn
  linarith

/-- All elementary divisors of `(L, M)` are `n` exactly when `M = t ^ n L`, for a uniformizer `t`
viewed as a unit `π` of `K`. -/
theorem latticeElementaryDivisors_eq_replicate_iff {t : R} (ht : Irreducible t) {π : Kˣ}
    (hπ : (π : K) = algebraMap R K t) {n : ℤ} :
    L.latticeElementaryDivisors K M = Multiset.replicate (finrank K V) n ↔ M = π ^ n • L := by
  rw [Multiset.eq_replicate, le_antisymm_iff (a := M),
    ← forall_le_latticeElementaryDivisors_iff ht hπ,
    ← forall_latticeElementaryDivisors_le_iff ht hπ, ← forall₂_and]
  simp [le_antisymm_iff, and_comm]

variable (L M) in
/-- All elementary divisors are zero exactly when the two lattices coincide. -/
@[simp]
theorem latticeElementaryDivisors_eq_replicate_zero_iff :
    L.latticeElementaryDivisors K M = Multiset.replicate (finrank K V) 0 ↔ L = M := by
  obtain ⟨t, π, ht, hπ, -⟩ := exists_units_maximalIdeal_smul_eq R K V
  rw [latticeElementaryDivisors_eq_replicate_iff ht hπ, zpow_zero, one_smul, eq_comm]

/-- All elementary divisors of `(L, M)` are `1` exactly when `M = 𝔪 L`. -/
theorem latticeElementaryDivisors_eq_replicate_one_iff :
    L.latticeElementaryDivisors K M = Multiset.replicate (finrank K V) 1 ↔
      M = maximalIdeal R • L := by
  obtain ⟨t, π, ht, hπ, h𝔪⟩ := exists_units_maximalIdeal_smul_eq R K V
  rw [latticeElementaryDivisors_eq_replicate_iff ht hπ, zpow_one, h𝔪]

variable (K L M) in
/-- The index `idx(L, M)` of two full lattices is the sum of their elementary divisors. -/
theorem lengthIndex_eq_sum_latticeElementaryDivisors :
    lengthIndex L M = (L.latticeElementaryDivisors K M).sum := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ht₀ : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  obtain ⟨a, b, c, -, hD, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  -- `M` is the image of `L` under the diagonal map with entries `t ^ a i` in the basis `b`.
  let B := b.extendOfIsFullLattice K
  let g := Matrix.toLin B B (Matrix.diagonal fun i ↦ algebraMap R K t ^ a i)
  have hdet : LinearMap.det g = algebraMap R K t ^ ∑ i, a i := by
    rw [LinearMap.det_toLin, Matrix.det_diagonal,
      Finset.prod_zpow_eq_zpow_sum_of_isUnit _ ht₀.isUnit]
  have hM : L.map (g.restrictScalars R) = M := by
    conv_lhs => rw [← b.span_range_extendOfIsFullLattice (K := K)]
    rw [map_span, ← c.span_range_extendOfIsFullLattice (K := K), ← Set.range_comp]
    refine congrArg (fun w ↦ span R (Set.range w)) (funext fun i ↦ ?_)
    have h := Matrix.toLin_self B B (Matrix.diagonal fun i ↦ algebraMap R K t ^ a i) i
    simpa [B, hbc, Matrix.diagonal_apply] using h
  have := lengthIndex_map_right_self_eq_log_ordFrac_det K L (g := g)
    (hdet ▸ zpow_ne_zero _ ht₀)
  rw [hM, hdet, Ring.log_ordFrac_zpow_of_prime ht.prime] at this
  rw [this, hD, Finset.sum_map_val]

end Inclusion

/-- Replacing both lattices by their integral duals negates all elementary divisors: if `L` has
basis `bᵢ` and `M` has basis `t ^ aᵢ • bᵢ`, the dual bases are `bᵢ*` and `t ^ (-aᵢ) • bᵢ*`. -/
@[simp]
theorem latticeElementaryDivisors_dualLattice :
    (L.dualLattice K).latticeElementaryDivisors K (M.dualLattice K) =
      (L.latticeElementaryDivisors K M).map Neg.neg := by
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, _, hD, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  have ht0 : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  rw [latticeElementaryDivisors_eq_of_basis _ _ ht (b.dualLatticeOfIsFullLattice K)
    (c.dualLatticeOfIsFullLattice K) (fun i ↦ -a i), hD, Multiset.map_map]
  · rfl
  · intro i
    simp only [Basis.dualLatticeOfIsFullLattice_apply]
    refine (c.extendOfIsFullLattice K).ext fun j ↦ ?_
    have hcb : c.extendOfIsFullLattice K j = algebraMap R K t ^ a j • b.extendOfIsFullLattice K j :=
      by simp [h]
    rw [Basis.dualBasis_apply_self, LinearMap.smul_apply, hcb, map_smul, Basis.dualBasis_apply_self]
    split_ifs with hji
    · subst hji
      rw [smul_smul, smul_eq_mul, mul_one, ← zpow_add₀ ht0, neg_add_cancel, zpow_zero]
    · simp

variable {W : Type*} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- The elementary divisors of the tensor product of two pairs of full lattices are the sums of
an elementary divisor of the first pair and one of the second, counted with multiplicity: if
`L` has basis `bᵢ`, `M` has basis `t ^ aᵢ • bᵢ`, `N` has basis `b'ⱼ` and `P` has basis
`t ^ a'ⱼ • b'ⱼ`, then the tensor lattices have bases `bᵢ ⊗ b'ⱼ` and
`t ^ (aᵢ + a'ⱼ) • (bᵢ ⊗ b'ⱼ)`. -/
@[simp]
theorem latticeElementaryDivisors_map₂_tensorProductMk (N P : Submodule R W)
    [N.IsFullLattice K] [P.IsFullLattice K] :
    (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) L N).latticeElementaryDivisors K
        (map₂ ((TensorProduct.mk K V W).restrictScalars₁₂ R R) M P) =
      (L.latticeElementaryDivisors K M ×ˢ N.latticeElementaryDivisors K P).map
        fun p ↦ p.1 + p.2 := by
  have := IsLattice.free K L
  have := IsLattice.free K M
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, _, hLM, hbc⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  obtain ⟨a', b', c', _, hNP, hbc'⟩ := N.exists_basis_latticeElementaryDivisors P ht (K := K)
  have ht0 : algebraMap R K t ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero
  rw [latticeElementaryDivisors_eq_of_basis _ _ ht
    ((b.tensorProduct b').map (L.tensorProductEquiv N)) ((c.tensorProduct c').map
      (M.tensorProductEquiv P)) (fun p ↦ a p.1 + a' p.2), hLM, hNP]
  · rw [← Finset.univ_product_univ, Finset.product_val]
    simp only [SProd.sprod, Multiset.product, Multiset.map_bind, Multiset.bind_map,
      Multiset.map_map, Function.comp_def]
  · rintro ⟨i, j⟩
    simp only [Basis.map_apply, Basis.tensorProduct_apply, coe_tensorProductEquiv_apply,
      tensorProductMap_tmul, hbc, hbc', TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_smul, zpow_add₀ ht0, mul_comm]

/-- Transporting both lattices by the same linear equivalence preserves their type. -/
@[simp]
theorem latticeElementaryDivisors_map (f : V ≃ₗ[K] W) :
    letI := isFullLattice_map L f.toLinearMap f.surjective
    letI := isFullLattice_map M f.toLinearMap f.surjective
    (L.map (f.toLinearMap.restrictScalars R)).latticeElementaryDivisors K
      (M.map (f.toLinearMap.restrictScalars R)) = L.latticeElementaryDivisors K M := by
  have := isFullLattice_map L f.toLinearMap f.surjective
  have := isFullLattice_map M f.toLinearMap f.surjective
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨a, b, c, _, hD, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  rw [hD]
  apply latticeElementaryDivisors_eq_of_basis (L.map (f.toLinearMap.restrictScalars R))
    (M.map (f.toLinearMap.restrictScalars R)) ht
    (b.map ((f.restrictScalars R).submoduleMap L))
    (c.map ((f.restrictScalars R).submoduleMap M))
  intro i
  exact (congrArg f (h i)).trans (f.map_smul _ _)

variable {L M} in
/-- Two pairs `(L, M)` and `(L', N)` of full lattices have equal elementary divisors exactly
when a linear equivalence of the ambient spaces carries `L` to `L'` and `M` to `N`. -/
theorem latticeElementaryDivisors_eq_iff_exists_map_eq {L' N : Submodule R W}
    [L'.IsFullLattice K] [N.IsFullLattice K] :
    L.latticeElementaryDivisors K M = L'.latticeElementaryDivisors K N ↔
      ∃ g : V ≃ₗ[K] W, L.map (g.toLinearMap.restrictScalars R) = L' ∧
        M.map (g.toLinearMap.restrictScalars R) = N := by
  constructor
  · intro hD
    obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨a, bₓ, cₓ, -, ha, hx⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
    obtain ⟨bᵧ, cᵧ, hy⟩ := exists_basis_of_latticeElementaryDivisors_eq ht (hD.symm.trans ha)
    have := IsLattice.free K L
    let e := bₓ.equiv bᵧ (Equiv.refl _)
    let g := LinearEquiv.extendOfIsFullLattice (K := K) e
    refine ⟨g, LinearEquiv.extendOfIsFullLattice_map e, ?_⟩
    rw [← cₓ.span_range_map_coe (g.toLinearMap.restrictScalars R), ← cᵧ.span_range_coe]
    refine congrArg (fun w => span R (Set.range w)) (funext fun i => ?_)
    rw [LinearMap.restrictScalars_apply, hx, hy, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.map_smul, LinearEquiv.extendOfIsFullLattice_apply e (bₓ i),
      Basis.equiv_apply, Equiv.refl_apply]
  · rintro ⟨g, rfl, rfl⟩
    exact (latticeElementaryDivisors_map L M g).symm

end Submodule

namespace Submodule

variable {R S K F V W : Type*}
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
  [Field K] [Field F] [Algebra R K] [IsFractionRing R K] [Algebra S F] [IsFractionRing S F]
  [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra K F] [Algebra R F]
  [IsScalarTower R K F] [IsScalarTower R S F]
  [AddCommGroup V] [Module R V] [Module K V] [IsScalarTower R K V]
  [AddCommGroup W] [Module R W] [Module K W] [Module S W] [Module F W]
  [IsScalarTower R K W] [IsScalarTower R S W] [IsScalarTower K F W] [IsScalarTower S F W]
  {f : V →ₗ[K] W}

/-- Under a local extension of DVRs of ramification index `e`, extending both lattices
multiplies each elementary divisor by `e`. -/
theorem latticeElementaryDivisors_span_image (L M : Submodule R V)
    [L.IsFullLattice K] [M.IsFullLattice K] (hf : IsBaseChange F f) :
    letI := hf.isFullLattice_span_image (S := S) L
    letI := hf.isFullLattice_span_image (S := S) M
    (span S (f '' (L : Set V))).latticeElementaryDivisors F (span S (f '' (M : Set V))) =
      (L.latticeElementaryDivisors K M).map
        (fun n ↦ ((IsLocalRing.maximalIdeal S).ramificationIdx R : ℤ) * n) := by
  have := hf.isFullLattice_span_image (S := S) L
  have := hf.isFullLattice_span_image (S := S) M
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
  obtain ⟨s, hs⟩ := IsDiscreteValuationRing.exists_irreducible S
  obtain ⟨a, b, c, _, hD, h⟩ := L.exists_basis_latticeElementaryDivisors M ht (K := K)
  let e := (IsLocalRing.maximalIdeal S).ramificationIdx R
  have ht' : algebraMap R S t ≠ 0 := by
    intro hz
    have htF := congrArg (algebraMap S F) hz
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R K F, map_zero,
      map_eq_zero] at htF
    exact ((map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht.ne_zero) htF
  obtain ⟨u, hu⟩ := TauCeti.IsDiscreteValuationRing.exists_unit_mul_pow_ramificationIdx ht ht' hs
  have hF : algebraMap K F (algebraMap R K t) =
      algebraMap S F (u : S) * algebraMap S F s ^ e := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S F, hu,
      map_mul, map_pow]
  -- The unit in the image of the old uniformizer acts on the first extended lattice basis.
  have hpow (n : ℤ) : algebraMap K F (algebraMap R K t ^ n) =
      algebraMap S F s ^ ((e : ℤ) * n) * algebraMap S F ↑(u ^ n) := by
    rw [← MonoidHom.coe_ofClass (algebraMap S F), ← Units.coe_map]
    simp only [map_zpow₀, hF, mul_zpow, map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map,
      MonoidHom.coe_ofClass, _root_.zpow_mul, zpow_natCast]
    rw [mul_comm]
  rw [hD, Multiset.map_map]
  apply (span S (f '' (L : Set V))).latticeElementaryDivisors_eq_of_basis _ hs
    ((b.baseChangeOfIsFullLattice hf).unitsSMul (fun i ↦ u ^ a i))
    (c.baseChangeOfIsFullLattice hf)
  intro i
  simp only [Function.comp_apply, Basis.unitsSMul_apply, Units.smul_def, Submodule.coe_smul,
    Basis.baseChangeOfIsFullLattice_apply, h, map_smul]
  rw [← algebraMap_smul F (R := K), hpow, mul_smul, algebraMap_smul]

end Submodule
