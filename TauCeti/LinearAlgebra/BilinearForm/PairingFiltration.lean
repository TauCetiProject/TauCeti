/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Dimension.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import TauCeti.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Ideal.Operations

/-!
# The pairing filtration of a bilinear form

At level `i`, the lattice `Aᵢ` consists of the vectors pairing into `π ^ i R` with the whole
module. The sublattice `Xᵢ` pairs into `π ^ (i + 1) R` with `Aᵢ`. Thus for a uniformizer `π`,
`Xᵢ` pulls back the left radical of the reduction of the rescaled form on `Aᵢ`.
All indices are integers. Nonpositive exponents in divisibility conditions impose no
restriction on an integral pairing.

Isometries preserve these lattices. Both commute with free scalar extension, in
particular with finite unramified extension of discrete valuation rings. The coordinate
argument follows `LinearMap.BilinForm.ker_baseChange`, testing divisibility in place of
vanishing.

At `π = 2` these are the first two auxiliary lattices in the construction of the smooth
integral orthogonal group of a dyadic lattice.

## References

* Sungmun Cho, *Group schemes and local densities of quadratic lattices in residue
  characteristic 2*, [§2.3 and Remark 2.8](https://arxiv.org/abs/1210.7625v3).
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open scoped Pointwise

section Semiring

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  (B : BilinForm R M) (π : R) (i : ℤ)

/-- The level `i` lattice of vectors pairing into `π ^ i R` with the ambient module. -/
def pairingFiltration : Submodule R M :=
  ⨅ y, Submodule.comap (B.flip y) (Ideal.span {π ^ i.toNat})

theorem mem_pairingFiltration {x : M} :
    x ∈ B.pairingFiltration π i ↔ ∀ y, π ^ i.toNat ∣ B x y := by
  simp [pairingFiltration, Ideal.mem_span_singleton]

/-- The filtration is constant on the nonpositive indices. -/
theorem pairingFiltration_eq_top_of_nonpos (hi : i ≤ 0) :
    B.pairingFiltration π i = ⊤ := by
  ext
  simp [mem_pairingFiltration, Int.toNat_eq_zero.mpr hi]

@[simp]
theorem pairingFiltration_zero : B.pairingFiltration π 0 = ⊤ :=
  B.pairingFiltration_eq_top_of_nonpos π 0 le_rfl

/-- Increasing the required divisibility shrinks the lattice. -/
theorem pairingFiltration_antitone : Antitone (B.pairingFiltration π) := by
  intro i j hij x hx
  exact (B.mem_pairingFiltration π i).mpr fun y ↦
    (pow_dvd_pow π (Int.toNat_le_toNat hij)).trans ((B.mem_pairingFiltration π j).mp hx y)

/-- Multiplication by `π` raises the filtration level by one. -/
theorem smul_pairingFiltration_le :
    π • B.pairingFiltration π i ≤ B.pairingFiltration π (i + 1) := by
  intro x hx
  obtain ⟨x, hx', rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hx
  refine (B.mem_pairingFiltration π _).mpr fun y ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine (pow_dvd_pow π (show (i + 1).toNat ≤ i.toNat + 1 by omega)).trans ?_
  rw [pow_succ']
  exact mul_dvd_mul_left π ((B.mem_pairingFiltration π i).mp hx' y)

/-- Every level has full rank, including levels missing from a Jordan splitting. -/
theorem rank_pairingFiltration (hπ : IsRightRegular π) :
    Module.rank R (B.pairingFiltration π i) = Module.rank R M := by
  refine le_antisymm (Submodule.rank_le _) ?_
  rw [← rank_top R M]
  have hr := hπ.pow i.toNat
  refine rank_le_of_isRightRegular (⊤ : Submodule R M) (B.pairingFiltration π i) hr fun x _ ↦ ?_
  refine (B.mem_pairingFiltration π i).mpr fun y ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact dvd_mul_right _ _

/-- The inverse image in level `i` of the radical of its rescaled residue pairing. -/
def filtrationRadical : Submodule R M :=
  B.pairingFiltration π i ⊓
    ⨅ y ∈ B.pairingFiltration π i, Submodule.comap (B.flip y) (Ideal.span {π ^ (i + 1).toNat})

theorem mem_filtrationRadical {x : M} :
    x ∈ B.filtrationRadical π i ↔ x ∈ B.pairingFiltration π i ∧
      ∀ y ∈ B.pairingFiltration π i, π ^ (i + 1).toNat ∣ B x y := by
  simp only [filtrationRadical, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    Ideal.mem_span_singleton, flip_apply]

/-- The radical is a sublattice of the corresponding filtration level. -/
theorem filtrationRadical_le : B.filtrationRadical π i ≤ B.pairingFiltration π i :=
  inf_le_left

/-- The next filtration level pairs trivially modulo the next power, even against all of `M`. -/
theorem pairingFiltration_add_one_le_filtrationRadical :
    B.pairingFiltration π (i + 1) ≤ B.filtrationRadical π i := by
  intro x hx
  exact (B.mem_filtrationRadical π i).mpr
    ⟨B.pairingFiltration_antitone π (by omega : i ≤ i + 1) hx,
      fun y _ ↦ (B.mem_pairingFiltration π _).mp hx y⟩

/-- The radical contains the submodule killed by passage to residue classes. -/
theorem smul_pairingFiltration_le_filtrationRadical :
    π • B.pairingFiltration π i ≤ B.filtrationRadical π i :=
  (B.smul_pairingFiltration_le π i).trans (B.pairingFiltration_add_one_le_filtrationRadical π i)

variable {B π} {P : Type*} [AddCommMonoid P] [Module R P] {C : BilinForm R P}

@[simp]
theorem IsometryEquiv.apply_mem_pairingFiltration_iff (e : B.IsometryEquiv C) {i : ℤ} {x : M} :
    e x ∈ C.pairingFiltration π i ↔ x ∈ B.pairingFiltration π i := by
  rw [mem_pairingFiltration, mem_pairingFiltration, e.surjective.forall]
  simp only [IsometryEquiv.coe_toLinearEquiv, e.map_app]

@[simp]
theorem IsometryEquiv.apply_mem_filtrationRadical_iff (e : B.IsometryEquiv C) {i : ℤ} {x : M} :
    e x ∈ C.filtrationRadical π i ↔ x ∈ B.filtrationRadical π i := by
  rw [mem_filtrationRadical, mem_filtrationRadical, e.surjective.forall]
  simp only [IsometryEquiv.coe_toLinearEquiv, e.map_app, e.apply_mem_pairingFiltration_iff]

/-- Isometries transport every filtration lattice. -/
@[simp]
theorem IsometryEquiv.map_pairingFiltration (e : B.IsometryEquiv C) (π : R) (i : ℤ) :
    (B.pairingFiltration π i).map e.toLinearEquiv.toLinearMap = C.pairingFiltration π i := by
  ext x
  obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, IsometryEquiv.coe_toLinearEquiv,
    e.apply_mem_pairingFiltration_iff]

/-- Isometries transport the radicals at every level. -/
@[simp]
theorem IsometryEquiv.map_filtrationRadical (e : B.IsometryEquiv C) (π : R) (i : ℤ) :
    (B.filtrationRadical π i).map e.toLinearEquiv.toLinearMap = C.filtrationRadical π i := by
  ext x
  obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective x
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, IsometryEquiv.coe_toLinearEquiv,
    e.apply_mem_filtrationRadical_iff]

end Semiring

section BaseChange

open TensorProduct

variable {R M A : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [CommSemiring A] [Algebra R A] (B : BilinForm R M)

/-- Pairing into an extended principal ideal against an extended submodule can be tested
coordinate by coordinate in a basis of the coefficient algebra. -/
theorem forall_dvd_baseChange_iff {ι : Type*} [DecidableEq ι] (b : Module.Basis ι R A)
    (P : Submodule R M) (r : R) (x : A ⊗[R] M) :
    (∀ y ∈ P.baseChange A, algebraMap R A r ∣ B.baseChange A x y) ↔
      ∀ j, ∀ y ∈ P, r ∣ B (equivFinsuppOfBasisLeft b x j) y := by
  have hcoord (y : M) (j : ι) :
      B (equivFinsuppOfBasisLeft b x j) y = b.repr (B.baseChange A x (1 ⊗ₜ[R] y)) j := by
    induction x using TensorProduct.inductionOn with
    | tmul a m => simp [mul_comm]
    | add z w hz hw => simp [hz, hw]
  constructor
  · intro H j y hy
    obtain ⟨c, hc⟩ := H _ (Submodule.tmul_mem_baseChange_of_mem 1 hy)
    rw [hcoord, hc, ← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul]
    exact dvd_mul_right _ _
  · intro H
    have hle : P.baseChange A ≤
        Submodule.comap (B.baseChange A x) (Ideal.span {algebraMap R A r}) := by
      refine Submodule.baseChange_le_iff_le_comap.mpr fun y hy ↦ ?_
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.mem_comap,
        Ideal.mem_span_singleton, TensorProduct.mk_apply]
      rw [← b.linearCombination_repr (B.baseChange A x _), Finsupp.linearCombination_apply,
        Finsupp.sum]
      refine Finset.dvd_sum fun j _ ↦ ?_
      rw [← hcoord, Algebra.smul_def]
      exact dvd_mul_of_dvd_left (map_dvd (algebraMap R A) (H j y hy)) _
    exact fun y hy ↦ Ideal.mem_span_singleton.mp (hle hy)

variable (A) [Module.Free R A]

/-- Free scalar extension commutes with every level of the pairing filtration. -/
@[simp]
theorem pairingFiltration_baseChange (π : R) (i : ℤ) :
    (B.baseChange A).pairingFiltration (algebraMap R A π) i =
      (B.pairingFiltration π i).baseChange A := by
  classical
  let b := Module.Free.chooseBasis R A
  ext x
  rw [mem_pairingFiltration, ← map_pow]
  have h := B.forall_dvd_baseChange_iff b ⊤ (π ^ i.toNat) x
  simp only [Submodule.baseChange_top, Submodule.mem_top, forall_const] at h
  rw [h]
  simpa only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor,
    mem_pairingFiltration] using (b.mem_range_lTensor_subtype_iff (B.pairingFiltration π i) x).symm

/-- Free scalar extension commutes with the inverse image of the residue radical. -/
@[simp]
theorem filtrationRadical_baseChange (π : R) (i : ℤ) :
    (B.baseChange A).filtrationRadical (algebraMap R A π) i =
      (B.filtrationRadical π i).baseChange A := by
  classical
  let b := Module.Free.chooseBasis R A
  ext x
  rw [mem_filtrationRadical, pairingFiltration_baseChange, ← map_pow,
    B.forall_dvd_baseChange_iff b]
  have h := b.mem_range_lTensor_subtype_iff (B.pairingFiltration π i) x
  have h' := b.mem_range_lTensor_subtype_iff (B.filtrationRadical π i) x
  simp only [Submodule.baseChange, LinearMap.mem_range, LinearMap.baseChange_eq_lTensor,
    mem_filtrationRadical, forall_and] at h h' ⊢
  rw [h', h]

end BaseChange

end LinearMap.BilinForm
