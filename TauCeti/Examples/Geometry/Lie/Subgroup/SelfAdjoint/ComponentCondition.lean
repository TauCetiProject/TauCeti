/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.ComponentCondition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.Examples.Geometry.Lie.Subgroup.SelfAdjoint.GeneralLinear
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.OrthogonalGroup
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The component condition for `GL(n, ℝ)` and `O(1, 1)`

* `GL(m, ℝ)` satisfies the component condition `Subgroup.LinearComponentCondition`, although it is
  not connected for nonempty `m`: every maximal abelian subspace of the symmetric matrices has a
  centralizer meeting both components
  (`TauCeti.Examples.ComponentCondition.linearComponentCondition_top`).
* `O(1, 1)`, the group of the real `2 × 2` matrices `g` with `gᵀ J g = J` for `J = !![0, 1; 1, 0]`,
  does not (`TauCeti.Examples.ComponentCondition.not_linearComponentCondition`). For the line `𝔞`
  spanned by `diag(1, -1)`, the elements of `M` are `diag(a, b)` with `a b = 1`, of determinant `1`,
  while `J ∈ O(1, 1)` has determinant `-1`.
-/

public section

open Matrix Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.ComponentCondition

/-! ### `GL(m, ℝ)` -/

/-- Two real functions with the same range that order a finite type in the same way are equal, if
one of them is injective. -/
private theorem eq_of_range_eq {m : Type*} [Finite m] {d d' : m → ℝ} (hd : Function.Injective d)
    (hr : Set.range d' = Set.range d) (h : ∀ i j, d j < d i → d' j < d' i) : d' = d := by
  let _ : LinearOrder m := LinearOrder.lift' d hd
  have h1 : StrictMono d := fun _ _ h ↦ h
  have h2 : StrictMono d' := fun i j hij ↦ h j i hij
  exact (h2.range_inj_of_wellFoundedLT h1).1 hr

/-- For `i ≠ j`, `H ↦ H i i - H j j` is a restricted root of `GL(m, ℝ)` on the diagonal matrices,
with root vector the matrix unit `E i j`. -/
private theorem exists_mem_restrictedRoots {m : Type*} [Fintype m] [DecidableEq m] {i j : m}
    (hij : i ≠ j) : ∃ μ ∈ (⊤ : Subgroup (GL m ℝ)).restrictedRoots (diagonalCartan ℝ m).toSubmodule,
      ∀ H, μ H = (H : Matrix m m ℝ) i i - (H : Matrix m m ℝ) j j := by
  set 𝔡 := (diagonalCartan ℝ m).toSubmodule
  let μ : Module.Dual ℝ 𝔡 :=
    (Matrix.entryLinearMap ℝ ℝ i i - Matrix.entryLinearMap ℝ ℝ j j) ∘ₗ 𝔡.subtype
  have hμ (H : 𝔡) : μ H = (H : Matrix m m ℝ) i i - (H : Matrix m m ℝ) j j := rfl
  have h0 : μ ⟨_, diagonal_mem_diagonalCartan (Pi.single i 1)⟩ ≠ 0 := by simp [hμ, hij.symm]
  refine ⟨μ, Subgroup.mem_restrictedRoots_iff_exists.2
    ⟨fun h ↦ h0 (by rw [h, LinearMap.zero_apply]), Matrix.single i j 1,
      Subgroup.mem_restrictedRootSpace.2 ⟨by simp, fun H ↦ ?_⟩,
      fun h ↦ one_ne_zero (α := ℝ) (by simpa using congrFun₂ h i j)⟩, hμ⟩
  obtain ⟨e, he⟩ : ∃ e : m → ℝ, diagonal e = (H : Matrix m m ℝ) :=
    ⟨_, (mem_diagonalCartan_iff_isDiag.1 H.property).diagonal_diag⟩
  rw [hμ, ← he]
  ext a b
  rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply]
  by_cases h : i = a ∧ j = b
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · simp [h]

/-- **`GL(m, ℝ)` satisfies the component condition**, for every maximal abelian subspace `𝔞` of the
symmetric matrices. -/
theorem linearComponentCondition_top {m : Type*} [Fintype m] [DecidableEq m]
    {𝔞 : Submodule ℝ (Matrix m m ℝ)}
    (h𝔞 : (⊤ : Subgroup (GL m ℝ)).IsMaximalAbelianSymmetric 𝔞) :
    (⊤ : Subgroup (GL m ℝ)).LinearComponentCondition 𝔞 := by
  have h𝔡 := MinimalParabolic.isMaximalAbelianSymmetric_diagonal (m := m)
  refine (h𝔡.linearComponentCondition_congr h𝔞 isClosed_univ).1 ?_
  -- Let `k` normalize the diagonal matrices and preserve the order of the entries of `diag(d)`.
  let d : m → ℝ := fun i ↦ (Fintype.equivFin m i : ℕ)
  have hd : Function.Injective d :=
    Nat.cast_injective.comp (Fin.val_injective.comp (Fintype.equivFin m).injective)
  have hreg := MinimalParabolic.isRegularElement_diagonal_iff.2 hd
  refine (h𝔡.linearComponentCondition_iff isClosed_univ (by simp) (by simp) hreg).2
    fun k hk hkN ↦ hreg.commute_of_commute _ (by simp) ?_
  have hkU := (Subgroup.mem_orthogonalNormalizer.1 hk).2.1
  have hpos := (h𝔡.smul_dynamicUnipotent_le_iff isClosed_univ (by simp)
    (H₀ := ⟨_, diagonal_mem_diagonalCartan d⟩) hreg ⟨k, hk⟩).1 hkN
  -- `k * diag(d) * kᵀ = diag(d')`, and `d'` has the same values in the same order.
  obtain ⟨d', hd'⟩ : ∃ d' : m → ℝ, diagonal d' =
      (k : Matrix m m ℝ) * diagonal d * (k : Matrix m m ℝ)ᵀ :=
    ⟨_, (mem_diagonalCartan_iff_isDiag.1 ((Subgroup.mem_orthogonalNormalizer.1 hk).2.2 _
      (diagonal_mem_diagonalCartan d))).diagonal_diag⟩
  have hr : Set.range d' = Set.range d := by
    rw [← spectrum_diagonal (R := ℝ), ← spectrum_diagonal (R := ℝ), hd',
      ← coe_inv_eq_transpose_of_mem_unitarySubgroup hkU, spectrum.units_conjugate]
  have hdd : d' = d := eq_of_range_eq hd hr fun i j hij ↦ by
    obtain ⟨μ, hμ, h⟩ := exists_mem_restrictedRoots (ne_of_apply_ne d hij.ne')
    have h1 := hpos μ hμ (by simpa [h] using hij)
    rw [h, Subgroup.coe_orthogonalNormalizerRepresentation_apply, ← hd'] at h1
    simpa using h1
  rw [← mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hkU, ← hd', hdd]

/-! ### `O(1, 1)` -/

private theorem mem_iff {g : GL (Fin 2) ℝ} : g ∈ unitaryGroupOf !![(0 : ℝ), 1; 1, 0] ↔
    (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![(0 : ℝ), 1; 1, 0] * g = !![(0 : ℝ), 1; 1, 0] := by
  rw [mem_unitaryGroupOf_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The exponentials of the multiples of `diag(1, -1)` lie in `O(1, 1)`. -/
private theorem diagonal_mem_linearLieAlgebra :
    diagonal ![(1 : ℝ), -1] ∈ (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).linearLieAlgebra := by
  refine Subgroup.mem_linearLieAlgebra_iff.2 fun t ↦ mem_iff.2 ?_
  rw [expUnit_coe, ← diagonal_smul, Matrix.exp_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, diagonal_apply, ← Real.exp_eq_exp_ℝ, ← Real.exp_add, Pi.coe_exp]

/-- **`O(1, 1)` does not satisfy the component condition**, for any maximal abelian subspace `𝔞` of
the symmetric part of its Lie algebra. -/
theorem not_linearComponentCondition {𝔞 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)}
    (h𝔞 : (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).IsMaximalAbelianSymmetric 𝔞) :
    ¬ (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).LinearComponentCondition 𝔞 := by
  set G := unitaryGroupOf !![(0 : ℝ), 1; 1, 0]
  -- It suffices to consider a maximal abelian subspace containing `diag(1, -1)`.
  obtain ⟨𝔟, h𝔟, hY⟩ := Subgroup.exists_isMaximalAbelianSymmetric_mem
    diagonal_mem_linearLieAlgebra (isSymm_diagonal _)
  rw [h𝔞.linearComponentCondition_congr h𝔟 (isClosed_unitaryGroupOf _),
    Subgroup.linearComponentCondition_iff_forall_exists_inv_mul_mem]
  intro h
  let g : GL (Fin 2) ℝ := GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])
  have hgG : g ∈ G := mem_iff.2 (by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [g, GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply])
  obtain ⟨k, hk, hkg⟩ := h g hgG
  obtain ⟨hkG, -, hkc⟩ := Subgroup.mem_orthogonalCentralizer.1 hk
  -- `k = diag(a, b)` with `a * b = 1`.
  have hkd := commute_diagonal_iff.1 (hkc _ hY).symm
  have h01 : (k : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := hkd 0 1 (by norm_num)
  have h10 : (k : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := hkd 1 0 (by norm_num)
  have hdk : (k : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    have h1 := congrFun₂ (mem_iff.1 hkG) 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at h1
    simp [det_fin_two, h01, h10, h1]
  -- The determinant is positive on the identity component, and `det g = -1`.
  have hpos : 0 < ((k⁻¹ * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    have hc := G.isPreconnected_ambientConnectedComponentOfOne.image
      (fun x : GL (Fin 2) ℝ ↦ (x : Matrix (Fin 2) (Fin 2) ℝ).det)
      (Units.continuous_val.matrix_det).continuousOn
    by_contra! hle
    obtain ⟨x, -, hx⟩ := hc.Icc_subset ⟨_, hkg, rfl⟩ ⟨1, one_mem _, rfl⟩ ⟨hle, by simp⟩
    exact (GeneralLinearGroup.det_ne_zero x) hx
  rw [Units.val_mul, det_mul, coe_units_inv, det_nonsing_inv, hdk] at hpos
  simp [g, GeneralLinearGroup.mkOfDetNeZero, det_fin_two] at hpos
  norm_num at hpos

end TauCeti.Examples.ComponentCondition
