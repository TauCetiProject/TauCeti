/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.ComponentCondition
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import Mathlib.LinearAlgebra.Matrix.Swap
import TauCeti.Examples.Geometry.Lie.Subgroup.SelfAdjoint.GeneralLinear
import TauCeti.Geometry.Lie.Subgroup.SelfAdjoint.ParabolicConjugacy
import TauCeti.Geometry.Lie.Subgroup.Unitary.Form
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unitary
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.GLPos.Basic
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The component condition for `GL(n, ℝ)` and `O(1, 1)`

* `GL(m, ℝ)` satisfies the component condition `Subgroup.LinearComponentCondition`, although it is
  not connected for nonempty `m`: every maximal abelian subspace of the symmetric matrices has a
  centralizer meeting both components
  (`TauCeti.Examples.ComponentCondition.linearComponentCondition_top`).
* `O(1, 1)`, the group of the real `2 × 2` matrices `g` with `gᵀ J g = J` for `J = !![0, 1; 1, 0]`,
  does not (`TauCeti.Examples.ComponentCondition.not_linearComponentCondition_unitaryGroupOf`). For
  the line `𝔞` spanned by `diag(1, -1)`, the elements of `M` are `diag(a, b)` with `a b = 1`, of
  determinant `1`, while `J ∈ O(1, 1)` has determinant `-1`.
* In `O(1, 1)` the whole Lie algebra commutes with `Y = diag(1, -1)`, as it does with `0`, but the
  dynamic parabolic subgroup of `Y` is smaller than that of `0`
  (`TauCeti.Examples.ComponentCondition.dynamicParabolic_unitaryGroupOf_lt`). So the component
  condition cannot be dropped from
  `Subgroup.IsMaximalAbelianSymmetric.dynamicParabolic_eq_iff`, which compares such subgroups
  through centralizers.
-/

public section

open Matrix Matrix.GeneralLinearGroup

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.ComponentCondition

/-! ### `GL(m, ℝ)` -/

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
  rw [hμ, ← Ring.lie_def]
  exact lie_single_of_mem_diagonalCartan H.property i j 1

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
  have hpos := (h𝔡.smul_dynamicUnipotent_le_iff isClosed_univ
    ⟨_, diagonal_mem_diagonalCartan d⟩ ⟨k, hk⟩).1 hkN
  -- `k * diag(d) * kᵀ = diag(d')`, and `d'` has the same values in the same order.
  obtain ⟨d', hd'⟩ : ∃ d' : m → ℝ, diagonal d' =
      (k : Matrix m m ℝ) * diagonal d * (k : Matrix m m ℝ)ᵀ :=
    ⟨_, (mem_diagonalCartan_iff_isDiag.1 ((Subgroup.mem_orthogonalNormalizer.1 hk).2.2 _
      (diagonal_mem_diagonalCartan d))).diagonal_diag⟩
  have hr : Set.range d' = Set.range d := by
    rw [← spectrum_diagonal (R := ℝ), ← spectrum_diagonal (R := ℝ), hd',
      ← coe_inv_eq_transpose_of_mem_unitarySubgroup hkU, spectrum.units_conjugate]
  have hlt (i j : m) (hij : d j < d i) : d' j < d' i := by
    obtain ⟨μ, hμ, h⟩ := exists_mem_restrictedRoots (ne_of_apply_ne d hij.ne')
    have h1 := hpos μ hμ (by simpa [h] using hij)
    rw [h, Subgroup.coe_orthogonalNormalizerRepresentation_apply, ← hd'] at h1
    simpa using h1
  have hdd : d' = d := by
    let _ : LinearOrder m := LinearOrder.lift' d hd
    -- The order on `m` is pulled back along `d`.
    have hlt_iff {i j : m} : i < j ↔ d i < d j := Iff.rfl
    have h1 : StrictMono d := fun _ _ hij ↦ hlt_iff.1 hij
    have h2 : StrictMono d' := fun i j hij ↦ hlt j i (hlt_iff.1 hij)
    exact (h2.range_inj_of_wellFoundedLT h1).1 hr
  rw [← mul_mul_transpose_eq_iff_commute_of_mem_unitarySubgroup hkU, ← hd', hdd]

/-! ### `O(1, 1)` -/

private theorem mem_iff {g : GL (Fin 2) ℝ} : g ∈ unitaryGroupOf !![(0 : ℝ), 1; 1, 0] ↔
    (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![(0 : ℝ), 1; 1, 0] * g = !![(0 : ℝ), 1; 1, 0] := by
  rw [mem_unitaryGroupOf_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The exponentials of the multiples of `diag(1, -1)` lie in `O(1, 1)`. -/
private theorem diagonal_mem_linearLieAlgebra :
    diagonal ![(1 : ℝ), -1] ∈ (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).linearLieAlgebra := by
  refine mem_linearLieAlgebra_unitaryGroupOf_iff.2 ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vecMul_diagonal]

/-- The swap matrix is `J = !![0, 1; 1, 0]`. -/
private theorem coe_swap :
    ((GeneralLinearGroup.swap ℝ 0 1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, 1; 1, 0] := by
  rw [GeneralLinearGroup.val_swap]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.swap, PEquiv.toMatrix_apply]

/-- `J` lies in `O(1, 1)`. -/
private theorem swap_mem :
    GeneralLinearGroup.swap ℝ 0 1 ∈ unitaryGroupOf !![(0 : ℝ), 1; 1, 0] := by
  rw [mem_iff, coe_swap]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- **`O(1, 1)` does not satisfy the component condition**, for any maximal abelian subspace `𝔞` of
the symmetric part of its Lie algebra. -/
theorem not_linearComponentCondition_unitaryGroupOf {𝔞 : Submodule ℝ (Matrix (Fin 2) (Fin 2) ℝ)}
    (h𝔞 : (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).IsMaximalAbelianSymmetric 𝔞) :
    ¬ (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).LinearComponentCondition 𝔞 := by
  set G := unitaryGroupOf !![(0 : ℝ), 1; 1, 0]
  -- It suffices to consider a maximal abelian subspace containing `diag(1, -1)`.
  obtain ⟨𝔟, h𝔟, hY⟩ := Subgroup.exists_isMaximalAbelianSymmetric_mem
    diagonal_mem_linearLieAlgebra (isSymm_diagonal _)
  rw [h𝔞.linearComponentCondition_congr h𝔟 (isClosed_unitaryGroupOf _),
    Subgroup.linearComponentCondition_iff_forall_exists_inv_mul_mem]
  intro h
  obtain ⟨k, hk, hkg⟩ := h _ swap_mem
  obtain ⟨hkG, -, hkc⟩ := Subgroup.mem_orthogonalCentralizer.1 hk
  -- `k = diag(a, b)` with `a * b = 1`.
  have hkd := commute_diagonal_iff.1 (hkc _ hY).symm
  have h01 : (k : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := hkd 0 1 (by norm_num)
  have h10 : (k : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := hkd 1 0 (by norm_num)
  have hdk : (k : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    have h1 := congrFun₂ (mem_iff.1 hkG) 0 1
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at h1
    simp [det_fin_two, h01, h10, h1]
  -- The determinant is positive on the identity component, and `det J = -1`.
  have hpos : 0 <
      ((k⁻¹ * GeneralLinearGroup.swap ℝ 0 1 : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    simpa using det_mul_det_pos_of_mem_connectedComponent
      (G.isPreconnected_ambientConnectedComponentOfOne.subset_connectedComponent (one_mem _) hkg)
  rw [Units.val_mul, det_mul, coe_units_inv, det_nonsing_inv, hdk, coe_swap] at hpos
  norm_num [det_fin_two] at hpos

/-- **Centralizers do not determine dynamic parabolic subgroups in `O(1, 1)`**: every element of its
Lie algebra commutes with `Y = diag(1, -1)`, as with `0`, but the dynamic parabolic subgroup of `Y`
is properly contained in that of `0`, which is `O(1, 1)`. -/
theorem dynamicParabolic_unitaryGroupOf_lt :
    (∀ Z ∈ (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).linearLieAlgebra,
      Commute Z (diagonal ![(1 : ℝ), -1])) ∧
    (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).dynamicParabolic (diagonal ![(1 : ℝ), -1]) <
      (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).dynamicParabolic 0 := by
  have h0 {g : GL (Fin 2) ℝ} (hg : g ∈ unitaryGroupOf !![(0 : ℝ), 1; 1, 0]) :
      g ∈ (unitaryGroupOf !![(0 : ℝ), 1; 1, 0]).dynamicParabolic 0 :=
    Subgroup.dynamicLevi_le_dynamicParabolic _ _
      (Subgroup.mem_dynamicLevi.2 ⟨hg, Commute.zero_right _⟩)
  refine ⟨fun Z hZ ↦ ?_, lt_of_le_of_ne (fun g hg ↦ h0 (Subgroup.dynamicParabolic_le _ _ hg))
    fun h ↦ ?_⟩
  · -- `Zᵀ * J = -J * Z`, so the entries of `Z` off the diagonal vanish.
    have h := mem_linearLieAlgebra_unitaryGroupOf_iff.1 hZ
    rw [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_neg] at h
    have h1 := congrFun₂ h 0 0
    have h2 := congrFun₂ h 1 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2
    refine (commute_diagonal_iff.2 fun i j hij ↦ ?_).symm
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · -- The element `J` lies in `O(1, 1)`, but its entry `(1, 0)` is not zero.
    have h1 := (Subgroup.mem_dynamicParabolic_diagonal_iff.1 (h.ge (h0 swap_mem))).2 1 0
      (by norm_num)
    rw [coe_swap] at h1
    simp at h1

end TauCeti.Examples.ComponentCondition
