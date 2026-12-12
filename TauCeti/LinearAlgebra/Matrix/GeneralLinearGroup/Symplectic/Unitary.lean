/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
public import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# The unitary group as the intersection of the symplectic, orthogonal and complex groups

Identify `ℂⁿ` with `ℝⁿ ⊕ ℝⁿ` by `x + i y ↦ (x, y)`. Multiplication by `i` becomes the standard
alternating matrix `J = !![0, -1; 1, 0]` (`Matrix.realify_I_smul_one`), and a complex matrix `A`
becomes its realification `Matrix.realify A`. The real matrices commuting with `J` are exactly the
realifications (`Matrix.commute_J_iff_exists_realify_eq`), so inside the real matrices of size
`2n` three groups are in play: the symplectic group `Sp(2n, ℝ)` of `Matrix.symplecticGroup`, the
orthogonal group `O(2n)` of `Matrix.orthogonalGroup`, and the complex-linear group, the commutant of
`J`. Any two of the conditions defining them imply the third, and the matrices satisfying all
three are the realified unitary matrices. So each of the three pairwise intersections is the
realification of `U(n)`.

This is proved twice: for the matrix submonoids, and for the corresponding subgroups of
`GL (n ⊕ n) ℝ`, namely `TauCeti.GLSymplectic n ℝ`, the unitary subgroup for the transpose, and the
range of `Matrix.GeneralLinearGroup.realify n ℂ`. In the general linear group the complex-linear
group is this range, which is the centralizer of `J`
(`Matrix.GeneralLinearGroup.mem_range_realify_iff`).

## Main results

* `Matrix.realify_I_smul_one`: multiplication by `i` realifies to `J`.
* `Matrix.commute_J_iff_exists_realify_eq`: a real matrix commutes with `J` exactly when it is the
  realification of a complex matrix.
* `Matrix.symplecticGroup_inf_orthogonalGroup`, `Matrix.symplecticGroup_inf_centralizer_J` and
  `Matrix.orthogonalGroup_inf_centralizer_J`: each pairwise intersection of the matrix submonoids
  is the realification of the unitary group.
* `Matrix.map_realifyAlgHom_unitaryGroup_eq_specialOrthogonalGroup`: in rank one the realified
  unitary group is `SO(2)`.
* `Matrix.GeneralLinearGroup.mem_range_realify_iff`: the realified general linear group is the
  centralizer of `J` in `GL (n ⊕ n) ℝ`.
* `Matrix.GeneralLinearGroup.star_mem_range_realify`: the realified general linear group is closed
  under transposition.
* `TauCeti.GLSymplectic.inf_unitarySubgroup`, `TauCeti.GLSymplectic.inf_range_realify` and
  `Matrix.GeneralLinearGroup.unitarySubgroup_inf_range_realify`: the same three identities for
  subgroups of `GL (n ⊕ n) ℝ`.
* `Matrix.GeneralLinearGroup.range_realify_comp_toUnits`: realifying the unitary group itself
  gives the orthogonal elements of the symplectic subgroup.

## References

* Dusa McDuff and Dietmar Salamon, *Introduction to Symplectic Topology*, third edition, Oxford
  University Press, 2017, Section 2.2 (the identities `Sp(2n) ∩ O(2n) = Sp(2n) ∩ GL(n, ℂ) =
  O(2n) ∩ GL(n, ℂ) = U(n)`).
-/

public section

open Matrix

namespace Matrix

variable {n : Type*} [DecidableEq n]

/-- Multiplication by `i` realifies to the standard alternating matrix `J`. -/
theorem realify_I_smul_one : (Complex.I • (1 : Matrix n n ℂ)).realify = J n ℝ := by
  simp [realify_smul_one]

variable [Fintype n]

/-- **The complex-linear real matrices**: a real matrix commutes with `J` exactly when it is the
realification of a complex matrix. -/
theorem commute_J_iff_exists_realify_eq {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    Commute (J n ℝ) M ↔ ∃ A : Matrix n n ℂ, A.realify = M := by
  refine ⟨fun h ↦ ?_, fun ⟨A, hA⟩ ↦ hA ▸ commute_J_realify A⟩
  -- In blocks, `J * M = M * J` says that `M = !![P, -R; R, P]`, the realification of `P + i R`.
  rw [← fromBlocks_toBlocks M] at h ⊢
  simp only [Commute, SemiconjBy, J, fromBlocks_multiply, fromBlocks_inj] at h
  refine ⟨Matrix.of fun i j ↦ ⟨M.toBlocks₁₁ i j, M.toBlocks₂₁ i j⟩, ?_⟩
  ext p q
  rcases p with i | i <;> rcases q with j | j
  · simp
  · simpa using congr_fun₂ h.1 i j
  · simp
  · simpa using (congr_fun₂ h.2.1 i j).symm

/-- Membership in the centralizer of `J` is commuting with `J`. -/
private theorem mem_centralizer_J_iff {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    M ∈ Submonoid.centralizer {J n ℝ} ↔ Commute (J n ℝ) M := by
  simp [Submonoid.mem_centralizer_iff, commute_iff_eq]

/-- An orthogonal matrix is symplectic exactly when it commutes with `J`. -/
private theorem mem_symplecticGroup_and_mem_orthogonalGroup_iff {R : Type*} [CommRing R]
    {A : Matrix (n ⊕ n) (n ⊕ n) R} :
    A ∈ symplecticGroup n R ∧ A ∈ orthogonalGroup (n ⊕ n) R ↔
      Commute (J n R) A ∧ A ∈ orthogonalGroup (n ⊕ n) R :=
  ⟨fun ⟨hS, hO⟩ ↦ ⟨SymplecticGroup.commute_J_of_mem_orthogonalGroup hS hO, hO⟩,
    fun ⟨h, hO⟩ ↦ ⟨(SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute h).2 hO, hO⟩⟩

/-- A matrix commuting with `J` is symplectic exactly when it is orthogonal. -/
private theorem mem_symplecticGroup_and_commute_J_iff {R : Type*} [CommRing R]
    {A : Matrix (n ⊕ n) (n ⊕ n) R} :
    A ∈ symplecticGroup n R ∧ Commute (J n R) A ↔
      Commute (J n R) A ∧ A ∈ orthogonalGroup (n ⊕ n) R :=
  ⟨fun ⟨hS, h⟩ ↦ ⟨h, (SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute h).1 hS⟩,
    fun ⟨h, hO⟩ ↦ ⟨(SymplecticGroup.mem_iff_mem_orthogonalGroup_of_commute h).2 hO, h⟩⟩

/-- A real matrix is a realified unitary matrix exactly when it commutes with `J` and is
orthogonal. -/
theorem mem_map_realifyAlgHom_unitaryGroup_iff {M : Matrix (n ⊕ n) (n ⊕ n) ℝ} :
    M ∈ (unitaryGroup n ℂ).map (realifyAlgHom n ℂ) ↔
      Commute (J n ℝ) M ∧ M ∈ orthogonalGroup (n ⊕ n) ℝ := by
  refine ⟨?_, fun ⟨h, hM⟩ ↦ ?_⟩
  · rintro ⟨A, hA, rfl⟩
    rw [realifyAlgHom_apply]
    exact ⟨commute_J_realify A, realify_mem_orthogonalGroup_iff.2 hA⟩
  · obtain ⟨A, rfl⟩ := commute_J_iff_exists_realify_eq.1 h
    exact ⟨A, realify_mem_orthogonalGroup_iff.1 hM, realifyAlgHom_apply A⟩

/-- **`Sp(2n, ℝ) ∩ O(2n) = U(n)`**: the orthogonal symplectic matrices are the realified unitary
matrices. -/
theorem symplecticGroup_inf_orthogonalGroup :
    symplecticGroup n ℝ ⊓ orthogonalGroup (n ⊕ n) ℝ =
      (unitaryGroup n ℂ).map (realifyAlgHom n ℂ) := by
  ext M
  rw [Submonoid.mem_inf, mem_map_realifyAlgHom_unitaryGroup_iff]
  exact mem_symplecticGroup_and_mem_orthogonalGroup_iff

/-- **`Sp(2n, ℝ) ∩ GL(n, ℂ) = U(n)`**: the symplectic matrices commuting with `J` are the
realified unitary matrices. -/
theorem symplecticGroup_inf_centralizer_J :
    symplecticGroup n ℝ ⊓ Submonoid.centralizer {J n ℝ} =
      (unitaryGroup n ℂ).map (realifyAlgHom n ℂ) := by
  ext M
  rw [Submonoid.mem_inf, mem_centralizer_J_iff, mem_map_realifyAlgHom_unitaryGroup_iff]
  exact mem_symplecticGroup_and_commute_J_iff

/-- **`O(2n) ∩ GL(n, ℂ) = U(n)`**: the orthogonal matrices commuting with `J` are the realified
unitary matrices. -/
theorem orthogonalGroup_inf_centralizer_J :
    orthogonalGroup (n ⊕ n) ℝ ⊓ Submonoid.centralizer {J n ℝ} =
      (unitaryGroup n ℂ).map (realifyAlgHom n ℂ) := by
  ext M
  rw [Submonoid.mem_inf, mem_centralizer_J_iff, mem_map_realifyAlgHom_unitaryGroup_iff]
  exact and_comm

/-- **`U(1) = SO(2)`**: in rank one the realified unitary matrices are exactly the rotations, the
orthogonal `2 × 2` matrices of determinant one. Realifying `e^(iθ)` gives the rotation by `θ`,
`cos θ • 1 + sin θ • J` (`Matrix.realify_smul_one`). By the three identities above, each pairwise
intersection of `Sp(2, ℝ)`, `O(2)` and `GL(1, ℂ)` is therefore `SO(2)`; in rank one the symplectic
condition is just `det = 1` (`Matrix.mem_symplecticGroup_iff_det_eq_one`). -/
theorem map_realifyAlgHom_unitaryGroup_eq_specialOrthogonalGroup [Unique n] :
    (unitaryGroup n ℂ).map (realifyAlgHom n ℂ) = specialOrthogonalGroup (n ⊕ n) ℝ := by
  ext M
  rw [← symplecticGroup_inf_orthogonalGroup, Submonoid.mem_inf,
    mem_symplecticGroup_iff_det_eq_one, mem_specialOrthogonalGroup_iff, and_comm]

namespace GeneralLinearGroup

/-- **The realified general linear group is the centralizer of `J`**: an invertible real matrix is
the realification of an invertible complex matrix exactly when it commutes with `J`. -/
theorem mem_range_realify_iff {M : GL (n ⊕ n) ℝ} :
    M ∈ (realify n ℂ).range ↔ Commute (J n ℝ) (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨A, rfl⟩
    rw [coe_realify]
    exact commute_J_realify _
  -- The inverse of `M` also commutes with `J`, so both are realifications; their preimages are
  -- inverse to each other because realification is injective and multiplicative.
  obtain ⟨A, hA⟩ := commute_J_iff_exists_realify_eq.1 h
  obtain ⟨B, hB⟩ := commute_J_iff_exists_realify_eq.1 (h.units_inv_right (u := M))
  refine ⟨⟨A, B, ?_, ?_⟩, Units.ext ?_⟩
  · simp [← Matrix.realify_inj, hA, hB]
  · simp [← Matrix.realify_inj, hA, hB]
  · simpa using hA

/-- **The realified general linear group is closed under transposition.** -/
theorem star_mem_range_realify {M : GL (n ⊕ n) ℝ} (hM : M ∈ (realify n ℂ).range) :
    star M ∈ (realify n ℂ).range := by
  obtain ⟨A, rfl⟩ := hM
  -- Realification turns the conjugate transpose into the transpose.
  refine ⟨star A, Units.ext ?_⟩
  simp [coe_realify, star_eq_conjTranspose, realify_conjTranspose,
    conjTranspose_eq_transpose_of_trivial]

/-- An invertible real matrix is a realified unitary matrix exactly when it commutes with `J` and
is orthogonal. -/
theorem mem_map_realify_unitarySubgroup_iff {M : GL (n ⊕ n) ℝ} :
    M ∈ (unitarySubgroup (GL n ℂ)).map (realify n ℂ) ↔
      Commute (J n ℝ) (M : Matrix (n ⊕ n) (n ⊕ n) ℝ) ∧ M ∈ unitarySubgroup (GL (n ⊕ n) ℝ) := by
  rw [mem_unitarySubgroup_iff_mem_orthogonalGroup, ← mem_map_realifyAlgHom_unitaryGroup_iff]
  refine ⟨?_, fun ⟨A, hA, hAM⟩ ↦ ?_⟩
  · rintro ⟨A, hA, rfl⟩
    exact ⟨A, by simpa [Units.unitary_eq] using hA, by simp⟩
  · refine ⟨Unitary.toUnits ⟨A, by simpa using hA⟩, by simpa [Units.unitary_eq] using hA,
      Units.ext ?_⟩
    simpa using hAM

/-- **`O(2n) ∩ GL(n, ℂ) = U(n)` in `GL (n ⊕ n) ℝ`**: the orthogonal elements of the realified
general linear group are the realified unitary matrices. This holds for every `RCLike 𝕜`. -/
theorem unitarySubgroup_inf_range_realify {𝕜 : Type*} [RCLike 𝕜] :
    unitarySubgroup (GL (n ⊕ n) ℝ) ⊓ (realify n 𝕜).range =
      (unitarySubgroup (GL n 𝕜)).map (realify n 𝕜) := by
  -- A realified matrix is orthogonal exactly when the original matrix is unitary.
  have h (A : GL n 𝕜) : realify n 𝕜 A ∈ unitarySubgroup (GL (n ⊕ n) ℝ) ↔
      A ∈ unitarySubgroup (GL n 𝕜) := by
    rw [mem_unitarySubgroup_iff_mem_orthogonalGroup, coe_realify, realify_mem_orthogonalGroup_iff]
    simp [Units.unitary_eq]
  ext M
  refine ⟨fun ⟨hM, A, hA⟩ ↦ ⟨A, (h A).1 (hA ▸ hM), hA⟩, ?_⟩
  rintro ⟨A, hA, rfl⟩
  exact ⟨(h A).2 hA, A, rfl⟩

end GeneralLinearGroup

end Matrix

namespace TauCeti.GLSymplectic

open Matrix Matrix.GeneralLinearGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **`Sp(2n, ℝ) ∩ O(2n) = U(n)` in `GL (n ⊕ n) ℝ`**: the orthogonal elements of the symplectic
subgroup are the realified unitary matrices. -/
theorem inf_unitarySubgroup :
    GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ) =
      (unitarySubgroup (GL n ℂ)).map (realify n ℂ) := by
  -- An orthogonal matrix is symplectic exactly when it commutes with `J`.
  ext M
  rw [Subgroup.mem_inf, mem_map_realify_unitarySubgroup_iff, mem_iff_mem_symplecticGroup,
    mem_unitarySubgroup_iff_mem_orthogonalGroup]
  exact mem_symplecticGroup_and_mem_orthogonalGroup_iff

/-- **`Sp(2n, ℝ) ∩ GL(n, ℂ) = U(n)` in `GL (n ⊕ n) ℝ`**: the symplectic elements of the realified
general linear group are the realified unitary matrices. -/
theorem inf_range_realify :
    GLSymplectic n ℝ ⊓ (realify n ℂ).range = (unitarySubgroup (GL n ℂ)).map (realify n ℂ) := by
  -- A matrix commuting with `J` is symplectic exactly when it is orthogonal.
  ext M
  rw [Subgroup.mem_inf, mem_range_realify_iff, mem_map_realify_unitarySubgroup_iff,
    mem_iff_mem_symplecticGroup, mem_unitarySubgroup_iff_mem_orthogonalGroup]
  exact mem_symplecticGroup_and_commute_J_iff

end TauCeti.GLSymplectic

namespace Matrix.GeneralLinearGroup

open TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The realifications of the unitary matrices, seen in `GL (n ⊕ n) ℝ`, are the orthogonal
elements of the symplectic subgroup. -/
theorem range_realify_comp_toUnits :
    ((realify n ℂ).comp Unitary.toUnits : unitaryGroup n ℂ →* GL (n ⊕ n) ℝ).range =
      GLSymplectic n ℝ ⊓ unitarySubgroup (GL (n ⊕ n) ℝ) := by
  rw [MonoidHom.range_comp, GLSymplectic.inf_unitarySubgroup]
  congr 1
  ext u
  refine ⟨?_, fun hu ↦ ⟨⟨u, by simpa [Units.unitary_eq] using hu⟩,
    Units.ext (Unitary.val_toUnits_apply _)⟩⟩
  rintro ⟨U, rfl⟩
  simp [Units.unitary_eq]

end Matrix.GeneralLinearGroup
