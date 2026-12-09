/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# `SL(2, ℝ)` inside `U(1, 1)` through the Cayley matrix

Let `J = [[0, -1], [1, 0]]` be the standard symplectic form `Matrix.J (Fin 1) ℂ` on
`Fin 1 ⊕ Fin 1`. A real `2 × 2` matrix `M` satisfies `Mᵀ J M = det M • J`, and for a real matrix
`Mᴴ = Mᵀ`. So a real matrix of determinant one preserves the Hermitian form of Gram matrix
`-i J`: `SL(2, ℝ)` lies in `Matrix.unitaryGroupOf (-i J)`. Conversely an element of this group of
determinant one is real: it preserves both `-i J` and, by the determinant identity, the bilinear
form of `-i J`, so `hᴴ = hᵀ`.

The **Cayley matrix** `C = [[i, i], [1, -1]]` (`TauCeti.Matrix.cayleyMatrix`) satisfies
`Cᴴ (2⁻¹ • (-i J)) C = diag(1, -1)`, the Gram matrix of `U(1, 1)`. So conjugation `g ↦ C⁻¹ g C`
(`Matrix.unitaryGroupOf.conjEquiv`) maps `Matrix.unitaryGroupOf (-i J)` isomorphically onto
`U(1, 1)`. Its restriction to `SL(2, ℝ)` is the homomorphism `TauCeti.Matrix.cayleyHom`. It is
injective, and `cayleyHom M` is central in `U(1, 1)` exactly when `M = ± 1`. Every element of
`U(1, 1)` of determinant one is in its image. As a map of projective lines, `C` sends `[1 : w]`
to `[i (1 + w) : 1 - w]`, that is `w` to the Cayley transform `i (1 + w) / (1 - w)` of the unit
disc onto the upper half-plane.

The topological statements, the isomorphism `PSL(2, ℝ) ≃ₜ* PU(1, 1)` and the comparison of the
actions on the unit disc and on the upper half-plane are in
`TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.PSL2R`.

## Main definitions

* `TauCeti.Matrix.cayleyMatrix`: the Cayley matrix `[[i, i], [1, -1]]` on `Fin 1 ⊕ Fin 1`.
* `TauCeti.Matrix.cayleyHom`: the homomorphism `M ↦ C⁻¹ M C` from `SL(2, ℝ)` to `U(1, 1)`.

## Main statements

* `Matrix.SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J`: a real matrix of determinant
  one on `l ⊕ l`, with `l` a singleton, preserves the Hermitian form of `c • J`.
* `Matrix.exists_toGL_map_eq_of_mem_unitaryGroupOf_smul_J`: conversely, for `c ≠ 0`, an element
  of `Matrix.unitaryGroupOf (c • J)` of determinant one is a real matrix.
* `TauCeti.Matrix.star_cayleyMatrix_mul_smul_mul_cayleyMatrix`: the congruence
  `Cᴴ (2⁻¹ • (-i J)) C = diag(1, -1)`.
* `TauCeti.Matrix.cayleyHom_injective`: `cayleyHom` is injective.
* `TauCeti.Matrix.cayleyHom_mem_center_iff`: `cayleyHom M` is central in `U(1, 1)` exactly when
  `M` is central in `SL(2, ℝ)`.
* `TauCeti.Matrix.exists_cayleyHom_eq_of_det_eq_one`: every element of `U(1, 1)` of determinant
  one is in the image of `cayleyHom`.

## References

* W. M. Goldman, *Complex Hyperbolic Geometry*, Oxford Mathematical Monographs, Oxford University
  Press (1999), Chapter 3.
-/

public section

open Complex LieAlgebra.Orthogonal Matrix
open scoped MatrixGroups

namespace Matrix

variable {l : Type*} [Fintype l] [Unique l] [DecidableEq l]

/-- A real matrix of determinant one on `l ⊕ l`, for a singleton `l`, read over `ℂ`, preserves
the Hermitian form of Gram matrix `c • J`, for every `c : ℂ`: for a real matrix `Mᴴ = Mᵀ`, and
`Mᵀ J M = det M • J` in rank two. -/
theorem SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J (c : ℂ)
    (N : SpecialLinearGroup (l ⊕ l) ℝ) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℝ ℂ) N) ∈
      unitaryGroupOf (c • J l ℂ) := by
  have hdet : ((N : Matrix (l ⊕ l) (l ⊕ l) ℝ).map (algebraMap ℝ ℂ)).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, N.det_coe, map_one]
  rw [mem_unitaryGroupOf_iff, SpecialLinearGroup.coe_GL_coe_matrix,
    SpecialLinearGroup.map_apply_coe, star_eq_conjTranspose,
    ← conjTranspose_map _ fun _ => by simp, conjTranspose_eq_transpose_of_trivial, transpose_map,
    Matrix.mul_smul, Matrix.smul_mul, transpose_mul_J_mul_eq_det_smul, hdet, one_smul]

/-- **An element of `unitaryGroupOf (c • J)` of determinant one is real**, for `c ≠ 0` and a
singleton `l`: it preserves the Hermitian form `hᴴ (c J) h = c J` and, since `det h = 1`, the
bilinear form `hᵀ (c J) h = c J`, so `hᴴ = hᵀ`. -/
theorem exists_toGL_map_eq_of_mem_unitaryGroupOf_smul_J {c : ℂ} (hc : c ≠ 0)
    {h : GL (l ⊕ l) ℂ} (hh : h ∈ unitaryGroupOf (c • J l ℂ))
    (hdet : (h : Matrix (l ⊕ l) (l ⊕ l) ℂ).det = 1) :
    ∃ N : SpecialLinearGroup (l ⊕ l) ℝ,
      SpecialLinearGroup.toGL (SpecialLinearGroup.map (algebraMap ℝ ℂ) N) = h := by
  set H : Matrix (l ⊕ l) (l ⊕ l) ℂ := (h : Matrix (l ⊕ l) (l ⊕ l) ℂ)
  have hJ : IsUnit (J l ℂ * H) :=
    ((isUnit_iff_isUnit_det _).mpr (isUnit_det_J l ℂ)).mul h.isUnit
  have hu : star H * (c • J l ℂ) * H = c • J l ℂ := mem_unitaryGroupOf_iff.mp hh
  have hs : Hᵀ * J l ℂ * H = J l ℂ := by rw [transpose_mul_J_mul_eq_det_smul, hdet, one_smul]
  have hst : star H = Hᵀ := by
    refine hJ.mul_left_inj.mp (smul_right_injective _ hc ?_)
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc] at hu ⊢
    rw [hu, ← Matrix.mul_assoc, hs]
  have hreal : ∀ i j, ((H i j).re : ℂ) = H i j := fun i j => conj_eq_iff_re.mp <| by
    simpa [star_eq_conjTranspose] using congrFun (congrFun hst j) i
  have hH : (H.map re).map (algebraMap ℝ ℂ) = H := Matrix.ext fun i j => by simp [hreal]
  have hdet' := RingHom.map_det (algebraMap ℝ ℂ) (H.map re)
  rw [RingHom.mapMatrix_apply, hH, hdet, ← map_one (algebraMap ℝ ℂ)] at hdet'
  -- the matrix of the real element is `(H.map re).map (algebraMap ℝ ℂ)` by definition of `map`
  exact ⟨⟨H.map re, (algebraMap ℝ ℂ).injective hdet'⟩, Units.ext hH⟩

end Matrix

namespace TauCeti.Matrix

/-- The **Cayley matrix** `C = [[i, i], [1, -1]]` on `Fin 1 ⊕ Fin 1`, with inverse
`2⁻¹ • Cᴴ`. As a map of projective lines it sends `[1 : w]` to `[i (1 + w) : 1 - w]`, so it carries
the unit disc to the upper half-plane by the Cayley transform `w ↦ i (1 + w) / (1 - w)`; it
transforms the Hermitian form of `U(1, 1)` into a multiple of `-i J`
(`TauCeti.Matrix.star_cayleyMatrix_mul_smul_mul_cayleyMatrix`). -/
noncomputable def cayleyMatrix : GL (Fin 1 ⊕ Fin 1) ℂ where
  val := fromBlocks (scalar (Fin 1) I) (scalar (Fin 1) I) 1 (-1)
  inv := (2⁻¹ : ℂ) • fromBlocks (scalar (Fin 1) (-I)) 1 (scalar (Fin 1) (-I)) (-1)
  val_inv := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Unique.eq_default i, Unique.eq_default j,
        Matrix.one_apply]
    all_goals ring_nf
    simp [I_sq]
  inv_val := by
    refine Matrix.ext fun i j => ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Unique.eq_default i, Unique.eq_default j,
        Matrix.one_apply]
    all_goals ring_nf
    all_goals simp [I_sq]
    all_goals norm_num

/-- The matrix of `TauCeti.Matrix.cayleyMatrix` is `[[i, i], [1, -1]]`. -/
theorem coe_cayleyMatrix : (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
    fromBlocks (scalar (Fin 1) I) (scalar (Fin 1) I) 1 (-1) :=
  (rfl)

/-- The inverse of the Cayley matrix is `2⁻¹ • [[-i, 1], [-i, -1]]`. -/
theorem coe_cayleyMatrix_inv : ((cayleyMatrix⁻¹ : GL (Fin 1 ⊕ Fin 1) ℂ) :
    Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      (2⁻¹ : ℂ) • fromBlocks (scalar (Fin 1) (-I)) 1 (scalar (Fin 1) (-I)) (-1) :=
  (rfl)

/-- **The Cayley congruence**: `Cᴴ (2⁻¹ • (-i J)) C = diag(1, -1)`, so the Cayley matrix carries
the Hermitian form of Gram matrix `-i J` to `2` times the form of `U(1, 1)`. -/
theorem star_cayleyMatrix_mul_smul_mul_cayleyMatrix :
    star (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *
        ((2⁻¹ : ℝ) • ((-I) • J (Fin 1) ℂ)) * cayleyMatrix =
      indefiniteDiagonal (Fin 1) (Fin 1) ℂ := by
  rw [star_eq_conjTranspose, coe_cayleyMatrix]
  ext (i | i) (j | j) <;>
    simp [J, indefiniteDiagonal, Matrix.mul_apply, Fintype.sum_sum_type,
      Unique.eq_default i, Unique.eq_default j] <;> ring_nf <;> simp [I_sq] <;> ring_nf

/-- The homomorphism `M ↦ C⁻¹ M C` from `SL(2, ℝ)` to `U(1, 1)`, for the Cayley matrix `C`: the
real matrix `M`, read on `Fin 1 ⊕ Fin 1`, lies in `Matrix.unitaryGroupOf (-i J)`
(`Matrix.SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J`), and conjugation by `C`
(`Matrix.unitaryGroupOf.conjEquiv`) maps that group onto `U(1, 1)`. -/
noncomputable def cayleyHom : SL(2, ℝ) →* indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ :=
  (unitaryGroupOf.conjEquiv (by norm_num : (2⁻¹ : ℝ) ≠ 0)
      star_cayleyMatrix_mul_smul_mul_cayleyMatrix).toMonoidHom.comp
    (((SpecialLinearGroup.toGL.comp (SpecialLinearGroup.map (algebraMap ℝ ℂ))).comp
      (SpecialLinearGroup.reindex ℝ
        (finSumFinEquiv (m := 1) (n := 1)).symm).toMonoidHom).codRestrict _
      fun _ => SpecialLinearGroup.toGL_map_mem_unitaryGroupOf_smul_J _ _)

/-- The matrix of `cayleyHom M` is `C⁻¹ M C`, with `M` read on `Fin 1 ⊕ Fin 1` over `ℂ`. -/
theorem coe_cayleyHom_apply (M : SL(2, ℝ)) :
    ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      ((cayleyMatrix⁻¹ : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *
        (reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).map (↑) *
        (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
  simp only [cayleyHom, MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    unitaryGroupOf.coe_conjEquiv_apply, MonoidHom.codRestrict_apply, coe_units_inv,
    SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.map_apply_coe,
    Complex.coe_algebraMap]
  exact congrArg
    (fun X : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ => _ * X.map ((↑) : ℝ → ℂ) * _)
    (SpecialLinearGroup.reindex_apply_coe _ _ M)

/-- The Cayley matrix intertwines `M` and `cayleyHom M`: `C * cayleyHom M = M * C`. -/
theorem cayleyMatrix_mul_coe_cayleyHom (M : SL(2, ℝ)) :
    (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) *
        ((cayleyHom M : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      (reindex finSumFinEquiv.symm finSumFinEquiv.symm
          (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).map (↑) *
        (cayleyMatrix : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) := by
  rw [coe_cayleyHom_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul]

/-- `TauCeti.Matrix.cayleyHom` is injective. -/
theorem cayleyHom_injective : Function.Injective cayleyHom := by
  intro M N h
  have h' := cayleyMatrix_mul_coe_cayleyHom N
  rw [← h, cayleyMatrix_mul_coe_cayleyHom, cayleyMatrix.isUnit.mul_left_inj] at h'
  exact Subtype.ext <| (reindex _ _).injective <| Matrix.map_injective ofReal_injective h'

/-- **The centre**: `cayleyHom M` is central in `U(1, 1)` exactly when `M` is central in
`SL(2, ℝ)`, that is `M = ± 1`. -/
theorem cayleyHom_mem_center_iff {M : SL(2, ℝ)} :
    cayleyHom M ∈ Subgroup.center (indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ) ↔
      M ∈ Subgroup.center SL(2, ℝ) := by
  refine ⟨fun h => Subgroup.mem_center_iff.mpr fun N => cayleyHom_injective ?_, fun h => ?_⟩
  · rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp h (cayleyHom N)
  obtain ⟨r, hr, hrM⟩ := _root_.Matrix.SpecialLinearGroup.mem_center_iff.mp h
  have hr2 : star (r : ℂ) * r = 1 := by
    rw [Complex.star_def, conj_ofReal, ← ofReal_mul, ← sq]
    simpa using congrArg ((↑) : ℝ → ℂ) hr
  have hscalar : (reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).map ((↑) : ℝ → ℂ) =
        scalar (Fin 1 ⊕ Fin 1) (r : ℂ) := by
    rw [← hrM]
    ext i j
    simp [scalar_apply, diagonal_apply, apply_ite ((↑) : ℝ → ℂ)]
  rw [indefiniteUnitaryGroup.center_eq_range_scalarHom]
  refine ⟨⟨(r : ℂ), Unitary.mem_iff_star_mul_self.mpr hr2⟩, unitaryGroupOf.ext ?_⟩
  rw [unitaryGroupOf.val_scalarHom, coe_cayleyHom_apply, hscalar, Matrix.mul_assoc,
    (scalar_commute (r : ℂ) (Commute.all _) _).eq, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul]

/-- **Every element of `U(1, 1)` of determinant one is `C⁻¹ M C` for some `M ∈ SL(2, ℝ)`**: its
conjugate `C g C⁻¹` preserves the Hermitian form of `-i J` and has determinant one, so it is
real (`Matrix.exists_toGL_map_eq_of_mem_unitaryGroupOf_smul_J`). -/
theorem exists_cayleyHom_eq_of_det_eq_one {g : indefiniteUnitaryGroup (Fin 1) (Fin 1) ℂ}
    (hg : ((g : GL (Fin 1 ⊕ Fin 1) ℂ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ).det = 1) :
    ∃ M : SL(2, ℝ), cayleyHom M = g := by
  obtain ⟨h, rfl⟩ := (unitaryGroupOf.conjEquiv (by norm_num : (2⁻¹ : ℝ) ≠ 0)
      star_cayleyMatrix_mul_smul_mul_cayleyMatrix).surjective g
  rw [unitaryGroupOf.coe_conjEquiv_apply, det_conj' cayleyMatrix.isUnit] at hg
  obtain ⟨N, hN⟩ := exists_toGL_map_eq_of_mem_unitaryGroupOf_smul_J (neg_ne_zero.mpr I_ne_zero)
    h.property hg
  refine ⟨(SpecialLinearGroup.reindex ℝ (finSumFinEquiv (m := 1) (n := 1)).symm).symm N,
    unitaryGroupOf.ext ?_⟩
  have hM : reindex finSumFinEquiv.symm finSumFinEquiv.symm
      ((((SpecialLinearGroup.reindex ℝ (finSumFinEquiv (m := 1) (n := 1)).symm).symm N :
        SL(2, ℝ)) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)) = N :=
    (SpecialLinearGroup.reindex_apply_coe ℝ _ _).symm.trans
      (congrArg Subtype.val (MulEquiv.apply_symm_apply _ N))
  rw [coe_cayleyHom_apply, unitaryGroupOf.coe_conjEquiv_apply, coe_units_inv, ← hN,
    SpecialLinearGroup.coe_GL_coe_matrix, SpecialLinearGroup.map_apply_coe, hM,
    Complex.coe_algebraMap]

end TauCeti.Matrix
