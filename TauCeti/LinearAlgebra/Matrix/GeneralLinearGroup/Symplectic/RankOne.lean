/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FixedSubmodule
public import TauCeti.LinearAlgebra.Eigenspace.Unipotent
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import TauCeti.LinearAlgebra.Matrix.Determinant.Reindex
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The rank-one symplectic group `Sp(2, R) = SL(2, R)`

In rank one the transported alternating form is `JFin 1 R = [[0, -1], [1, 0]]`, and a `2 × 2`
matrix `M` satisfies `M J Mᵀ = det(M) J`. So every matrix of determinant one is symplectic;
together with `TauCeti.GLSymplecticFin.det_eq_one`, this identifies `Sp(2, R)` with `SL(2, R)`
inside `GL(2, R)`.

## Main declarations

* `TauCeti.JFin_one_eq`: the alternating form `JFin 1` written out.
* `TauCeti.commute_JFin_one_iff`: the matrices commuting with `JFin 1` are those of the form
  `!![a, -b; b, a]`.
* `TauCeti.submatrix_mul_JFin_mul_transpose`: reindexing `M J Mᵀ` along `finSumFinEquiv` gives the
  same product with Mathlib's `Matrix.J`.
* `Matrix.mul_JFin_one_mul_transpose_eq_det_smul`: a `2 × 2` matrix `M` satisfies
  `M J Mᵀ = det(M) J`.
* `Matrix.SpecialLinearGroup.toGL_mem_GLSymplecticFin`: `SL(2, R)` lies in `Sp(2, R)`.
* `TauCeti.GLSymplecticFin.one_eq_ker_det`: `Sp(2, R)` is the kernel of the determinant.
* `TauCeti.GLSymplecticFin.mulEquivSpecialLinearGroup`: the multiplicative equivalence with
  `SL(2, R)`, via `Matrix.SpecialLinearGroup.toGLKerEquiv`.
* `TauCeti.GLSymplectic.det_one_sub_eq_two_sub_trace`: a symplectic `2 × 2` matrix `A`, indexed by
  `ι ⊕ ι` for a one-element type `ι`, satisfies `det (1 - A) = 2 - trace A`.
* `TauCeti.GLSymplecticFin.finrank_fixedSubmodule_eq_one_of_isUnipotent`: a nonidentity
  unipotent symplectic matrix over a field fixes exactly one line.
-/

public section

open Matrix

namespace TauCeti

universe u

variable (R : Type u) [CommRing R]

/-- The transported alternating form of `Sp₂`, written out. -/
theorem JFin_one_eq : JFin 1 R = !![0, -1; 1, 0] := by
  rw [JFin_eq_submatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.J, finSumFinEquiv, Fin.addCases, Matrix.fromBlocks]

variable {R} in
/-- **A `2 × 2` matrix commutes with `JFin 1 R = !![0, -1; 1, 0]` exactly when it has the form
`!![a, -b; b, a]`.** -/
theorem commute_JFin_one_iff {A : Matrix (Fin 2) (Fin 2) R} :
    Commute A (JFin 1 R) ↔ A 0 1 = -A 1 0 ∧ A 0 0 = A 1 1 := by
  rw [JFin_one_eq, eta_fin_two A, Commute, SemiconjBy, mul_fin_two, mul_fin_two,
    EmbeddingLike.apply_eq_iff_eq]
  simp only [vecCons_inj, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  grind

section JFin

variable {R}

/-- Reindexing `M J Mᵀ` along `finSumFinEquiv` gives the same product for the reindexed `M` and
Mathlib's `Matrix.J`. -/
theorem submatrix_mul_JFin_mul_transpose {m : ℕ} (M : Matrix (Fin (m + m)) (Fin (m + m)) R) :
    (M * JFin m R * Mᵀ).submatrix finSumFinEquiv finSumFinEquiv =
      M.submatrix finSumFinEquiv finSumFinEquiv * J (Fin m) R *
        Mᵀ.submatrix finSumFinEquiv finSumFinEquiv := by
  rw [← JFin_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- A `2 × 2` matrix scales the transported alternating form by its determinant:
`M J Mᵀ = det(M) J`. This is `Matrix.transpose_mul_J_mul_eq_det_smul` read through the
reindexing. -/
theorem _root_.Matrix.mul_JFin_one_mul_transpose_eq_det_smul
    (M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R) :
    M * JFin 1 R * Mᵀ = M.det • JFin 1 R := by
  -- Apply the `Fin 1 ⊕ Fin 1` statement to `Mᵀ` read in those coordinates, then compare both
  -- sides after reindexing along `finSumFinEquiv`.
  apply (reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
  have h := transpose_mul_J_mul_eq_det_smul (Mᵀ.submatrix finSumFinEquiv finSumFinEquiv)
  rw [transpose_submatrix, transpose_transpose, det_submatrix_equiv_self, det_transpose] at h
  rw [reindex_apply, reindex_apply, Equiv.symm_symm, submatrix_mul_JFin_mul_transpose, h,
    ← JFin_submatrix]
  exact (congrFun₂ (submatrix_smul M.det (JFin 1 R)) _ _).symm

end JFin

variable {R} in
/-- **`SL(2, R)` lies in `Sp(2, R)`**: a `2 × 2` matrix of determinant one preserves the
alternating form, since `M J Mᵀ = det M • J` in rank two. This is the converse of
`TauCeti.GLSymplecticFin.det_eq_one` for `m = 1`. -/
theorem _root_.Matrix.SpecialLinearGroup.toGL_mem_GLSymplecticFin
    (g : Matrix.SpecialLinearGroup (Fin 2) R) :
    Matrix.SpecialLinearGroup.toGL g ∈ GLSymplecticFin 1 R := by
  rw [GLSymplecticFin.mem_iff, Matrix.SpecialLinearGroup.coe_GL_coe_matrix,
    Matrix.mul_JFin_one_mul_transpose_eq_det_smul, g.det_coe, one_smul]

namespace GLSymplecticFin

/-- Inside `GL(2, R)`, the rank-one symplectic subgroup is the kernel of the determinant. -/
theorem one_eq_ker_det :
    GLSymplecticFin 1 R = (GeneralLinearGroup.det : GL (Fin 2) R →* Rˣ).ker := by
  apply le_antisymm
  · intro M hM
    exact MonoidHom.mem_ker.mpr (Units.ext (det_eq_one ⟨M, hM⟩))
  · rw [← SpecialLinearGroup.range_toGL_eq_ker_det]
    intro M hM
    obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp hM
    exact g.toGL_mem_GLSymplecticFin

/-- The rank-one symplectic group in `Fin 2` coordinates is `SL(2, R)`, with the same
underlying invertible matrices in both groups. -/
def mulEquivSpecialLinearGroup : GLSymplecticFin 1 R ≃* SpecialLinearGroup (Fin 2) R :=
  (MulEquiv.subgroupCongr (one_eq_ker_det R)).trans SpecialLinearGroup.toGLKerEquiv.symm

variable {R}

/-- The comparison with `SL(2, R)` preserves the underlying invertible matrix. -/
@[simp]
theorem mulEquivSpecialLinearGroup_apply_toGL (g : GLSymplecticFin 1 R) :
    SpecialLinearGroup.toGL (mulEquivSpecialLinearGroup R g) = (g : GL (Fin 2) R) := by
  rw [← SpecialLinearGroup.toGLKerEquiv_apply_coe, mulEquivSpecialLinearGroup,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply, MulEquiv.subgroupCongr_apply]

/-- The comparison with `SL(2, R)` preserves the underlying matrix. -/
@[simp]
theorem coe_mulEquivSpecialLinearGroup_apply (g : GLSymplecticFin 1 R) :
    (↑(mulEquivSpecialLinearGroup R g) : Matrix (Fin 2) (Fin 2) R) =
      ((g : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) := by
  simpa only [SpecialLinearGroup.coe_GL_coe_matrix] using
    congrArg Units.val (mulEquivSpecialLinearGroup_apply_toGL g)

/-- The inverse comparison with `SL(2, R)` recovers the underlying invertible matrix. -/
@[simp]
theorem _root_.Matrix.SpecialLinearGroup.coe_GLSymplecticFin_mulEquivSpecialLinearGroup_symm_apply
    (g : SpecialLinearGroup (Fin 2) R) :
    ((mulEquivSpecialLinearGroup R).symm g : GL (Fin 2) R) = SpecialLinearGroup.toGL g := by
  rw [mulEquivSpecialLinearGroup, MulEquiv.symm_trans_apply,
    MulEquiv.subgroupCongr_symm_apply, MulEquiv.symm_symm,
    SpecialLinearGroup.toGLKerEquiv_apply_coe]

end GLSymplecticFin

variable {R} in
/-- For a symplectic `2 × 2` matrix `A`, read in the coordinates `ι ⊕ ι` for a one-element type
`ι`, `det (1 - A) = 2 - trace A`. -/
theorem GLSymplectic.det_one_sub_eq_two_sub_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Unique ι] (A : GLSymplectic ι R) :
    (1 - ((A : GL (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R)).det =
      2 - ((A : GL (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R).trace := by
  let e : ι ⊕ ι ≃ Fin 2 :=
    ((Equiv.ofUnique ι (Fin 1)).sumCongr (Equiv.ofUnique ι (Fin 1))).trans finSumFinEquiv
  rw [← det_one_sub_reindex e, det_one_sub_eq_two_sub_trace_of_det_eq_one
    (by rw [det_reindex_self, SymplecticGroup.det_eq_one
      (GLSymplectic.mem_iff_mem_symplecticGroup.1 A.property)]), trace_reindex_self]

end TauCeti

namespace TauCeti.GLSymplecticFin

open Function Module Subgroup Matrix.GeneralLinearGroup

variable {K : Type*} [Field K]

/-- A nonidentity unipotent in a symplectic plane fixes exactly one line. -/
theorem finrank_fixedSubmodule_eq_one_of_isUnipotent {g : GLSymplecticFin 1 K}
    (hu : (toLin g.val).IsUnipotent) (hg : g ≠ 1) :
    finrank K (toLin g.val : End K (Fin (1 + 1) → K)).fixedSubmodule = 1 := by
  let T : End K (Fin (1 + 1) → K) := toLin g.val
  have htop : T.fixedSubmodule ≠ ⊤ := by
    intro ht
    apply hg
    apply Subtype.ext
    apply toLin.injective
    rw [Subgroup.coe_one, map_one]
    exact Units.ext (LinearMap.fixedSubmodule_eq_top_iff.mp ht)
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr htop)
  rw [finrank_top, finrank_pi, Fintype.card_fin] at hlt
  refine le_antisymm (Nat.le_of_lt_succ hlt) (Submodule.one_le_finrank_iff.mpr ?_)
  rw [LinearMap.GeneralLinearGroup.isUnipotent_def] at hu
  obtain ⟨n, hn⟩ := hu
  have hgen : T.HasGenEigenvalue 1 n := by
    rw [End.hasGenEigenvalue_iff, End.genEigenspace_nat, one_smul]
    dsimp only [T]
    rw [hn, LinearMap.ker_zero]
    exact top_ne_bot
  have he := End.hasEigenvalue_iff.mp (End.hasEigenvalue_of_hasGenEigenvalue hgen)
  rw [End.eigenspace_def, one_smul] at he
  rw [LinearMap.fixedSubmodule_eq_ker]
  exact he

end TauCeti.GLSymplecticFin
