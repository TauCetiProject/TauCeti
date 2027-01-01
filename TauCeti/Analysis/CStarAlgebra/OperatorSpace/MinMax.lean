/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Concrete
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.CStarAlgebra.Basic
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular
import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Level

/-!
# The minimal and maximal operator space structures of a normed space

Every complex normed space `E` has a smallest operator space structure `MIN(E)` and a largest one
`MAX(E)`. The norm of a matrix `x` over `MIN(E)` is the supremum of the norms of the scalar matrices
`[f (x i j)]` over the functionals `f` in the unit ball of the dual, and its norm over `MAX(E)` is
the supremum of its norms for all operator space structures on `E`.

They are characterized by their universal properties: every bounded map from an operator space to
`MIN(E)`, and every bounded map from `MAX(E)` to an operator space, is completely bounded, with
completely bounded norm equal to its norm.

## Main declarations

* `TauCeti.OperatorSpace.minimal`, `TauCeti.OperatorSpace.maximal`: the structures `MIN(E)` and
  `MAX(E)`, with `matrixNorm_minimal_le_iff` and `matrixNorm_maximal_le_iff`.
* `TauCeti.OperatorSpace.matrixNorm_minimal_le_iff_forall_norm_sum_le`: the norm of `MIN(E)` tested
  on pairs of scalar vectors.
* `TauCeti.OperatorSpace.matrixNorm_minimal_le`, `TauCeti.OperatorSpace.matrixNorm_le_maximal`:
  every operator space structure on `E` lies between `MIN(E)` and `MAX(E)`.
* `TauCeti.OperatorSpace.matrixNorm_minimal_map_le`,
  `TauCeti.OperatorSpace.isLeast_matrixNorm_minimal_map_le`: the universal property of `MIN(E)`.
* `TauCeti.OperatorSpace.matrixNorm_map_le_maximal`,
  `TauCeti.OperatorSpace.isLeast_matrixNorm_map_le_maximal`: the universal property of `MAX(E)`.
* `TauCeti.OperatorSpace.induced_minimal`: `MIN` is compatible with isometric embeddings.
* `TauCeti.OperatorSpace.matrixNorm_minimal_strongDual_le_iff`: the duality `MAX(E)* = MIN(E*)` on
  the matrix norms.
* `TauCeti.OperatorSpace.instSubsingletonComplex`: `ℂ` has only one operator space structure, so
  that `MIN(ℂ) = MAX(ℂ) = ℂ`.
* `TauCeti.OperatorSpace.norm_ofMatrix_map_strongDual_le`: a bounded functional on an operator space
  is completely bounded, with completely bounded norm at most its norm.

## Implementation notes

`minimal E` and `maximal E` are definitions rather than instances, since a normed space may carry
another operator space structure. Their matrix norms are written `(minimal E).matrixNorm x`.

The completely bounded norm of a map between abstract operator spaces is expressed as the least
constant that bounds all amplifications, since `LinearMap.cbNorm` is defined for C⋆-algebras only.

## References

* D. P. Blecher and V. I. Paulsen, *Tensor products of operator spaces*, J. Funct. Anal. 99 (1991),
  262–292.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003.
* V. Paulsen, *Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {m n k l : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype l]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-! ### Suprema of operator space structures -/

section ISup

variable {ι : Type*} {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
  [sG : ∀ i, OperatorSpace (G i)]

private theorem bddAbove_matrixNorm_map (u : ∀ i, E →ₗ[ℂ] G i) (hu : ∀ i x, ‖u i x‖ ≤ ‖x‖)
    (x : Matrix m n E) : BddAbove (Set.range fun i ↦ matrixNorm (x.map (u i))) := by
  refine ⟨∑ i, ∑ j, ‖x i j‖, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (matrixNorm_le_sum_norm_entry _).trans <|
    Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ hu i _

private theorem iSup_matrixNorm_map_le_iff (u : ∀ i, E →ₗ[ℂ] G i) (hu : ∀ i x, ‖u i x‖ ≤ ‖x‖)
    (x : Matrix m n E) {c : ℝ} (hc : 0 ≤ c) :
    ⨆ i, matrixNorm (x.map (u i)) ≤ c ↔ ∀ i, matrixNorm (x.map (u i)) ≤ c :=
  ⟨fun h i ↦ (le_ciSup (bddAbove_matrixNorm_map u hu x) i).trans h, fun h ↦ Real.iSup_le h hc⟩

/-- The operator space structure on `E` defined by a family of contractions `u i` into operator
spaces that determines the norm of `E`: the norm of a matrix is the supremum of the norms of its
images. -/
@[instance_reducible]
noncomputable def iSupInduced (u : ∀ i, E →ₗ[ℂ] G i) (hu : ∀ i x, ‖u i x‖ ≤ ‖x‖)
    (h : ∀ (x : E) (c : ℝ), 0 ≤ c → (∀ i, ‖u i x‖ ≤ c) → ‖x‖ ≤ c) : OperatorSpace E where
  finMatrixNorm _ _ x := ⨆ i, matrixNorm (x.map (u i))
  finMatrixNorm_nonneg _ := Real.iSup_nonneg fun _ ↦ matrixNorm_nonneg _
  finMatrixNorm_one_one x := by
    have hnn : 0 ≤ ⨆ i, matrixNorm (x.map (u i)) := Real.iSup_nonneg fun _ ↦ matrixNorm_nonneg _
    refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (norm_nonneg _)) (h _ _ hnn fun i ↦ ?_)
    · simpa using hu i (x 0 0)
    · refine (Eq.le ?_).trans (le_ciSup (by exact bddAbove_matrixNorm_map u hu x) i)
      simp
  finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ x y := by
    have hz (i : ι) : matrixNorm (((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm
        finSumFinEquiv.symm).map (u i)) =
          max (matrixNorm (x.map (u i))) (matrixNorm (y.map (u i))) := by
      rw [← submatrix_map, matrixNorm_submatrix_equiv, fromBlocks_map,
        Matrix.map_zero _ (map_zero (u i)), Matrix.map_zero _ (map_zero (u i)),
        matrixNorm_fromBlocks_zero₁₂_zero₂₁]
    have hx : 0 ≤ ⨆ i, matrixNorm (x.map (u i)) := Real.iSup_nonneg fun _ ↦ matrixNorm_nonneg _
    have hxy := bddAbove_matrixNorm_map u hu
      ((fromBlocks x 0 0 y).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)
    refine le_antisymm (Real.iSup_le (fun i ↦ ?_) (hx.trans (le_max_left _ _))) (max_le ?_ ?_)
    · rw [hz]
      exact max_le_max (le_ciSup (by exact bddAbove_matrixNorm_map u hu x) i)
        (le_ciSup (by exact bddAbove_matrixNorm_map u hu y) i)
    · exact Real.iSup_le (fun i ↦ ((le_max_left _ _).trans (hz i).ge).trans (le_ciSup hxy i))
        (Real.iSup_nonneg fun _ ↦ matrixNorm_nonneg _)
    · exact Real.iSup_le (fun i ↦ ((le_max_right _ _).trans (hz i).ge).trans (le_ciSup hxy i))
        (Real.iSup_nonneg fun _ ↦ matrixNorm_nonneg _)
  finMatrixNorm_scalarMulMul_le α x β := by
    have hx : 0 ≤ ⨆ i, matrixNorm (x.map (u i)) := Real.iSup_nonneg fun _ ↦ matrixNorm_nonneg _
    refine Real.iSup_le (fun i ↦ ?_) (by positivity)
    rw [map_scalarMulMul]
    refine (matrixNorm_scalarMulMul_le _ _ _).trans ?_
    gcongr
    exact le_ciSup (by exact bddAbove_matrixNorm_map u hu x) i

/-- The value of the field `finMatrixNorm` of `iSupInduced u`. -/
private theorem finMatrixNorm_iSupInduced {u : ∀ i, E →ₗ[ℂ] G i} {hu : ∀ i x, ‖u i x‖ ≤ ‖x‖}
    {h : ∀ (x : E) (c : ℝ), 0 ≤ c → (∀ i, ‖u i x‖ ≤ c) → ‖x‖ ≤ c} {k l : ℕ}
    (x : Matrix (Fin k) (Fin l) E) :
    (iSupInduced u hu h).finMatrixNorm k l x = ⨆ i, matrixNorm (x.map (u i)) :=
  rfl

/-- The norm of a matrix for `iSupInduced u` is at most `c` exactly when the norms of all its images
are. -/
theorem matrixNorm_iSupInduced_le_iff {u : ∀ i, E →ₗ[ℂ] G i} {hu : ∀ i x, ‖u i x‖ ≤ ‖x‖}
    {h : ∀ (x : E) (c : ℝ), 0 ≤ c → (∀ i, ‖u i x‖ ≤ c) → ‖x‖ ≤ c} {x : Matrix m n E} {c : ℝ}
    (hc : 0 ≤ c) :
    (iSupInduced u hu h).matrixNorm x ≤ c ↔ ∀ i, matrixNorm (x.map (u i)) ≤ c := by
  rw [(iSupInduced u hu h).matrixNorm_def, finMatrixNorm_iSupInduced,
    iSup_matrixNorm_map_le_iff u hu _ hc]
  refine forall_congr' fun i ↦ ?_
  rw [← submatrix_map, matrixNorm_submatrix_equiv]

end ISup

/-! ### The minimal structure -/

variable (E) in
/-- The **minimal operator space structure** `MIN(E)` of a normed space `E`: the norm of a matrix
`x` is the supremum of the norms of the scalar matrices `[f (x i j)]` over the functionals `f` of
norm at most `1`. -/
@[instance_reducible]
noncomputable def minimal : OperatorSpace E :=
  iSupInduced (ι := {f : StrongDual ℂ E // ‖f‖ ≤ 1}) (G := fun _ ↦ ℂ) (fun f ↦ f.val.toLinearMap)
    (fun f x ↦ f.val.le_of_opNorm_le f.property x |>.trans_eq (one_mul _))
    fun x c _ h ↦ by
      obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℂ x
      simpa [hgx] using h ⟨g, hg⟩

/-- A matrix `x` has norm at most `c` over `MIN(E)` exactly when all the scalar matrices
`[f (x i j)]` do, for the functionals `f` of norm at most `1`. -/
theorem matrixNorm_minimal_le_iff {x : Matrix m n E} {c : ℝ} :
    (minimal E).matrixNorm x ≤ c ↔
      ∀ f : StrongDual ℂ E, ‖f‖ ≤ 1 → ‖ofMatrix (x.map f)‖ ≤ c := by
  by_cases hc : 0 ≤ c
  · refine (matrixNorm_iSupInduced_le_iff hc).trans ?_
    simp
  · exact iff_of_false (fun h ↦ hc (((minimal E).matrixNorm_nonneg x).trans h))
      fun h ↦ hc ((norm_nonneg _).trans (h 0 (by simp)))

/-- A matrix `x` has norm at most `c` over `MIN(E)` exactly when
`‖∑ i j, (w i v j) • x i j‖ ≤ c ‖w‖ ‖v‖` for all scalar vectors `w` and `v`. -/
theorem matrixNorm_minimal_le_iff_forall_norm_sum_le {x : Matrix m n E} {c : ℝ} (hc : 0 ≤ c) :
    (minimal E).matrixNorm x ≤ c ↔ ∀ (w : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n),
      ‖∑ i, ∑ j, (w i * v j) • x i j‖ ≤ c * ‖w‖ * ‖v‖ := by
  simp only [matrixNorm_minimal_le_iff, norm_ofMatrix_le_iff_forall_norm_sum_le hc]
  have h (f : StrongDual ℂ E) (w : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) :
      ∑ i, ∑ j, w i * v j * x.map f i j = f (∑ i, ∑ j, (w i * v j) • x i j) := by
    simp [map_sum]
  simp only [h]
  refine ⟨fun H w v ↦ ?_, fun H f hf w v ↦ ?_⟩
  · obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℂ (∑ i, ∑ j, (w i * v j) • x i j)
    simpa [hgx] using H g hg w v
  · exact ((f.le_of_opNorm_le hf _).trans_eq (one_mul _)).trans (H w v)

section Structure

variable [OperatorSpace E]

/-- `MIN(E)` is the smallest operator space structure on `E`. -/
theorem matrixNorm_minimal_le (x : Matrix m n E) : (minimal E).matrixNorm x ≤ matrixNorm x :=
  (matrixNorm_minimal_le_iff_forall_norm_sum_le (matrixNorm_nonneg x)).2
    (norm_sum_smul_le_matrixNorm x)

/-- **Universal property of `MIN(F)`**: a bounded map `u` from an operator space to `MIN(F)` is
completely bounded, with `‖u‖_cb ≤ ‖u‖`. -/
theorem matrixNorm_minimal_map_le (u : E →L[ℂ] F) (x : Matrix m n E) :
    (minimal F).matrixNorm (x.map u) ≤ ‖u‖ * matrixNorm x := by
  have hx := matrixNorm_nonneg x
  refine (matrixNorm_minimal_le_iff_forall_norm_sum_le (by positivity)).2 fun w v ↦ ?_
  have h : ∑ i, ∑ j, (w i * v j) • x.map u i j = u (∑ i, ∑ j, (w i * v j) • x i j) := by
    simp [map_sum]
  rw [h]
  calc _ ≤ ‖u‖ * (matrixNorm x * ‖w‖ * ‖v‖) :=
        u.le_opNorm_of_le (norm_sum_smul_le_matrixNorm x w v)
    _ = _ := by ring

/-- **Universal property of `MIN(F)`**: the completely bounded norm of a bounded map `u` from an
operator space to `MIN(F)` is its norm. -/
theorem isLeast_matrixNorm_minimal_map_le (u : E →L[ℂ] F) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ (k l : ℕ) (x : Matrix (Fin k) (Fin l) E),
      (minimal F).matrixNorm (x.map u) ≤ c * matrixNorm x} ‖u‖ := by
  refine ⟨⟨norm_nonneg _, fun _ _ x ↦ matrixNorm_minimal_map_le u x⟩, fun c ⟨hc, h⟩ ↦ ?_⟩
  refine u.opNorm_le_bound hc fun a ↦ ?_
  let := minimal F
  simpa using h 1 1 (of fun _ _ ↦ a)

/-- **Universal property of `MIN(F)`**: a linear map from an operator space to `MIN(F)` is a
complete contraction exactly when it is a contraction. -/
theorem isCompleteContraction_minimal_iff {u : E →ₗ[ℂ] F} :
    letI := minimal F; u.IsCompleteContraction ↔ ∀ a, ‖u a‖ ≤ ‖a‖ := by
  let := minimal F
  refine ⟨fun h ↦ h.norm_apply_le, fun h ↦ LinearMap.isCompleteContraction_def.2 fun k l x ↦ ?_⟩
  have h' (a : E) : ‖u a‖ ≤ 1 * ‖a‖ := (h a).trans_eq (one_mul _).symm
  exact (matrixNorm_minimal_map_le (u.mkContinuous 1 h') x).trans <|
    mul_le_of_le_one_left (matrixNorm_nonneg x) (u.mkContinuous_norm_le zero_le_one h')

end Structure

/-- The minimal structure is compatible with isometric embeddings: a subspace of `MIN(F)` is
minimal. -/
theorem induced_minimal (u : E →ₗᵢ[ℂ] F) : letI := minimal F; induced u = minimal E := by
  let := minimal F
  refine OperatorSpace.ext (funext fun k ↦ funext fun l ↦ funext fun x ↦ ?_)
  rw [← (induced u).matrixNorm_fin, ← (minimal E).matrixNorm_fin,
    matrixNorm_induced]
  have h (w : EuclideanSpace ℂ (Fin k)) (v : EuclideanSpace ℂ (Fin l)) :
      ‖∑ i, ∑ j, (w i * v j) • x.map u i j‖ = ‖∑ i, ∑ j, (w i * v j) • x i j‖ := by
    rw [← u.norm_map]
    simp [map_sum]
  refine le_antisymm ?_ ?_
  · refine (matrixNorm_minimal_le_iff_forall_norm_sum_le
      ((minimal E).matrixNorm_nonneg x)).2 fun w v ↦ ?_
    rw [h]
    exact (minimal E).norm_sum_smul_le_matrixNorm x w v
  · refine (matrixNorm_minimal_le_iff_forall_norm_sum_le (matrixNorm_nonneg _)).2 fun w v ↦ ?_
    rw [← h]
    exact norm_sum_smul_le_matrixNorm (x.map u) w v

/-! ### The maximal structure -/

variable (E) in
/-- The **maximal operator space structure** `MAX(E)` of a normed space `E`: the norm of a matrix
is the supremum of its norms for all operator space structures on `E`. -/
@[instance_reducible]
noncomputable def maximal : OperatorSpace E :=
  iSupInduced (ι := OperatorSpace E) (G := fun _ ↦ E) (sG := fun s ↦ s) (fun _ ↦ .id)
    (fun _ _ ↦ le_rfl) fun _ _ _ h ↦ h (minimal E)

/-- A matrix has norm at most `c` over `MAX(E)` exactly when it does for every operator space
structure on `E`. -/
theorem matrixNorm_maximal_le_iff {x : Matrix m n E} {c : ℝ} :
    (maximal E).matrixNorm x ≤ c ↔ ∀ s : OperatorSpace E, s.matrixNorm x ≤ c := by
  by_cases hc : 0 ≤ c
  · refine (matrixNorm_iSupInduced_le_iff (ι := OperatorSpace E) (G := fun _ ↦ E)
      (sG := fun s ↦ s) (u := fun _ ↦ .id) hc).trans (forall_congr' fun s ↦ ?_)
    simp
  · exact iff_of_false (fun h ↦ hc (((maximal E).matrixNorm_nonneg x).trans h))
      fun h ↦ hc (((minimal E).matrixNorm_nonneg x).trans (h (minimal E)))

/-- `MAX(E)` is the largest operator space structure on `E`. -/
theorem matrixNorm_le_maximal [s : OperatorSpace E] (x : Matrix m n E) :
    matrixNorm x ≤ (maximal E).matrixNorm x :=
  matrixNorm_maximal_le_iff.1 le_rfl s

section Contraction

variable [OperatorSpace F]

/-- The structure on `E` whose matrix norms are the larger of those of `MIN(E)` and those of the
images under a contraction `u` into an operator space. -/
@[instance_reducible]
private noncomputable def supMinimal (u : E →ₗ[ℂ] F) (hu : ∀ a, ‖u a‖ ≤ ‖a‖) : OperatorSpace E where
  finMatrixNorm _ _ x := max ((minimal E).matrixNorm x) (matrixNorm (x.map u))
  finMatrixNorm_nonneg _ := (matrixNorm_nonneg _).trans (le_max_right _ _)
  finMatrixNorm_one_one x := by
    let := minimal E
    simpa using hu (x 0 0)
  finMatrixNorm_fromBlocks_zero₁₂_zero₂₁ x y := by
    let := minimal E
    rw [matrixNorm_submatrix_equiv, ← submatrix_map, matrixNorm_submatrix_equiv, fromBlocks_map,
      Matrix.map_zero _ (map_zero u), Matrix.map_zero _ (map_zero u),
      matrixNorm_fromBlocks_zero₁₂_zero₂₁, matrixNorm_fromBlocks_zero₁₂_zero₂₁, max_max_max_comm]
  finMatrixNorm_scalarMulMul_le α x β := by
    let := minimal E
    rw [map_scalarMulMul]
    refine max_le ((matrixNorm_scalarMulMul_le _ _ _).trans ?_)
      ((matrixNorm_scalarMulMul_le _ _ _).trans ?_) <;> gcongr
    exacts [le_max_left _ _, le_max_right _ _]

/-- The value of the field `finMatrixNorm` of `supMinimal u`. -/
private theorem finMatrixNorm_supMinimal {u : E →ₗ[ℂ] F} {hu : ∀ a, ‖u a‖ ≤ ‖a‖} {k l : ℕ}
    (x : Matrix (Fin k) (Fin l) E) :
    (supMinimal u hu).finMatrixNorm k l x =
      max ((minimal E).matrixNorm x) (matrixNorm (x.map u)) :=
  rfl

private theorem matrixNorm_map_le_maximal_of_contraction (u : E →ₗ[ℂ] F)
    (hu : ∀ a, ‖u a‖ ≤ ‖a‖) (x : Matrix m n E) :
    matrixNorm (x.map u) ≤ (maximal E).matrixNorm x := by
  refine le_trans ?_ (matrixNorm_maximal_le_iff.1 le_rfl (supMinimal u hu))
  rw [(supMinimal u hu).matrixNorm_def, finMatrixNorm_supMinimal,
    ← matrixNorm_submatrix_equiv (x.map u) (Fintype.equivFin m).symm (Fintype.equivFin n).symm,
    submatrix_map]
  exact le_max_right _ _

/-- **Universal property of `MAX(E)`**: a bounded map `u` from `MAX(E)` to an operator space is
completely bounded, with `‖u‖_cb ≤ ‖u‖`. -/
theorem matrixNorm_map_le_maximal (u : E →L[ℂ] F) (x : Matrix m n E) :
    matrixNorm (x.map u) ≤ ‖u‖ * (maximal E).matrixNorm x := by
  rcases (norm_nonneg u).eq_or_lt with h0 | h0
  · rw [norm_eq_zero.1 h0.symm]
    have : x.map (0 : E →L[ℂ] F) = 0 := by ext; simp
    rw [this, matrixNorm_zero, norm_zero, zero_mul]
  have hn : ‖((‖u‖ : ℂ)⁻¹)‖ = ‖u‖⁻¹ := by simp
  have h := matrixNorm_map_le_maximal_of_contraction ((‖u‖ : ℂ)⁻¹ • u.toLinearMap) (fun a ↦ by
    rw [LinearMap.smul_apply, norm_smul, hn, inv_mul_le_iff₀ h0]
    exact u.le_opNorm a) x
  have hx : x.map ((‖u‖ : ℂ)⁻¹ • u.toLinearMap) = (‖u‖ : ℂ)⁻¹ • x.map u := by ext; simp
  rwa [hx, matrixNorm_smul, hn, inv_mul_le_iff₀ h0] at h

/-- **Universal property of `MAX(E)`**: the completely bounded norm of a bounded map `u` from
`MAX(E)` to an operator space is its norm. -/
theorem isLeast_matrixNorm_map_le_maximal (u : E →L[ℂ] F) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ (k l : ℕ) (x : Matrix (Fin k) (Fin l) E),
      matrixNorm (x.map u) ≤ c * (maximal E).matrixNorm x} ‖u‖ := by
  refine ⟨⟨norm_nonneg _, fun _ _ x ↦ matrixNorm_map_le_maximal u x⟩, fun c ⟨hc, h⟩ ↦ ?_⟩
  refine u.opNorm_le_bound hc fun a ↦ ?_
  let := maximal E
  simpa using h 1 1 (of fun _ _ ↦ a)

/-- **Universal property of `MAX(E)`**: a linear map from `MAX(E)` to an operator space is a
complete contraction exactly when it is a contraction. -/
theorem isCompleteContraction_maximal_iff {u : E →ₗ[ℂ] F} :
    letI := maximal E; u.IsCompleteContraction ↔ ∀ a, ‖u a‖ ≤ ‖a‖ :=
  letI := maximal E
  ⟨fun h ↦ h.norm_apply_le, fun h ↦ LinearMap.isCompleteContraction_def.2 fun _ _ x ↦
    matrixNorm_map_le_maximal_of_contraction u h x⟩

end Contraction

/-! ### Duality -/

/-- **The duality `MAX(E)* = MIN(E*)`.** A matrix `f` of functionals on `E` is a map
`x ↦ [f i j x]` from `E` to the scalar matrices `M_{m,n}`, and its norm over `MIN(E*)` is the
completely bounded norm of that map on `MAX(E)`: it is at most `c` exactly when
`‖[f i j (x p q)]‖ ≤ c ‖x‖` for all matrices `x` over `MAX(E)`. -/
theorem matrixNorm_minimal_strongDual_le_iff {f : Matrix m n (StrongDual ℂ E)} {c : ℝ}
    (hc : 0 ≤ c) :
    (minimal (StrongDual ℂ E)).matrixNorm f ≤ c ↔ ∀ (k l : ℕ) (x : Matrix (Fin k) (Fin l) E),
      ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ ≤ c * (maximal E).matrixNorm x := by
  rw [matrixNorm_minimal_le_iff_forall_norm_sum_le hc]
  have hsum (w : EuclideanSpace ℂ m) (v : EuclideanSpace ℂ n) (a : E) :
      (∑ i, ∑ j, (w i * v j) • f i j) a = ∑ i, ∑ j, w i * v j * f i j a := by
    simp [_root_.sum_apply]
  refine ⟨fun h k l x ↦ ?_, fun h w v ↦ ?_⟩
  · -- `a ↦ [f i j a]` is bounded by `c` from `E` to the operator space `M_{m,n}(ℂ)`.
    let := matrixNormedAddCommGroup m n ℂ
    let := matrixNormedSpace m n ℂ
    let := matrixOperatorSpace m n ℂ
    let φ : E →ₗ[ℂ] Matrix m n ℂ :=
      { toFun a := of fun i j ↦ f i j a
        map_add' a b := by ext; simp
        map_smul' z a := by ext; simp }
    have hφ (a : E) : ‖φ a‖ ≤ c * ‖a‖ := by
      rw [norm_matrixNormedAddCommGroup, matrixNorm_eq_norm_ofMatrix,
        norm_ofMatrix_le_iff_forall_norm_sum_le (by positivity)]
      intro w v
      refine (Eq.le ?_).trans ((ContinuousLinearMap.le_of_opNorm_le _ (h w v) a).trans_eq (by ring))
      rw [hsum]
      simp [φ]
    have key := (matrixNorm_map_le_maximal (φ.mkContinuous c hφ) x).trans <|
      mul_le_mul_of_nonneg_right (φ.mkContinuous_norm_le hc hφ)
        ((maximal E).matrixNorm_nonneg x)
    -- Flattening `[φ (x p q)]` and exchanging the two pairs of indices gives `[f i j (x p q)]`.
    have hx : Matrix.comp _ _ _ _ _ (x.map (φ.mkContinuous c hφ)) =
        kroneckerMap (fun a (ψ : StrongDual ℂ E) ↦ ψ a) x f := by
      ext i j
      simp [φ]
    rwa [matrixNorm_matrix, matrixNorm_eq_norm_ofMatrix, hx,
      norm_ofMatrix_kroneckerMap_swap (fun (ψ : StrongDual ℂ E) a ↦ ψ a)] at key
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    have h1 := h 1 1 (of fun _ _ ↦ a)
    rw [(maximal E).matrixNorm_of_unique, of_apply,
      norm_ofMatrix_le_iff_forall_norm_sum_le (by positivity)] at h1
    let W : EuclideanSpace ℂ (m × Fin 1) := WithLp.toLp 2 fun i ↦ w i.1
    let V : EuclideanSpace ℂ (n × Fin 1) := WithLp.toLp 2 fun j ↦ v j.1
    have hW : ‖W‖ = ‖w‖ := by simp [W, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    have hV : ‖V‖ = ‖v‖ := by simp [V, EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    have h2 := h1 W V
    rw [hW, hV] at h2
    rw [hsum]
    refine (Eq.le ?_).trans (h2.trans_eq (by ring))
    simp [W, V, Fintype.sum_prod_type]

/-! ### The complex numbers -/

/-- The complex numbers have only one operator space structure, that of the C⋆-algebra `ℂ`. In
particular `MIN(ℂ) = MAX(ℂ) = ℂ`. -/
instance instSubsingletonComplex : Subsingleton (OperatorSpace ℂ) := by
  have key (s : OperatorSpace ℂ) (k l : ℕ) (x : Matrix (Fin k) (Fin l) ℂ) :
      s.finMatrixNorm k l x = ‖ofMatrix x‖ := by
    rw [← s.matrixNorm_fin]
    refine le_antisymm ?_ ?_
    · -- Write `x` as the product `x 1 1` and apply Ruan's second axiom to the middle factor.
      have h := s.matrixNorm_scalarMulMul_le x (1 : Matrix (Fin l) (Fin l) ℂ)
        (1 : Matrix (Fin l) (Fin l) ℂ)
      rw [scalarMulMul_eq_mul_mul, Matrix.mul_one, Matrix.mul_one] at h
      have h1 : ‖ofMatrix (1 : Matrix (Fin l) (Fin l) ℂ)‖ ≤ 1 :=
        CStarRing.norm_one_le (E := CStarMatrix (Fin l) (Fin l) ℂ)
      have h2 : s.matrixNorm (1 : Matrix (Fin l) (Fin l) ℂ) ≤ 1 := by
        rw [← diagonal_one, s.matrixNorm_diagonal]
        exact (pi_norm_const_le _).trans_eq norm_one
      calc _ ≤ ‖ofMatrix x‖ * s.matrixNorm (1 : Matrix (Fin l) (Fin l) ℂ) *
            ‖ofMatrix (1 : Matrix (Fin l) (Fin l) ℂ)‖ := h
        _ ≤ ‖ofMatrix x‖ * 1 * 1 := by gcongr
        _ = _ := by ring
    · rw [norm_ofMatrix_le_iff_forall_norm_sum_le (s.matrixNorm_nonneg x)]
      intro w v
      simpa using s.norm_sum_smul_le_matrixNorm x w v
  exact ⟨fun s t ↦ by ext k l x; rw [key s, key t]⟩

/-- A bounded functional on an operator space is completely bounded, with completely bounded norm
at most its norm. -/
theorem norm_ofMatrix_map_strongDual_le [OperatorSpace E] (φ : StrongDual ℂ E)
    (x : Matrix m n E) : ‖ofMatrix (x.map φ)‖ ≤ ‖φ‖ * matrixNorm x := by
  have h := matrixNorm_minimal_map_le φ x
  rwa [Subsingleton.elim (minimal ℂ) instCStarAlgebra, matrixNorm_eq_norm_ofMatrix] at h

end OperatorSpace

end TauCeti
