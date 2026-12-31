/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.Level
public import TauCeti.Analysis.CStarAlgebra.OperatorSpace.MinMax
import TauCeti.Analysis.CStarAlgebra.Matrix.Rectangular

/-!
# The dual of an operator space

Let `E` be an operator space. A matrix `f ∈ M_{m,n}(E*)` of bounded functionals is a map
`a ↦ [f i j a]` from `E` to the scalar matrices `M_{m,n}`, and the **dual operator space** `E*`
gives `f` the completely bounded norm of this map: `M_{m,n}(E*) = CB(E, M_{m,n})`. Explicitly,
`‖f‖` is the least constant `c ≥ 0` with `‖[f i j (x p q)]‖ ≤ c ‖x‖` for all matrices `x` over `E`,
where `[f i j (x p q)]` is a scalar matrix with rows `(i, p)` and columns `(j, q)`. At level one
this is the usual norm of the dual, because bounded functionals are completely bounded with the same
norm.

## Main declarations

* `TauCeti.OperatorSpace.dual`: the operator space structure on `StrongDual ℂ E`.
* `TauCeti.OperatorSpace.matrixNorm_dual_le_iff`,
  `TauCeti.OperatorSpace.matrixNorm_dual_le_iff_forall_le_one`: its matrix norms are the completely
  bounded norms.
* `TauCeti.OperatorSpace.norm_ofMatrix_kroneckerMap_apply_le`: the bound
  `‖[f i j (x p q)]‖ ≤ ‖f‖ ‖x‖`, over any finite index types.
* `LinearMap.IsCompleteContraction.precomp`: the adjoint of a complete contraction is a complete
  contraction.
* `LinearMap.IsCompleteQuotient.precomp`: the adjoint of a complete quotient map is a complete
  isometry.

## Implementation notes

The matrix `[f i j (x p q)]` is written `kroneckerMap (fun φ a ↦ φ a) f x`.

`OperatorSpace.dual` takes the operator space structure of `E` as an explicit argument and is not
an instance. This allows statements comparing several structures, such as
`(maximal E).dual = minimal (StrongDual ℂ E)`, and avoids a second instance on `ℂ →L[ℂ] ℂ`, which
is a C⋆-algebra.

## References

* E. G. Effros and Z.-J. Ruan, *Operator Spaces*, London Math. Soc. Monographs 23, Oxford
  University Press, 2000.
* G. Pisier, *Introduction to Operator Space Theory*, London Math. Soc. Lecture Note Series 294,
  Cambridge University Press, 2003.
-/

public section

open Matrix CStarMatrix
open scoped ComplexOrder

namespace TauCeti

namespace OperatorSpace

variable {m n k l : Type*} [Fintype m] [Fintype n] [Fintype k] [Fintype l]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A bounded functional on an operator space is completely bounded, with completely bounded norm
at most its norm. -/
theorem norm_ofMatrix_map_strongDual_le [OperatorSpace E] (φ : StrongDual ℂ E)
    (x : Matrix m n E) : ‖ofMatrix (x.map φ)‖ ≤ ‖φ‖ * matrixNorm x := by
  have h := matrixNorm_minimal_map_le φ x
  rwa [Subsingleton.elim (minimal ℂ) instCStarAlgebra, matrixNorm_eq_norm_ofMatrix] at h

/-- The **dual operator space** `E*` of an operator space `E`. The norm of a matrix `f` of
functionals is the completely bounded norm of the map `a ↦ [f i j a]` from `E` to the scalar
matrices, `M_{m,n}(E*) = CB(E, M_{m,n})`. -/
@[instance_reducible]
noncomputable def dual (s : OperatorSpace E) : OperatorSpace (StrongDual ℂ E) :=
  letI (i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1}) :=
    matrixNormedAddCommGroup (Fin i.1) (Fin i.2.1) ℂ
  letI (i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1}) :=
    matrixNormedSpace (Fin i.1) (Fin i.2.1) ℂ
  letI (i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1}) :=
    matrixOperatorSpace (Fin i.1) (Fin i.2.1) ℂ
  iSupInduced (ι := Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1})
    (G := fun i ↦ Matrix (Fin i.1) (Fin i.2.1) ℂ)
    (fun i ↦
      { toFun φ := i.2.2.val.map φ
        map_add' φ ψ := by ext; simp
        map_smul' c φ := by ext; simp })
    (fun i φ ↦ by
      refine (norm_matrixNormedAddCommGroup _).trans_le ?_
      rw [matrixNorm_eq_norm_ofMatrix]
      exact (norm_ofMatrix_map_strongDual_le φ _).trans
        (mul_le_of_le_one_right (norm_nonneg φ) i.2.2.property))
    fun φ c hc h ↦ by
      refine φ.opNorm_le_of_unit_norm hc fun a ha ↦ ?_
      have := (norm_matrixNormedAddCommGroup _).symm.trans_le
        (h ⟨1, 1, of fun _ _ ↦ a, by simp [ha]⟩)
      simpa using this

/-- The dual norm of a matrix `f` of functionals is at most `c` exactly when
`‖[f i j (x p q)]‖ ≤ c` for all matrices `x` over `E` of norm at most `1`. -/
theorem matrixNorm_dual_le_iff_forall_le_one {s : OperatorSpace E}
    {f : Matrix m n (StrongDual ℂ E)} {c : ℝ} :
    s.dual.matrixNorm f ≤ c ↔ ∀ (k l : ℕ) (x : Matrix (Fin k) (Fin l) E), s.matrixNorm x ≤ 1 →
      ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ ≤ c := by
  by_cases hc : 0 ≤ c
  swap
  · exact iff_of_false (fun h ↦ hc ((s.dual.matrixNorm_nonneg f).trans h))
      fun h ↦ hc ((norm_nonneg _).trans (h 0 0 0 (by simp)))
  let (i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1}) :=
    matrixNormedAddCommGroup (Fin i.1) (Fin i.2.1) ℂ
  let (i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1}) :=
    matrixNormedSpace (Fin i.1) (Fin i.2.1) ℂ
  let (i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1}) :=
    matrixOperatorSpace (Fin i.1) (Fin i.2.1) ℂ
  have h : s.dual.matrixNorm f ≤ c ↔
      ∀ i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1},
        matrixNorm (f.map fun φ ↦ i.2.2.val.map φ) ≤ c :=
    matrixNorm_iSupInduced_le_iff hc
  -- Flattening the matrix of matrices `[x.map (f i j)]` gives `[f i j (x p q)]`.
  have key (i : Σ k l : ℕ, {x : Matrix (Fin k) (Fin l) E // s.matrixNorm x ≤ 1}) :
      matrixNorm (f.map fun φ ↦ i.2.2.val.map φ) =
        ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f i.2.2.val)‖ :=
    (matrixNorm_matrix _).trans (matrixNorm_eq_norm_ofMatrix _)
  simp only [h, key, Sigma.forall, Subtype.forall]

/-- Exchanging the two factors of `[f i j (x p q)]` preserves its norm. -/
theorem norm_ofMatrix_kroneckerMap_apply_swap (f : Matrix m n (StrongDual ℂ E))
    (x : Matrix k l E) :
    ‖ofMatrix (kroneckerMap (fun a (φ : StrongDual ℂ E) ↦ φ a) x f)‖ =
      ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ := by
  rw [← norm_ofMatrix_submatrix_equiv (kroneckerMap (fun φ a ↦ φ a) f x) (.prodComm k m)
    (.prodComm l n)]
  congr 1

/-- The dual norm of a matrix `f` of functionals bounds the scalar matrices `[f i j (x p q)]`:
`‖[f i j (x p q)]‖ ≤ ‖f‖ ‖x‖`. -/
theorem norm_ofMatrix_kroneckerMap_apply_le {s : OperatorSpace E}
    (f : Matrix m n (StrongDual ℂ E)) (x : Matrix k l E) :
    ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ ≤ s.dual.matrixNorm f * s.matrixNorm x := by
  rcases (s.matrixNorm_nonneg x).eq_or_lt with hx | hx
  · obtain rfl := s.matrixNorm_eq_zero_iff.1 hx.symm
    have h : kroneckerMap (fun (φ : StrongDual ℂ E) a ↦ φ a) f (0 : Matrix k l E) = 0 := by
      ext; simp
    simp [h]
  -- Normalize `x` and reindex it over `Fin`.
  let y := ((s.matrixNorm x : ℂ)⁻¹ • x).submatrix (Fintype.equivFin k).symm
    (Fintype.equivFin l).symm
  have hnorm : ‖(s.matrixNorm x : ℂ)⁻¹‖ = (s.matrixNorm x)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hy : s.matrixNorm y ≤ 1 := by
    rw [s.matrixNorm_submatrix_equiv, s.matrixNorm_smul, hnorm, inv_mul_cancel₀ hx.ne']
  have h := (matrixNorm_dual_le_iff_forall_le_one (f := f)).1 le_rfl _ _ y hy
  have hfy : kroneckerMap (fun (φ : StrongDual ℂ E) a ↦ φ a) f y =
      ((s.matrixNorm x : ℂ)⁻¹ • kroneckerMap (fun (φ : StrongDual ℂ E) a ↦ φ a) f x).submatrix
        ((Equiv.refl m).prodCongr (Fintype.equivFin k).symm)
        ((Equiv.refl n).prodCongr (Fintype.equivFin l).symm) := by
    ext
    simp [y]
  rwa [hfy, norm_ofMatrix_submatrix_equiv, norm_ofMatrix_smul, hnorm, inv_mul_le_iff₀ hx,
    mul_comm] at h

/-- The dual norm of a matrix `f` of functionals is the completely bounded norm of the map
`a ↦ [f i j a]`: it is at most `c` exactly when `‖[f i j (x p q)]‖ ≤ c ‖x‖` for all matrices `x`
over `E`. -/
theorem matrixNorm_dual_le_iff {s : OperatorSpace E} {f : Matrix m n (StrongDual ℂ E)} {c : ℝ}
    (hc : 0 ≤ c) :
    s.dual.matrixNorm f ≤ c ↔ ∀ (k l : ℕ) (x : Matrix (Fin k) (Fin l) E),
      ‖ofMatrix (kroneckerMap (fun φ a ↦ φ a) f x)‖ ≤ c * s.matrixNorm x :=
  ⟨fun h _ _ x ↦ (norm_ofMatrix_kroneckerMap_apply_le f x).trans
    (mul_le_mul_of_nonneg_right h (s.matrixNorm_nonneg x)),
  fun h ↦ matrixNorm_dual_le_iff_forall_le_one.2 fun k l x hx ↦
    (h k l x).trans (mul_le_of_le_one_right hc hx)⟩

/-- Larger matrix norms on `E` give smaller matrix norms on `E*`. -/
theorem matrixNorm_dual_le_matrixNorm_dual {s t : OperatorSpace E}
    (h : ∀ (k l : ℕ) (x : Matrix (Fin k) (Fin l) E), s.matrixNorm x ≤ t.matrixNorm x)
    (f : Matrix m n (StrongDual ℂ E)) : t.dual.matrixNorm f ≤ s.dual.matrixNorm f :=
  (matrixNorm_dual_le_iff (s.dual.matrixNorm_nonneg f)).2 fun k l x ↦
    (norm_ofMatrix_kroneckerMap_apply_le f x).trans
      (mul_le_mul_of_nonneg_left (h k l x) (s.dual.matrixNorm_nonneg f))

end OperatorSpace

end TauCeti

namespace LinearMap

open TauCeti.OperatorSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {s : TauCeti.OperatorSpace E} {t : TauCeti.OperatorSpace F} {u : E →L[ℂ] F}

/-- Pairing `[f i j ∘ u]` with `x` is pairing `f` with `[u (x p q)]`. -/
private theorem kroneckerMap_precomp {m n k l : Type*} (f : Matrix m n (StrongDual ℂ F))
    (x : Matrix k l E) :
    kroneckerMap (fun (φ : StrongDual ℂ E) a ↦ φ a) (f.map (ContinuousLinearMap.precomp ℂ u)) x =
      kroneckerMap (fun φ a ↦ φ a) f (x.map u) := by
  ext
  simp

/-- The adjoint `φ ↦ φ ∘ u` of a complete contraction `u` is a complete contraction between the
dual operator spaces. -/
theorem IsCompleteContraction.precomp
    (hu : IsCompleteContraction (sE := s) (sF := t) u.toLinearMap) :
    IsCompleteContraction (sE := t.dual) (sF := s.dual)
      (ContinuousLinearMap.precomp ℂ u).toLinearMap := by
  let := s.dual
  let := t.dual
  refine isCompleteContraction_def.2 fun m n f ↦ ?_
  refine (matrixNorm_dual_le_iff (t.dual.matrixNorm_nonneg f)).2 fun k l x ↦ ?_
  rw [ContinuousLinearMap.coe_coe, kroneckerMap_precomp]
  exact (norm_ofMatrix_kroneckerMap_apply_le f _).trans
    (mul_le_mul_of_nonneg_left (hu.matrixNorm_map_le x) (t.dual.matrixNorm_nonneg f))

/-- The adjoint `φ ↦ φ ∘ u` of a complete quotient map `u` is a complete isometry between the
dual operator spaces. -/
theorem IsCompleteQuotient.precomp
    (hu : IsCompleteQuotient (sE := s) (sF := t) u.toLinearMap) :
    IsCompleteIsometry (sE := t.dual) (sF := s.dual)
      (ContinuousLinearMap.precomp ℂ u).toLinearMap := by
  let := s.dual
  let := t.dual
  refine isCompleteIsometry_def.2 fun m n f ↦
    (hu.isCompleteContraction.precomp.matrixNorm_map_le f).antisymm ?_
  have h0 := s.dual.matrixNorm_nonneg (f.map (ContinuousLinearMap.precomp ℂ u))
  refine (matrixNorm_dual_le_iff h0).2 fun k l y ↦ ?_
  -- Lift `y` to matrices over `E` whose norms are arbitrarily close to that of `y`.
  refine ge_of_tendsto (x := nhdsWithin (t.matrixNorm y) (Set.Ioi (t.matrixNorm y)))
    (((continuous_const_mul _).tendsto _).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun c hc ↦ ?_)
  obtain ⟨x, rfl, hx⟩ := hu.exists_map_eq hc
  rw [ContinuousLinearMap.coe_coe, ← kroneckerMap_precomp]
  exact (norm_ofMatrix_kroneckerMap_apply_le _ x).trans (mul_le_mul_of_nonneg_left hx.le h0)

end LinearMap
