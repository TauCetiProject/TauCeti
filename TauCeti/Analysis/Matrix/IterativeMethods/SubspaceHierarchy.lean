/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin

/-!
# The multigrid hierarchy of nested subspaces

Let `V 0 ≤ V 1 ≤ ⋯` be nested subspaces of a module `E` with a bilinear form `a`, and let `b ℓ` be
a finite basis of `V ℓ`. The level matrices `A_ℓ = (a(bᵢ, bⱼ))ᵢⱼ`, the prolongations given by the
matrices of the inclusions `V ℓ → V (ℓ + 1)`, and their transposes as restrictions form a
multigrid hierarchy `TauCeti.LevelHierarchy.ofSubmodules`. This is how finite element spaces on
nested meshes give a multigrid method: the coarse-to-fine operator is the inclusion.

In terms of the functions `∑ xᵢ bᵢ` with coordinates `x`, the level matrix represents `a`, the
prolongation keeps the function, and for a symmetric form that is positive definite on `V (ℓ + 1)`
the levels `ℓ` and `ℓ + 1` are in the Galerkin setting.

## Main definitions

* `TauCeti.LevelHierarchy.ofSubmodules`: the hierarchy of nested subspaces with bases.

## Main results

* `TauCeti.LevelHierarchy.dotProduct_ofSubmodules_A_mulVec`: `xᵀ A_ℓ y = a(∑ xᵢ bᵢ, ∑ yᵢ bᵢ)`.
* `TauCeti.LevelHierarchy.equivFun_symm_ofSubmodules_prol_mulVec`: prolongation keeps the function
  represented by a coordinate vector.
* `TauCeti.LevelHierarchy.isGalerkinLevel_ofSubmodules`: the Galerkin setting.
* `TauCeti.LevelHierarchy.energyNorm_ofSubmodules_A`: the energy norm of `x` is `√a(v, v)` for
  `v = ∑ xᵢ bᵢ`.
* `TauCeti.LevelHierarchy.conjTranspose_prol_mulVec_ofSubmodules_eq_zero_iff`: `pᴴ A y = 0` if and
  only if `∑ yᵢ bᵢ` is `a`-orthogonal to the coarse space.
* `TauCeti.LevelHierarchy.l2_opNorm_ofSubmodules_A_le`,
  `TauCeti.LevelHierarchy.norm_le_mul_energyNorm_ofSubmodules_A`: an inverse estimate bounds the
  norm of the level matrix, and a duality estimate for functions orthogonal to the coarse space
  bounds their coordinates.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 6.3, pp. 159–160.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, (11.75a,b), p. 304.
-/

public section

open Matrix Module

namespace TauCeti.LevelHierarchy

section CommRing

variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

/-- The multigrid hierarchy of nested submodules `V 0 ≤ V 1 ≤ ⋯` with finite bases `b ℓ` and a
bilinear form `a`: the level matrix is `(a(bᵢ, bⱼ))ᵢⱼ`, the prolongation is the matrix of the
inclusion `V ℓ → V (ℓ + 1)`, the restriction is its transpose, and `N ℓ` is the approximate
inverse defining the smoother. -/
noncomputable abbrev ofSubmodules (a : LinearMap.BilinForm R E) {V : ℕ → Submodule R E}
    (hV : ∀ ℓ, V ℓ ≤ V (ℓ + 1)) {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) R (V ℓ))
    (N : ∀ ℓ, Matrix (Fin (size ℓ)) (Fin (size ℓ)) R) : LevelHierarchy R where
  size := size
  A ℓ := LinearMap.BilinForm.toMatrix (b ℓ) (a.restrict (V ℓ))
  prol ℓ := LinearMap.toMatrix (b ℓ) (b (ℓ + 1)) (Submodule.inclusion (hV ℓ))
  restr ℓ := (LinearMap.toMatrix (b ℓ) (b (ℓ + 1)) (Submodule.inclusion (hV ℓ)))ᵀ
  N := N

variable (a : LinearMap.BilinForm R E) {V : ℕ → Submodule R E} (hV : ∀ ℓ, V ℓ ≤ V (ℓ + 1))
  {size : ℕ → ℕ} (b : ∀ ℓ, Basis (Fin (size ℓ)) R (V ℓ))
  (N : ∀ ℓ, Matrix (Fin (size ℓ)) (Fin (size ℓ)) R) (ℓ : ℕ)

/-- The unknowns of the hierarchy at level `ℓ` are the coordinates in the basis `b ℓ`. -/
@[simp]
theorem ofSubmodules_size : (ofSubmodules a hV b N).size = size := rfl

/-- The approximate inverses of the hierarchy are the given ones. -/
@[simp]
theorem ofSubmodules_N : (ofSubmodules a hV b N).N = N := rfl

/-- The restrictions of the hierarchy are the transposes of its prolongations. -/
theorem ofSubmodules_restr :
    (ofSubmodules a hV b N).restr ℓ = ((ofSubmodules a hV b N).prol ℓ)ᵀ := rfl

/-- The entries of the level matrix are the values of the form on basis vectors. -/
theorem ofSubmodules_A_apply (i j : Fin (size ℓ)) :
    (ofSubmodules a hV b N).A ℓ i j = a (b ℓ i) (b ℓ j) := by
  simp

/-- The level matrix represents the form: `xᵀ A_ℓ y = a(∑ xᵢ bᵢ, ∑ yᵢ bᵢ)`. -/
theorem dotProduct_ofSubmodules_A_mulVec (x y : Fin (size ℓ) → R) :
    x ⬝ᵥ ((ofSubmodules a hV b N).A ℓ *ᵥ y) =
      a ((b ℓ).equivFun.symm x : V ℓ) ((b ℓ).equivFun.symm y : V ℓ) :=
  LinearMap.BilinForm.dotProduct_toMatrix_mulVec (b ℓ) (a.restrict (V ℓ)) x y

/-- Prolongation keeps the function represented by a coordinate vector. -/
theorem equivFun_symm_ofSubmodules_prol_mulVec (x : Fin (size ℓ) → R) :
    (((b (ℓ + 1)).equivFun.symm ((ofSubmodules a hV b N).prol ℓ *ᵥ x) : V (ℓ + 1)) : E) =
      ((b ℓ).equivFun.symm x : V ℓ) := by
  have h : (ofSubmodules a hV b N).prol ℓ *ᵥ x =
      (b (ℓ + 1)).equivFun (Submodule.inclusion (hV ℓ) ((b ℓ).equivFun.symm x)) := by
    have := LinearMap.toMatrix_mulVec_repr (b ℓ) (b (ℓ + 1)) (Submodule.inclusion (hV ℓ))
      ((b ℓ).equivFun.symm x)
    rwa [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  rw [h, LinearEquiv.symm_apply_apply, Submodule.coe_inclusion]

/-- The level matrices are the Galerkin products of the next finer ones. -/
theorem ofSubmodules_A_eq : (ofSubmodules a hV b N).A ℓ =
    (ofSubmodules a hV b N).restr ℓ * (ofSubmodules a hV b N).A (ℓ + 1) *
      (ofSubmodules a hV b N).prol ℓ := by
  rw [ofSubmodules_restr]
  exact (LinearMap.BilinForm.toMatrix_comp (b (ℓ + 1)) (b ℓ) (a.restrict (V (ℓ + 1)))
    (Submodule.inclusion (hV ℓ)) (Submodule.inclusion (hV ℓ))).symm ▸ rfl

end CommRing

section Real

open scoped ComplexOrder

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {a : LinearMap.BilinForm ℝ E}
  {V : ℕ → Submodule ℝ E} (hV : ∀ ℓ, V ℓ ≤ V (ℓ + 1)) {size : ℕ → ℕ}
  (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ (V ℓ)) (N : ∀ ℓ, Matrix (Fin (size ℓ)) (Fin (size ℓ)) ℝ)
  {ℓ : ℕ}

/-- The level matrix of a symmetric form that is nonnegative on `V ℓ` is positive semidefinite. -/
theorem posSemidef_ofSubmodules_A (hsymm : a.IsSymm) (hnonneg : ∀ v ∈ V ℓ, 0 ≤ a v v) :
    ((ofSubmodules a hV b N).A ℓ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    rw [conjTranspose_apply, ofSubmodules_A_apply, ofSubmodules_A_apply, star_trivial]
    exact hsymm.eq _ _
  · rw [star_trivial, dotProduct_ofSubmodules_A_mulVec]
    exact hnonneg _ (Subtype.property _)

/-- The level matrix of a symmetric form that is positive definite on `V ℓ` is positive
definite. -/
theorem posDef_ofSubmodules_A (hsymm : a.IsSymm) (hpos : ∀ v ∈ V ℓ, v ≠ 0 → 0 < a v v) :
    ((ofSubmodules a hV b N).A ℓ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (posSemidef_ofSubmodules_A hV b N hsymm fun v hv ↦ ?_).1
    fun x hx ↦ ?_
  · rcases eq_or_ne v 0 with rfl | h0
    · simp
    · exact (hpos v hv h0).le
  · rw [star_trivial, dotProduct_ofSubmodules_A_mulVec]
    refine hpos _ (Subtype.property _) fun h ↦ hx ?_
    exact (b ℓ).equivFun.symm.map_eq_zero_iff.1 (Subtype.ext h)

/-- **The Galerkin setting for nested subspaces.** For a symmetric form that is positive definite
on `V (ℓ + 1)`, the levels `ℓ` and `ℓ + 1` form a Galerkin level: the fine matrix is positive
definite, the restriction is the adjoint of the prolongation, and the coarse matrix is the
invertible Galerkin product. -/
theorem isGalerkinLevel_ofSubmodules (hsymm : a.IsSymm)
    (hpos : ∀ v ∈ V (ℓ + 1), v ≠ 0 → 0 < a v v) :
    (ofSubmodules a hV b N).IsGalerkinLevel ℓ where
  coarse_eq := ofSubmodules_A_eq a hV b N ℓ
  isUnit_coarse := (posDef_ofSubmodules_A hV b N hsymm fun v hv ↦ hpos v (hV ℓ hv)).isUnit
  posDef_fine := posDef_ofSubmodules_A hV b N hsymm hpos
  restr_eq := by rw [conjTranspose_eq_transpose_of_trivial, ofSubmodules_restr]

/-- The energy norm of a coordinate vector `x` is `√a(v, v)` for `v = ∑ xᵢ bᵢ`. -/
theorem energyNorm_ofSubmodules_A (x : Fin (size ℓ) → ℝ) :
    energyNorm ((ofSubmodules a hV b N).A ℓ) x =
      √(a ((b ℓ).equivFun.symm x : V ℓ) ((b ℓ).equivFun.symm x : V ℓ)) := by
  rw [energyNorm_def, star_trivial, dotProduct_ofSubmodules_A_mulVec, RCLike.re_to_real]

/-- A fine coordinate vector `y` satisfies `pᴴ A y = 0` if and only if the function `∑ yᵢ bᵢ` is
`a`-orthogonal to the coarse space `V ℓ`. -/
theorem conjTranspose_prol_mulVec_ofSubmodules_eq_zero_iff (y : Fin (size (ℓ + 1)) → ℝ) :
    ((ofSubmodules a hV b N).prol ℓ)ᴴ *ᵥ ((ofSubmodules a hV b N).A (ℓ + 1) *ᵥ y) = 0 ↔
      ∀ v ∈ V ℓ, a v ((b (ℓ + 1)).equivFun.symm y : V (ℓ + 1)) = 0 := by
  have key (x : Fin (size ℓ) → ℝ) :
      x ⬝ᵥ (((ofSubmodules a hV b N).prol ℓ)ᴴ *ᵥ ((ofSubmodules a hV b N).A (ℓ + 1) *ᵥ y)) =
        a ((b ℓ).equivFun.symm x : V ℓ) ((b (ℓ + 1)).equivFun.symm y : V (ℓ + 1)) := by
    rw [conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec, vecMul_transpose,
      dotProduct_ofSubmodules_A_mulVec, equivFun_symm_ofSubmodules_prol_mulVec]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ dotProduct_eq_zero _ fun x ↦ ?_⟩
  · have := key ((b ℓ).equivFun ⟨v, hv⟩)
    rwa [h, dotProduct_zero, LinearEquiv.symm_apply_apply, eq_comm] at this
  · rw [dotProduct_comm, key]
    exact h _ (Subtype.property _)

section Bounds

open scoped Matrix.Norms.L2Operator

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] (T : E →ₗ[ℝ] F) {c δ : ℝ}

include T in
/-- **The spectral bound from an inverse estimate.** Let `T` map `E` to a seminormed space. If
`√a(v, v) ≤ δ ‖T v‖` on `V ℓ` and the basis satisfies `‖T (∑ xᵢ bᵢ)‖ ≤ c ‖x‖`, then
`‖A_ℓ‖ ≤ (δ c)²`. For finite elements `T v` is the value of `v` in `L²` and the hypothesis on `a` is
the inverse estimate, with `δ` proportional to the inverse mesh size. -/
theorem l2_opNorm_ofSubmodules_A_le (hsymm : a.IsSymm) (hnonneg : ∀ v ∈ V ℓ, 0 ≤ a v v)
    (hinv : ∀ v ∈ V ℓ, √(a v v) ≤ δ * ‖T v‖)
    (hb : ∀ x, ‖T ((b ℓ).equivFun.symm x : V ℓ)‖ ≤ c * ‖WithLp.toLp 2 x‖) :
    ‖(ofSubmodules a hV b N).A ℓ‖ ≤ (δ * c) ^ 2 := by
  rw [← sq_abs, abs_mul]
  refine ((posSemidef_ofSubmodules_A hV b N hsymm hnonneg).l2_opNorm_le_sq_iff
    (by positivity)).2 fun x ↦ ?_
  rw [energyNorm_ofSubmodules_A, mul_assoc]
  calc _ ≤ δ * ‖T ((b ℓ).equivFun.symm x : V ℓ)‖ := hinv _ (Subtype.property _)
    _ ≤ |δ| * ‖T ((b ℓ).equivFun.symm x : V ℓ)‖ := by gcongr; exact le_abs_self δ
    _ ≤ |δ| * (|c| * ‖WithLp.toLp 2 x‖) := by
      gcongr
      exact (hb x).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (norm_nonneg _))

include T in
/-- **The duality estimate in coordinates.** Let `T` map `E` to a seminormed space. If
`‖T e‖ ≤ δ √a(e, e)` for every `e ∈ V (ℓ + 1)` that is `a`-orthogonal to `V ℓ`, and the fine basis
satisfies `‖x‖ ≤ c ‖T (∑ xᵢ bᵢ)‖`, then every fine coordinate vector `y` with `pᴴ A y = 0` satisfies
`‖y‖ ≤ c δ ‖y‖_A`. This is the hypothesis of
`TauCeti.LevelHierarchy.IsGalerkinLevel.l2_opNorm_inv_sub_coarse_le`. -/
theorem norm_le_mul_energyNorm_ofSubmodules_A
    (hdual : ∀ e ∈ V (ℓ + 1), (∀ v ∈ V ℓ, a v e = 0) → ‖T e‖ ≤ δ * √(a e e))
    (hb : ∀ x, ‖WithLp.toLp 2 x‖ ≤ c * ‖T ((b (ℓ + 1)).equivFun.symm x : V (ℓ + 1))‖)
    (y : Fin (size (ℓ + 1)) → ℝ)
    (hy : ((ofSubmodules a hV b N).prol ℓ)ᴴ *ᵥ ((ofSubmodules a hV b N).A (ℓ + 1) *ᵥ y) = 0) :
    ‖WithLp.toLp 2 y‖ ≤ c * δ * energyNorm ((ofSubmodules a hV b N).A (ℓ + 1)) y := by
  rcases le_total 0 c with hc | hc
  · rw [energyNorm_ofSubmodules_A, mul_assoc]
    exact (hb y).trans (mul_le_mul_of_nonneg_left (hdual _ (Subtype.property _)
      ((conjTranspose_prol_mulVec_ofSubmodules_eq_zero_iff hV b N y).1 hy)) hc)
  · -- For `c ≤ 0` the hypothesis on the basis forces `y = 0`.
    have h0 : y = 0 := by
      simpa using (hb y).trans (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _))
    simp [h0]

end Bounds

end Real

end TauCeti.LevelHierarchy
