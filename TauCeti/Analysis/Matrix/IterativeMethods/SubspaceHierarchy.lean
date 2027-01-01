/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.Galerkin
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# The multigrid hierarchy of nested subspaces

Let `V 0 ≤ V 1 ≤ ⋯` be nested subspaces of a module `E` with a bilinear form `a`, and let `b ℓ` be
a finite basis of `V ℓ`. The level matrices `A_ℓ = (a(bᵢ, bⱼ))ᵢⱼ`, the prolongations given by the
matrices of the inclusions `V ℓ → V (ℓ + 1)`, and their transposes as restrictions form a
multigrid hierarchy `TauCeti.LevelHierarchy.ofSubmodules`. This is how finite element spaces on
nested meshes give a multigrid method: the coarse-to-fine operator is the inclusion.

In terms of the functions `∑ xᵢ bᵢ` with coordinates `x`, the level matrix represents `a`, the
prolongation keeps the function, and for a form symmetric and positive definite on `V (ℓ + 1)`
the levels `ℓ` and `ℓ + 1` are in the Galerkin setting.

## Main definitions

* `TauCeti.LevelHierarchy.ofSubmodules`: the hierarchy of nested subspaces with bases.

## Main results

* `TauCeti.LevelHierarchy.ofSubmodules_A`, `TauCeti.LevelHierarchy.ofSubmodules_prol`: the level
  matrix is `LinearMap.BilinForm.toMatrix` of the restricted form, and the prolongation is
  `LinearMap.toMatrix` of the inclusion. Mathlib's lemmas on these matrices then apply, such as
  `LinearMap.BilinForm.dotProduct_toMatrix_mulVec`: `xᵀ A_ℓ y = a(∑ xᵢ bᵢ, ∑ yᵢ bᵢ)`.
* `TauCeti.LevelHierarchy.isGalerkinLevel_ofSubmodules`: the Galerkin setting.
* `TauCeti.LevelHierarchy.energyNorm_ofSubmodules_A`: the energy norm of `x` is `√a(v, v)` for
  `v = ∑ xᵢ bᵢ`.
* `TauCeti.LevelHierarchy.ofSubmodules_restr_mulVec_eq_zero_iff`: `r A y = 0` if and only if
  `e = ∑ yᵢ bᵢ` satisfies `a(v, e) = 0` for every `v ∈ V ℓ`.
* `TauCeti.LevelHierarchy.norm_le_mul_energyNorm_ofSubmodules_A`: a duality estimate for the
  functions `e ∈ V (ℓ + 1)` with `a(v, e) = 0` for every `v ∈ V ℓ` bounds their coordinates.

## References

* S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element Methods*, 3rd ed.,
  Springer, 2008, Section 6.3, pp. 159–160.
* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, (11.75a,b), p. 304.
-/

public section

open Matrix Module

namespace TauCeti.LevelHierarchy

section CommSemiring

variable {R E : Type*} [CommSemiring R] [AddCommMonoid E] [Module R E]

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

/-- The level matrix is the matrix `(a(bᵢ, bⱼ))ᵢⱼ` of the form restricted to `V ℓ`. -/
theorem ofSubmodules_A :
    (ofSubmodules a hV b N).A ℓ = LinearMap.BilinForm.toMatrix (b ℓ) (a.restrict (V ℓ)) := rfl

/-- The prolongation is the matrix of the inclusion `V ℓ → V (ℓ + 1)`. -/
theorem ofSubmodules_prol : (ofSubmodules a hV b N).prol ℓ =
    LinearMap.toMatrix (b ℓ) (b (ℓ + 1)) (Submodule.inclusion (hV ℓ)) := rfl

/-- A fine coordinate vector `y` satisfies `r A y = 0` if and only if the function `e = ∑ yᵢ bᵢ`
satisfies `a(v, e) = 0` for every `v` in the coarse space `V ℓ`. -/
theorem ofSubmodules_restr_mulVec_eq_zero_iff (y : Fin (size (ℓ + 1)) → R) :
    (ofSubmodules a hV b N).restr ℓ *ᵥ ((ofSubmodules a hV b N).A (ℓ + 1) *ᵥ y) = 0 ↔
      ∀ v ∈ V ℓ, a v ((b (ℓ + 1)).equivFun.symm y : V (ℓ + 1)) = 0 := by
  -- Prolongation keeps the function represented by a coordinate vector.
  have hprol (x : Fin (size ℓ) → R) : (b (ℓ + 1)).equivFun.symm
      (LinearMap.toMatrix (b ℓ) (b (ℓ + 1)) (Submodule.inclusion (hV ℓ)) *ᵥ x) =
        Submodule.inclusion (hV ℓ) ((b ℓ).equivFun.symm x) := by
    rw [Basis.equivFun_symm_apply, LinearMap.sum_toMatrix_mulVec_smul, Basis.equivFun_symm_apply]
  have key (x : Fin (size ℓ) → R) :
      x ⬝ᵥ ((ofSubmodules a hV b N).restr ℓ *ᵥ ((ofSubmodules a hV b N).A (ℓ + 1) *ᵥ y)) =
        a ((b ℓ).equivFun.symm x : V ℓ) ((b (ℓ + 1)).equivFun.symm y : V (ℓ + 1)) := by
    rw [ofSubmodules_restr, ofSubmodules_prol, ofSubmodules_A, dotProduct_mulVec, vecMul_transpose]
    simp only [LinearMap.BilinForm.dotProduct_toMatrix_mulVec, hprol, Submodule.coe_inclusion,
      LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply]
  refine ⟨fun h v hv ↦ ?_, fun h ↦ dotProduct_eq_zero _ fun x ↦ ?_⟩
  · have := key ((b ℓ).equivFun ⟨v, hv⟩)
    rwa [h, dotProduct_zero, LinearEquiv.symm_apply_apply, eq_comm] at this
  · rw [dotProduct_comm, key]
    exact h _ (Subtype.property _)

end CommSemiring

section Ordered

variable {R E : Type*} [PartialOrder R] [AddCommGroup E] {size : ℕ → ℕ} {ℓ : ℕ}

/-- The level matrix of a form that is symmetric and positive definite on `V ℓ` is positive
definite. -/
theorem posDef_ofSubmodules_A [CommRing R] [StarRing R] [TrivialStar R] [Module R E]
    {a : LinearMap.BilinForm R E} {V : ℕ → Submodule R E} (hV : ∀ ℓ, V ℓ ≤ V (ℓ + 1))
    (b : ∀ ℓ, Basis (Fin (size ℓ)) R (V ℓ)) (N : ∀ ℓ, Matrix (Fin (size ℓ)) (Fin (size ℓ)) R)
    (hsymm : (a.restrict (V ℓ)).IsSymm) (hpos : ∀ v ∈ V ℓ, v ≠ 0 → 0 < a v v) :
    ((ofSubmodules a hV b N).A ℓ).PosDef := by
  rw [ofSubmodules_A, ← LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix (b ℓ) _ hsymm]
  intro v hv
  rw [LinearMap.BilinMap.toQuadraticMap_apply, LinearMap.BilinForm.restrict_apply,
    LinearMap.domRestrict_apply]
  exact hpos v v.property (Submodule.coe_eq_zero.not.2 hv)

/-- **The Galerkin setting for nested subspaces.** For a form that is symmetric and positive
definite on `V (ℓ + 1)`, the levels `ℓ` and `ℓ + 1` form a Galerkin level: the fine matrix is
positive definite, the restriction is the adjoint of the prolongation, and the coarse matrix is the
invertible Galerkin product. -/
theorem isGalerkinLevel_ofSubmodules [Field R] [StarRing R] [TrivialStar R] [Module R E]
    {a : LinearMap.BilinForm R E} {V : ℕ → Submodule R E} (hV : ∀ ℓ, V ℓ ≤ V (ℓ + 1))
    (b : ∀ ℓ, Basis (Fin (size ℓ)) R (V ℓ)) (N : ∀ ℓ, Matrix (Fin (size ℓ)) (Fin (size ℓ)) R)
    (hsymm : (a.restrict (V (ℓ + 1))).IsSymm) (hpos : ∀ v ∈ V (ℓ + 1), v ≠ 0 → 0 < a v v) :
    (ofSubmodules a hV b N).IsGalerkinLevel ℓ := by
  -- The form on the coarse space is the pullback of the form on the fine space.
  have hcomp : a.restrict (V ℓ) = (a.restrict (V (ℓ + 1))).comp (Submodule.inclusion (hV ℓ))
      (Submodule.inclusion (hV ℓ)) := by
    ext u v
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.BilinForm.restrict_apply,
      LinearMap.domRestrict_apply, Submodule.coe_inclusion]
  have hsymm' : (a.restrict (V ℓ)).IsSymm := ⟨fun u v ↦ by
    rw [hcomp]
    exact hsymm.eq (Submodule.inclusion (hV ℓ) u) (Submodule.inclusion (hV ℓ) v)⟩
  exact
    { coarse_eq := by
        rw [ofSubmodules_restr, ofSubmodules_A, ofSubmodules_A, ofSubmodules_prol, hcomp,
          LinearMap.BilinForm.toMatrix_comp (b (ℓ + 1)) (b ℓ)]
      isUnit_coarse := (posDef_ofSubmodules_A hV b N hsymm' fun v hv ↦ hpos v (hV ℓ hv)).isUnit
      posDef_fine := posDef_ofSubmodules_A hV b N hsymm hpos
      restr_eq := by rw [conjTranspose_eq_transpose_of_trivial, ofSubmodules_restr] }

end Ordered

section Real

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {a : LinearMap.BilinForm ℝ E}
  {V : ℕ → Submodule ℝ E} (hV : ∀ ℓ, V ℓ ≤ V (ℓ + 1)) {size : ℕ → ℕ}
  (b : ∀ ℓ, Basis (Fin (size ℓ)) ℝ (V ℓ)) (N : ∀ ℓ, Matrix (Fin (size ℓ)) (Fin (size ℓ)) ℝ)
  {ℓ : ℕ}

/-- The energy norm of a coordinate vector `x` is `√a(v, v)` for `v = ∑ xᵢ bᵢ`. -/
theorem energyNorm_ofSubmodules_A (x : Fin (size ℓ) → ℝ) :
    energyNorm ((ofSubmodules a hV b N).A ℓ) x =
      √(a ((b ℓ).equivFun.symm x : V ℓ) ((b ℓ).equivFun.symm x : V ℓ)) := by
  rw [energyNorm_def, ofSubmodules_A]
  simp only [star_trivial, LinearMap.BilinForm.dotProduct_toMatrix_mulVec,
    LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, RCLike.re_to_real]

/-- **The duality estimate in coordinates.** Let `T` be a function, not necessarily linear, from
`E` to a seminormed group. If `‖T e‖ ≤ δ √a(e, e)` for every `e ∈ V (ℓ + 1)` with `a(v, e) = 0` for
every `v ∈ V ℓ`, then every fine coordinate vector `y` with `r A y = 0` and
`‖y‖ ≤ c ‖T (∑ yᵢ bᵢ)‖` satisfies `‖y‖ ≤ c δ ‖y‖_A`. This is the hypothesis of
`TauCeti.LevelHierarchy.IsGalerkinLevel.l2_opNorm_inv_sub_coarse_le`. The stability of the basis is
needed only for these `y`, not for the coordinates of coarse functions. -/
theorem norm_le_mul_energyNorm_ofSubmodules_A {F : Type*} [SeminormedAddCommGroup F] (T : E → F)
    {c δ : ℝ} (hdual : ∀ e ∈ V (ℓ + 1), (∀ v ∈ V ℓ, a v e = 0) → ‖T e‖ ≤ δ * √(a e e))
    {y : Fin (size (ℓ + 1)) → ℝ}
    (hb : ‖WithLp.toLp 2 y‖ ≤ c * ‖T ((b (ℓ + 1)).equivFun.symm y : V (ℓ + 1))‖)
    (hy : (ofSubmodules a hV b N).restr ℓ *ᵥ ((ofSubmodules a hV b N).A (ℓ + 1) *ᵥ y) = 0) :
    ‖WithLp.toLp 2 y‖ ≤ c * δ * energyNorm ((ofSubmodules a hV b N).A (ℓ + 1)) y := by
  rcases le_total 0 c with hc | hc
  · rw [energyNorm_ofSubmodules_A, mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (hdual _ (Subtype.property _)
      ((ofSubmodules_restr_mulVec_eq_zero_iff a hV b N ℓ y).1 hy)) hc)
  · -- For `c ≤ 0` the stability hypothesis forces `y = 0`.
    have h0 : y = 0 := by
      simpa using hb.trans (mul_nonpos_of_nonpos_of_nonneg hc (norm_nonneg _))
    simp [h0]

end Real

end TauCeti.LevelHierarchy
