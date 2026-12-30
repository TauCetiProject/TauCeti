/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Matrices of families under linear maps

Multiplying a coordinate matrix on the left applies a linear map to each vector.
A spanning family determines the map.

In the period equation `κ P = P' ρ`, `κ` is the matrix of the linear map `f`, and `P` and
`P'` are the coordinate matrices of the source and target families. The entries of the
coefficient matrix `ρ` are mapped from the base semiring `R` to `K` for the product.
For bases of submodules over `R`, the equation tests whether `f` restricts to a map
between the submodules and determines `ρ` uniquely when it does. In particular, it
describes maps between lattices in complex vector spaces via their period matrices.
-/

public section

open Module Matrix

variable {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
  {K : Type*} [CommSemiring K] [Module K E] [Module K F]
  {ι ι' κ κ' : Type*} [Fintype κ] [Finite κ'] [DecidableEq κ]

namespace Module.Basis

/-- Left multiplication applies a linear map to each vector of a family. -/
theorem linearMap_toMatrix_mul_toMatrix (e : Basis κ K E) (d : Basis κ' K F)
    (f : E →ₗ[K] F) (v : ι → E) :
    LinearMap.toMatrix e d f * e.toMatrix v = d.toMatrix (f ∘ v) := by
  ext i j
  exact congrFun (LinearMap.toMatrix_mulVec_repr e d f (v j)) i

/-- A linear map is determined by the product of its matrix with the coordinates
of any spanning family. -/
theorem eq_of_linearMap_toMatrix_mul_toMatrix_eq {f g : E →ₗ[K] F} (e : Basis κ K E)
    (d : Basis κ' K F) (v : ι → E) (hv : Submodule.span K (Set.range v) = ⊤)
    (h : LinearMap.toMatrix e d f * e.toMatrix v = LinearMap.toMatrix e d g * e.toMatrix v) :
    f = g := by
  rw [linearMap_toMatrix_mul_toMatrix, linearMap_toMatrix_mul_toMatrix] at h
  exact LinearMap.ext_on_range hv fun j => d.ext_elem fun i => congrArg (fun A => A i j) h

variable {R : Type*} [CommSemiring R] [Algebra R K] [Module R F]
  [IsScalarTower R K F] [Fintype ι']

/-- The period equation holds exactly when each column of the coefficient matrix
expresses the corresponding image as a linear combination of the target family. -/
theorem linearMap_toMatrix_mul_basis_toMatrix_eq_mul_map_iff (e : Basis κ K E)
    (d : Basis κ' K F) (v : ι → E) (w : ι' → F)
    (f : E →ₗ[K] F) (ρ : Matrix ι' ι R) :
    LinearMap.toMatrix e d f * e.toMatrix v =
      d.toMatrix w * ρ.map (algebraMap R K) ↔
      ∀ j, f (v j) = (∑ k, ρ k j • w k) := by
  rw [e.linearMap_toMatrix_mul_toMatrix]
  have right (i : κ') (j : ι) :
      (d.toMatrix w * ρ.map (algebraMap R K)) i j =
        d.repr (∑ k, ρ k j • w k) i := by
    simp [Matrix.mul_apply, Basis.toMatrix_apply,
      ← algebraMap_smul K, -algebraMap_smul, mul_comm]
  constructor
  · intro h j
    apply d.repr.injective
    ext i
    exact (congrArg (fun A => A i j) h).trans (right i j)
  · intro h
    ext i j
    rw [Basis.toMatrix_apply, Function.comp_apply, right, h]

end Module.Basis

namespace Submodule

variable {R : Type*} [CommSemiring R] [Algebra R K] [Module R F]
  [IsScalarTower R K F] [Fintype ι']

variable [Module R E] [IsScalarTower R K E]

/-- The period equation characterizes agreement of a linear map with a base-semiring map on
the source submodule. Neither submodule has to be discrete or span its ambient space. -/
theorem linearMap_toMatrix_mul_basis_toMatrix_eq_mul_map_toMatrix_iff [Fintype ι] [DecidableEq ι]
    (L : Submodule R E) (M : Submodule R F)
    (b : Basis ι R L) (c : Basis ι' R M) (e : Basis κ K E) (d : Basis κ' K F)
    (f : E →ₗ[K] F) (u : L →ₗ[R] M) :
    LinearMap.toMatrix e d f * e.toMatrix (L.subtype ∘ b) =
      d.toMatrix (M.subtype ∘ c) * (LinearMap.toMatrix b c u).map (algebraMap R K) ↔
      ∀ x : L, f x = (u x : F) := by
  simp only [e.linearMap_toMatrix_mul_basis_toMatrix_eq_mul_map_iff d,
    Function.comp_apply, subtype_apply]
  have expansion (j : ι) :
      ∑ i, LinearMap.toMatrix b c u i j • (c i : F) = (u (b j) : F) := by
    simpa only [LinearMap.toMatrix_apply] using
      (c.eq_sum_repr_smul_of_mem (u (b j)).property).symm
  simp only [expansion]
  constructor
  · intro h
    exact b.comp_apply_eq_of_apply (f.restrictScalars R) L.subtype M.subtype u h
  · exact fun h j => h (b j)

/-- A linear map carries the source submodule into the target exactly when its matrix
satisfies the period equation for a unique coefficient matrix. -/
theorem mapsTo_iff_existsUnique_linearMap_toMatrix_mul_basis_toMatrix_eq_mul_map
    (L : Submodule R E) (M : Submodule R F)
    (b : Basis ι R L) (c : Basis ι' R M) (e : Basis κ K E) (d : Basis κ' K F)
    (f : E →ₗ[K] F) :
    Set.MapsTo f L M ↔ ∃! ρ : Matrix ι' ι R,
      LinearMap.toMatrix e d f * e.toMatrix (L.subtype ∘ b) =
        d.toMatrix (M.subtype ∘ c) * ρ.map (algebraMap R K) := by
  simp only [e.linearMap_toMatrix_mul_basis_toMatrix_eq_mul_map_iff d,
    Function.comp_apply, subtype_apply]
  constructor
  · intro h
    let ρ := c.toMatrix fun j => ⟨f (b j), h (b j).property⟩
    have expansion (j : ι) : f (b j) = ∑ i, ρ i j • (c i : F) :=
      c.eq_sum_repr_smul_of_mem (h (b j).property)
    refine ⟨ρ, expansion, fun σ hσ => Matrix.ext_col fun j => ?_⟩
    apply c.linearIndependent_coe_basis.fintypeLinearCombination_injective
    exact (hσ j).symm.trans (expansion j)
  · rintro ⟨ρ, hρ, _⟩
    have hle : L ≤ M.comap (f.restrictScalars R) := by
      rw [← Submodule.comap_subtype_eq_top, Submodule.eq_top_iff_forall_basis_mem b]
      intro j
      rw [mem_comap, mem_comap, LinearMap.restrictScalars_apply, coe_subtype, hρ]
      exact M.sum_mem fun i _ => M.smul_mem _ (c i).property
    exact fun _ hx => hle hx

end Submodule
