/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection

/-!
# The rank normal form of a linear map

A linear map `D : V →ₗ[K] W` between finite-dimensional vector spaces, of rank
`r = dim (range D)`, reads as `(x₁, …, x_m) ↦ (x₁, …, x_r, 0, …, 0)` in suitable coordinates
`V ≃ₗ[K] K^m` and `W ≃ₗ[K] K^n` (`LinearMap.exists_rank_normal_form`). This is the coordinate-free
form of Mathlib's `Matrix.exists_rank_normal_form`, which treats square matrices only, and it is
the linear input for writing a map of constant rank as a coordinate projection followed by a
coordinate inclusion.

The source coordinates are the coordinates of `D v` in the range followed by those of the
projection of `v` onto `ker D` along a complement; the target coordinates are those of the
projections onto the range of `D` and onto a complement of it.
-/

public section

open Module

namespace LinearMap

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W] [FiniteDimensional K V] [FiniteDimensional K W]

/-- Two families of coordinates `a` and `b` on `V` that jointly determine vectors, with `r + s`
coordinates in total where `r + s = dim V`, are the coordinates of a linear equivalence
`V ≃ₗ[K] K^(dim V)`: the first `r` coordinates are those of `a`, and the remaining ones those of
`b`. -/
private theorem exists_linearEquiv_apply_eq_dite {r s : ℕ} (a : V →ₗ[K] Fin r → K)
    (b : V →ₗ[K] Fin s → K) (hab : ∀ v, a v = 0 → b v = 0 → v = 0)
    (hdim : r + s = finrank K V) :
    ∃ A : V ≃ₗ[K] (Fin (finrank K V) → K), ∀ v (j : Fin (finrank K V)),
      A v j = if h : (j : ℕ) < r then a v ⟨j, h⟩ else b v ⟨j - r, by omega⟩ := by
  let A₀ : V →ₗ[K] Fin (finrank K V) → K :=
    { toFun v j := if h : (j : ℕ) < r then a v ⟨j, h⟩ else b v ⟨j - r, by omega⟩
      map_add' v w := by
        ext j
        by_cases h : (j : ℕ) < r <;> simp [h]
      map_smul' c v := by
        ext j
        by_cases h : (j : ℕ) < r <;> simp [h] }
  have hinj : Function.Injective A₀ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    refine hab v (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have h := congrFun hv ⟨i, by omega⟩
      simpa [A₀, i.isLt] using h
    · have h := congrFun hv ⟨i + r, by omega⟩
      simpa [A₀] using h
  refine ⟨A₀.linearEquivOfInjective hinj (finrank_fin_fun K).symm, fun v j ↦ ?_⟩
  rw [LinearMap.linearEquivOfInjective_apply]
  simp [A₀]

/-- **The rank normal form of a linear map.** A linear map `D : V →ₗ[K] W` between
finite-dimensional vector spaces is `(x₁, …, x_m) ↦ (x₁, …, x_r, 0, …, 0)` in suitable linear
coordinates on `V` and `W`, where `r` is the dimension of the range of `D`. -/
theorem exists_rank_normal_form (D : V →ₗ[K] W) :
    ∃ (A : V ≃ₗ[K] (Fin (finrank K V) → K)) (B : W ≃ₗ[K] (Fin (finrank K W) → K)),
      ∀ v (j : Fin (finrank K W)), B (D v) j =
        if h : (j : ℕ) < finrank K (range D) then
          A v ⟨j, h.trans_le D.finrank_range_le⟩ else 0 := by
  set r := finrank K (range D)
  obtain ⟨C, hC⟩ := (ker D).exists_isCompl
  obtain ⟨C', hC'⟩ := (range D).exists_isCompl
  have hrk := D.finrank_range_add_finrank_ker
  have hrc := Submodule.finrank_add_eq_of_isCompl hC'
  let eR : range D ≃ₗ[K] (Fin r → K) := LinearEquiv.ofFinrankEq _ _ (finrank_fin_fun K).symm
  let eK : ker D ≃ₗ[K] (Fin (finrank K V - r) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun]; omega)
  let eC : C' ≃ₗ[K] (Fin (finrank K W - r) → K) :=
    LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun]; omega)
  -- Source coordinates: those of `D v` in the range, then those of the kernel component of `v`.
  obtain ⟨A, hA⟩ := exists_linearEquiv_apply_eq_dite (eR.toLinearMap ∘ₗ D.rangeRestrict)
    (eK.toLinearMap ∘ₗ (ker D).projectionOnto C hC) (fun v ha hb ↦ by
      have hv : v ∈ ker D := by
        rw [← ker_rangeRestrict, mem_ker]
        simpa using ha
      have hv' : v ∈ C := by simpa using hb
      simpa using hC.disjoint.le_bot ⟨hv, hv'⟩) (by omega)
  -- Target coordinates: those of the range component, then those of the complement component.
  obtain ⟨B, hB⟩ := exists_linearEquiv_apply_eq_dite
    (eR.toLinearMap ∘ₗ (range D).projectionOnto C' hC')
    (eC.toLinearMap ∘ₗ C'.projectionOnto (range D) hC'.symm) (fun w ha hb ↦ by
      have hw : w ∈ C' := by simpa using ha
      have hw' : w ∈ range D := by simpa using hb
      simpa using hC'.disjoint.le_bot ⟨hw', hw⟩) (by omega)
  refine ⟨A, B, fun v j ↦ ?_⟩
  have hDv : D v ∈ range D := mem_range_self D v
  -- `D v` lies in the range, so its range component is `D v` and its complement component is `0`.
  have hR : (range D).projectionOnto C' hC' (D v) = D.rangeRestrict v := by
    rw [Submodule.projectionOnto_apply_of_mem_left hC' hDv]
    exact Subtype.ext (codRestrict_apply _ _ _).symm
  rw [hB]
  split_ifs with hj
  · simp [hA, hj, hR]
  · simp [Submodule.projectionOnto_apply_of_mem_right hC'.symm hDv]

end LinearMap
