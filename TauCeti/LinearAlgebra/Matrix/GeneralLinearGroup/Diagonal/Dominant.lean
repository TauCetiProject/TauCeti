/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus

import Mathlib.Data.Fintype.Order

/-!
# Dominant diagonal matrices in `GL_m(R)` for a valuation

Given a valuation `v : Valuation R Γ₀` on a ring `R` and a finite preordered index type `m`, a
diagonal matrix `TauCeti.diagGL t` (`t : m → Rˣ`) is *dominant* if its diagonal entries have weakly
increasing multiplicative valuations (`i ≤ j → v (t i) ≤ v (t j)`).

This file packages these matrices as the submonoid `Valuation.dominantDiagSubmonoid v m` of
`GL m R`, defined as the image of `TauCeti.dominantTorus m v` under `TauCeti.diagGL`:

* `Valuation.dominantDiagSubmonoid`: the submonoid `T⁺ ⊆ GL_m(R)` of dominant diagonal matrices.
* `Valuation.mem_dominantDiagSubmonoid_iff`: existential membership characterization.
* `Valuation.diagGL_mem_dominantDiagSubmonoid_iff`: `diagGL t ∈ v.dominantDiagSubmonoid m` iff
  `i ↦ v (t i)` is monotone.
* `Valuation.diagGL_ite_inv_mem_dominantDiagSubmonoid`: if `v (ϖ : R) ≤ 1`, then
  `diagGL (fun i ↦ if a ≤ i then ϖ⁻¹ else 1)` lies in `v.dominantDiagSubmonoid m`.
* `Valuation.exists_monotone_mul`: for any `t : m → Rˣ` over a finite linear order `m`, there exists
  a dominant `d : m → Rˣ` such that `d * t` is also dominant.
-/

public section

open Matrix TauCeti

namespace Valuation

variable {R Γ₀ : Type*} [Ring R] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation R Γ₀)
  {m : Type*} [Fintype m] [DecidableEq m] [Preorder m]

/-- The submonoid of `GL_m(R)` consisting of dominant diagonal matrices `diagGL t`, where
`t : m → Rˣ` has weakly increasing multiplicative valuations (`i ≤ j → v (t i) ≤ v (t j)`). -/
def dominantDiagSubmonoid (m : Type*) [Fintype m] [DecidableEq m] [Preorder m] :
    Submonoid (GL m R) :=
  (dominantTorus m v).map diagGL

/-- A matrix lies in `v.dominantDiagSubmonoid m` iff it is `diagGL t` for some `t : m → Rˣ` with
weakly increasing multiplicative valuations. -/
theorem mem_dominantDiagSubmonoid_iff {g : GL m R} :
    g ∈ v.dominantDiagSubmonoid m ↔
      ∃ t : m → Rˣ, (Monotone fun i ↦ v (t i : R)) ∧ diagGL t = g := by
  simp [dominantDiagSubmonoid]

/-- A diagonal matrix `diagGL t` lies in `v.dominantDiagSubmonoid m` iff its diagonal entries have
weakly increasing multiplicative valuations. -/
@[simp]
theorem diagGL_mem_dominantDiagSubmonoid_iff {t : m → Rˣ} :
    diagGL t ∈ v.dominantDiagSubmonoid m ↔ Monotone fun i ↦ v (t i : R) := by
  simpa only [dominantDiagSubmonoid, mem_dominantTorus_iff] using
    (Submonoid.mem_map_iff_mem diagGL_injective (S := dominantTorus m v) (x := t))

/-- If `v (ϖ : R) ≤ 1`, then the step diagonal matrix
`diagGL (fun i ↦ if a ≤ i then ϖ⁻¹ else 1)` lies in `v.dominantDiagSubmonoid m`. -/
theorem diagGL_ite_inv_mem_dominantDiagSubmonoid {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation R Γ₀) {m : Type*} [Fintype m]
    [DecidableEq m] [Preorder m] [DecidableLE m] {ϖ : Rˣ} (hϖ : v (ϖ : R) ≤ 1) (a : m) :
    diagGL (fun i ↦ if a ≤ i then ϖ⁻¹ else 1) ∈ v.dominantDiagSubmonoid m := by
  have hne : v (ϖ : R) ≠ 0 :=
    left_ne_zero_of_mul (by rw [← map_mul, Units.mul_inv, map_one]; exact one_ne_zero)
  have h1 : 1 ≤ (v (ϖ : R))⁻¹ := (one_le_inv₀ (pos_iff_ne_zero.mpr hne)).mpr hϖ
  rw [diagGL_mem_dominantDiagSubmonoid_iff]
  intro i j hij
  by_cases hi : a ≤ i
  · simp [hi, hi.trans hij]
  · by_cases hj : a ≤ j <;> simp [hi, hj, h1]

/-- For any `t : m → Rˣ` over a finite linear order `m`, there exists a dominant diagonal tuple
`d : m → Rˣ` (meaning `i ↦ v (d i : R)` is monotone) such that `d * t` is also dominant. -/
theorem exists_monotone_mul {m : Type*} [Finite m] [LinearOrder m] (t : m → Rˣ) :
    ∃ d : m → Rˣ, (Monotone fun i ↦ v (d i : R)) ∧ (Monotone fun i ↦ v ((d * t) i : R)) := by
  classical
  have := Fintype.ofFinite m
  let S : Finset Rˣ :=
    insert 1 ((Finset.univ ×ˢ Finset.univ).image fun p : m × m ↦ t p.fst * (t p.snd)⁻¹)
  obtain ⟨u, -, hu⟩ := S.exists_max_image (fun x : Rˣ ↦ v (x : R)) ⟨1, by simp [S]⟩
  have hu1 : 1 ≤ v (u : R) := by simpa using hu 1 (by simp [S])
  have hu_ratio (i j : m) : v (t i : R) ≤ v (u : R) * v (t j : R) := by
    have hle := hu _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(i, j), by simp, rfl⟩))
    simpa [← map_mul, mul_assoc] using mul_le_mul' hle (le_rfl (a := v (t j : R)))
  let e : m ≃o Fin (Fintype.card m) := (Fintype.orderIsoFinOfCardEq m rfl).symm
  refine ⟨fun i ↦ u ^ (e i : ℕ), fun i j hij ↦ by
      simpa using pow_le_pow_right₀ hu1 (e.monotone hij), fun i j hij ↦ ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hpow := pow_le_pow_right₀ hu1 (Nat.succ_le_of_lt (e.strictMono hlt))
    calc v ((u ^ (e i : ℕ) * t i : Rˣ) : R)
        = v (u : R) ^ (e i : ℕ) * v (t i : R) := by simp
      _ ≤ v (u : R) ^ (e i : ℕ) * (v (u : R) * v (t j : R)) := mul_le_mul' le_rfl (hu_ratio i j)
      _ = v (u : R) ^ ((e i : ℕ) + 1) * v (t j : R) := by rw [pow_succ, mul_assoc]
      _ ≤ v (u : R) ^ (e j : ℕ) * v (t j : R) := mul_le_mul' hpow le_rfl
      _ = v ((u ^ (e j : ℕ) * t j : Rˣ) : R) := by simp

end Valuation
