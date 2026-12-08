/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom

/-!
# The integral symplectic plane

The lattice `ℤ²` in `ℚ²` with pairing `d (x₁y₂ - x₂y₁)` is a symplectic
integer lattice for each nonzero integer `d`. Its dual consists exactly of vectors
whose coordinates become integral after multiplication by `d`. In particular the
principal plane is self-dual. This also supplies nonprincipal examples without
requiring the integral pairing to be perfect.
-/

public section

noncomputable section

namespace TauCeti.SymplecticOLattice

/-- The alternating form of weight `d` on the rational plane. -/
def planePairing (d : ℤ) : LinearMap.BilinForm ℚ (ℚ × ℚ) :=
  (d : ℚ) • (LinearMap.BilinForm.linMulLin (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ) -
    LinearMap.BilinForm.linMulLin (LinearMap.snd ℚ ℚ ℚ) (LinearMap.fst ℚ ℚ ℚ))

@[simp]
theorem planePairing_apply (d : ℤ) (x y : ℚ × ℚ) :
    planePairing d x y = d * (x.1 * y.2 - x.2 * y.1) := (rfl)

/-- The plane form of any weight is alternating. -/
theorem planePairing_isAlt (d : ℤ) : (planePairing d).IsAlt := by
  intro x
  simp [mul_comm]

/-- A nonzero weight gives a nondegenerate form on the rational plane. -/
theorem planePairing_nondegenerate {d : ℤ} (hd : d ≠ 0) :
    (planePairing d).Nondegenerate := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  constructor
  · intro x hx
    have h₁ := hx (0, 1)
    have h₂ := hx (1, 0)
    exact Prod.ext (by simpa [hd'] using h₁) (by simpa [hd'] using h₂)
  · intro x hx
    have h₁ := hx (0, 1)
    have h₂ := hx (1, 0)
    exact Prod.ext (by simpa [hd'] using h₁) (by simpa [hd'] using h₂)

/-- The standard integral lattice with alternating weight `d ≠ 0`. -/
def plane (d : ℤ) (hd : d ≠ 0) : SymplecticOLattice ℤ (ℚ × ℚ) where
  toSubmodule := (1 : Submodule ℤ ℚ).prod 1
  isFullLattice := by
    have h : (1 : Submodule ℤ ℚ).IsFullLattice ℚ := by
      rw [Submodule.one_eq_span]
      exact Submodule.isFullLattice_span (Set.finite_singleton 1) (by simp)
    exact Submodule.IsFullLattice.prod _ _
  pairing := planePairing d
  isAlt := planePairing_isAlt d
  nondegenerate := planePairing_nondegenerate hd
  integral := by
    intro x hx y hy
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hx.1
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp hx.2
    obtain ⟨c, hc⟩ := Submodule.mem_one.mp hy.1
    obtain ⟨e, he⟩ := Submodule.mem_one.mp hy.2
    exact Submodule.mem_one.mpr ⟨d * (a * e - b * c), by simp [← ha, ← hb, ← hc, ← he]⟩
  adjoint := by
    intro a x y
    simp [mul_sub]
    ring

@[simp]
theorem plane_pairing (d : ℤ) (hd : d ≠ 0) : (plane d hd).pairing = planePairing d := (rfl)

@[simp]
theorem mem_plane {d : ℤ} {hd : d ≠ 0} {x : ℚ × ℚ} :
    x ∈ (plane d hd).toSubmodule ↔ x.1 ∈ (1 : Submodule ℤ ℚ) ∧
      x.2 ∈ (1 : Submodule ℤ ℚ) := Iff.rfl

/-- In the dual plane, multiplying either coordinate by the weight gives an integer. -/
@[simp]
theorem mem_plane_dual {d : ℤ} {hd : d ≠ 0} {x : ℚ × ℚ} :
    x ∈ (plane d hd).dual ↔ (d : ℚ) * x.1 ∈ (1 : Submodule ℤ ℚ) ∧
      (d : ℚ) * x.2 ∈ (1 : Submodule ℤ ℚ) := by
  rw [(plane d hd).mem_dual]
  constructor
  · intro hx
    have h₁ := hx (0, 1) (by simp [mem_plane])
    have h₂ := hx (1, 0) (by simp [mem_plane])
    refine ⟨?_, ?_⟩
    · simpa using h₁
    · simpa using neg_mem h₂
  · rintro ⟨h₁, h₂⟩ y hy
    have hy' := (mem_plane (d := d) (hd := hd)).mp hy
    obtain ⟨a, ha⟩ := Submodule.mem_one.mp hy'.1
    obtain ⟨b, hb⟩ := Submodule.mem_one.mp hy'.2
    have h := sub_mem ((1 : Submodule ℤ ℚ).smul_mem b h₁)
      ((1 : Submodule ℤ ℚ).smul_mem a h₂)
    convert h using 1
    simp [← ha, ← hb, mul_sub, mul_comm, mul_left_comm, mul_assoc]

/-- The principal symplectic plane is self-dual. -/
@[simp]
theorem plane_one_dual : (plane 1 one_ne_zero).dual = (plane 1 one_ne_zero).toSubmodule := by
  ext x
  simp only [mem_plane_dual, mem_plane, Int.cast_one, one_mul]

/-- The principal symplectic plane has dual index one. -/
@[simp]
theorem plane_one_dualIndex : (plane 1 one_ne_zero).dualIndex = 1 :=
  (plane 1 one_ne_zero).dualIndex_eq_one_iff.mpr plane_one_dual

end TauCeti.SymplecticOLattice
