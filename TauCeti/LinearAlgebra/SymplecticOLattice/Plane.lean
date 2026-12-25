/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.PolarizationType
public import TauCeti.LinearAlgebra.SymplecticOLattice.Real
public import TauCeti.Geometry.Symplectic.Rescale
public import TauCeti.Geometry.Symplectic.SymplecticTransport
public import TauCeti.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.BilinearForm.Hom
import TauCeti.Algebra.Algebra.Operations
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The integral symplectic plane

The lattice `ℤ²` in `ℚ²` with pairing `d (x₁y₂ - x₂y₁)` is a symplectic
integer lattice for each nonzero integer `d`. Its dual consists exactly of vectors
whose coordinates become integral after multiplication by `d`. In particular the
principal plane is self-dual (`SymplecticOLattice.dual_plane_one`). This also supplies
nonprincipal examples without requiring the integral pairing to be perfect: the plane of
weight `d` has rank two, polarization type `(|d|)` and dual index `d²`, and its pairing vanishes
after base change to a ring in which `d = 0` (`SymplecticOLattice.baseChange_plane_eq_zero`).
Under real scalar extension, its pairing becomes the standard real symplectic form rescaled by `d`.
-/

public section

noncomputable section

open scoped TensorProduct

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
  constructor <;> intro x hx <;>
    exact Prod.ext (by simpa [hd'] using hx (0, 1)) (by simpa [hd'] using hx (1, 0))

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
    simp only [planePairing_apply, Prod.smul_fst, Prod.smul_snd, star_trivial]
    simp only [zsmul_eq_mul]
    ring

@[simp]
theorem pairing_plane (d : ℤ) (hd : d ≠ 0) : (plane d hd).pairing = planePairing d := (rfl)

@[simp]
theorem mem_plane {d : ℤ} {hd : d ≠ 0} {x : ℚ × ℚ} :
    x ∈ (plane d hd).toSubmodule ↔ x.1 ∈ (1 : Submodule ℤ ℚ) ∧
      x.2 ∈ (1 : Submodule ℤ ℚ) := Iff.rfl

/-- The integral pairing of the plane of weight `d` takes values divisible by `d`. -/
theorem dvd_integralPairing_plane {d : ℤ} (hd : d ≠ 0) (x y : (plane d hd).lattice) :
    d ∣ (plane d hd).integralPairing x y := by
  -- The pairing is `d` times that of the principal plane, which has the same lattice.
  have h (z : (plane d hd).lattice) : (z : ℚ × ℚ) ∈ (plane 1 one_ne_zero).toSubmodule :=
    mem_plane.mpr (mem_plane.mp ((plane d hd).mem_lattice.mp z.property))
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp ((plane 1 one_ne_zero).integral x (h x) y (h y))
  refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
  simpa using congrArg ((d : ℚ) * ·) hk.symm

/-- The pairing of the plane of weight `d` vanishes over a ring in which `d = 0`. -/
theorem baseChange_plane_eq_zero {R : Type*} [CommRing R] {d : ℤ} (hd : d ≠ 0) (hR : (d : R) = 0) :
    (plane d hd).baseChange R = 0 := by
  refine LinearMap.ext_one_tmul₂ fun x y ↦ ?_
  obtain ⟨k, hk⟩ := dvd_integralPairing_plane hd x y
  simp [hk, hR]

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
theorem dual_plane_one : (plane 1 one_ne_zero).dual = (plane 1 one_ne_zero).toSubmodule := by
  ext x
  simp only [mem_plane_dual, mem_plane, Int.cast_one, one_mul]

/-- The basis `e = (1, 0)`, `f = (0, sign d)` of the integral plane of weight `d`, indexed by
`Fin 1 ⊕ Fin 1` as in the elementary divisor normal form, in which the pairing has the normal
form `⟨e, f⟩ = |d|`. -/
private def planeBasis (d : ℤ) (hd : d ≠ 0) : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (plane d hd).lattice :=
  let intBasis := Submodule.basisOneOfInjective (A := ℚ) (Fin 1) Int.cast_injective
  ((intBasis.prod intBasis).unitsSMul
    (Sum.elim 1 fun _ ↦ (Int.isUnit_iff_natAbs_eq.mpr (Int.natAbs_sign_of_ne_zero hd)).unit)).map
    ((Submodule.prodEquiv _ _).symm ≪≫ₗ
      LinearEquiv.ofEq _ _ (Submodule.ext fun _ ↦ (plane d hd).mem_lattice.symm))

/-- The first vector of `planeBasis` is `e = (1, 0)`. -/
private theorem coe_planeBasis_inl (d : ℤ) (hd : d ≠ 0) (i : Fin 1) :
    (planeBasis d hd (.inl i) : ℚ × ℚ) = (1, 0) := by
  simp [planeBasis, Module.Basis.unitsSMul_apply, Module.Basis.prod_apply]

/-- The second vector of `planeBasis` is `f = (0, sign d)`. -/
private theorem coe_planeBasis_inr (d : ℤ) (hd : d ≠ 0) (i : Fin 1) :
    (planeBasis d hd (.inr i) : ℚ × ℚ) = (0, (d.sign : ℚ)) := by
  simp [planeBasis, Module.Basis.unitsSMul_apply, Module.Basis.prod_apply]

/-- The integral plane has rank two. -/
@[simp]
theorem finrank_lattice_plane (d : ℤ) (hd : d ≠ 0) :
    Module.finrank ℤ (plane d hd).lattice = 2 := by
  simp [Module.finrank_eq_card_basis (planeBasis d hd)]

private theorem toMatrix_planeBasis (d : ℤ) (hd : d ≠ 0) :
    LinearMap.BilinForm.toMatrix (planeBasis d hd) (plane d hd).integralPairing =
      Matrix.fromBlocks 0 (Matrix.diagonal fun _ ↦ |d|) (-Matrix.diagonal fun _ ↦ |d|) 0 := by
  have habs : (d : ℚ) * d.sign = |(d : ℚ)| := by
    exact_mod_cast (mul_comm d d.sign).trans (Int.sign_mul_self_eq_abs d)
  ext i j
  apply Int.cast_injective (α := ℚ)
  rcases i with i | i <;> rcases j with j | j <;>
    obtain rfl := Subsingleton.elim i 0 <;> obtain rfl := Subsingleton.elim j 0 <;>
    simp [LinearMap.BilinForm.toMatrix_apply, coe_planeBasis_inl, coe_planeBasis_inr, habs]

/-- **The plane of weight `d` has polarization type `(|d|)`.** -/
@[simp]
theorem polarizationType_plane (d : ℤ) (hd : d ≠ 0) :
    (plane d hd).polarizationType = fun _ ↦ |d| := by
  have hg : Module.finrank ℤ (plane d hd).lattice / 2 = 1 := by simp
  rw [(plane d hd).polarizationType_eq hg (fun _ ↦ abs_nonneg d) (fun _ _ _ ↦ dvd_rfl)
    (toMatrix_planeBasis d hd)]
  -- Composing the constant function with `Fin.cast hg` leaves it constant.
  rfl

/-- **The plane of weight `d` has dual index `d²`.** -/
@[simp]
theorem dualIndex_plane (d : ℤ) (hd : d ≠ 0) : (plane d hd).dualIndex = d.natAbs ^ 2 := by
  have h := (plane d hd).dualIndex_eq_prod_polarizationType_sq
  simp only [polarizationType_plane, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    finrank_lattice_plane, Nat.reduceDiv, pow_one, sq_abs] at h
  exact_mod_cast h.trans (Int.natAbs_sq d).symm

/-- Realification of the integral plane gives the standard real symplectic form of weight `d`. -/
theorem realForm_plane (d : ℤ) (hd : d ≠ 0) :
    (plane d hd).realForm =
      ((stdSymplecticForm (V := ℝ)).rescale (d : ℝ) (by exact_mod_cast hd)).transport
        (TensorProduct.prodScalarRight ℚ ℝ ℝ).symm := by
  apply SymplecticForm.toBilinForm_injective
  refine TensorProduct.AlgebraTensorModule.ext fun a x => ?_
  refine TensorProduct.AlgebraTensorModule.ext fun b y => ?_
  simp [SymplecticOLattice.pairing_plane, SymplecticOLattice.planePairing_apply,
    SymplecticForm.transport_toBilinForm, SymplecticForm.rescale_toBilinForm, Algebra.smul_def]
  ring

end TauCeti.SymplecticOLattice
