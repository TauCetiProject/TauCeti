/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.PolarizationType
public import Mathlib.LinearAlgebra.BilinearForm.Hom

/-!
# The integral symplectic plane

The lattice `ℤ²` in `ℚ²` with pairing `d (x₁y₂ - x₂y₁)` is a symplectic
integer lattice for each nonzero integer `d`. Its dual consists exactly of vectors
whose coordinates become integral after multiplication by `d`. In particular the
principal plane is self-dual. This also supplies nonprincipal examples without
requiring the integral pairing to be perfect.

In the standard basis `e = (1, 0)`, `f = (0, 1)` the integral pairing has matrix
`[[0, d], [-d, 0]]`. Hence the plane of weight `d` has dual index `d²`, polarization type `(|d|)`,
and is self-dual at a prime `p` exactly when `p` does not divide `d`.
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

/-- The standard symplectic pair `e = (1, 0)`, `f = (0, 1)` of the plane lattice, with `e` on the
left and `f` on the right. -/
private def planeVec (d : ℤ) (hd : d ≠ 0) : Fin 1 ⊕ Fin 1 → (plane d hd).lattice :=
  Sum.elim (fun _ ↦ ⟨(1, 0), by simp [mem_plane]⟩) (fun _ ↦ ⟨(0, 1), by simp [mem_plane]⟩)

/-- The standard pair is linearly independent over `ℤ`. -/
private theorem linearIndependent_planeVec (d : ℤ) (hd : d ≠ 0) :
    LinearIndependent ℤ (planeVec d hd) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg Subtype.val hg
  simp only [planeVec, Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
    Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero] at h
  rcases i with i | i <;> rw [Subsingleton.elim i 0]
  · simpa using congrArg Prod.fst h
  · simpa using congrArg Prod.snd h

/-- The standard pair spans the plane lattice over `ℤ`. -/
private theorem top_le_span_planeVec (d : ℤ) (hd : d ≠ 0) :
    ⊤ ≤ Submodule.span ℤ (Set.range (planeVec d hd)) := by
  rintro ⟨x, hx⟩ -
  have hx' := (mem_plane (hd := hd)).mp ((plane d hd).mem_lattice.mp hx)
  obtain ⟨a, ha⟩ := Submodule.mem_one.mp hx'.1
  obtain ⟨b, hb⟩ := Submodule.mem_one.mp hx'.2
  have hsum : (⟨x, hx⟩ : (plane d hd).lattice) =
      a • planeVec d hd (.inl 0) + b • planeVec d hd (.inr 0) := by
    ext <;> simp [planeVec, ← ha, ← hb]
  rw [hsum]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl 0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr 0, rfl⟩))

/-- The standard `ℤ`-basis `e = (1, 0)`, `f = (0, 1)` of the plane lattice, indexed so that
`e` is the left and `f` the right vector of the symplectic pair. -/
def planeBasis (d : ℤ) (hd : d ≠ 0) : Module.Basis (Fin 1 ⊕ Fin 1) ℤ (plane d hd).lattice :=
  .mk (linearIndependent_planeVec d hd) (top_le_span_planeVec d hd)

/-- The left vector of the standard basis is `e = (1, 0)`. -/
@[simp]
theorem coe_planeBasis_inl (d : ℤ) (hd : d ≠ 0) (i : Fin 1) :
    (planeBasis d hd (.inl i) : ℚ × ℚ) = (1, 0) := by
  simp [planeBasis, planeVec]

/-- The right vector of the standard basis is `f = (0, 1)`. -/
@[simp]
theorem coe_planeBasis_inr (d : ℤ) (hd : d ≠ 0) (i : Fin 1) :
    (planeBasis d hd (.inr i) : ℚ × ℚ) = (0, 1) := by
  simp [planeBasis, planeVec]

/-- In the standard basis, the integral pairing of the plane of weight `d` has matrix
`[[0, d], [-d, 0]]`. -/
theorem toMatrix_planeBasis_integralPairing (d : ℤ) (hd : d ≠ 0) :
    LinearMap.BilinForm.toMatrix (planeBasis d hd) (plane d hd).integralPairing =
      Matrix.fromBlocks 0 (Matrix.diagonal fun _ ↦ d) (-Matrix.diagonal fun _ ↦ d) 0 := by
  ext (i | i) (j | j) <;> apply Int.cast_injective (α := ℚ) <;>
    simp [LinearMap.BilinForm.toMatrix_apply, Subsingleton.elim i j]

/-- The plane of weight `d` has dual index `d²`. -/
@[simp]
theorem dualIndex_plane (d : ℤ) (hd : d ≠ 0) : (plane d hd).dualIndex = d.natAbs ^ 2 := by
  rw [(plane d hd).dualIndex_eq_natAbs_det (planeBasis d hd),
    LinearMap.BilinForm.det_toMatrix_eq_prod_sq_of_toMatrix_eq_fromBlocks
      (toMatrix_planeBasis_integralPairing d hd), Fin.prod_univ_one, Int.natAbs_pow]

/-- The plane of weight `d` has polarization type `(|d|)`. -/
@[simp]
theorem polarizationType_plane {d : ℤ} (hd : d ≠ 0) :
    (plane d hd).polarizationType = fun _ ↦ |d| := by
  have hg : Module.finrank ℤ (plane d hd).lattice / 2 = 1 := by
    rw [Module.finrank_eq_card_basis (planeBasis d hd)]
    simp
  -- Rescaling `f` by the sign of `d` turns the weight `d` into `|d|`.
  let u : ℤˣ := if 0 ≤ d then 1 else -1
  have hu : d * u = |d| := by
    by_cases h : 0 ≤ d
    · simp [u, h, abs_of_nonneg h]
    · simp [u, h, abs_of_neg (not_le.mp h)]
  have hb : LinearMap.BilinForm.toMatrix ((planeBasis d hd).unitsSMul (Sum.elim 1 fun _ ↦ u))
      (plane d hd).integralPairing =
        Matrix.fromBlocks 0 (Matrix.diagonal fun _ ↦ |d|) (-Matrix.diagonal fun _ ↦ |d|) 0 := by
    have h (x y : Fin 1 ⊕ Fin 1) : (plane d hd).integralPairing (planeBasis d hd x)
        (planeBasis d hd y) = Matrix.fromBlocks 0 (Matrix.diagonal fun _ ↦ d)
          (-Matrix.diagonal fun _ ↦ d) 0 x y := by
      rw [← LinearMap.BilinForm.toMatrix_apply, toMatrix_planeBasis_integralPairing]
    ext (i | i) (j | j) <;>
      simp [LinearMap.BilinForm.toMatrix_apply, Module.Basis.unitsSMul_apply, Units.smul_def, h,
        Subsingleton.elim i j, ← hu, mul_comm]
  rw [(plane d hd).polarizationType_eq hg (fun _ ↦ abs_nonneg d) (fun _ _ _ ↦ dvd_rfl) hb]
  rfl

/-- The plane of weight `d` is self-dual at `p` exactly when `p` does not divide `d`. For a prime
`p` this is `p ∤ d²`, matching `isSelfDualAt_iff_not_dvd_dualIndex`; the statement holds for every
natural number `p`, since the discriminant module `(ℤ/d)²` has elements of every order dividing
`d`. -/
theorem isSelfDualAt_plane_iff {d : ℤ} (hd : d ≠ 0) {p : ℕ} :
    (plane d hd).IsSelfDualAt p ↔ ¬ (p : ℤ) ∣ d := by
  have hd' : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  rw [isSelfDualAt_iff]
  constructor
  · -- The dual vector `(d⁻¹, 0)` needs a multiple of `d` to become integral.
    intro h hpd
    obtain ⟨n, hn, hx⟩ := h ((d : ℚ)⁻¹, 0) (by simp [hd'])
    obtain ⟨m, hm⟩ := Submodule.mem_one.mp ((mem_plane (hd := hd)).mp hx).1
    have hnm : (n : ℤ) = m * d := by
      have : (n : ℚ) = m * d := by
        simp only [Prod.smul_mk, nsmul_eq_mul, Algebra.algebraMap_eq_smul_one, zsmul_eq_mul,
          mul_one] at hm
        rw [hm, mul_assoc, inv_mul_cancel₀ hd', mul_one]
      exact_mod_cast this
    exact hn (Int.natCast_dvd_natCast.mp (hpd.trans ⟨m, by rw [hnm, mul_comm]⟩))
  · -- Multiplying by `|d|` makes every dual vector integral.
    intro hpd x hx
    refine ⟨d.natAbs, fun h ↦ hpd (Int.natCast_dvd.mpr h), ?_⟩
    rw [mem_plane_dual] at hx
    have habs (y : ℚ) (hy : (d : ℚ) * y ∈ (1 : Submodule ℤ ℚ)) :
        (d.natAbs : ℚ) * y ∈ (1 : Submodule ℤ ℚ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      rcases abs_choice (d : ℚ) with h | h <;> rw [h]
      · exact hy
      · simpa only [neg_mul] using neg_mem hy
    exact (mem_plane (hd := hd)).mpr ⟨by simpa using habs _ hx.1, by simpa using habs _ hx.2⟩

end TauCeti.SymplecticOLattice
