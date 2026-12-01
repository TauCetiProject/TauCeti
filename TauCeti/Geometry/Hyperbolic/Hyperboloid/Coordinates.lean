/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import TauCeti.LinearAlgebra.Reflection

/-!
# Real hyperbolic space in coordinates and the group `SO₀(n, 1)`

Real hyperbolic space `ℍⁿ` is the upper sheet of `[x, x] = 1` in `Fin (n + 1) → ℝ`, where
`[x, y] = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ` is the Lorentz form, with index `0` the time coordinate
(Wawrzyńczyk, *Group Representations and Special Functions*, §11.2 (11.2.2)–(11.2.5),
pp. 394–395). The group `SO₀(n, 1)` is the subgroup of `SL(n + 1, ℝ)` of the
matrices that preserve the Lorentz form and map `ℍⁿ` onto itself; its rotation subgroup
`K ≅ SO(n)` is the stabilizer of the base point `o = e₀`; and `d(x, y) = arcosh [x, y]` is the
hyperbolic distance. This is the coordinate form of `TauCeti.hyperboloid` for
`E = EuclideanSpace ℝ (Fin n)`, to which `TauCeti.RealHyperbolic.hyperboloidEquiv` identifies it.

## Main definitions and results

* `TauCeti.RealHyperbolic.lorentz`, `hyperboloid`, `basePoint`, `hyperbolicDist`: the Lorentz form,
  `ℍⁿ`, `o` and `d`.
* `TauCeti.RealHyperbolic.lorentzGroup n`: the group `SO₀(n, 1)`.
* `TauCeti.RealHyperbolic.rotationSubgroup n`, `orbitMap n`: `K` and the orbit map `g ↦ g o`.
* `TauCeti.RealHyperbolic.exists_orbitMap_eq`: `SO₀(n, 1)` acts transitively on `ℍⁿ`.
* `TauCeti.RealHyperbolic.hyperbolicDist_mulVec`: `d(gx, gy) = d(x, y)`.
* `TauCeti.RealHyperbolic.one_le_lorentz`, `lorentz_eq_one_iff`: `[x, y] ≥ 1` on `ℍⁿ`, with
  equality only at `x = y`.
* `TauCeti.RealHyperbolic.hyperboloidEquiv`: `ℍⁿ ≃ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))`.

## Implementation notes

Transitivity is proved with Lorentz reflections `v ↦ v - (2 [u, v] / [u, u]) u`, the matrices of
`Module.reflection`: for `x ∈ ℍⁿ` the product of the reflections in `x + o` and in `o` maps `o`
to `x`, has determinant `1` (`TauCeti.det_one_sub_vecMulVec`), preserves the Lorentz form and
maps `ℍⁿ` onto itself.

The definitions and the proofs of transitivity and invariance are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>): `SFVK/RankOne/Basic/Hyperbolic.lean` (the
definitions) and `SFVK/RankOne/Hyperbolic.lean` (`exists_orbitMap_eq`, `hyperbolicDist_mulVec`).
-/

public section

open Matrix Set

namespace TauCeti.RealHyperbolic

/-- The Lorentz form `[x, y] = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ`. -/
def lorentz {n : ℕ} (x y : Fin (n + 1) → ℝ) : ℝ :=
  x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ

/-- The defining formula of `lorentz`. -/
theorem lorentz_def {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x y = x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ := by
  rw [lorentz]

/-- In the coordinates `x ↦ (x₀, (x₁, …, xₙ))` of `ℝ × EuclideanSpace ℝ (Fin n)`, the Lorentz
form is the negative of `TauCeti.lorentzForm`. -/
theorem lorentz_eq_neg_lorentzForm {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x y = -lorentzForm (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ)
      (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ) := by
  simp [lorentz_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

/-- The Lorentz form is symmetric. -/
theorem lorentz_comm {n : ℕ} (x y : Fin (n + 1) → ℝ) : lorentz x y = lorentz y x := by
  rw [lorentz_eq_neg_lorentzForm, lorentzForm_comm, ← lorentz_eq_neg_lorentzForm]

/-- The Euclidean covector `(x₀, -x₁, …, -xₙ)` of a Lorentz vector. -/
private def signedCoordinates {n : ℕ} (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (x 0) (fun i ↦ -x i.succ)

private theorem signedCoordinates_dotProduct {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    signedCoordinates x ⬝ᵥ y = lorentz x y := by
  simp only [signedCoordinates, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    neg_mul, Finset.sum_neg_distrib, lorentz_def, sub_eq_add_neg]

/-- The Lorentz form is additive in its second argument. -/
theorem lorentz_add_right {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz x (y + z) = lorentz x y + lorentz x z := by
  simp only [← signedCoordinates_dotProduct, dotProduct_add]

/-- The Lorentz form is subtractive in its second argument. -/
theorem lorentz_sub_right {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz x (y - z) = lorentz x y - lorentz x z := by
  simp only [← signedCoordinates_dotProduct, dotProduct_sub]

/-- The Lorentz form is odd in its second argument. -/
@[simp]
theorem lorentz_neg_right {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x (-y) = -lorentz x y := by
  simp only [← signedCoordinates_dotProduct, dotProduct_neg]

/-- The Lorentz form is homogeneous in its second argument. -/
theorem lorentz_smul_right {n : ℕ} (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    lorentz x (c • y) = c * lorentz x y := by
  simp only [← signedCoordinates_dotProduct, dotProduct_smul, smul_eq_mul]

/-- The Lorentz form is additive in its first argument. -/
theorem lorentz_add_left {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz (x + y) z = lorentz x z + lorentz y z := by
  simp only [lorentz_comm _ z, lorentz_add_right]

/-- The Lorentz form is subtractive in its first argument. -/
theorem lorentz_sub_left {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz (x - y) z = lorentz x z - lorentz y z := by
  simp only [lorentz_comm _ z, lorentz_sub_right]

/-- The Lorentz form is odd in its first argument. -/
@[simp]
theorem lorentz_neg_left {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz (-x) y = -lorentz x y := by
  simp only [lorentz_comm _ y, lorentz_neg_right]

/-- The Lorentz form is homogeneous in its first argument. -/
theorem lorentz_smul_left {n : ℕ} (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    lorentz (c • x) y = c * lorentz x y := by
  simp only [lorentz_comm _ y, lorentz_smul_right]

/-- The hyperboloid model `ℍⁿ = {x | [x, x] = 1, x₀ > 0}`. -/
def hyperboloid (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | lorentz x x = 1 ∧ 0 < x 0}

/-- Membership in `ℍⁿ`. -/
theorem mem_hyperboloid {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ hyperboloid n ↔ lorentz x x = 1 ∧ 0 < x 0 := by
  rw [hyperboloid, mem_ofPred_eq]

/-- The base point `o = e₀`. -/
def basePoint (n : ℕ) : Fin (n + 1) → ℝ := Pi.single 0 1

/-- The defining formula of `basePoint`. -/
theorem basePoint_def (n : ℕ) : basePoint n = Pi.single 0 1 := by
  rw [basePoint]

/-- Pairing with the base point gives the time coordinate: `[o, x] = x₀`. -/
@[simp]
theorem lorentz_basePoint_left {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lorentz (basePoint n) x = x 0 := by
  simp [lorentz_def, basePoint_def, Fin.succ_ne_zero]

/-- Pairing with the base point gives the time coordinate: `[x, o] = x₀`. -/
@[simp]
theorem lorentz_basePoint_right {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lorentz x (basePoint n) = x 0 := by
  rw [lorentz_comm, lorentz_basePoint_left]

/-- The base point lies in `ℍⁿ`. -/
@[simp]
theorem basePoint_mem_hyperboloid (n : ℕ) : basePoint n ∈ hyperboloid n := by
  rw [mem_hyperboloid, lorentz_basePoint_left]
  simp [basePoint_def]

/-- The hyperbolic distance `d(x, y) = arcosh [x, y]`. -/
noncomputable def hyperbolicDist {n : ℕ} (x y : Fin (n + 1) → ℝ) : ℝ := Real.arcosh (lorentz x y)

/-- The defining formula of `hyperbolicDist`. -/
theorem hyperbolicDist_def {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist x y = Real.arcosh (lorentz x y) := by
  rw [hyperbolicDist]

/-- The hyperbolic distance is symmetric. -/
theorem hyperbolicDist_comm {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist x y = hyperbolicDist y x := by
  rw [hyperbolicDist_def, hyperbolicDist_def, lorentz_comm]

/-- The distance from the base point is `d(o, x) = arcosh x₀`. -/
@[simp]
theorem hyperbolicDist_basePoint_left {n : ℕ} (x : Fin (n + 1) → ℝ) :
    hyperbolicDist (basePoint n) x = Real.arcosh (x 0) := by
  rw [hyperbolicDist_def, lorentz_basePoint_left]

/-- The expansion `∑ (xᵢ - yᵢ)² = ∑ xᵢ² + ∑ yᵢ² - 2 ∑ xᵢ yᵢ` of the spatial parts. -/
private theorem sum_spatial_sub_sq {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (x i.succ - y i.succ) ^ 2 =
      ∑ i : Fin n, x i.succ * x i.succ + ∑ i : Fin n, y i.succ * y i.succ -
        2 * ∑ i : Fin n, x i.succ * y i.succ := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On `ℍⁿ`, `∑ (xᵢ - yᵢ)² ≤ (x₀ y₀)² - (1 + ∑ xᵢ yᵢ)²`. -/
private theorem sum_spatial_sub_sq_le {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) :
    ∑ i : Fin n, (x i.succ - y i.succ) ^ 2 ≤
      (x 0 * y 0) ^ 2 - (1 + ∑ i : Fin n, x i.succ * y i.succ) ^ 2 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n ↦ x i.succ)
    (fun i : Fin n ↦ y i.succ)
  have hx1 := hx.1
  have hy1 := hy.1
  rw [lorentz_def] at hx1 hy1
  have hxx : x 0 * x 0 = 1 + ∑ i : Fin n, x i.succ * x i.succ := by linarith
  have hyy : y 0 * y 0 = 1 + ∑ i : Fin n, y i.succ * y i.succ := by linarith
  rw [sum_spatial_sub_sq]
  simp only [sq] at hcs ⊢
  rw [mul_mul_mul_comm, hxx, hyy]
  nlinarith [hcs]

/-- **The reverse Cauchy–Schwarz inequality** on `ℍⁿ`: `[x, y] ≥ 1`. -/
theorem one_le_lorentz {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : 1 ≤ lorentz x y := by
  have hd : 0 ≤ ∑ i : Fin n, (x i.succ - y i.succ) ^ 2 := by positivity
  have h2 : (1 + ∑ i : Fin n, x i.succ * y i.succ) ^ 2 ≤ (x 0 * y 0) ^ 2 := by
    linarith [sum_spatial_sub_sq_le hx hy]
  have h := (abs_le_of_sq_le_sq' h2 (mul_pos hx.2 hy.2).le).2
  rw [lorentz_def]
  linarith

/-- Equality in `[x, y] ≥ 1` holds only at `x = y`. -/
theorem lorentz_eq_one_iff {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : lorentz x y = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hx.1⟩
  rw [lorentz_def] at h
  have hxy : x 0 * y 0 = 1 + ∑ i : Fin n, x i.succ * y i.succ := by linarith
  have hle := sum_spatial_sub_sq_le hx hy
  rw [hxy, sub_self] at hle
  -- the spatial parts agree
  have hsp (i : Fin n) : x i.succ = y i.succ := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j.succ - y j.succ)).mp
      (hle.antisymm (by positivity)) i (Finset.mem_univ _)
    rwa [sq_eq_zero_iff, sub_eq_zero] at this
  -- and then the time coordinates
  have hx1 := hx.1
  have hy1 := hy.1
  rw [lorentz_def, Finset.sum_congr rfl fun i _ ↦ by rw [hsp i]] at hx1
  rw [lorentz_def] at hy1
  have h0 : x 0 = y 0 := (mul_self_inj hx.2.le hy.2.le).mp (by linarith)
  funext i
  exact Fin.cases h0 hsp i

/-- The distance between points of `ℍⁿ` is nonnegative. -/
theorem hyperbolicDist_nonneg {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : 0 ≤ hyperbolicDist x y := by
  rw [hyperbolicDist_def]
  exact Real.arcosh_nonneg (one_le_lorentz hx hy)

/-- The distance between points of `ℍⁿ` vanishes only at `x = y`. -/
theorem hyperbolicDist_eq_zero_iff {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : hyperbolicDist x y = 0 ↔ x = y := by
  rw [hyperbolicDist_def, Real.arcosh_eq_zero_iff (one_le_lorentz hx hy), lorentz_eq_one_iff hx hy]

/-- The group `SO₀(n, 1)`: the matrices of determinant one that preserve the Lorentz form and
map `ℍⁿ` onto itself. -/
def lorentzGroup (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) where
  carrier := {g | (∀ x y, lorentz (g.val *ᵥ x) (g.val *ᵥ y) = lorentz x y) ∧
    (fun x => g.val *ᵥ x) '' hyperboloid n = hyperboloid n}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    have h : (fun x => (a * b).val *ᵥ x) = (fun x => a.val *ᵥ x) ∘ fun x => b.val *ᵥ x := by
      ext x : 1
      simp [Matrix.mulVec_mulVec]
    refine ⟨fun x y => ?_, ?_⟩
    · simp only [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ha, hb]
    · rw [h, Set.image_comp, hb', ha']
  one_mem' := by simp
  inv_mem' := by
    rintro g ⟨hg, hg'⟩
    have hc : ∀ x, g.val *ᵥ ((g⁻¹).val *ᵥ x) = x := fun x => by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    have hc' : ∀ x, (g⁻¹).val *ᵥ (g.val *ᵥ x) = x := fun x => by
      rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
    refine ⟨fun x y => ?_, ?_⟩
    · rw [← hg, hc, hc]
    · apply Set.Subset.antisymm
      · rintro _ ⟨x, hx, rfl⟩
        rw [← hg'] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        simpa only [hc'] using hz
      · intro x hx
        refine ⟨g.val *ᵥ x, ?_, hc' x⟩
        rw [← hg']
        exact Set.mem_image_of_mem _ hx

/-- Membership in `SO₀(n, 1)`. -/
theorem mem_lorentzGroup_iff {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ} :
    g ∈ lorentzGroup n ↔ (∀ x y, lorentz (g.val *ᵥ x) (g.val *ᵥ y) = lorentz x y) ∧
      (fun x => g.val *ᵥ x) '' hyperboloid n = hyperboloid n := by
  rw [lorentzGroup, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_ofPred_eq]

/-- Elements of `SO₀(n, 1)` preserve the Lorentz form. -/
@[simp]
theorem lorentz_mulVec {n : ℕ} (g : lorentzGroup n) (x y : Fin (n + 1) → ℝ) :
    lorentz ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x)
      ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ y) = lorentz x y :=
  (mem_lorentzGroup_iff.mp g.property).1 x y

/-- Elements of `SO₀(n, 1)` map `ℍⁿ` to itself. -/
theorem mulVec_mem_hyperboloid {n : ℕ} (g : lorentzGroup n) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x ∈ hyperboloid n := by
  rw [← (mem_lorentzGroup_iff.mp g.property).2]
  exact Set.mem_image_of_mem _ hx

/-- The maximal compact subgroup `K ≅ SO(n)` of `SO₀(n, 1)`, the stabilizer of `o`. -/
def rotationSubgroup (n : ℕ) : Subgroup (lorentzGroup n) where
  carrier := {g | (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n = basePoint n}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      ← Matrix.mulVec_mulVec] at *
    rw [hb, ha]
  one_mem' := by simp
  inv_mem' := by
    intro g hg
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hg]
    rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, ← Subgroup.coe_mul,
      inv_mul_cancel]
    simp

/-- Membership in the rotation subgroup: fixing the base point. -/
theorem mem_rotationSubgroup_iff {n : ℕ} {g : lorentzGroup n} :
    g ∈ rotationSubgroup n ↔
      (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n = basePoint n := by
  rw [rotationSubgroup, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_ofPred_eq]

/-- The orbit map `g ↦ g o`. -/
def orbitMap (n : ℕ) (g : lorentzGroup n) : Fin (n + 1) → ℝ :=
  (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n

/-- The defining formula of `orbitMap`. -/
theorem orbitMap_def (n : ℕ) (g : lorentzGroup n) :
    orbitMap n g = (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n := by
  rw [orbitMap]

/-- The orbit map sends the identity to the base point. -/
@[simp]
theorem orbitMap_one (n : ℕ) : orbitMap n 1 = basePoint n := by
  simp [orbitMap_def]

/-- The orbit map takes values in `ℍⁿ`. -/
@[simp]
theorem orbitMap_mem_hyperboloid (n : ℕ) (g : lorentzGroup n) : orbitMap n g ∈ hyperboloid n :=
  mulVec_mem_hyperboloid g (basePoint_mem_hyperboloid n)

/-- The orbit map is equivariant: `(g h) o = g (h o)`. -/
theorem orbitMap_mul (n : ℕ) (g h : lorentzGroup n) :
    orbitMap n (g * h) = (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ orbitMap n h := by
  simp [orbitMap_def, Matrix.mulVec_mulVec]

/-- The fibers of the orbit map are the left cosets of the rotation subgroup. -/
theorem orbitMap_eq_orbitMap_iff {n : ℕ} {g h : lorentzGroup n} :
    orbitMap n g = orbitMap n h ↔ g⁻¹ * h ∈ rotationSubgroup n := by
  rw [mem_rotationSubgroup_iff, ← orbitMap_def, orbitMap_mul]
  constructor
  · intro hgh
    rw [← hgh, ← orbitMap_mul, inv_mul_cancel, orbitMap_one]
  · intro hgh
    rw [← mul_inv_cancel_left g h, orbitMap_mul, orbitMap_mul, hgh, orbitMap_def]

/-! ### Transitivity -/

/-- The linear functional `v ↦ 2 [u, v] / [u, u]`. -/
private noncomputable def reflectionDual {n : ℕ} (u : Fin (n + 1) → ℝ) :
    Module.Dual ℝ (Fin (n + 1) → ℝ) :=
  dotProductBilin ℝ ℝ ((2 / lorentz u u) • signedCoordinates u)

private theorem reflectionDual_apply {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    reflectionDual u v = 2 / lorentz u u * lorentz u v := by
  rw [reflectionDual, dotProductBilin_apply_apply, smul_dotProduct, signedCoordinates_dotProduct,
    smul_eq_mul]

private theorem reflectionDual_self {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : lorentz u u ≠ 0) :
    reflectionDual u u = 2 := by
  rw [reflectionDual_apply]
  field_simp

/-- The matrix of the Lorentz reflection `v ↦ v - (2 [u, v] / [u, u]) u` in a non-null vector
`u`, the coordinate form of `Module.reflection`. -/
private noncomputable def reflection {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : lorentz u u ≠ 0) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  LinearMap.toMatrix' (Module.reflection (reflectionDual_self hu)).toLinearMap

private theorem reflection_mulVec {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : lorentz u u ≠ 0)
    (v : Fin (n + 1) → ℝ) :
    reflection hu *ᵥ v = v - ((2 / lorentz u u) * lorentz u v) • u := by
  rw [reflection, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe, Module.reflection_apply,
    reflectionDual_apply]

private theorem det_reflection {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : lorentz u u ≠ 0) :
    (reflection hu).det = -1 := by
  rw [reflection, LinearMap.det_toMatrix', ← LinearEquiv.coe_det]
  simp [Module.det_reflection (reflectionDual_self hu)]

private theorem lorentz_reflection_mulVec {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : lorentz u u ≠ 0)
    (v w : Fin (n + 1) → ℝ) :
    lorentz (reflection hu *ᵥ v) (reflection hu *ᵥ w) = lorentz v w := by
  simp only [reflection_mulVec, lorentz_sub_left, lorentz_sub_right, lorentz_smul_left,
    lorentz_smul_right, lorentz_comm v u]
  field_simp
  ring

private theorem reflection_mulVec_reflection_mulVec {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : lorentz u u ≠ 0) (v : Fin (n + 1) → ℝ) :
    reflection hu *ᵥ (reflection hu *ᵥ v) = v := by
  rw [reflection, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  exact Module.involutive_reflection _ v

/-- A vector with `[y, y] = 1` that pairs positively with a point of `ℍⁿ` lies in `ℍⁿ`. -/
private theorem mem_hyperboloid_of_lorentz_pos {n : ℕ} {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) (hy : lorentz y y = 1) (hxy : 0 < lorentz x y) :
    y ∈ hyperboloid n := by
  refine ⟨hy, ?_⟩
  by_contra! h
  have hne : y 0 ≠ 0 := by
    intro hy0
    have hself := hy
    rw [lorentz_def, hy0, zero_mul, zero_sub] at hself
    have : 0 ≤ ∑ i : Fin n, y i.succ * y i.succ := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    linarith
  have hneg : -y ∈ hyperboloid n := by
    refine ⟨?_, ?_⟩
    · simp [hy]
    · simp only [Pi.neg_apply, Left.neg_pos_iff]
      exact lt_of_le_of_ne h hne
  have hp := (zero_lt_one.trans_le (one_le_lorentz hx hneg))
  rw [lorentz_neg_right] at hp
  linarith

/-- The product of the reflections in `x + o` and in `o` lies in `SO₀(n, 1)` and maps `o` to
`x`. -/
private theorem exists_mem_lorentzGroup_mulVec_basePoint {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    ∃ A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, A.det = 1 ∧
      (∀ y z, lorentz (A *ᵥ y) (A *ᵥ z) = lorentz y z) ∧
      (∀ z, ∃ w, A *ᵥ w = z) ∧ A *ᵥ basePoint n = x := by
  set o := basePoint n
  have hoo : lorentz o o = 1 := (basePoint_mem_hyperboloid n).1
  have huo : lorentz (x + o) o = x 0 + 1 := by
    rw [lorentz_add_left, lorentz_basePoint_right, hoo]
  have huu : lorentz (x + o) (x + o) = 2 * (x 0 + 1) := by
    rw [lorentz_add_right, huo, lorentz_add_left, hx.1, lorentz_basePoint_left]
    ring
  have ho₀ : lorentz o o ≠ 0 := by rw [hoo]; norm_num
  have hu₀ : lorentz (x + o) (x + o) ≠ 0 := by rw [huu]; linarith [hx.2]
  refine ⟨reflection hu₀ * reflection ho₀, ?_, fun y z ↦ ?_, fun z ↦ ⟨reflection ho₀ *ᵥ
    (reflection hu₀ *ᵥ z), ?_⟩, ?_⟩
  · rw [det_mul, det_reflection hu₀, det_reflection ho₀]
    norm_num
  · rw [← mulVec_mulVec, ← mulVec_mulVec, lorentz_reflection_mulVec hu₀,
      lorentz_reflection_mulVec ho₀]
  · rw [← mulVec_mulVec, reflection_mulVec_reflection_mulVec ho₀,
      reflection_mulVec_reflection_mulVec hu₀]
  · have hRo : reflection ho₀ *ᵥ o = -o := by
      rw [reflection_mulVec, hoo]
      norm_num
      module
    have hRu : reflection hu₀ *ᵥ o = -x := by
      have hc : 2 / (2 * (x 0 + 1)) * (x 0 + 1) = 1 := by
        have : x 0 + 1 ≠ 0 := by linarith [hx.2]
        field_simp
      rw [reflection_mulVec, huu, huo, hc, one_smul]
      abel
    rw [← mulVec_mulVec, hRo, mulVec_neg, hRu, neg_neg]

/-- **Transitivity**: every point of `ℍⁿ` is `g o` for some `g ∈ SO₀(n, 1)`. -/
theorem exists_orbitMap_eq (n : ℕ) {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    ∃ g : lorentzGroup n, orbitMap n g = x := by
  obtain ⟨A, hdet, hA, hsurj, hAo⟩ := exists_mem_lorentzGroup_mulVec_basePoint hx
  have ho := basePoint_mem_hyperboloid n
  refine ⟨⟨⟨A, hdet⟩, mem_lorentzGroup_iff.mpr ⟨hA, Subset.antisymm ?_ fun z hz ↦ ?_⟩⟩, hAo⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine mem_hyperboloid_of_lorentz_pos hx ((hA z z).trans hz.1) ?_
    rw [← hAo, hA]
    exact zero_lt_one.trans_le (one_le_lorentz ho hz)
  · obtain ⟨w, rfl⟩ := hsurj z
    refine ⟨w, ⟨(hA w w).symm.trans hz.1, ?_⟩, rfl⟩
    have h : lorentz (basePoint n) w = lorentz x (A *ᵥ w) := by rw [← hA, hAo]
    rw [lorentz_basePoint_left] at h
    rw [h]
    exact zero_lt_one.trans_le (one_le_lorentz hx hz)

/-- **Invariance of the distance**: `d(g x, g y) = d(x, y)` for `g ∈ SO₀(n, 1)`. -/
@[simp]
theorem hyperbolicDist_mulVec (n : ℕ) (g : lorentzGroup n) (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x)
      ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ y) = hyperbolicDist x y := by
  rw [hyperbolicDist_def, hyperbolicDist_def, lorentz_mulVec]

/-! ### Comparison with `TauCeti.hyperboloid` -/

/-- The Lorentz square `[x, x]` is the Minkowski square norm of `(x₀, (x₁, …, xₙ))` in
`ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem lorentz_self_eq_minkowskiNormSq {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lorentz x x = minkowskiNormSq (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ) := by
  rw [lorentz_eq_neg_lorentzForm, lorentzForm_self, neg_neg]

/-- `ℍⁿ` is `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))` in the coordinates
`x ↦ (x₀, (x₁, …, xₙ))`. -/
theorem mem_hyperboloid_iff_mem_hyperboloid {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ hyperboloid n ↔
      (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ) ∈
        TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) := by
  rw [mem_hyperboloid, TauCeti.mem_hyperboloid, lorentz_self_eq_minkowskiNormSq, and_comm]

/-- The identification of `ℍⁿ ⊆ Fin (n + 1) → ℝ` with
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) ⊆ ℝ × EuclideanSpace ℝ (Fin n)` by
`x ↦ (x₀, (x₁, …, xₙ))`. -/
def hyperboloidEquiv (n : ℕ) :
    hyperboloid n ≃ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) where
  toFun x := ⟨((x : Fin (n + 1) → ℝ) 0, WithLp.toLp 2 fun i ↦ (x : Fin (n + 1) → ℝ) i.succ),
    mem_hyperboloid_iff_mem_hyperboloid.mp x.property⟩
  invFun v := ⟨Fin.cons (v : ℝ × EuclideanSpace ℝ (Fin n)).1
      (v : ℝ × EuclideanSpace ℝ (Fin n)).2.ofLp,
    mem_hyperboloid_iff_mem_hyperboloid.mpr (by simp)⟩
  left_inv x := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  right_inv v := by
    ext <;> simp

/-- The coordinates of `hyperboloidEquiv`. -/
@[simp]
theorem hyperboloidEquiv_apply {n : ℕ} (x : hyperboloid n) :
    (hyperboloidEquiv n x : ℝ × EuclideanSpace ℝ (Fin n)) =
      ((x : Fin (n + 1) → ℝ) 0, WithLp.toLp 2 fun i ↦ (x : Fin (n + 1) → ℝ) i.succ) := by
  rfl

/-- The inverse of `hyperboloidEquiv` in coordinates. -/
@[simp]
theorem hyperboloidEquiv_symm_apply {n : ℕ} (v : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))) :
    ((hyperboloidEquiv n).symm v : Fin (n + 1) → ℝ) =
      Fin.cons (v : ℝ × EuclideanSpace ℝ (Fin n)).1 (v : ℝ × EuclideanSpace ℝ (Fin n)).2.ofLp := by
  rfl

end TauCeti.RealHyperbolic
