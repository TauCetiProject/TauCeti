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
public import TauCeti.LinearAlgebra.SesquilinearForm.IsometryGroup
import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.TimeCone
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal

/-!
# Real hyperbolic space in coordinates and the group `SO₀(n, 1)`

Real hyperbolic space `ℍⁿ` is the upper sheet of `[x, x] = 1` in `Fin (n + 1) → ℝ`, where
`[x, y] = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ` is the Lorentz form, with index `0` the time coordinate
(Wawrzyńczyk, *Group Representations and Special Functions*, §11.2 (11.2.2)–(11.2.5),
pp. 394–395). The group `SO₀(n, 1)` is the subgroup of `SL(n + 1, ℝ)` of the
matrices that preserve the Lorentz form and map `ℍⁿ` onto itself; its rotation subgroup
`K ≅ SO(n)` is the stabilizer of the base point `o = e₀`; and `d(x, y) = arcosh [x, y]` is the
hyperbolic distance.

Everything is transported from the coordinate-free objects on `ℝ × EuclideanSpace ℝ (Fin n)`
along the coordinates `x ↦ (x₀, (x₁, …, xₙ))` (`TauCeti.RealHyperbolic.coordEquiv`): the Lorentz
form is the negative of `TauCeti.minkowskiForm`, and `ℍⁿ` is the preimage of
`TauCeti.hyperboloid`, to which `TauCeti.RealHyperbolic.hyperboloidEquiv` identifies it.
`SO₀(n, 1)` is the intersection of the isometry group of the Lorentz form with the stabilizer of
`ℍⁿ`, and it acts on `ℍⁿ`.

## Main definitions and results

* `TauCeti.RealHyperbolic.lorentz`, `hyperboloid`, `basePoint`, `hyperbolicDist`: the Lorentz form,
  `ℍⁿ`, `o` and `d`.
* `TauCeti.RealHyperbolic.lorentzGroup n`: the group `SO₀(n, 1)`, with the membership criterion
  `mem_lorentzGroup_of_lorentz_mulVec` (form preservation and `(g o)₀ > 0`) and its action on
  `hyperboloid n`.
* `TauCeti.RealHyperbolic.rotationSubgroup n`, `orbitMap n`: `K` and the orbit map `g ↦ g o`;
  `rotationSubgroup_eq_stabilizer`: `K` is the stabilizer of `o` for the action on `ℍⁿ`.
* `TauCeti.RealHyperbolic.exists_orbitMap_eq`: `SO₀(n, 1)` acts transitively on `ℍⁿ`, registered
  as a `MulAction.IsPretransitive` instance.
* `TauCeti.RealHyperbolic.hyperbolicDist_mulVec`, `hyperbolicDist_smul`: `d(gx, gy) = d(x, y)`.
* `TauCeti.RealHyperbolic.one_le_lorentz`, `lorentz_eq_one_iff`: `[x, y] ≥ 1` on `ℍⁿ`, with
  equality only at `x = y`.
* `TauCeti.RealHyperbolic.hyperboloidEquiv`: `ℍⁿ ≃ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))`.

## Implementation notes

A vector `y` lies on `ℍⁿ` exactly when `[y, y] = 1` and `[x, y] > 0` for some (equivalently
every) `x ∈ ℍⁿ` (`mem_hyperboloid_iff_lorentz_pos`). So a form-preserving matrix maps `ℍⁿ` onto
itself as soon as it maps `o` into `ℍⁿ`. Transitivity uses the product of the Lorentz reflections
in `o + x` and in `o`, Tau Ceti's `QuadraticMap.reflectionPairSpecialOrthogonal` for the quadratic
form `v ↦ [v, v]`, which maps `o` to `x` and has determinant one.

The definitions and the proofs of transitivity and invariance are adapted from lean-SFVK
(<https://github.com/bjbraams/lean-SFVK>): `SFVK/RankOne/Basic/Hyperbolic.lean` (the
definitions) and `SFVK/RankOne/Hyperbolic.lean` (`exists_orbitMap_eq`, `hyperbolicDist_mulVec`).
-/

public section

open Matrix Set
open scoped Pointwise RealInnerProductSpace

namespace TauCeti.RealHyperbolic

/-! ### Coordinates and the Lorentz form -/

/-- The coordinates `x ↦ (x₀, (x₁, …, xₙ))` identifying `Fin (n + 1) → ℝ` with
`ℝ × EuclideanSpace ℝ (Fin n)`. -/
noncomputable def coordEquiv (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  (Fin.consLinearEquiv ℝ fun _ : Fin (n + 1) ↦ ℝ).symm ≪≫ₗ
    (LinearEquiv.refl ℝ ℝ).prodCongr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm

/-- The coordinates of `coordEquiv`. -/
@[simp]
theorem coordEquiv_apply {n : ℕ} (x : Fin (n + 1) → ℝ) :
    coordEquiv n x = (x 0, WithLp.toLp 2 fun i ↦ x i.succ) :=
  (rfl)

/-- The inverse of `coordEquiv`. -/
@[simp]
theorem coordEquiv_symm_apply {n : ℕ} (v : ℝ × EuclideanSpace ℝ (Fin n)) :
    (coordEquiv n).symm v = Fin.cons v.1 v.2.ofLp :=
  (rfl)

/-- The Lorentz form `[x, y] = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ`: the negative of
`TauCeti.minkowskiForm` in the coordinates `coordEquiv n`. -/
noncomputable def lorentz {n : ℕ} (x y : Fin (n + 1) → ℝ) : ℝ :=
  -minkowskiForm (EuclideanSpace ℝ (Fin n)) (coordEquiv n x) (coordEquiv n y)

/-- The Lorentz form as a bilinear form on `Fin (n + 1) → ℝ`. -/
noncomputable def lorentzBilin (n : ℕ) : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ) :=
  -(minkowskiForm (EuclideanSpace ℝ (Fin n))).compl₁₂ (coordEquiv n).toLinearMap
    (coordEquiv n).toLinearMap

/-- Evaluation of `lorentzBilin`. -/
@[simp]
theorem lorentzBilin_apply {n : ℕ} (x y : Fin (n + 1) → ℝ) : lorentzBilin n x y = lorentz x y :=
  (rfl)

/-- The Lorentz form in coordinates: `[x, y] = t s - ⟪p, q⟫` for `x = (t, p)`, `y = (s, q)`. -/
theorem lorentz_eq_fst_mul_fst_sub_inner {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x y = (coordEquiv n x).1 * (coordEquiv n y).1 -
      ⟪(coordEquiv n x).2, (coordEquiv n y).2⟫ := by
  rw [lorentz, minkowskiForm_apply]
  ring

/-- The defining formula of `lorentz`. -/
theorem lorentz_def {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x y = x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ := by
  simp [lorentz_eq_fst_mul_fst_sub_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

/-- In the coordinates `x ↦ (x₀, (x₁, …, xₙ))` of `ℝ × EuclideanSpace ℝ (Fin n)`, the Lorentz
form is the negative of `TauCeti.lorentzForm`. -/
theorem lorentz_eq_neg_lorentzForm {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x y = -lorentzForm (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ)
      (y 0, WithLp.toLp 2 fun i : Fin n ↦ y i.succ) := by
  rw [lorentz, minkowskiForm_apply, lorentzForm_apply, coordEquiv_apply, coordEquiv_apply]
  ring

/-- The Lorentz form is symmetric. -/
theorem lorentz_comm {n : ℕ} (x y : Fin (n + 1) → ℝ) : lorentz x y = lorentz y x := by
  rw [lorentz_eq_neg_lorentzForm, lorentzForm_comm, ← lorentz_eq_neg_lorentzForm]

/-- The Lorentz form is additive in its second argument. -/
theorem lorentz_add_right {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz x (y + z) = lorentz x y + lorentz x z := by
  simp only [← lorentzBilin_apply, map_add]

/-- The Lorentz form is subtractive in its second argument. -/
theorem lorentz_sub_right {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz x (y - z) = lorentz x y - lorentz x z := by
  simp only [← lorentzBilin_apply, map_sub]

/-- The Lorentz form is odd in its second argument. -/
@[simp]
theorem lorentz_neg_right {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x (-y) = -lorentz x y := by
  simp only [← lorentzBilin_apply, map_neg]

/-- The Lorentz form is homogeneous in its second argument. -/
theorem lorentz_smul_right {n : ℕ} (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    lorentz x (c • y) = c * lorentz x y := by
  simp only [← lorentzBilin_apply, map_smul, smul_eq_mul]

/-- The Lorentz form is additive in its first argument. -/
theorem lorentz_add_left {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz (x + y) z = lorentz x z + lorentz y z := by
  simp only [← lorentzBilin_apply, map_add, LinearMap.add_apply]

/-- The Lorentz form is subtractive in its first argument. -/
theorem lorentz_sub_left {n : ℕ} (x y z : Fin (n + 1) → ℝ) :
    lorentz (x - y) z = lorentz x z - lorentz y z := by
  simp only [← lorentzBilin_apply, map_sub, LinearMap.sub_apply]

/-- The Lorentz form is odd in its first argument. -/
@[simp]
theorem lorentz_neg_left {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz (-x) y = -lorentz x y := by
  simp only [← lorentzBilin_apply, map_neg, LinearMap.neg_apply]

/-- The Lorentz form is homogeneous in its first argument. -/
theorem lorentz_smul_left {n : ℕ} (c : ℝ) (x y : Fin (n + 1) → ℝ) :
    lorentz (c • x) y = c * lorentz x y := by
  simp only [← lorentzBilin_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- The Lorentz square `[x, x]` is the Minkowski square norm of `(x₀, (x₁, …, xₙ))` in
`ℝ × EuclideanSpace ℝ (Fin n)`. -/
theorem lorentz_self_eq_minkowskiNormSq {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lorentz x x = minkowskiNormSq (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ) := by
  rw [lorentz_eq_neg_lorentzForm, lorentzForm_self, neg_neg]

/-! ### The hyperboloid and the base point -/

/-- The hyperboloid model `ℍⁿ = {x | [x, x] = 1, x₀ > 0}`: the preimage of
`TauCeti.hyperboloid` under the coordinates `coordEquiv n`. -/
noncomputable def hyperboloid (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  coordEquiv n ⁻¹' TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))

/-- `ℍⁿ` is `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))` in the coordinates
`x ↦ (x₀, (x₁, …, xₙ))`. -/
theorem mem_hyperboloid_iff_mem_hyperboloid {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ hyperboloid n ↔
      (x 0, WithLp.toLp 2 fun i : Fin n ↦ x i.succ) ∈
        TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) :=
  Iff.rfl

/-- Membership in `ℍⁿ`. -/
theorem mem_hyperboloid {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ hyperboloid n ↔ lorentz x x = 1 ∧ 0 < x 0 := by
  rw [mem_hyperboloid_iff_mem_hyperboloid, TauCeti.mem_hyperboloid,
    ← lorentz_self_eq_minkowskiNormSq, and_comm]

/-- The base point `o = e₀`. -/
def basePoint (n : ℕ) : Fin (n + 1) → ℝ := Pi.single 0 1

/-- The defining formula of `basePoint`. -/
theorem basePoint_def (n : ℕ) : basePoint n = Pi.single 0 1 := by
  rw [basePoint]

/-- The time coordinate of the base point is `1`. -/
@[simp]
theorem basePoint_zero (n : ℕ) : basePoint n 0 = 1 := by
  simp [basePoint_def]

/-- The spatial coordinates of the base point vanish. -/
@[simp]
theorem basePoint_succ (n : ℕ) (i : Fin n) : basePoint n i.succ = 0 := by
  simp [basePoint_def, Fin.succ_ne_zero]

/-- Pairing with the base point gives the time coordinate: `[o, x] = x₀`. -/
@[simp]
theorem lorentz_basePoint_left {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lorentz (basePoint n) x = x 0 := by
  simp [lorentz_def]

/-- Pairing with the base point gives the time coordinate: `[x, o] = x₀`. -/
@[simp]
theorem lorentz_basePoint_right {n : ℕ} (x : Fin (n + 1) → ℝ) :
    lorentz x (basePoint n) = x 0 := by
  rw [lorentz_comm, lorentz_basePoint_left]

/-- The base point lies in `ℍⁿ`. -/
@[simp]
theorem basePoint_mem_hyperboloid (n : ℕ) : basePoint n ∈ hyperboloid n :=
  mem_hyperboloid.mpr ⟨by simp, by simp⟩

/-! ### The reverse Cauchy–Schwarz inequality and the distance -/

/-- On `ℍⁿ`, the Minkowski square of `coordEquiv n x` is `-1`. -/
private theorem minkowskiForm_coordEquiv_self {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    minkowskiForm (EuclideanSpace ℝ (Fin n)) (coordEquiv n x) (coordEquiv n x) = -1 := by
  have h := (mem_hyperboloid.mp hx).1
  rw [lorentz] at h
  linarith

/-- Points of `ℍⁿ` pair positively: `[x, y] > 0`, since `t > ‖p‖`, `s > ‖q‖` and
`⟪p, q⟫ ≤ ‖p‖ ‖q‖` for `x = (t, p)`, `y = (s, q)`. -/
private theorem lorentz_pos {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : 0 < lorentz x y := by
  have hxc := mem_futureCone.mp (hyperboloid_subset_futureCone (Set.mem_preimage.mp hx))
  have hyc := mem_futureCone.mp (hyperboloid_subset_futureCone (Set.mem_preimage.mp hy))
  rw [lorentz_eq_fst_mul_fst_sub_inner]
  linarith [real_inner_le_norm (coordEquiv n x).2 (coordEquiv n y).2,
    mul_lt_mul'' hxc hyc (norm_nonneg _) (norm_nonneg _)]

/-- **The reverse Cauchy–Schwarz inequality** on `ℍⁿ`: `[x, y] ≥ 1`. It is the reverse
Cauchy–Schwarz inequality `1 = b v v * b w w ≤ (b v w) ^ 2 = [x, y] ^ 2` of the Lorentzian form
`b = TauCeti.minkowskiForm`, for `v`, `w` the coordinates of `x`, `y`. -/
theorem one_le_lorentz {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : 1 ≤ lorentz x y := by
  have hv := minkowskiForm_coordEquiv_self hx
  have h := isLorentzian_minkowskiForm.apply_mul_apply_le_sq (hv.trans_le (by norm_num))
    (coordEquiv n y)
  rw [hv, minkowskiForm_coordEquiv_self hy] at h
  rw [← abs_of_pos (lorentz_pos hx hy), ← one_le_sq_iff_one_le_abs, lorentz, neg_sq]
  linarith

/-- Equality in `[x, y] ≥ 1` holds only at `x = y`: by the equality case of the reverse
Cauchy–Schwarz inequality, the coordinates of `y` are a multiple `c` of those of `x`, and
`[x, y] = c [x, x] = c` forces `c = 1`. -/
theorem lorentz_eq_one_iff {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : lorentz x y = 1 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ (mem_hyperboloid.mp hx).1⟩
  have hv := minkowskiForm_coordEquiv_self hx
  have hvw : minkowskiForm _ (coordEquiv n x) (coordEquiv n y) = -1 := by
    rw [lorentz] at h
    linarith
  have hsq := (isLorentzian_minkowskiForm.apply_mul_apply_eq_sq_iff (w := coordEquiv n y)
    (LinearMap.BilinForm.isTimelike_iff.mpr (hv.trans_lt (by norm_num)))).mp
    (by rw [hv, minkowskiForm_coordEquiv_self hy, hvw]; norm_num)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hsq
  rw [← hc, map_smul, smul_eq_mul, hv] at hvw
  rw [show c = 1 by linarith, one_smul] at hc
  exact (coordEquiv n).injective hc

/-- A vector `y` lies in `ℍⁿ` exactly when `[y, y] = 1` and `y` pairs positively with a given
point `x` of `ℍⁿ`. -/
theorem mem_hyperboloid_iff_lorentz_pos {n : ℕ} {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) : y ∈ hyperboloid n ↔ lorentz y y = 1 ∧ 0 < lorentz x y := by
  refine ⟨fun hy ↦ ⟨(mem_hyperboloid.mp hy).1, zero_lt_one.trans_le (one_le_lorentz hx hy)⟩,
    fun ⟨hy, hxy⟩ ↦ mem_hyperboloid.mpr ⟨hy, ?_⟩⟩
  -- otherwise `-y` lies in `ℍⁿ` and `[x, -y] < 0`
  by_contra! h
  have hs : 0 ≤ ∑ i : Fin n, y i.succ * y i.succ :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i.succ)
  have hne : y 0 ≠ 0 := fun hy0 ↦ by
    have := hy
    rw [lorentz_def, hy0, zero_mul, zero_sub] at this
    linarith
  have hneg : -y ∈ hyperboloid n :=
    mem_hyperboloid.mpr ⟨by simp [hy], by simpa using lt_of_le_of_ne h hne⟩
  linarith [one_le_lorentz hx hneg, lorentz_neg_right x y, hxy]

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

/-- The distance to the base point is `d(x, o) = arcosh x₀`. -/
@[simp]
theorem hyperbolicDist_basePoint_right {n : ℕ} (x : Fin (n + 1) → ℝ) :
    hyperbolicDist x (basePoint n) = Real.arcosh (x 0) := by
  rw [hyperbolicDist_def, lorentz_basePoint_right]

/-- The distance between points of `ℍⁿ` is nonnegative. -/
theorem hyperbolicDist_nonneg {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : 0 ≤ hyperbolicDist x y := by
  rw [hyperbolicDist_def]
  exact Real.arcosh_nonneg (one_le_lorentz hx hy)

/-- The distance between points of `ℍⁿ` vanishes only at `x = y`. -/
theorem hyperbolicDist_eq_zero_iff {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : hyperbolicDist x y = 0 ↔ x = y := by
  rw [hyperbolicDist_def, Real.arcosh_eq_zero_iff (one_le_lorentz hx hy), lorentz_eq_one_iff hx hy]

/-- The distance from a point of `ℍⁿ` to itself vanishes. -/
@[simp]
theorem hyperbolicDist_self {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    hyperbolicDist x x = 0 :=
  (hyperbolicDist_eq_zero_iff hx hx).mpr rfl

/-! ### The group `SO₀(n, 1)` -/

/-- The group `SO₀(n, 1)`: the matrices of determinant one that preserve the Lorentz form and
map `ℍⁿ` onto itself, that is, the isometry group of `lorentzBilin n` pulled back to
`SL(n + 1, ℝ)`, intersected with the stabilizer of `ℍⁿ`. -/
noncomputable def lorentzGroup (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ) :=
  (lorentzBilin n).isometryGroup.comap Matrix.SpecialLinearGroup.toLin' ⊓
    MulAction.stabilizer _ (hyperboloid n)

/-- Membership in `SO₀(n, 1)`. -/
theorem mem_lorentzGroup_iff {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ} :
    g ∈ lorentzGroup n ↔ (∀ x y, lorentz (g.val *ᵥ x) (g.val *ᵥ y) = lorentz x y) ∧
      (fun x => g.val *ᵥ x) '' hyperboloid n = hyperboloid n := by
  simp [lorentzGroup, Matrix.SpecialLinearGroup.toLin'_apply, MulAction.mem_stabilizer_iff,
    ← Set.image_smul, Matrix.SpecialLinearGroup.smul_def]

/-- A form-preserving matrix that maps `o` into `ℍⁿ` maps `ℍⁿ` into itself. -/
private theorem smul_mem_hyperboloid_of_lorentz {n : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ}
    (hg : ∀ x y : Fin (n + 1) → ℝ, lorentz (g • x) (g • y) = lorentz x y)
    (ho : g • basePoint n ∈ hyperboloid n)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) : g • x ∈ hyperboloid n := by
  rw [mem_hyperboloid_iff_lorentz_pos ho, hg, hg, lorentz_basePoint_left]
  exact ⟨(mem_hyperboloid.mp hx).1, (mem_hyperboloid.mp hx).2⟩

/-- **A membership criterion for `SO₀(n, 1)`**: a matrix of determinant one that preserves the
Lorentz form belongs to `SO₀(n, 1)` as soon as it maps `o` to a vector of positive time
coordinate. -/
theorem mem_lorentzGroup_of_lorentz_mulVec {n : ℕ}
    {g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ}
    (hg : ∀ x y, lorentz (g.val *ᵥ x) (g.val *ᵥ y) = lorentz x y)
    (ho : 0 < (g.val *ᵥ basePoint n) 0) : g ∈ lorentzGroup n := by
  -- the action `g • x` and `toLin' g x` are both `g.val *ᵥ x`
  have hgs : ∀ x y : Fin (n + 1) → ℝ, lorentz (g • x) (g • y) = lorentz x y := by
    simpa only [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec] using hg
  have hI : g ∈ (lorentzBilin n).isometryGroup.comap Matrix.SpecialLinearGroup.toLin' :=
    Subgroup.mem_comap.mpr (LinearMap.mem_isometryGroup_iff.mpr fun x y ↦ by
      simpa only [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply,
        lorentzBilin_apply] using hg x y)
  have hg' : ∀ x y : Fin (n + 1) → ℝ, lorentz (g⁻¹ • x) (g⁻¹ • y) = lorentz x y := fun x y ↦ by
    simpa only [Matrix.SpecialLinearGroup.toLin'_apply, Matrix.toLin'_apply, lorentzBilin_apply,
      Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec] using
      LinearMap.mem_isometryGroup_iff.mp (Subgroup.mem_comap.mp (inv_mem hI)) x y
  have hgo : g • basePoint n ∈ hyperboloid n := by
    rw [mem_hyperboloid_iff_lorentz_pos (basePoint_mem_hyperboloid n), hgs]
    exact ⟨(mem_hyperboloid.mp (basePoint_mem_hyperboloid n)).1,
      (lorentz_basePoint_left _).symm ▸ ho⟩
  -- `g⁻¹ o` pairs with `o` as `o` pairs with `g o`
  have hgo' : g⁻¹ • basePoint n ∈ hyperboloid n := by
    rw [mem_hyperboloid_iff_lorentz_pos (basePoint_mem_hyperboloid n)]
    refine ⟨(hg' _ _).trans (mem_hyperboloid.mp (basePoint_mem_hyperboloid n)).1, ?_⟩
    rw [← hgs, smul_inv_smul, lorentz_basePoint_right]
    exact ho
  refine Subgroup.mem_inf.mpr ⟨hI, MulAction.mem_stabilizer_iff.mpr (Set.ext fun x ↦ ?_)⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  refine ⟨fun hx ↦ ?_, smul_mem_hyperboloid_of_lorentz hg' hgo'⟩
  rw [← smul_inv_smul g x]
  exact smul_mem_hyperboloid_of_lorentz hgs hgo hx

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

/-- The action of `SO₀(n, 1)` on vectors is matrix multiplication. -/
theorem lorentzGroup_smul_eq_mulVec {n : ℕ} (g : lorentzGroup n) (x : Fin (n + 1) → ℝ) :
    g • x = (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x := by
  rw [Subgroup.smul_def, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec]

/-- Elements of `SO₀(n, 1)` preserve the Lorentz form, for the action `g • x`. -/
@[simp]
theorem lorentz_smul {n : ℕ} (g : lorentzGroup n) (x y : Fin (n + 1) → ℝ) :
    lorentz (g • x) (g • y) = lorentz x y := by
  rw [lorentzGroup_smul_eq_mulVec, lorentzGroup_smul_eq_mulVec, lorentz_mulVec]

/-- `SO₀(n, 1)` acts on `ℍⁿ` by matrix multiplication. -/
noncomputable instance (n : ℕ) : MulAction (lorentzGroup n) (hyperboloid n) where
  smul g x := ⟨g • (x : Fin (n + 1) → ℝ), mulVec_mem_hyperboloid g x.property⟩
  one_smul x := Subtype.ext (one_smul _ (x : Fin (n + 1) → ℝ))
  mul_smul g h x := Subtype.ext (mul_smul g h (x : Fin (n + 1) → ℝ))

/-- The action of `SO₀(n, 1)` on `ℍⁿ` in coordinates. -/
@[simp]
theorem coe_smul_hyperboloid {n : ℕ} (g : lorentzGroup n) (x : hyperboloid n) :
    ((g • x : hyperboloid n) : Fin (n + 1) → ℝ) =
      (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x :=
  -- the action on `ℍⁿ` is defined as the action `g • ↑x` on vectors
  lorentzGroup_smul_eq_mulVec g x

/-- The maximal compact subgroup `K ≅ SO(n)` of `SO₀(n, 1)`, the stabilizer of `o`. -/
noncomputable def rotationSubgroup (n : ℕ) : Subgroup (lorentzGroup n) :=
  MulAction.stabilizer (lorentzGroup n) (basePoint n)

/-- Membership in the rotation subgroup: fixing the base point. -/
theorem mem_rotationSubgroup_iff {n : ℕ} {g : lorentzGroup n} :
    g ∈ rotationSubgroup n ↔
      (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n = basePoint n :=
  MulAction.mem_stabilizer_iff

/-- `K` is the stabilizer of the base point for the action of `SO₀(n, 1)` on `ℍⁿ`. -/
theorem rotationSubgroup_eq_stabilizer (n : ℕ) :
    rotationSubgroup n =
      MulAction.stabilizer (lorentzGroup n) (⟨basePoint n, basePoint_mem_hyperboloid n⟩ :
        hyperboloid n) := by
  ext g
  simp [mem_rotationSubgroup_iff, MulAction.mem_stabilizer_iff, Subtype.ext_iff]

/-- The orbit map `g ↦ g o`. -/
def orbitMap (n : ℕ) (g : lorentzGroup n) : Fin (n + 1) → ℝ :=
  (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n

/-- The defining formula of `orbitMap`. -/
theorem orbitMap_def (n : ℕ) (g : lorentzGroup n) :
    orbitMap n g = (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n := by
  rw [orbitMap]

/-- The orbit map is the action on the base point. -/
theorem orbitMap_eq_smul (n : ℕ) (g : lorentzGroup n) : orbitMap n g = g • basePoint n := by
  rw [orbitMap_def, lorentzGroup_smul_eq_mulVec]

/-- The orbit map sends the identity to the base point. -/
@[simp]
theorem orbitMap_one (n : ℕ) : orbitMap n 1 = basePoint n := by
  rw [orbitMap_eq_smul, one_smul]

/-- The orbit map takes values in `ℍⁿ`. -/
@[simp]
theorem orbitMap_mem_hyperboloid (n : ℕ) (g : lorentzGroup n) : orbitMap n g ∈ hyperboloid n :=
  mulVec_mem_hyperboloid g (basePoint_mem_hyperboloid n)

/-- The orbit map is equivariant: `(g h) o = g (h o)`. -/
theorem orbitMap_mul (n : ℕ) (g h : lorentzGroup n) :
    orbitMap n (g * h) = (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ orbitMap n h := by
  rw [orbitMap_eq_smul, orbitMap_eq_smul, mul_smul, lorentzGroup_smul_eq_mulVec]

/-- The fibers of the orbit map are the left cosets of the rotation subgroup. -/
theorem orbitMap_eq_orbitMap_iff {n : ℕ} {g h : lorentzGroup n} :
    orbitMap n g = orbitMap n h ↔ g⁻¹ * h ∈ rotationSubgroup n := by
  rw [rotationSubgroup, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, orbitMap_eq_smul,
    orbitMap_eq_smul, eq_comm]

/-! ### Transitivity -/

/-- **Transitivity**: every point of `ℍⁿ` is `g o` for some `g ∈ SO₀(n, 1)`. The element is the
product of the Lorentz reflections in `o + x` and in `o`. -/
theorem exists_orbitMap_eq (n : ℕ) {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    ∃ g : lorentzGroup n, orbitMap n g = x := by
  set o := basePoint n
  set Q := (lorentzBilin n).toQuadraticMap
  have hQ (v : Fin (n + 1) → ℝ) : Q v = lorentz v v := by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, lorentzBilin_apply]
  have hoo : lorentz o o = 1 := (mem_hyperboloid.mp (basePoint_mem_hyperboloid n)).1
  have hxx : lorentz x x = 1 := (mem_hyperboloid.mp hx).1
  -- `[o + x, o + x] = 2 (1 + x₀) ≠ 0` and `[o, o] = 1`
  have hu : Q (o + x) ≠ 0 := by
    rw [hQ, lorentz_add_left, lorentz_add_right, lorentz_add_right, hoo, hxx,
      lorentz_basePoint_left, lorentz_basePoint_right]
    linarith [(mem_hyperboloid.mp hx).2]
  have ho : Q o ≠ 0 := by rw [hQ, hoo]; exact one_ne_zero
  let _ := invertibleOfNonzero hu
  let _ := invertibleOfNonzero ho
  -- the product `f` of the reflections in `o + x` and in `o`, of determinant one
  obtain ⟨f, hf, hfo⟩ : ∃ f ∈ QuadraticMap.specialOrthogonalGroup Q, f o = x := by
    refine ⟨_, (QuadraticMap.reflectionPairSpecialOrthogonal Q (o + x) o).property, ?_⟩
    -- `f` maps `o` to `x`, since `[o, o] = [x, x]`
    rw [QuadraticMap.reflectionPairSpecialOrthogonal_apply,
      TauCeti.QuadraticMap.reflection_apply_self, map_neg,
      TauCeti.QuadraticMap.reflection_add_apply_eq_neg_of_map_eq Q o x (by rw [hQ, hQ, hoo, hxx]),
      neg_neg]
  obtain ⟨hfQ, hdet⟩ := QuadraticMap.mem_specialOrthogonalGroup_iff.mp hf
  -- `f` as a matrix of determinant one
  obtain ⟨A, hA⟩ : ∃ A : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ, ∀ v, A.val *ᵥ v = f v :=
    ⟨⟨LinearMap.toMatrix' f, by rw [LinearMap.det_toMatrix', ← LinearEquiv.coe_det, hdet,
      Units.val_one]⟩, fun v ↦ LinearMap.toMatrix'_mulVec _ v⟩
  -- `f` preserves the polar form `2 [·, ·]`, hence the Lorentz form
  have hAl (v w : Fin (n + 1) → ℝ) : lorentz (A.val *ᵥ v) (A.val *ᵥ w) = lorentz v w := by
    have h := TauCeti.QuadraticMap.polar_apply_of_mem_orthogonalGroup hfQ v w
    simp only [Q, LinearMap.BilinMap.polar_toQuadraticMap, lorentzBilin_apply] at h
    rw [hA, hA]
    linarith [lorentz_comm v w, lorentz_comm (f v) (f w)]
  have hx0 : 0 < (A.val *ᵥ o) 0 := by rw [hA, hfo]; exact (mem_hyperboloid.mp hx).2
  exact ⟨⟨A, mem_lorentzGroup_of_lorentz_mulVec hAl hx0⟩, (hA o).trans hfo⟩

/-- `SO₀(n, 1)` acts transitively on `ℍⁿ`: every point is in the orbit of the base point. -/
instance (n : ℕ) : MulAction.IsPretransitive (lorentzGroup n) (hyperboloid n) :=
  MulAction.IsPretransitive.of_orbit (x₀ := ⟨basePoint n, basePoint_mem_hyperboloid n⟩) fun x ↦ by
    obtain ⟨g, hg⟩ := exists_orbitMap_eq n x.property
    exact ⟨g, Subtype.ext (by rw [coe_smul_hyperboloid, ← orbitMap_def, hg])⟩

/-- **Invariance of the distance**: `d(g x, g y) = d(x, y)` for `g ∈ SO₀(n, 1)`. -/
@[simp]
theorem hyperbolicDist_mulVec (n : ℕ) (g : lorentzGroup n) (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x)
      ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ y) = hyperbolicDist x y := by
  rw [hyperbolicDist_def, hyperbolicDist_def, lorentz_mulVec]

/-- **Invariance of the distance** for the action `g • x`: `d(g x, g y) = d(x, y)`. -/
@[simp]
theorem hyperbolicDist_smul (n : ℕ) (g : lorentzGroup n) (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist (g • x) (g • y) = hyperbolicDist x y := by
  rw [hyperbolicDist_def, hyperbolicDist_def, lorentz_smul]

/-! ### Comparison with `TauCeti.hyperboloid` -/

/-- The identification of `ℍⁿ ⊆ Fin (n + 1) → ℝ` with
`TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) ⊆ ℝ × EuclideanSpace ℝ (Fin n)` by
`x ↦ (x₀, (x₁, …, xₙ))`, the restriction of `coordEquiv n`. -/
noncomputable def hyperboloidEquiv (n : ℕ) :
    hyperboloid n ≃ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) :=
  (coordEquiv n).toEquiv.subtypeEquiv fun _ ↦ Iff.rfl

/-- The coordinates of `hyperboloidEquiv`. -/
@[simp]
theorem hyperboloidEquiv_apply {n : ℕ} (x : hyperboloid n) :
    (hyperboloidEquiv n x : ℝ × EuclideanSpace ℝ (Fin n)) =
      ((x : Fin (n + 1) → ℝ) 0, WithLp.toLp 2 fun i ↦ (x : Fin (n + 1) → ℝ) i.succ) :=
  (rfl)

/-- The inverse of `hyperboloidEquiv` in coordinates. -/
@[simp]
theorem hyperboloidEquiv_symm_apply {n : ℕ} (v : TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))) :
    ((hyperboloidEquiv n).symm v : Fin (n + 1) → ℝ) =
      Fin.cons (v : ℝ × EuclideanSpace ℝ (Fin n)).1 (v : ℝ × EuclideanSpace ℝ (Fin n)).2.ofLp :=
  (rfl)

end TauCeti.RealHyperbolic
