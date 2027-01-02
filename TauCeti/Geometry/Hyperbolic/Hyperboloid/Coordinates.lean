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
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Form
import TauCeti.Analysis.Normed.Module.Normalize
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.SesquilinearForm
import TauCeti.LinearAlgebra.QuadraticForm.CartanDieudonne.SpecialOrthogonal
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar.Basic

/-!
# Real hyperbolic space in coordinates and the group `SO₀(n, 1)`

Real hyperbolic space `ℍⁿ` is the upper sheet of `[x, x] = 1` in `Fin (n + 1) → ℝ`, where
`[x, y] = x₀ y₀ - x₁ y₁ - ⋯ - xₙ yₙ` is the Lorentz form, with index `0` the time coordinate
(Wawrzyńczyk, *Group Representations and Special Functions*, §11.2 (11.2.2)–(11.2.5),
pp. 394–395). The group `SO₀(n, 1)` is the subgroup of `SL(n + 1, ℝ)` of the
matrices that preserve the Lorentz form and map `ℍⁿ` onto itself; its rotation subgroup
`K` is the stabilizer of the base point `o = e₀`; and `d(x, y) = arcosh [x, y]` is the
hyperbolic distance for `x, y ∈ ℍⁿ`.

The form and hyperboloid are transported from the coordinate-free objects on
`ℝ × EuclideanSpace ℝ (Fin n)` along the coordinates `x ↦ (x₀, (x₁, …, xₙ))`
(`TauCeti.RealHyperbolic.coordEquiv`): the Lorentz form is the negative of `TauCeti.minkowskiForm`,
and `ℍⁿ` is the preimage of
`TauCeti.hyperboloid`, to which `TauCeti.RealHyperbolic.hyperboloidEquiv` identifies it.
`SO₀(n, 1)` is the intersection of the isometry group of the Lorentz form with the stabilizer of
`ℍⁿ`, and it acts on `ℍⁿ`. The distance formula and matrix group are constructed from
this transported form and hyperboloid.

## Main definitions and results

* `TauCeti.RealHyperbolic.lorentz`, `hyperboloid`, `basePoint`, `hyperbolicDist`: the Lorentz form,
  `ℍⁿ`, `o` and `d`.
* `TauCeti.RealHyperbolic.lorentzMatrix n`: the matrix `J = diag(1, -1, …, -1)` of the Lorentz
  form, `[x, y] = xᵀ J y`; `forall_lorentz_mulVec_eq_iff`: a matrix `M` preserves the form exactly
  when `Mᵀ J M = J`.
* `TauCeti.RealHyperbolic.lorentzGroup n`: the group `SO₀(n, 1)`, with the membership criterion
  `mem_lorentzGroup_of_lorentz_mulVec` (form preservation and `(g o)₀ > 0`) and its action on
  `hyperboloid n`.
* `TauCeti.RealHyperbolic.rotationSubgroup n`, `orbitMap n`: `K` and the orbit map `g ↦ g o`;
  `rotationSubgroup_eq_stabilizer`: `K` is the stabilizer of `o` for the action on `ℍⁿ`;
  `mem_rotationSubgroup_iff_forall_orbitMap_succ_eq_zero`: `g ∈ K` exactly when the spatial
  coordinates of `g o` vanish.
* `TauCeti.RealHyperbolic.exists_orbitMap_eq`: `SO₀(n, 1)` acts transitively on `ℍⁿ`, registered
  as a `MulAction.IsPretransitive` instance.
* `TauCeti.RealHyperbolic.hyperbolicDist_mulVec`, `hyperbolicDist_smul`: `d(gx, gy) = d(x, y)`.
* `TauCeti.RealHyperbolic.one_le_lorentz`, `lorentz_eq_one_iff`: `[x, y] ≥ 1` on `ℍⁿ`, with
  equality only at `x = y`; `one_le_apply_zero`: `x₀ ≥ 1` on `ℍⁿ`.
* `TauCeti.RealHyperbolic.exists_eq_cons_cosh_arcosh_sinh_arcosh_smul`: polar coordinates
  `x = (cosh t, sinh t • u)` on `ℍⁿ`, `n ≠ 0`, with `t = arcosh x₀` and `u` in the unit sphere.
* `TauCeti.RealHyperbolic.hyperboloidEquiv`: `ℍⁿ ≃ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))`.
* The global chart `hyperboloidChart` sends `y` to `(√(1 + |y|²), y)`. It is a closed embedding
  with range `ℍⁿ` (`isClosedEmbedding_hyperboloidChart`, `range_hyperboloidChart`).
* The set `futureCone` is characterized by `mem_futureCone` and invariant under `SO₀(n, 1)`
  (`preimage_mulVec_futureCone`). The chart and cone support the construction of invariant volume.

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

/-- The Lorentz form of `(s, p)` and `(t, q)` is `s t - ⟪p, q⟫`. -/
@[simp] theorem lorentz_cons_cons {n : ℕ} (s t : ℝ) (p q : EuclideanSpace ℝ (Fin n)) :
    lorentz (Fin.cons s p.ofLp) (Fin.cons t q.ofLp) = s * t - ⟪p, q⟫ := by
  simpa using lorentz_eq_fst_mul_fst_sub_inner ((coordEquiv n).symm (s, p))
    ((coordEquiv n).symm (t, q))

/-- The defining formula of `lorentz`. -/
theorem lorentz_def {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x y = x 0 * y 0 - ∑ i : Fin n, x i.succ * y i.succ := by
  simp [lorentz_eq_fst_mul_fst_sub_inner, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    mul_comm]

/-- The Lorentz pairing of continuous vector-valued functions is continuous. -/
@[fun_prop]
theorem _root_.Continuous.lorentz {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f g : α → Fin (n + 1) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a ↦ TauCeti.RealHyperbolic.lorentz (f a) (g a) := by
  simp only [lorentz_def]
  fun_prop

/-- The Lorentz form is symmetric. -/
theorem lorentz_comm {n : ℕ} (x y : Fin (n + 1) → ℝ) : lorentz x y = lorentz y x := by
  rw [lorentz_eq_fst_mul_fst_sub_inner, lorentz_eq_fst_mul_fst_sub_inner, real_inner_comm,
    mul_comm]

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
    lorentz x x = minkowskiNormSq (coordEquiv n x) := by
  rw [lorentz, minkowskiForm_apply_self, minkowskiNormSq_def]
  ring

/-! ### The matrix of the Lorentz form -/

/-- The matrix `J = diag(1, -1, …, -1)` of the Lorentz form. -/
def lorentzMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  diagonal (Fin.cons 1 fun _ ↦ -1)

/-- The defining formula of `lorentzMatrix`. -/
theorem lorentzMatrix_def (n : ℕ) :
    lorentzMatrix n = diagonal (Fin.cons 1 fun _ ↦ -1) := by
  rw [lorentzMatrix]

/-- `J = diag(1, -1)` in blocks of sizes `1` and `n`. -/
theorem lorentzMatrix_eq_cornerBlockSucc (n : ℕ) : lorentzMatrix n = cornerBlockSucc 1 (-1) := by
  rw [lorentzMatrix_def, ← cornerBlockSucc_diagonal, ← diagonal_one, diagonal_neg]

/-- `J` fixes the time coordinate and changes the sign of the spatial coordinates. -/
@[simp]
theorem lorentzMatrix_mulVec_cons {n : ℕ} (a : ℝ) (v : Fin n → ℝ) :
    lorentzMatrix n *ᵥ Fin.cons a v = Fin.cons a (-v) := by
  rw [lorentzMatrix_eq_cornerBlockSucc, cornerBlockSucc_mulVec_cons, one_mul, neg_mulVec,
    one_mulVec]

/-- `J` is symmetric. -/
@[simp]
theorem transpose_lorentzMatrix (n : ℕ) : (lorentzMatrix n)ᵀ = lorentzMatrix n := by
  rw [lorentzMatrix_def, diagonal_transpose]

/-- `J² = 1`. -/
@[simp]
theorem lorentzMatrix_mul_self (n : ℕ) : lorentzMatrix n * lorentzMatrix n = 1 := by
  simp [lorentzMatrix_eq_cornerBlockSucc]

/-- `J` is the matrix of the Lorentz form: `[x, y] = xᵀ J y`. -/
theorem lorentz_eq_dotProduct_lorentzMatrix_mulVec {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    lorentz x y = x ⬝ᵥ lorentzMatrix n *ᵥ y := by
  rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, lorentzMatrix_mulVec_cons]
  simp only [lorentz_def, Fin.cons_zero, Fin.cons_succ]
  simp only [← vecCons.eq_def, cons_dotProduct_cons, dotProduct_neg, sub_eq_add_neg]
  simp only [dotProduct, Fin.tail]

/-- A matrix `M` preserves the Lorentz form exactly when `Mᵀ J M = J`. -/
theorem forall_lorentz_mulVec_eq_iff {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    (∀ x y, lorentz (M *ᵥ x) (M *ᵥ y) = lorentz x y) ↔
      Mᵀ * lorentzMatrix n * M = lorentzMatrix n := by
  simpa [lorentz_eq_dotProduct_lorentzMatrix_mulVec] using
    (transpose_map_mul_mul_eq_self_iff (σ := RingHom.id ℝ) (Q := lorentzMatrix n) (g := M)).symm

/-- `diag(1, A)` preserves the Lorentz form exactly when `A` is orthogonal. -/
theorem forall_lorentz_cornerBlockSucc_mulVec_eq_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (∀ x y, lorentz (cornerBlockSucc 1 A *ᵥ x) (cornerBlockSucc 1 A *ᵥ y) = lorentz x y) ↔
      A ∈ orthogonalGroup (Fin n) ℝ := by
  have hA : star A = Aᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [forall_lorentz_mulVec_eq_iff, ← conjTranspose_eq_transpose_of_trivial,
    ← star_eq_conjTranspose, lorentzMatrix_eq_cornerBlockSucc, mem_orthogonalGroup_iff']
  simp [hA]

/-! ### The hyperboloid and the base point -/

/-- The hyperboloid model `ℍⁿ = {x | [x, x] = 1, x₀ > 0}`: the preimage of
`TauCeti.hyperboloid` under the coordinates `coordEquiv n`. -/
noncomputable def hyperboloid (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  coordEquiv n ⁻¹' TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))

/-- `ℍⁿ` is `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))` in the coordinates
`x ↦ (x₀, (x₁, …, xₙ))`. -/
theorem mem_hyperboloid_iff_coordEquiv_mem {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ hyperboloid n ↔ coordEquiv n x ∈ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) := by
  rw [hyperboloid, Set.mem_preimage]

/-- Membership in `ℍⁿ`. -/
theorem mem_hyperboloid {n : ℕ} {x : Fin (n + 1) → ℝ} :
    x ∈ hyperboloid n ↔ lorentz x x = 1 ∧ 0 < x 0 := by
  rw [mem_hyperboloid_iff_coordEquiv_mem, TauCeti.mem_hyperboloid,
    ← lorentz_self_eq_minkowskiNormSq, and_comm, coordEquiv_apply]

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

/-- The base point in terms of time and space: `o = (1, 0)`. -/
theorem basePoint_eq_cons (n : ℕ) : basePoint n = Fin.cons 1 0 := by
  ext i
  cases i using Fin.cases <;> simp

/-- The first spatial coordinate of the base point vanishes. -/
@[simp]
theorem basePoint_one (n : ℕ) : basePoint (n + 1) 1 = 0 := by
  rw [← Fin.succ_zero_eq_one, basePoint_succ]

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

/-- Points of `ℍⁿ` satisfy `[x, y] ≥ 1` (reverse Cauchy–Schwarz inequality). -/
theorem one_le_lorentz {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : 1 ≤ lorentz x y := by
  rw [lorentz]
  exact Hyperboloid.one_le_neg_minkowskiForm (mem_hyperboloid_iff_coordEquiv_mem.mp hx)
    (mem_hyperboloid_iff_coordEquiv_mem.mp hy)

/-- The time coordinate of a point of `ℍⁿ` is at least `1`. -/
theorem one_le_apply_zero {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) : 1 ≤ x 0 := by
  simpa using one_le_lorentz (basePoint_mem_hyperboloid n) hx

/-- **Polar coordinates on `ℍⁿ`**, `n ≠ 0`: a point `x` is `(cosh t, sinh t • u)` with
`t = arcosh x₀`, its distance from the base point, and `u` in the unit sphere of `ℝⁿ`. -/
theorem exists_eq_cons_cosh_arcosh_sinh_arcosh_smul {n : ℕ} (hn : n ≠ 0) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      x = Fin.cons (Real.cosh (Real.arcosh (x 0)))
        (Real.sinh (Real.arcosh (x 0)) • (u : EuclideanSpace ℝ (Fin n))).ofLp := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨e, he⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) zero_le_one
  have h1 := one_le_apply_zero hx
  have hnorm : ‖(coordEquiv n x).2‖ = Real.sinh (Real.arcosh (x 0)) := by
    have h := (mem_hyperboloid.mp hx).1
    rw [lorentz_eq_fst_mul_fst_sub_inner, real_inner_self_eq_norm_sq, coordEquiv_apply] at h
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr (Real.arcosh_nonneg h1)),
      Real.sinh_sq, Real.cosh_arcosh h1, coordEquiv_apply]
    linarith
  refine ⟨sphereDirection ⟨e, mem_sphere_zero_iff_norm.mpr he⟩ (coordEquiv n x).2, ?_⟩
  rw [← hnorm, norm_smul_sphereDirection, Real.cosh_arcosh h1]
  simpa only [coordEquiv_symm_apply, coordEquiv_apply] using
    ((coordEquiv n).symm_apply_apply x).symm

/-- On `ℍⁿ`, `[x, y] = 1` exactly when `x = y`. -/
theorem lorentz_eq_one_iff {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n)
    (hy : y ∈ hyperboloid n) : lorentz x y = 1 ↔ x = y := by
  rw [lorentz, Hyperboloid.neg_minkowskiForm_eq_one_iff
    (mem_hyperboloid_iff_coordEquiv_mem.mp hx) (mem_hyperboloid_iff_coordEquiv_mem.mp hy),
    (coordEquiv n).injective.eq_iff]

/-- A vector `y` lies in `ℍⁿ` exactly when `[y, y] = 1` and `y` pairs positively with a given
point `x` of `ℍⁿ`. -/
theorem mem_hyperboloid_iff_lorentz_pos {n : ℕ} {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ hyperboloid n) : y ∈ hyperboloid n ↔ lorentz y y = 1 ∧ 0 < lorentz x y := by
  rw [mem_hyperboloid_iff_coordEquiv_mem, mem_hyperboloid_iff_neg_minkowskiForm_pos
    (TauCeti.hyperboloid_subset_futureCone (mem_hyperboloid_iff_coordEquiv_mem.mp hx)),
    lorentz_self_eq_minkowskiNormSq, lorentz]

/-- The ambient formula `d(x, y) = arcosh [x, y]`, interpreted as hyperbolic distance when
`x, y ∈ ℍⁿ`. -/
noncomputable def hyperbolicDist {n : ℕ} (x y : Fin (n + 1) → ℝ) : ℝ := Real.arcosh (lorentz x y)

/-- The defining formula of `hyperbolicDist`. -/
theorem hyperbolicDist_def {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist x y = Real.arcosh (lorentz x y) := by
  rw [hyperbolicDist]

/-- The ambient distance formula is symmetric. -/
theorem hyperbolicDist_comm {n : ℕ} (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist x y = hyperbolicDist y x := by
  rw [hyperbolicDist_def, hyperbolicDist_def, lorentz_comm]

/-- The ambient distance formula at the base point is `d(o, x) = arcosh x₀`. -/
@[simp]
theorem hyperbolicDist_basePoint_left {n : ℕ} (x : Fin (n + 1) → ℝ) :
    hyperbolicDist (basePoint n) x = Real.arcosh (x 0) := by
  rw [hyperbolicDist_def, lorentz_basePoint_left]

/-- The ambient distance formula at the base point is `d(x, o) = arcosh x₀`. -/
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
      simpa only [Matrix.SpecialLinearGroup.toLin'_apply, lorentzBilin_apply] using hg x y)
  have hg' : ∀ x y : Fin (n + 1) → ℝ, lorentz (g⁻¹ • x) (g⁻¹ • y) = lorentz x y := fun x y ↦ by
    simpa only [Matrix.SpecialLinearGroup.toLin'_apply, lorentzBilin_apply,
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

/-- The underlying invertible matrix of a Lorentz group element preserves the Lorentz matrix. -/
theorem toGL_mem_unitaryGroupOf {n : ℕ} (g : lorentzGroup n) :
    SpecialLinearGroup.toGL g.val ∈ unitaryGroupOf (lorentzMatrix n) := by
  rw [mem_unitaryGroupOf_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    SpecialLinearGroup.coe_GL_coe_matrix]
  exact forall_lorentz_mulVec_eq_iff.mp (lorentz_mulVec g)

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

/-- The rotation subgroup `K`, the stabilizer of the base point `o` in `SO₀(n, 1)`. -/
noncomputable def rotationSubgroup (n : ℕ) : Subgroup (lorentzGroup n) :=
  MulAction.stabilizer (lorentzGroup n) (basePoint n)

/-- Membership in the rotation subgroup: fixing the base point. -/
theorem mem_rotationSubgroup_iff {n : ℕ} {g : lorentzGroup n} :
    g ∈ rotationSubgroup n ↔
      (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ basePoint n = basePoint n := by
  rw [rotationSubgroup, MulAction.mem_stabilizer_iff, lorentzGroup_smul_eq_mulVec]

/-- An element of `K` is the block matrix `diag(1, A)` of its lower right block `A`. -/
theorem cornerBlockSucc_submatrix_of_mem_rotationSubgroup {n : ℕ} {g : lorentzGroup n}
    (hg : g ∈ rotationSubgroup n) :
    cornerBlockSucc 1 ((g : SpecialLinearGroup (Fin (n + 1)) ℝ).val.submatrix Fin.succ Fin.succ) =
      (g : SpecialLinearGroup (Fin (n + 1)) ℝ).val := by
  rw [mem_rotationSubgroup_iff, basePoint_def, mulVec_single_one_eq_single_one_iff] at hg
  apply Matrix.ext_fin_succ
  · simp [hg]
  · intro j
    simpa [lorentzMatrix_def, diagonal_mul, diagonal_apply_ne _ (Fin.succ_ne_zero j).symm,
      SpecialLinearGroup.coe_GL_coe_matrix] using
      (mul_val_apply_eq_apply_of_mem_unitaryGroupOf (toGL_mem_unitaryGroupOf g) hg j.succ).symm
  · simp [hg]
  · simp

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

/-- `K` consists of the `g` for which the spatial coordinates of `g o` vanish. -/
theorem mem_rotationSubgroup_iff_forall_orbitMap_succ_eq_zero {n : ℕ} {g : lorentzGroup n} :
    g ∈ rotationSubgroup n ↔ ∀ i : Fin n, orbitMap n g i.succ = 0 := by
  rw [mem_rotationSubgroup_iff, ← orbitMap_def]
  refine ⟨fun h i ↦ by rw [h, basePoint_succ], fun h ↦ ?_⟩
  have hg := orbitMap_mem_hyperboloid n g
  obtain ⟨h1, h0⟩ := mem_hyperboloid.mp hg
  simp only [lorentz_def, h, mul_zero, Finset.sum_const_zero, sub_zero] at h1
  refine ((lorentz_eq_one_iff (basePoint_mem_hyperboloid n) hg).mp ?_).symm
  rw [lorentz_basePoint_left]
  nlinarith

/-! ### Transitivity -/

/-- **Transitivity**: every point of `ℍⁿ` is `g o` for some `g ∈ SO₀(n, 1)`. -/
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
  have hfI : f ∈ (lorentzBilin n).isometryGroup :=
    TauCeti.QuadraticMap.orthogonalGroup_toQuadraticMap_eq_isometryGroup
      ((isUnit_of_invertible (2 : ℝ)).isSMulRegular ℝ) (B := lorentzBilin n)
      ⟨fun x y ↦ lorentz_comm x y⟩ ▸ hfQ
  have hAl (v w : Fin (n + 1) → ℝ) : lorentz (A.val *ᵥ v) (A.val *ᵥ w) = lorentz v w := by
    rw [hA, hA]
    exact LinearMap.mem_isometryGroup_iff.mp hfI v w
  have hx0 : 0 < (A.val *ᵥ o) 0 := by rw [hA, hfo]; exact (mem_hyperboloid.mp hx).2
  exact ⟨⟨A, mem_lorentzGroup_of_lorentz_mulVec hAl hx0⟩, (hA o).trans hfo⟩

/-- `SO₀(n, 1)` acts transitively on `ℍⁿ`: every point is in the orbit of the base point. -/
instance (n : ℕ) : MulAction.IsPretransitive (lorentzGroup n) (hyperboloid n) :=
  MulAction.IsPretransitive.of_orbit (x₀ := ⟨basePoint n, basePoint_mem_hyperboloid n⟩) fun x ↦ by
    obtain ⟨g, hg⟩ := exists_orbitMap_eq n x.property
    exact ⟨g, Subtype.ext (by rw [coe_smul_hyperboloid, ← orbitMap_def, hg])⟩

/-- **Invariance of the ambient distance formula**: `d(g x, g y) = d(x, y)` for `g ∈ SO₀(n, 1)`. -/
@[simp]
theorem hyperbolicDist_mulVec (n : ℕ) (g : lorentzGroup n) (x y : Fin (n + 1) → ℝ) :
    hyperbolicDist ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x)
      ((g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ y) = hyperbolicDist x y := by
  rw [hyperbolicDist_def, hyperbolicDist_def, lorentz_mulVec]

/-- **Invariance of the ambient distance formula** for the action: `d(g • x, g • y) = d(x, y)`. -/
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
  (coordEquiv n).toEquiv.subtypeEquiv fun _ ↦ mem_hyperboloid_iff_coordEquiv_mem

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

/-! ### The global chart and the future cone -/

open Function Topology

variable {n : ℕ}

/-- The chart `y ↦ (√(1 + |y|²), y)` of `ℍⁿ` over `ℝⁿ`: `TauCeti.Hyperboloid.parametrization` in
the coordinates `coordEquiv n`. -/
noncomputable def hyperboloidChart (n : ℕ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  (coordEquiv n).symm (Hyperboloid.parametrization (WithLp.toLp 2 y))

/-- The chart is `TauCeti.Hyperboloid.parametrization` in the coordinates `coordEquiv n`. -/
theorem coordEquiv_hyperboloidChart (y : Fin n → ℝ) :
    coordEquiv n (hyperboloidChart n y) = Hyperboloid.parametrization (WithLp.toLp 2 y) := by
  rw [hyperboloidChart, LinearEquiv.apply_symm_apply]

/-- The chart in coordinates. -/
theorem hyperboloidChart_def (n : ℕ) (y : Fin n → ℝ) :
    hyperboloidChart n y = Fin.cons (√(1 + ∑ i, y i ^ 2)) y := by
  rw [hyperboloidChart, Hyperboloid.coe_parametrization, coordEquiv_symm_apply,
    EuclideanSpace.real_norm_sq_eq]

/-- The time coordinate of the chart. -/
@[simp]
theorem hyperboloidChart_zero (y : Fin n → ℝ) :
    hyperboloidChart n y 0 = √(1 + ∑ i, y i ^ 2) := by
  rw [hyperboloidChart_def, Fin.cons_zero]

/-- The spatial coordinates of the chart. -/
@[simp]
theorem hyperboloidChart_succ (y : Fin n → ℝ) (i : Fin n) :
    hyperboloidChart n y i.succ = y i := by
  rw [hyperboloidChart_def, Fin.cons_succ]

/-- The chart takes values in `ℍⁿ`. -/
@[simp]
theorem hyperboloidChart_mem_hyperboloid (y : Fin n → ℝ) :
    hyperboloidChart n y ∈ hyperboloid n := by
  rw [mem_hyperboloid_iff_coordEquiv_mem, coordEquiv_hyperboloidChart]
  exact Subtype.property _

/-- A point of `ℍⁿ` is the value of the chart at its spatial coordinates. -/
@[simp]
theorem hyperboloidChart_comp_succ {x : Fin (n + 1) → ℝ} (hx : x ∈ hyperboloid n) :
    hyperboloidChart n (fun i ↦ x i.succ) = x := by
  refine (coordEquiv n).injective ?_
  rw [coordEquiv_hyperboloidChart]
  simpa only [Hyperboloid.parametrization_symm_apply, coordEquiv_apply] using
    congrArg Subtype.val (Hyperboloid.parametrization.apply_symm_apply
      ⟨coordEquiv n x, mem_hyperboloid_iff_coordEquiv_mem.1 hx⟩)

/-- The range of the chart is `ℍⁿ`. -/
@[simp]
theorem range_hyperboloidChart (n : ℕ) : range (hyperboloidChart n) = hyperboloid n :=
  Subset.antisymm (range_subset_iff.2 hyperboloidChart_mem_hyperboloid)
    fun _ hx ↦ ⟨_, hyperboloidChart_comp_succ hx⟩

/-- The chart is continuous. -/
@[fun_prop]
theorem continuous_hyperboloidChart (n : ℕ) : Continuous (hyperboloidChart n) := by
  rw [funext (hyperboloidChart_def n)]
  exact Continuous.finCons (by fun_prop) continuous_id

/-- The chart is a closed embedding of `ℝⁿ` into `ℝⁿ⁺¹`. -/
theorem isClosedEmbedding_hyperboloidChart (n : ℕ) : IsClosedEmbedding (hyperboloidChart n) :=
  LeftInverse.isClosedEmbedding (f := fun x i ↦ x i.succ) (fun y ↦ by simp) (by fun_prop)
    (continuous_hyperboloidChart n)

/-- The open future cone `TauCeti.futureCone` in the coordinates `coordEquiv n`. -/
noncomputable def futureCone (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  coordEquiv n ⁻¹' TauCeti.futureCone (EuclideanSpace ℝ (Fin n))

/-- Coordinate cone membership is membership in the future cone under `coordEquiv`. -/
theorem mem_futureCone_iff_coordEquiv_mem {x : Fin (n + 1) → ℝ} :
    x ∈ futureCone n ↔ coordEquiv n x ∈ TauCeti.futureCone (EuclideanSpace ℝ (Fin n)) := by
  rw [futureCone, mem_preimage]

/-- A point lies in the future cone iff its spatial norm is less than its time coordinate. -/
@[simp]
theorem mem_futureCone {x : Fin (n + 1) → ℝ} :
    x ∈ futureCone n ↔ √(∑ i : Fin n, x i.succ ^ 2) < x 0 := by
  simp only [mem_futureCone_iff_coordEquiv_mem, TauCeti.mem_futureCone, coordEquiv_apply,
    EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs]

/-- The hyperboloid lies in the open future cone. -/
theorem hyperboloid_subset_futureCone (n : ℕ) : hyperboloid n ⊆ futureCone n :=
  fun _ hx ↦ mem_futureCone_iff_coordEquiv_mem.2
    (TauCeti.hyperboloid_subset_futureCone (mem_hyperboloid_iff_coordEquiv_mem.1 hx))

/-- The future cone is open in the ambient coordinate space. -/
theorem isOpen_futureCone (n : ℕ) : IsOpen (futureCone n) := by
  rw [show futureCone n = {x | √(∑ i : Fin n, x i.succ ^ 2) < x 0} from
    Set.ext fun _ ↦ mem_futureCone]
  exact isOpen_lt (by fun_prop) (by fun_prop)

/-- `SO₀(n, 1)` maps the future cone into itself. -/
theorem mulVec_mem_futureCone (g : lorentzGroup n) {x : Fin (n + 1) → ℝ} (hx : x ∈ futureCone n) :
    (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x ∈ futureCone n := by
  rw [mem_futureCone_iff_coordEquiv_mem] at hx ⊢
  let L := (coordEquiv n).toLinearMap ∘ₗ g.val.val.mulVecLin ∘ₗ (coordEquiv n).symm.toLinearMap
  have hL : MapsTo L (TauCeti.hyperboloid _) (TauCeti.hyperboloid _) := by
    intro v hv
    apply mem_hyperboloid_iff_coordEquiv_mem.1
    apply mulVec_mem_hyperboloid g
    rwa [mem_hyperboloid_iff_coordEquiv_mem, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  simpa only [L, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
    Matrix.mulVecLin_apply] using L.mapsTo_futureCone_of_mapsTo_hyperboloid hL hx

/-- The preimage of the future cone under an element of `SO₀(n, 1)` is the cone itself. -/
@[simp] theorem preimage_mulVec_futureCone (g : lorentzGroup n) :
    (fun x ↦ (g : Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x) ⁻¹' futureCone n =
      futureCone n := by
  refine Subset.antisymm (fun x hx ↦ ?_) fun _ ↦ mulVec_mem_futureCone g
  have h := mulVec_mem_futureCone g⁻¹ (mem_preimage.1 hx)
  rwa [← lorentzGroup_smul_eq_mulVec, ← lorentzGroup_smul_eq_mulVec, inv_smul_smul] at h

end TauCeti.RealHyperbolic
