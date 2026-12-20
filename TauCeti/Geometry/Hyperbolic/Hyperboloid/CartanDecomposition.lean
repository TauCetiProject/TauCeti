/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Boost
public import TauCeti.LinearAlgebra.Matrix.CornerBlockSucc
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares
import TauCeti.Topology.Algebra.Matrix.CornerBlock
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The Cartan decomposition of `SO₀(n, 1)`

Let `G = SO₀(n, 1)`, with its rotation subgroup `K`, the stabilizer of the base point `o = e₀`,
and the boosts `a_t`. The matrices in `K` are the block matrices `diag(1, A)` with `A ∈ SO(n)`, so
`K` is isomorphic to `SO(n)` and compact. The Cartan involution `θ(g) = (g⁻¹)ᵀ = J g J`, where
`J = diag(1, -1, …, -1)` is the matrix of the Lorentz form, is a continuous automorphism of `G`
of order at most two; its fixed points are the elements of `K`, and it inverts the boosts. Every
`g ∈ G` is a product `k₁ a_t k₂` with `k₁, k₂ ∈ K`, where `|t| = d(o, g o)`; in dimension `n ≥ 2`
one can take `t = d(o, g o)`. Hence `G = K P`, where `P` is the set of the `p` with `θ(p) = p⁻¹`.

For `n = 1` the group `K` is trivial and `G` consists of the boosts `a_t`, `t ∈ ℝ`, so that
negative `t` are needed there.

## Main definitions and results

* `TauCeti.RealHyperbolic.lorentzMatrix n`: the matrix `J` of the Lorentz form;
  `forall_lorentz_mulVec_eq_iff`: `M` preserves the form exactly when `Mᵀ J M = J`.
* `TauCeti.RealHyperbolic.rotationEquiv n`: the isomorphism `A ↦ diag(1, A)` of topological groups
  of `SO(n)` onto `K`; `K` is a compact space.
* `TauCeti.RealHyperbolic.cartanInvolution n`: the Cartan involution `θ`, with
  `coe_cartanInvolution_eq_mul_mul` (`θ(g) = J g J`), `cartanInvolution_eq_self_iff`
  (`θ(g) = g` exactly for `g ∈ K`) and `cartanInvolution_boost` (`θ(a_t) = a_{-t}`).
* `TauCeti.RealHyperbolic.exists_smul_orbitMap_boost_eq`,
  `exists_smul_orbitMap_boost_hyperbolicDist_eq`: polar coordinates on `ℍⁿ`.
* `TauCeti.RealHyperbolic.exists_eq_mul_boost_mul`, `exists_eq_mul_boost_hyperbolicDist_mul`: the
  decomposition `G = K A K`; `hyperbolicDist_basePoint_orbitMap_mul_boost_mul`: `|t| = d(o, g o)`.
* `TauCeti.RealHyperbolic.exists_eq_mul_cartanInvolution_eq_inv`: the decomposition `G = K P`.

## References

* A. Wawrzyńczyk, *Group Representations and Special Functions*, D. Reidel, 1984, §11.2,
  pp. 394–398, and §18.1, Example 1, p. 611.
* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 2,
  Kluwer, 1993, §9.1.5 (13), pp. 12–13.
-/

public section

open Matrix

namespace TauCeti.RealHyperbolic

/-! ### The matrix of the Lorentz form -/

/-- The base point in terms of time and space: `o = (1, 0)`. -/
theorem basePoint_eq_cons (n : ℕ) : basePoint n = Fin.cons 1 0 := by
  ext i
  cases i using Fin.cases <;> simp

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
  simp only [lorentz_def, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- A matrix `M` preserves the Lorentz form exactly when `Mᵀ J M = J`. -/
theorem forall_lorentz_mulVec_eq_iff {n : ℕ} {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} :
    (∀ x y, lorentz (M *ᵥ x) (M *ᵥ y) = lorentz x y) ↔
      Mᵀ * lorentzMatrix n * M = lorentzMatrix n := by
  have h (x y : Fin (n + 1) → ℝ) :
      lorentz (M *ᵥ x) (M *ᵥ y) = x ⬝ᵥ (Mᵀ * lorentzMatrix n * M) *ᵥ y := by
    rw [lorentz_eq_dotProduct_lorentzMatrix_mulVec, ← vecMul_transpose, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  simp_rw [h, lorentz_eq_dotProduct_lorentzMatrix_mulVec, ext_iff_mulVec]
  refine ⟨fun H y ↦ dotProduct_eq _ _ fun x ↦ ?_, fun H x y ↦ by rw [H]⟩
  rw [dotProduct_comm, H, dotProduct_comm]

/-! ### The rotation subgroup is `SO(n)` -/

/-- `K` consists of the `g` for which the spatial coordinates of `g o` vanish. -/
theorem mem_rotationSubgroup_iff_orbitMap_succ {n : ℕ} {g : lorentzGroup n} :
    g ∈ rotationSubgroup n ↔ ∀ i : Fin n, orbitMap n g i.succ = 0 := by
  rw [mem_rotationSubgroup_iff, ← orbitMap_def]
  refine ⟨fun h i ↦ by rw [h, basePoint_succ], fun h ↦ ?_⟩
  have hg := orbitMap_mem_hyperboloid n g
  obtain ⟨h1, h0⟩ := mem_hyperboloid.mp hg
  simp only [lorentz_def, h, mul_zero, Finset.sum_const_zero, sub_zero] at h1
  refine ((lorentz_eq_one_iff (basePoint_mem_hyperboloid n) hg).mp ?_).symm
  rw [lorentz_basePoint_left]
  nlinarith

/-- `diag(1, A)` preserves the Lorentz form exactly when `A` is orthogonal. -/
theorem forall_lorentz_cornerBlockSucc_mulVec_eq_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    (∀ x y, lorentz (cornerBlockSucc 1 A *ᵥ x) (cornerBlockSucc 1 A *ᵥ y) = lorentz x y) ↔
      A ∈ orthogonalGroup (Fin n) ℝ := by
  have hA : star A = Aᵀ := by rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [forall_lorentz_mulVec_eq_iff, ← conjTranspose_eq_transpose_of_trivial,
    ← star_eq_conjTranspose, lorentzMatrix_eq_cornerBlockSucc, mem_orthogonalGroup_iff']
  simp [hA]

/-- An element of `K` is the block matrix `diag(1, A)` of its lower right block `A`. -/
theorem cornerBlockSucc_submatrix_of_mem_rotationSubgroup {n : ℕ} {g : lorentzGroup n}
    (hg : g ∈ rotationSubgroup n) :
    cornerBlockSucc 1 ((g : SpecialLinearGroup (Fin (n + 1)) ℝ).val.submatrix Fin.succ Fin.succ) =
      (g : SpecialLinearGroup (Fin (n + 1)) ℝ).val := by
  rw [mem_rotationSubgroup_iff] at hg
  have hcol (i : Fin (n + 1)) :
      (g : SpecialLinearGroup (Fin (n + 1)) ℝ).val i 0 = basePoint n i := by
    rw [← congrFun hg i, basePoint_def, mulVec_single_one, col_apply]
  -- the first row pairs with `x` as `o = g o` pairs with `g x`, that is, as `o` pairs with `x`
  have hrow (x : Fin (n + 1) → ℝ) :
      ((g : SpecialLinearGroup (Fin (n + 1)) ℝ).val *ᵥ x) 0 = x 0 := by
    rw [← lorentz_basePoint_left x, ← lorentz_mulVec g (basePoint n) x, hg,
      lorentz_basePoint_left]
  ext i j
  cases i using Fin.cases with
  | zero =>
    have h := hrow (Pi.single j 1)
    rw [mulVec_single_one, col_apply] at h
    rw [h]
    cases j using Fin.cases <;> simp [Fin.succ_ne_zero]
  | succ i => cases j using Fin.cases <;> simp [hcol]

/-- A map into `SO₀(n, 1)` is continuous exactly when its matrix is. -/
theorem continuous_lorentzGroup_iff {n : ℕ} {X : Type*} [TopologicalSpace X]
    {f : X → lorentzGroup n} :
    Continuous f ↔ Continuous fun x ↦ (f x : SpecialLinearGroup (Fin (n + 1)) ℝ).val :=
  (SpecialLinearGroup.isClosedEmbedding_val.isInducing.comp
    Topology.IsInducing.subtypeVal).continuous_iff

/-- **The rotation subgroup is `SO(n)`**: the isomorphism `A ↦ diag(1, A)` of topological groups
of `SO(n)` onto `K`. -/
noncomputable def rotationEquiv (n : ℕ) :
    specialOrthogonalGroup (Fin n) ℝ ≃ₜ* rotationSubgroup n where
  toFun A := ⟨⟨⟨cornerBlockSucc 1 A.val, by
      rw [det_cornerBlockSucc, one_mul, (mem_specialOrthogonalGroup_iff.mp A.property).2]⟩,
    mem_lorentzGroup_of_lorentz_mulVec
      (forall_lorentz_cornerBlockSucc_mulVec_eq_iff.mpr
        (mem_specialOrthogonalGroup_iff.mp A.property).1)
      (by simp [basePoint_eq_cons])⟩,
    mem_rotationSubgroup_iff.mpr (by simp [basePoint_eq_cons])⟩
  invFun g := ⟨(g.val : SpecialLinearGroup (Fin (n + 1)) ℝ).val.submatrix Fin.succ Fin.succ, by
    have h := cornerBlockSucc_submatrix_of_mem_rotationSubgroup g.property
    rw [mem_specialOrthogonalGroup_iff, ← forall_lorentz_cornerBlockSucc_mulVec_eq_iff,
      ← one_mul (det _), ← det_cornerBlockSucc, h]
    exact ⟨lorentz_mulVec g.val, (g.val : SpecialLinearGroup (Fin (n + 1)) ℝ).property⟩⟩
  left_inv A := Subtype.ext (submatrix_succ_succ_cornerBlockSucc 1 A.val)
  right_inv g := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    cornerBlockSucc_submatrix_of_mem_rotationSubgroup g.property
  map_mul' A B := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    (by simp : cornerBlockSucc 1 (A.val * B.val) =
      cornerBlockSucc 1 A.val * cornerBlockSucc 1 B.val)
  continuous_toFun := Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
    continuous_lorentzGroup_iff.mpr <| continuous_const.matrix_cornerBlockSucc continuous_subtypeVal
  continuous_invFun := by fun_prop

/-- The matrix of `rotationEquiv n A` is `diag(1, A)`. -/
@[simp]
theorem coe_rotationEquiv {n : ℕ} (A : specialOrthogonalGroup (Fin n) ℝ) :
    ((rotationEquiv n A : lorentzGroup n) : SpecialLinearGroup (Fin (n + 1)) ℝ).val =
      cornerBlockSucc 1 A.val :=
  (rfl)

/-- The rotation given by `A ∈ SO(n)` fixes the time coordinate and acts by `A` on the spatial
coordinates. -/
@[simp]
theorem rotationEquiv_smul_cons {n : ℕ} (A : specialOrthogonalGroup (Fin n) ℝ) (a : ℝ)
    (v : Fin n → ℝ) :
    (rotationEquiv n A : lorentzGroup n) • (Fin.cons a v : Fin (n + 1) → ℝ) =
      Fin.cons a (A.val *ᵥ v) := by
  rw [lorentzGroup_smul_eq_mulVec, coe_rotationEquiv, cornerBlockSucc_mulVec_cons, one_mul]

/-- The rotation subgroup `K` is compact. -/
instance (n : ℕ) : CompactSpace (rotationSubgroup n) :=
  (rotationEquiv n).toHomeomorph.compactSpace

/-! ### The Cartan involution -/

/-- For `g ∈ SO₀(n, 1)`, `(g⁻¹)ᵀ = J g J`. -/
private theorem transpose_inv_eq_mul_mul {n : ℕ} (g : lorentzGroup n) :
    (g : SpecialLinearGroup (Fin (n + 1)) ℝ)⁻¹.val.transpose =
      lorentzMatrix n * (g : SpecialLinearGroup (Fin (n + 1)) ℝ).val * lorentzMatrix n := by
  set A := (g : SpecialLinearGroup (Fin (n + 1)) ℝ)
  have hJ : A.valᵀ * lorentzMatrix n * A.val = lorentzMatrix n :=
    forall_lorentz_mulVec_eq_iff.mp (lorentz_mulVec g)
  have hA : A.val.transpose * A⁻¹.val.transpose = 1 := by
    rw [← transpose_mul, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      transpose_one]
  have hB : A.val.transpose * (lorentzMatrix n * A.val * lorentzMatrix n) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, lorentzMatrix_mul_self]
  exact left_inv_eq_right_inv (mul_eq_one_comm.mp hA) hB

/-- The inverse transpose of an element of `SO₀(n, 1)` is in `SO₀(n, 1)`. -/
private theorem transpose_inv_mem {n : ℕ} (g : lorentzGroup n) :
    (g : SpecialLinearGroup (Fin (n + 1)) ℝ)⁻¹.transpose ∈ lorentzGroup n := by
  have hJ (x y : Fin (n + 1) → ℝ) :
      lorentz (lorentzMatrix n *ᵥ x) (lorentzMatrix n *ᵥ y) = lorentz x y :=
    forall_lorentz_mulVec_eq_iff.mpr (by simp) x y
  have ho : lorentzMatrix n *ᵥ basePoint n = basePoint n := by simp [basePoint_eq_cons]
  have hz (x : Fin (n + 1) → ℝ) : (lorentzMatrix n *ᵥ x) 0 = x 0 := by
    simp [lorentzMatrix_def, mulVec_diagonal]
  refine mem_lorentzGroup_of_lorentz_mulVec (fun x y ↦ ?_) ?_
  · rw [SpecialLinearGroup.coe_transpose, transpose_inv_eq_mul_mul]
    simp only [← mulVec_mulVec, hJ, lorentz_mulVec]
  · rw [SpecialLinearGroup.coe_transpose, transpose_inv_eq_mul_mul, ← mulVec_mulVec,
      ← mulVec_mulVec, ho, hz, ← orbitMap_def]
    exact (mem_hyperboloid.mp (orbitMap_mem_hyperboloid n g)).2

/-- **The Cartan involution** `θ(g) = (g⁻¹)ᵀ` of `SO₀(n, 1)`, an automorphism of topological
groups. -/
noncomputable def cartanInvolution (n : ℕ) : lorentzGroup n ≃ₜ* lorentzGroup n :=
  let θ (g : lorentzGroup n) : lorentzGroup n :=
    ⟨(g : SpecialLinearGroup (Fin (n + 1)) ℝ)⁻¹.transpose, transpose_inv_mem g⟩
  have hθ (g : lorentzGroup n) : (θ g : SpecialLinearGroup (Fin (n + 1)) ℝ).val =
      lorentzMatrix n * (g : SpecialLinearGroup (Fin (n + 1)) ℝ).val * lorentzMatrix n :=
    (SpecialLinearGroup.coe_transpose _).trans (transpose_inv_eq_mul_mul g)
  have hJ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
      lorentzMatrix n * (lorentzMatrix n * M) = M := by
    rw [← Matrix.mul_assoc, lorentzMatrix_mul_self, Matrix.one_mul]
  have hinv : Function.Involutive θ := fun g ↦ Subtype.ext <| Subtype.ext <| by
    rw [hθ, hθ]
    simp only [Matrix.mul_assoc, lorentzMatrix_mul_self, hJ, Matrix.mul_one]
  have hcont : Continuous θ := continuous_lorentzGroup_iff.mpr <| by
    simp only [hθ]
    exact (continuous_const.mul (continuous_lorentzGroup_iff.mp continuous_id)).mul
      continuous_const
  { hinv.toPerm θ with
    map_mul' := fun g h ↦ Subtype.ext <| Subtype.ext <| by
      refine (hθ _).trans ?_
      rw [Subgroup.coe_mul, Subgroup.coe_mul, SpecialLinearGroup.coe_mul,
        SpecialLinearGroup.coe_mul]
      refine Eq.trans ?_ (congrArg₂ (· * ·) (hθ g) (hθ h)).symm
      simp only [Matrix.mul_assoc, hJ]
    continuous_toFun := hcont
    continuous_invFun := hcont }

/-- The matrix of `θ(g)` is `(g⁻¹)ᵀ`. -/
theorem coe_cartanInvolution {n : ℕ} (g : lorentzGroup n) :
    (cartanInvolution n g : SpecialLinearGroup (Fin (n + 1)) ℝ) =
      (g : SpecialLinearGroup (Fin (n + 1)) ℝ)⁻¹.transpose :=
  (rfl)

/-- `θ(g) = J g J`. -/
theorem coe_cartanInvolution_eq_mul_mul {n : ℕ} (g : lorentzGroup n) :
    (cartanInvolution n g : SpecialLinearGroup (Fin (n + 1)) ℝ).val =
      lorentzMatrix n * (g : SpecialLinearGroup (Fin (n + 1)) ℝ).val * lorentzMatrix n := by
  rw [coe_cartanInvolution, SpecialLinearGroup.coe_transpose, transpose_inv_eq_mul_mul]

/-- `θ` is an involution. -/
@[simp]
theorem cartanInvolution_cartanInvolution {n : ℕ} (g : lorentzGroup n) :
    cartanInvolution n (cartanInvolution n g) = g :=
  (cartanInvolution n).left_inv g

/-- The fixed points of `θ` are the elements of `K`. -/
@[simp]
theorem cartanInvolution_eq_self_iff {n : ℕ} {g : lorentzGroup n} :
    cartanInvolution n g = g ↔ g ∈ rotationSubgroup n := by
  have hθ := coe_cartanInvolution_eq_mul_mul g
  constructor
  · intro h
    -- `g` commutes with `J`, hence the first column `g o` of `g` is a multiple of `o`
    rw [h] at hθ
    refine mem_rotationSubgroup_iff_orbitMap_succ.mpr fun i ↦ ?_
    rw [orbitMap_def, basePoint_def, mulVec_single_one, col_apply]
    refine ((commute_diagonal_cons_one_neg_one_iff (.of_ne_zero two_ne_zero)).mp ?_).1 i
    rw [← lorentzMatrix_def, commute_iff_eq]
    nth_rw 1 [hθ]
    rw [Matrix.mul_assoc, lorentzMatrix_mul_self, Matrix.mul_one]
  · intro hg
    refine Subtype.ext (Subtype.ext (hθ.trans ?_))
    rw [← cornerBlockSucc_submatrix_of_mem_rotationSubgroup hg, lorentzMatrix_eq_cornerBlockSucc]
    simp

/-- `θ` inverts the boosts: `θ(a_t) = a_{-t}`. -/
@[simp]
theorem cartanInvolution_boost (n : ℕ) (t : ℝ) :
    cartanInvolution (n + 1) (boost n t) = boost n (-t) := by
  refine Subtype.ext (Subtype.ext ?_)
  rw [coe_cartanInvolution, SpecialLinearGroup.coe_transpose, ← Subgroup.coe_inv, ← boost_neg,
    coe_boost, transpose_boostMatrix]

/-! ### The Cartan decomposition -/

/-- **Polar coordinates on `ℍⁿ`, `n ≥ 2`**: every point `x` is `k a_t o` with `k ∈ K` and
`t = d(o, x)`. -/
theorem exists_smul_orbitMap_boost_hyperbolicDist_eq (n : ℕ) {x : Fin (n + 1 + 1 + 1) → ℝ}
    (hx : x ∈ hyperboloid (n + 1 + 1)) :
    ∃ k ∈ rotationSubgroup (n + 1 + 1),
      k • orbitMap (n + 1 + 1) (boost (n + 1) (hyperbolicDist (basePoint (n + 1 + 1)) x)) = x := by
  have h1 : 1 ≤ x 0 := by simpa using one_le_lorentz (basePoint_mem_hyperboloid _) hx
  have hxx := (mem_hyperboloid.mp hx).1
  rw [lorentz_def] at hxx
  -- a rotation of the spatial coordinates `(sinh t, 0, …, 0)` onto those of `x`
  obtain ⟨A, hA, hAx⟩ := exists_mem_specialOrthogonalGroup_mulVec_eq (ι := Fin (n + 1 + 1))
    (x := Fin.cons (Real.sinh (Real.arcosh (x 0))) 0) (y := Fin.tail x) (by simp) (by
      have hc := Real.cosh_sq_sub_sinh_sq (Real.arcosh (x 0))
      rw [Real.cosh_arcosh h1] at hc
      have hs : ∑ i, Fin.tail x i * Fin.tail x i = x 0 * x 0 - 1 := by
        simp only [Fin.tail]
        linarith
      rw [dotProduct, dotProduct, hs, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      linarith)
  refine ⟨rotationEquiv _ ⟨A, hA⟩, (rotationEquiv _ ⟨A, hA⟩).property, ?_⟩
  rw [hyperbolicDist_basePoint_left, orbitMap_boost, rotationEquiv_smul_cons, hAx,
    Real.cosh_arcosh h1, Fin.cons_self_tail]

/-- **Polar coordinates on `ℍⁿ`, `n ≥ 1`**: every point is `k a_t o` with `k ∈ K` and `t ∈ ℝ`. -/
theorem exists_smul_orbitMap_boost_eq (n : ℕ) {x : Fin (n + 1 + 1) → ℝ}
    (hx : x ∈ hyperboloid (n + 1)) :
    ∃ k ∈ rotationSubgroup (n + 1), ∃ t : ℝ, k • orbitMap (n + 1) (boost n t) = x := by
  cases n with
  | zero =>
    -- on the hyperbola `x = (cosh t, sinh t)` with `t = arsinh x₁`
    refine ⟨1, one_mem _, Real.arsinh (x 1), ?_⟩
    obtain ⟨hxx, hx0⟩ := mem_hyperboloid.mp hx
    rw [lorentz_def, Fin.sum_univ_one, Fin.succ_zero_eq_one] at hxx
    have hc : Real.cosh (Real.arsinh (x 1)) = x 0 := by
      rw [Real.cosh_arsinh, Real.sqrt_eq_iff_mul_self_eq (by positivity) hx0.le]
      linarith
    rw [one_smul, orbitMap_boost, hc, Real.sinh_arsinh]
    ext i
    fin_cases i <;> rfl
  | succ n =>
    obtain ⟨k, hk, hkx⟩ := exists_smul_orbitMap_boost_hyperbolicDist_eq n hx
    exact ⟨k, hk, _, hkx⟩

/-- In a decomposition `g = k₁ a_t k₂` with `k₁, k₂ ∈ K`, `|t| = d(o, g o)`. -/
theorem hyperbolicDist_basePoint_orbitMap_mul_boost_mul {n : ℕ} {k₁ k₂ : lorentzGroup (n + 1)}
    (hk₁ : k₁ ∈ rotationSubgroup (n + 1)) (hk₂ : k₂ ∈ rotationSubgroup (n + 1)) (t : ℝ) :
    hyperbolicDist (basePoint (n + 1)) (orbitMap (n + 1) (k₁ * boost n t * k₂)) = |t| := by
  have h (k) (hk : k ∈ rotationSubgroup (n + 1)) : k • basePoint (n + 1) = basePoint (n + 1) := by
    rw [lorentzGroup_smul_eq_mulVec, mem_rotationSubgroup_iff.mp hk]
  rw [orbitMap_eq_smul, mul_smul, mul_smul, h k₂ hk₂, ← orbitMap_eq_smul]
  nth_rw 1 [← h k₁ hk₁]
  rw [hyperbolicDist_smul, hyperbolicDist_basePoint_orbitMap_boost]

/-- **The Cartan decomposition `G = K A K`** of `G = SO₀(n, 1)`, `n ≥ 1`: every `g ∈ G` is
`k₁ a_t k₂` with `k₁, k₂ ∈ K` and `t ∈ ℝ`; here `|t| = d(o, g o)` by
`hyperbolicDist_basePoint_orbitMap_mul_boost_mul`. -/
theorem exists_eq_mul_boost_mul (n : ℕ) (g : lorentzGroup (n + 1)) :
    ∃ k₁ ∈ rotationSubgroup (n + 1), ∃ t : ℝ, ∃ k₂ ∈ rotationSubgroup (n + 1),
      g = k₁ * boost n t * k₂ := by
  obtain ⟨k, hk, t, h⟩ := exists_smul_orbitMap_boost_eq n (orbitMap_mem_hyperboloid (n + 1) g)
  rw [orbitMap_eq_smul, ← mul_smul, ← orbitMap_eq_smul, orbitMap_eq_orbitMap_iff] at h
  exact ⟨k, hk, t, _, h, (mul_inv_cancel_left _ _).symm⟩

/-- **The Cartan decomposition `G = K A K`** of `G = SO₀(n, 1)`, `n ≥ 2`, with a nonnegative
parameter: every `g ∈ G` is `k₁ a_t k₂` with `k₁, k₂ ∈ K` and `t = d(o, g o)`. -/
theorem exists_eq_mul_boost_hyperbolicDist_mul (n : ℕ) (g : lorentzGroup (n + 1 + 1)) :
    ∃ k₁ ∈ rotationSubgroup (n + 1 + 1), ∃ k₂ ∈ rotationSubgroup (n + 1 + 1),
      g = k₁ * boost (n + 1)
        (hyperbolicDist (basePoint (n + 1 + 1)) (orbitMap (n + 1 + 1) g)) * k₂ := by
  obtain ⟨k, hk, h⟩ := exists_smul_orbitMap_boost_hyperbolicDist_eq n
    (orbitMap_mem_hyperboloid (n + 1 + 1) g)
  rw [orbitMap_eq_smul, ← mul_smul, ← orbitMap_eq_smul, orbitMap_eq_orbitMap_iff] at h
  exact ⟨k, hk, _, h, (mul_inv_cancel_left _ _).symm⟩

/-- **The Cartan decomposition `G = K P`** of `G = SO₀(n, 1)`: every `g ∈ G` is `k p` with `k ∈ K`
and `θ(p) = p⁻¹`. -/
theorem exists_eq_mul_cartanInvolution_eq_inv (n : ℕ) (g : lorentzGroup n) :
    ∃ k ∈ rotationSubgroup n, ∃ p : lorentzGroup n, cartanInvolution n p = p⁻¹ ∧ g = k * p := by
  cases n with
  | zero =>
    -- `ℍ⁰` is a point, so that `G = K`
    exact ⟨g, mem_rotationSubgroup_iff_orbitMap_succ.mpr fun i ↦ i.elim0, 1, by simp,
      (mul_one g).symm⟩
  | succ n =>
    -- `k₁ a_t k₂ = (k₁ k₂) (k₂⁻¹ a_t k₂)`
    obtain ⟨k₁, hk₁, t, k₂, hk₂, rfl⟩ := exists_eq_mul_boost_mul n g
    refine ⟨k₁ * k₂, mul_mem hk₁ hk₂, k₂⁻¹ * boost n t * k₂, ?_, by group⟩
    rw [map_mul, map_mul, map_inv, cartanInvolution_eq_self_iff.mpr hk₂, cartanInvolution_boost,
      boost_neg]
    group

end TauCeti.RealHyperbolic
