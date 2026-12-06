/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The bilinear form of a basis

A basis `b` of a module `M` over a commutative semiring defines the bilinear form `b.toDual`, in
which the basis vectors are orthonormal. This file records that this form is symmetric and
nondegenerate, that it is the dot product of coordinates, and that matching bases up to
reindexing transports their forms.

Over a linearly ordered semiring the form `b.toDual` is positive definite, since `b.toDual x x` is
the sum of the squares of the coordinates of `x`. Over `ℤ` a nonzero square is at least `1`, so
the vectors with `b.toDual x x = 1` are exactly the `± b i`.

For a finite basis `b`, the element `∑ i, b i ⊗ b i` of `M ⊗ M` is the tensor dual to the form
`b.toDual`: contracting its first factor against `b.toDual f` returns `f`, and it is the only
element of `M ⊗ M` with this property. Two families `u` and `v` indexed by the same finite type
as `b` have `∑ i, u i ⊗ v i = ∑ i, b i ⊗ b i` exactly when they are dual for `b.toDual`, and then
both are bases. This is the linear algebra behind the dual-basis criterion for the Cauchy kernel
of the symmetric functions.

## Main results

* `Module.Basis.toDual_comm`: `b.toDual x y = b.toDual y x`.
* `Module.Basis.isSymm_toDual`, `Module.Basis.nondegenerate_toDual`: the form `b.toDual` is
  symmetric and nondegenerate.
* `Module.Basis.toDual_apply_eq_finsuppSum`, `Module.Basis.toDual_apply_eq_sum`: `b.toDual x y`
  is the dot product of the coordinates of `x` and `y`.
* `Module.Basis.posDef_toQuadraticMap_toDual`: over a linearly ordered semiring, `b.toDual x x > 0`
  for every `x ≠ 0`.
* `Module.Basis.toDual_self_eq_one_iff`: for a basis over `ℤ`, `b.toDual x x = 1` exactly when
  `x = b i` or `x = -b i` for some `i`.
* `Module.Basis.lid_rTensor_toDual_sum_tmul_self`,
  `Module.Basis.forall_lid_rTensor_toDual_eq_iff`: `∑ i, b i ⊗ b i` is the unique element of
  `M ⊗ M` whose contraction against `b.toDual f` is `f` for every `f`.
* `Module.Basis.sum_tmul_eq_sum_tmul_self_iff`: `∑ i, u i ⊗ v i = ∑ i, b i ⊗ b i` exactly when
  `b.toDual (u i) (v j) = δ_ij`.
* `Module.Basis.dualBases_of_toDual_eq`: if `b.toDual (u i) (v j) = δ_ij`, then `v` and the
  functionals `b.toDual (u i)` are dual bases; in particular `v` is a basis (and so is `u`, by
  symmetry).
-/

public section

namespace Module.Basis

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  (b : Basis ι R M)

/-- **The bilinear form of a basis is symmetric.** -/
theorem toDual_comm (x y : M) : b.toDual x y = b.toDual y x := by
  have : b.toDual.flip = b.toDual :=
    LinearMap.BilinForm.ext_basis b fun i j => by simp [toDual_apply, eq_comm]
  exact LinearMap.congr_fun₂ this y x

/-- **The bilinear form of a basis is a symmetric bilinear form.** -/
theorem isSymm_toDual : LinearMap.BilinForm.IsSymm b.toDual :=
  LinearMap.BilinForm.isSymm_def.mpr b.toDual_comm

/-- **The bilinear form of a basis is nondegenerate.** -/
theorem nondegenerate_toDual : LinearMap.BilinForm.Nondegenerate b.toDual :=
  ⟨fun x hx => b.toDual_inj x (LinearMap.ext hx),
    fun y hy => b.toDual_inj y (LinearMap.ext fun x => by rw [toDual_comm]; exact hy x)⟩

/-- **The bilinear form of a basis is the dot product of coordinates**, summed over the support
of the coordinates of `x`. -/
theorem toDual_apply_eq_finsuppSum (x y : M) :
    b.toDual x y = (b.repr x).sum fun i c => c * b.repr y i := by
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, toDual_apply_right, smul_eq_mul]

/-- **The bilinear form of a finite basis is the dot product of coordinates.** -/
theorem toDual_apply_eq_sum [Fintype ι] (x y : M) :
    b.toDual x y = ∑ i, b.repr x i * b.repr y i :=
  (b.toDual_apply_eq_finsuppSum x y).trans (Finsupp.sum_fintype _ _ fun _ => zero_mul _)

/-- **The bilinear form of a basis over a linearly ordered semiring is positive definite**:
`b.toDual x x`, the sum of the squares of the coordinates of `x`, is positive for `x ≠ 0`. -/
theorem posDef_toQuadraticMap_toDual [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] :
    (LinearMap.BilinMap.toQuadraticMap b.toDual).PosDef := by
  intro x hx
  rw [LinearMap.BilinMap.toQuadraticMap_apply, toDual_apply_eq_finsuppSum]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hx)
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _)
    ⟨i, Finsupp.mem_support_iff.mpr hi, mul_self_pos.mpr hi⟩

/-- A linear equivalence matching two bases up to reindexing transports their orthonormal
bilinear forms. -/
theorem toDual_comp_of_basis {N κ : Type*} [AddCommMonoid N] [Module R N] [DecidableEq κ]
    (b' : Basis κ R N) (e : M ≃ₗ[R] N) (σ : ι ≃ κ) (h : ∀ i, e (b i) = b' (σ i)) :
    LinearMap.BilinForm.comp b'.toDual e.toLinearMap e.toLinearMap = b.toDual := by
  refine LinearMap.BilinForm.ext_basis b fun i j => ?_
  simp only [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_toLinearMap, h, toDual_apply,
    Equiv.apply_eq_iff_eq]

end Module.Basis

/-! ### The tensor dual to the form of a basis -/

namespace Module.Basis

open Matrix TensorProduct

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
  [DecidableEq ι] (b : Basis ι R M)

/-- **Contraction reproduces against `∑ i, b i ⊗ b i`**: contracting the first factor of
`∑ i, b i ⊗ b i` against `b.toDual f` returns `f`. -/
theorem lid_rTensor_toDual_sum_tmul_self (f : M) :
    TensorProduct.lid R M ((b.toDual f).rTensor M (∑ i, b i ⊗ₜ[R] b i)) = f := by
  simp [toDual_apply_left, b.sum_repr]

/-- **`∑ i, b i ⊗ b i` is the unique reproducing tensor**: an element `x` of `M ⊗ M` whose
first factor contracts against `b.toDual f` to `f`, for every `f`, is `∑ i, b i ⊗ b i`. -/
theorem forall_lid_rTensor_toDual_eq_iff (x : M ⊗[R] M) :
    (∀ f, TensorProduct.lid R M ((b.toDual f).rTensor M x) = f) ↔
      x = ∑ i, b i ⊗ₜ[R] b i := by
  refine ⟨fun h => (equivFinsuppOfBasisLeft b).injective <| Finsupp.ext fun k => ?_,
    fun h => h ▸ b.lid_rTensor_toDual_sum_tmul_self⟩
  rw [equivFinsuppOfBasisLeft_apply, equivFinsuppOfBasisLeft_apply, ← coe_toDual_self, h,
    lid_rTensor_toDual_sum_tmul_self]

/-- **The Gram matrix of two families for `b.toDual`** is the product of the transposed
coordinate matrix of the first with the coordinate matrix of the second. -/
theorem transpose_toMatrix_mul_toMatrix (u v : ι → M) :
    (b.toMatrix u)ᵀ * b.toMatrix v = Matrix.of fun i j => b.toDual (u i) (v j) := by
  ext i j
  simp [Matrix.mul_apply, toMatrix_apply, toDual_apply_eq_sum]

/-- **The dual-basis criterion for `∑ i, b i ⊗ b i`**: for families `u` and `v` indexed by the
same finite type as `b`, `∑ i, u i ⊗ v i = ∑ i, b i ⊗ b i` exactly when `u` and `v` are dual for
the form `b.toDual`, that is `b.toDual (u i) (v j) = δ_ij`. No basis hypothesis is made on `u`
or `v`; both are then bases (`Module.Basis.dualBases_of_toDual_eq`). -/
theorem sum_tmul_eq_sum_tmul_self_iff (u v : ι → M) :
    ∑ i, u i ⊗ₜ[R] v i = ∑ i, b i ⊗ₜ[R] b i ↔
      ∀ i j, b.toDual (u i) (v j) = if i = j then 1 else 0 := by
  -- Read both sides in the coordinates `k ↦ ∑ i, u_{ik} v_i` of the first factor; the left side
  -- becomes the matrix identity `U Vᵀ = 1` and the pairing condition `Uᵀ V = 1`.
  have hcoord : ∑ i, u i ⊗ₜ[R] v i = ∑ i, b i ⊗ₜ[R] b i ↔
      b.toMatrix u * (b.toMatrix v)ᵀ = 1 := by
    rw [← (equivFinsuppOfBasisLeft b).injective.eq_iff, Finsupp.ext_iff, ← Matrix.ext_iff]
    refine forall_congr' fun k => ?_
    simp only [map_sum, Finsupp.finsetSum_apply, equivFinsuppOfBasisLeft_apply_tmul_apply,
      repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
    rw [← b.repr.injective.eq_iff, Finsupp.ext_iff]
    refine forall_congr' fun l => ?_
    simp [Matrix.mul_apply, toMatrix_apply, Matrix.one_apply, Finsupp.single_apply]
  rw [hcoord, mul_eq_one_comm, ← Matrix.transpose_inj, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_one, transpose_toMatrix_mul_toMatrix,
    ← Matrix.ext_iff]
  simp [Matrix.one_apply]

omit [Fintype ι] in
/-- **Families dual for `b.toDual` are bases**: if `b.toDual (u i) (v j) = δ_ij`, then `v` and the
coordinate functionals `b.toDual (u i)` are dual bases; in particular `v` is a basis
(`Module.DualBases.basis`). Exchanging the roles of `u` and `v` (`Module.Basis.toDual_comm`) shows
that `u` is a basis too. -/
theorem dualBases_of_toDual_eq [Finite ι] {u v : ι → M}
    (h : ∀ i j, b.toDual (u i) (v j) = if i = j then 1 else 0) :
    Module.DualBases v fun i => b.toDual (u i) where
  eval_same i := by simp [h]
  eval_of_ne i j hij := by simp [h, hij]
  total {m₁ m₂} hm := by
    have := Fintype.ofFinite ι
    have hsum := (b.sum_tmul_eq_sum_tmul_self_iff u v).mpr h
    have key (m : M) : ∑ i, b.toDual (u i) m • v i = m := by
      simpa [hsum.symm, b.toDual_comm m] using b.lid_rTensor_toDual_sum_tmul_self m
    rw [← key m₁, ← key m₂]
    simp only [hm]

end Module.Basis

/-! ### Vectors of norm one for the form of a basis over `ℤ` -/

namespace Module.Basis

variable {M ι : Type*} [AddCommGroup M] [DecidableEq ι] (b : Basis ι ℤ M)

/-- **The vectors of norm one for the form of a basis over `ℤ` are the `± b i`.** Over `ℤ` a
nonzero square is at least `1`, so a sum of squares equal to `1` has exactly one nonzero term,
and that term is `1`. The analogue for a basis over `ℚ` fails: for `i ≠ j`, the vector
`x = (3 b i + 4 b j) / 5` has `b.toDual x x = 1`. -/
theorem toDual_self_eq_one_iff (x : M) : b.toDual x x = 1 ↔ ∃ i, x = b i ∨ x = -b i := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [toDual_apply_eq_finsuppSum, Finsupp.sum] at h
    obtain ⟨i, hi⟩ : (b.repr x).support.Nonempty := by
      by_contra! he
      simp [he] at h
    rw [← Finset.add_sum_erase _ _ hi] at h
    -- The square of the coordinate at `i` is at least `1` and the other squares are nonnegative,
    -- so the square at `i` is `1` and every other coordinate is `0`.
    have hle : 1 ≤ b.repr x i * b.repr x i := mul_self_pos.mpr (Finsupp.mem_support_iff.mp hi)
    have hrest : 0 ≤ ∑ j ∈ (b.repr x).support.erase i, b.repr x j * b.repr x j :=
      Finset.sum_nonneg fun j _ => mul_self_nonneg _
    have hzero := (Finset.sum_mul_self_eq_zero_iff ((b.repr x).support.erase i) (b.repr x)).mp
      (by linarith)
    have hx : x = b.repr x i • b i := by
      rw [← b.repr_symm_single, ← b.repr.symm_apply_apply x]
      congr 1
      ext j
      by_cases hj : j = i
      · simp [hj]
      · rw [Finsupp.single_eq_of_ne hj]
        by_contra hj'
        exact hj' (hzero j (Finset.mem_erase.mpr ⟨hj, Finsupp.mem_support_iff.mpr hj'⟩))
    rcases mul_self_eq_one_iff.mp (by linarith : b.repr x i * b.repr x i = 1) with h1 | h1
    · exact ⟨i, .inl (by rw [hx, h1, one_smul])⟩
    · exact ⟨i, .inr (by rw [hx, h1, neg_one_smul])⟩
  · rintro ⟨i, rfl | rfl⟩ <;> simp [toDual_apply]

end Module.Basis
