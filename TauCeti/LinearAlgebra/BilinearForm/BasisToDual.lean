/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Data.Int.SumSquares
import TauCeti.LinearAlgebra.PerfectPairing.Basis

/-!
# The bilinear form of a basis

A basis `b` of a module `M` over a commutative semiring defines the bilinear form `b.toDual`, in
which the basis vectors are orthonormal. This file records that this form is symmetric and
nondegenerate, that it is the dot product of coordinates, and that matching bases up to
reindexing transports their forms.

More generally, weights `w : ι → R` define the weighted form `b.weightedToDual w`, in which the
basis vectors are orthogonal with `⟨b i, b i⟩ = w i`; the weight `1` gives `b.toDual`. The weighted
form is symmetric, a weighted dot product of coordinates, nondegenerate when the weights are
non-zero-divisors and positive definite when they are positive, and the corresponding facts about
`b.toDual` are its case `w = 1`. When `b` is finite and the weights are units, the weighted form is
moreover a perfect pairing.

Over a linearly ordered semiring the form `b.toDual` is positive definite, since `b.toDual x x` is
the sum of the squares of the coordinates of `x`. Over `ℤ` a nonzero square is at least `1`, so
the vectors with `b.toDual x x = 1` are exactly the `± b i`; among the vectors with nonnegative
coordinates they are exactly the `b i`. The vectors with `b.toDual x x = 2` are exactly the
`± b i ± b j` with `i ≠ j`. The vectors with `b.toDual x x = b.toDual (b i) x` are `0` and `b i`.

For a finite basis `b`, the element `∑ i, b i ⊗ b i` of `M ⊗ M` is the tensor dual to the form
`b.toDual`: contracting its first factor against `b.toDual f` returns `f`, and it is the only
element of `M ⊗ M` with this property. Two families `u` and `v` indexed by the same finite type
as `b` have `∑ i, u i ⊗ v i = ∑ i, b i ⊗ b i` exactly when they are dual for `b.toDual`, and then
both are bases. This is the linear algebra behind the dual-basis criterion for the Cauchy kernel
of the symmetric functions.

## Main definitions

* `Module.Basis.weightedToDual b w`: the bilinear form with `⟨b i, b j⟩ = δ_ij w i`.

## Main results

* `Module.Basis.flip_eq_smul_coord`: if a bilinear map `B` satisfies `B (b i) z = δ_ij a` for all
  `i`, then `B.flip z = a • b.coord j`.
* `Module.Basis.weightedToDual_apply`, `Module.Basis.weightedToDual_apply_left`: the basis vectors
  are orthogonal for the weighted form, with `⟨b i, b i⟩ = w i`, and `⟨x, b j⟩ = w j x_j`.
* `Module.Basis.weightedToDual_apply_eq_finsuppSum`: the weighted form is the weighted dot product
  of coordinates.
* `Module.Basis.isSymm_weightedToDual`, `Module.Basis.nondegenerate_weightedToDual`,
  `Module.Basis.posDef_toQuadraticMap_weightedToDual`: the weighted form is symmetric,
  nondegenerate for non-zero-divisor weights and positive definite for positive weights.
* `Module.Basis.weightedToDual_smul_apply`, `Module.Basis.isPerfPair_weightedToDual`: for weights
  `w` with inverses `w'` the families `w' i • b i` and `b i` are dual, and the weighted form of a
  finite basis is a perfect pairing.
* `Module.Basis.toDual_comm`: `b.toDual x y = b.toDual y x`.
* `Module.Basis.isSymm_toDual`, `Module.Basis.nondegenerate_toDual`: the form `b.toDual` is
  symmetric and nondegenerate.
* `Module.Basis.toDual_apply_eq_finsuppSum`, `Module.Basis.toDual_apply_eq_sum`: `b.toDual x y`
  is the dot product of the coordinates of `x` and `y`.
* `Module.Basis.toDual_self_eq_finsuppSum_sq`: `b.toDual x x` is the sum of the squares of the
  coordinates of `x`.
* `Module.Basis.posDef_toQuadraticMap_toDual`: over a linearly ordered semiring, `b.toDual x x > 0`
  for every `x ≠ 0`.
* `Module.Basis.toDual_pos`: over an ordered semiring, `b.toDual x y > 0` when `x` and `y` have
  nonnegative coordinates and a common basis vector in their supports.
* `Module.Basis.toDual_self_eq_one_iff`: for a basis over `ℤ`, `b.toDual x x = 1` exactly when
  `x = b i` or `x = -b i` for some `i`.
* `Module.Basis.toDual_self_eq_one_iff_of_nonneg`: if `x` has nonnegative coordinates, then
  `b.toDual x x = 1` exactly when `x = b i` for some `i`.
* `Module.Basis.toDual_self_eq_two_iff`, `Module.Basis.toDual_self_eq_two_iff_of_nonneg`: for a
  basis over `ℤ`, `b.toDual x x = 2` exactly when `x = ± b i ± b j` for some `i ≠ j`; if `x` has
  nonnegative coordinates, exactly when `x = b i + b j` for some `i ≠ j`.
* `Module.Basis.toDual_self_eq_repr_iff`: for a basis over `ℤ`, `b.toDual x x` is the coordinate
  of `x` at `b i` exactly when `x = 0` or `x = b i`.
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

/-! ### Bilinear maps and coordinates -/

/-- **A bilinear map which pairs only `b j` with `z` is a multiple of the coordinate at `b j`**: if
`B (b i) z` is `a` for `i = j` and `0` otherwise, then `x ↦ B x z` is `a • b.coord j`. -/
theorem flip_eq_smul_coord {N : Type*} [AddCommMonoid N] [Module R N] (B : M →ₗ[R] N →ₗ[R] R)
    {z : N} {j : ι} {a : R} (h : ∀ i, B (b i) z = if i = j then a else 0) :
    B.flip z = a • b.coord j :=
  b.ext fun i => by simp [h, Finsupp.single_apply, eq_comm (a := j)]

/-! ### The weighted bilinear form of a basis -/

/-- **The weighted bilinear form of a basis**: for weights `w : ι → R`, the bilinear form in which
the basis vectors are orthogonal with `b.weightedToDual w (b i) (b i) = w i`
(`Module.Basis.weightedToDual_apply`). It is `b.toDual` precomposed with the diagonal map
`b i ↦ w i • b i`, and the weight `1` gives `b.toDual` (`Module.Basis.weightedToDual_one`). -/
noncomputable def weightedToDual (w : ι → R) : LinearMap.BilinForm R M :=
  b.toDual ∘ₗ b.constr R fun i => w i • b i

/-- **Pairing with a basis vector on the right reads off a weighted coordinate**:
`b.weightedToDual w x (b j) = w j * b.repr x j`. -/
theorem weightedToDual_apply_left (w : ι → R) (x : M) (j : ι) :
    b.weightedToDual w x (b j) = w j * b.repr x j := by
  refine LinearMap.congr_fun (b.flip_eq_smul_coord (b.weightedToDual w) fun i => ?_) x
  rcases eq_or_ne i j with rfl | h
  · simp [weightedToDual, toDual_apply]
  · simp [weightedToDual, toDual_apply, h]

/-- **The basis vectors are orthogonal for the weighted form**, with `⟨b i, b i⟩ = w i`. -/
@[simp]
theorem weightedToDual_apply (w : ι → R) (i j : ι) :
    b.weightedToDual w (b i) (b j) = if i = j then w i else 0 := by
  rw [weightedToDual_apply_left, repr_self, Finsupp.single_apply]
  rcases eq_or_ne i j with rfl | h
  · simp
  · simp [h, h.symm]

/-- **The weight `1` gives the bilinear form of the basis.** -/
@[simp]
theorem weightedToDual_one : b.weightedToDual (fun _ => 1) = b.toDual :=
  LinearMap.BilinForm.ext_basis b fun i j => by simp [toDual_apply]

/-- **The weighted bilinear form of a basis is symmetric.** -/
theorem weightedToDual_comm (w : ι → R) (x y : M) :
    b.weightedToDual w x y = b.weightedToDual w y x := by
  have h : LinearMap.flip (b.weightedToDual w) = b.weightedToDual w :=
    LinearMap.BilinForm.ext_basis b fun i j => by
      rcases eq_or_ne i j with rfl | h
      · rfl
      · simp [h, h.symm]
  exact LinearMap.congr_fun₂ h y x

/-- **The weighted bilinear form of a basis is a symmetric bilinear form.** -/
theorem isSymm_weightedToDual (w : ι → R) : (b.weightedToDual w).IsSymm :=
  LinearMap.BilinForm.isSymm_def.mpr (b.weightedToDual_comm w)

/-- **The weighted bilinear form of a basis is a weighted dot product of coordinates**:
`b.weightedToDual w x y = ∑ᵢ w i * (x_i * y_i)`, where `x_i` and `y_i` are the coordinates of `x`
and `y` at `b i`, summed over the support of the coordinates of `x`. -/
theorem weightedToDual_apply_eq_finsuppSum (w : ι → R) (x y : M) :
    b.weightedToDual w x y = (b.repr x).sum fun i c => w i * (c * b.repr y i) := by
  conv_lhs => rw [← b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, LinearMap.smul_apply, weightedToDual_comm, weightedToDual_apply_left,
    smul_eq_mul, mul_left_comm]

/-- **The weighted bilinear form of a basis is nondegenerate when the weights are
non-zero-divisors.** -/
theorem nondegenerate_weightedToDual {w : ι → R} (hw : ∀ i, w i ∈ nonZeroDivisors R) :
    (b.weightedToDual w).Nondegenerate := by
  have hL : (b.weightedToDual w).SeparatingLeft := fun x hx =>
    b.ext_elem fun j => by
      simpa [mul_left_mem_nonZeroDivisors_eq_zero_iff (hw j)] using
        (b.weightedToDual_apply_left w x j).symm.trans (hx (b j))
  exact ⟨hL, fun y hy => hL y fun x => (b.weightedToDual_comm w y x).trans (hy x)⟩

/-- **The families `w' i • b i` and `b i` are dual for the form with weights `w`**, when `w'` is
inverse to `w`. -/
theorem weightedToDual_smul_apply {w w' : ι → R} (hw : ∀ i, w i * w' i = 1) (i j : ι) :
    b.weightedToDual w (w' i • b i) (b j) = if i = j then 1 else 0 := by
  rw [LinearMap.map_smul₂, weightedToDual_apply, smul_eq_mul, mul_ite, mul_zero, mul_comm, hw]

/-- **The weighted bilinear form of a finite basis is a perfect pairing when the weights are
units.** -/
theorem isPerfPair_weightedToDual [Finite ι] {w : ι → R} (hw : ∀ i, IsUnit (w i)) :
    (b.weightedToDual w).IsPerfPair := by
  choose w' hw' using fun i => (hw i).exists_right_inv
  refine (b.isUnitSMul fun i => .of_mul_eq_one_right (w i) (hw' i)).isPerfPair_of_apply_eq_ite b _
    (.refl ι) fun i j => ?_
  rw [isUnitSMul_apply, b.weightedToDual_smul_apply hw', Equiv.refl_apply]
  exact if_congr eq_comm rfl rfl

/-- **The weighted bilinear form of a basis is positive definite for positive weights**, over a
linearly ordered semiring: `b.weightedToDual w x x`, the sum of the squares of the coordinates of
`x` weighted by `w`, is positive for `x ≠ 0`. -/
theorem posDef_toQuadraticMap_weightedToDual [LinearOrder R] [IsStrictOrderedRing R]
    [ExistsAddOfLE R] {w : ι → R} (hw : ∀ i, 0 < w i) :
    (LinearMap.BilinMap.toQuadraticMap (b.weightedToDual w)).PosDef := by
  intro x hx
  rw [LinearMap.BilinMap.toQuadraticMap_apply, weightedToDual_apply_eq_finsuppSum]
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (b.repr.map_ne_zero_iff.mpr hx)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hw j).le (mul_self_nonneg _))
    ⟨i, Finsupp.mem_support_iff.mpr hi, mul_pos (hw i) (mul_self_pos.mpr hi)⟩

/-! ### The bilinear form of a basis -/

/-- **The bilinear form of a basis is symmetric.** -/
theorem toDual_comm (x y : M) : b.toDual x y = b.toDual y x := by
  simpa using b.weightedToDual_comm (fun _ => 1) x y

/-- **The bilinear form of a basis is a symmetric bilinear form.** -/
theorem isSymm_toDual : LinearMap.BilinForm.IsSymm b.toDual :=
  LinearMap.BilinForm.isSymm_def.mpr b.toDual_comm

/-- **The bilinear form of a basis is nondegenerate.** -/
theorem nondegenerate_toDual : LinearMap.BilinForm.Nondegenerate b.toDual := by
  simpa using b.nondegenerate_weightedToDual (w := fun _ => 1) fun _ => one_mem _

/-- **The bilinear form of a basis is the dot product of coordinates**, summed over the support
of the coordinates of `x`. -/
theorem toDual_apply_eq_finsuppSum (x y : M) :
    b.toDual x y = (b.repr x).sum fun i c => c * b.repr y i := by
  simpa using b.weightedToDual_apply_eq_finsuppSum (fun _ => 1) x y

/-- **For the bilinear form of a basis, `b.toDual x x` is the sum of the squares of the coordinates
of `x`**, summed over the support of the coordinates. -/
theorem toDual_self_eq_finsuppSum_sq (x : M) :
    b.toDual x x = (b.repr x).sum fun _ c => c ^ 2 := by
  simp [toDual_apply_eq_finsuppSum, Finsupp.sum, sq]

/-- **The bilinear form of a finite basis is the dot product of coordinates.** -/
theorem toDual_apply_eq_sum [Fintype ι] (x y : M) :
    b.toDual x y = ∑ i, b.repr x i * b.repr y i :=
  (b.toDual_apply_eq_finsuppSum x y).trans (Finsupp.sum_fintype _ _ fun _ => zero_mul _)

/-- **The bilinear form of a basis over a linearly ordered semiring is positive definite**:
`b.toDual x x`, the sum of the squares of the coordinates of `x`, is positive for `x ≠ 0`. -/
theorem posDef_toQuadraticMap_toDual [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] :
    (LinearMap.BilinMap.toQuadraticMap b.toDual).PosDef := by
  simpa using b.posDef_toQuadraticMap_weightedToDual (w := fun _ => 1) fun _ => one_pos

/-- **The bilinear form of a basis is positive on the positive cone**: if `x` and `y` have
nonnegative coordinates and share a basis vector in their supports, then `b.toDual x y > 0`. -/
theorem toDual_pos [PartialOrder R] [IsStrictOrderedRing R] {x y : M}
    (hx : ∀ i, 0 ≤ b.repr x i) (hy : ∀ i, 0 ≤ b.repr y i) {i : ι} (hxi : 0 < b.repr x i)
    (hyi : 0 < b.repr y i) : 0 < b.toDual x y := by
  rw [toDual_apply_eq_finsuppSum]
  refine lt_of_lt_of_le (mul_pos hxi hyi) ?_
  exact Finset.single_le_sum (f := fun j => b.repr x j * b.repr y j)
    (fun j _ => mul_nonneg (hx j) (hy j)) (Finsupp.mem_support_iff.2 hxi.ne')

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
    simp only [map_sum, sum_apply, equivFinsuppOfBasisLeft_apply_tmul_apply,
      repr_self, Finsupp.single_apply, ite_smul, one_smul, zero_smul]
    rw [← b.repr.injective.eq_iff, Finsupp.ext_iff]
    refine forall_congr' fun l => ?_
    simp [Matrix.mul_apply, toMatrix_apply, Matrix.one_apply, Finsupp.single_apply,
      eq_comm (a := l)]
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

/-! ### Vectors of norm one and two for the form of a basis over `ℤ` -/

namespace Module.Basis

section AddCommMonoid

-- A `ℤ`-module structure on an additive commutative monoid suffices here, so these lemmas also
-- apply to `ℤ`-algebras given as semirings.
variable {M ι : Type*} [AddCommMonoid M] [Module ℤ M] [DecidableEq ι] (b : Basis ι ℤ M)

/-- The vectors of norm one in terms of their coordinates. -/
private theorem toDual_self_eq_one_iff_repr (x : M) :
    b.toDual x x = 1 ↔ ∃ i, b.repr x = Finsupp.single i 1 ∨ b.repr x = -Finsupp.single i 1 := by
  rw [toDual_self_eq_finsuppSum_sq, TauCeti.finsuppSum_sq_eq_one_iff]

/-- **The vectors of norm one with nonnegative coordinates in a basis over `ℤ` are the basis
vectors.** -/
theorem toDual_self_eq_one_iff_of_nonneg {x : M} (hx : ∀ i, 0 ≤ b.repr x i) :
    b.toDual x x = 1 ↔ ∃ i, x = b i := by
  rw [toDual_self_eq_one_iff_repr]
  refine exists_congr fun i => ?_
  rw [← b.repr.injective.eq_iff, b.repr_self, or_iff_left]
  intro h
  simpa [h] using hx i

/-- **The vectors of norm two for the form of a basis over `ℤ` are the `± b i ± b j` with
`i ≠ j`.** -/
theorem toDual_self_eq_two_iff (x : M) :
    b.toDual x x = 2 ↔ ∃ i j, i ≠ j ∧ ∃ u v : ℤˣ, x = (u : ℤ) • b i + (v : ℤ) • b j := by
  rw [toDual_self_eq_finsuppSum_sq, TauCeti.finsuppSum_sq_eq_two_iff]
  refine exists₂_congr fun i j => and_congr_right fun _ => exists₂_congr fun u v => ?_
  rw [← b.repr.injective.eq_iff]
  simp

/-- A vector with nonnegative coordinates has norm two for the form of a basis `b` over `ℤ` if and
only if it is the sum of two distinct basis vectors. -/
theorem toDual_self_eq_two_iff_of_nonneg {x : M} (hx : ∀ i, 0 ≤ b.repr x i) :
    b.toDual x x = 2 ↔ ∃ i j, i ≠ j ∧ x = b i + b j := by
  rw [toDual_self_eq_two_iff]
  refine exists₂_congr fun i j => and_congr_right fun hij => ⟨?_, fun h => ⟨1, 1, by simpa using h⟩⟩
  rintro ⟨u, v, rfl⟩
  have hu := hx i
  have hv := hx j
  simp only [map_add, map_smul, repr_self, _root_.add_apply, _root_.smul_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne hij.symm,
    smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hu hv
  obtain rfl : u = 1 := (Int.units_eq_one_or u).resolve_right fun h => by simp [h] at hu
  obtain rfl : v = 1 := (Int.units_eq_one_or v).resolve_right fun h => by simp [h] at hv
  simp

/-- For the form of a basis over `ℤ`, the norm of `x` equals the coordinate of `x` at `b i` exactly
when `x` is `0` or `b i`. Over `ℚ` this fails for `x = (b i + b j) / 2` with `i ≠ j`. -/
theorem toDual_self_eq_repr_iff (x : M) (i : ι) :
    b.toDual x x = b.repr x i ↔ x = 0 ∨ x = b i := by
  refine ⟨fun h => ?_, by rintro (rfl | rfl) <;> simp [toDual_apply]⟩
  have hsq : b.repr x i ^ 2 ≤ b.repr x i := by
    by_cases hi : b.repr x i = 0
    · simp [hi]
    · conv_rhs => rw [← h, toDual_self_eq_finsuppSum_sq]
      exact Finset.single_le_sum (f := fun j => b.repr x j ^ 2) (fun j _ => sq_nonneg _)
        (Finsupp.mem_support_iff.2 hi)
  have h01 : b.repr x i = 0 ∨ b.repr x i = 1 := by
    have h0 : 0 ≤ b.repr x i := by nlinarith
    have h1 : b.repr x i ≤ 1 := by nlinarith
    omega
  rcases h01 with hi | hi
  · refine Or.inl (not_not.1 fun hx => ?_)
    exact (b.posDef_toQuadraticMap_toDual x hx).ne' (h.trans hi)
  · refine Or.inr (b.repr.injective ?_)
    obtain ⟨j, hj | hj⟩ := (b.toDual_self_eq_one_iff_repr x).1 (h.trans hi)
    · rw [hj] at hi
      obtain ⟨rfl, -⟩ := Finsupp.single_apply_ne_zero.1 (hi.trans_ne one_ne_zero)
      rw [hj, repr_self]
    · rw [hj, neg_apply, Finsupp.single_apply] at hi
      split_ifs at hi
      omega

end AddCommMonoid

variable {M ι : Type*} [AddCommGroup M] [DecidableEq ι] (b : Basis ι ℤ M)

/-- **The vectors of norm one for the form of a basis over `ℤ` are the `± b i`.** Over `ℤ` a
nonzero square is at least `1`, so a sum of squares equal to `1` has exactly one nonzero term,
and that term is `1`. The analogue for a basis over `ℚ` fails: for `i ≠ j`, the vector
`x = (3 b i + 4 b j) / 5` has `b.toDual x x = 1`. -/
theorem toDual_self_eq_one_iff (x : M) : b.toDual x x = 1 ↔ ∃ i, x = b i ∨ x = -b i := by
  rw [toDual_self_eq_one_iff_repr]
  refine exists_congr fun i => or_congr ?_ ?_
  · rw [← b.repr_self, b.repr.injective.eq_iff]
  · rw [← b.repr_self, ← map_neg, b.repr.injective.eq_iff]

end Module.Basis
