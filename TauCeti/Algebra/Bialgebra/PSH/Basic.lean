/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Bilinear
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Bialgebra.Basic
import TauCeti.Data.Int.SumSquares
import TauCeti.LinearAlgebra.BilinearForm.BasisToDual

/-!
# Positive self-adjoint Hopf algebras

A *positive self-adjoint Hopf algebra* (PSH-algebra) in the sense of Zelevinsky is a connected
graded bialgebra `H` over `ℤ` together with a homogeneous `ℤ`-basis `Ω` such that

* the structure constants `c(α, β, γ)` of `basis α * basis β` along `basis γ` are nonnegative;
* the comultiplication is adjoint to the multiplication with respect to the bilinear form making
  `Ω` orthonormal: the coefficient of `basis α ⊗ basis β` in `Δ (basis γ)` is `c(α, β, γ)`.

We work with Mathlib's `Bialgebra ℤ H` over a `Semiring H`, so that the `ℤ`-module structure is
the one coming from `Algebra ℤ H`, and record the grading by a degree function on the basis with
finite homogeneous layers.

This file sets up the structure, the orthonormal form `PSHAlgebra.inner` on `H` and its
counterpart `PSHAlgebra.tensorInner` on `H ⊗[ℤ] H`, and the self-adjointness identity
`⟪x * y, z⟫ = ⟪x ⊗ y, Δ z⟫`. It then proves Zelevinsky's observation that a PSH-algebra is
automatically commutative and cocommutative. The argument only uses connectedness, homogeneity
and self-adjointness: by induction on `deg α + deg β`, the elements `basis α * basis β` and
`basis β * basis α` pair identically against every product of two positive-degree basis
elements, because `Δ` is multiplicative and products of lower total degree already commute; as
both elements are themselves such products, the form is positive definite, and so they are equal.

## Main declarations

* `TauCeti.PSHAlgebra`: the structure of a PSH-algebra on a `ℤ`-bialgebra.
* `TauCeti.PSHAlgebra.inner`: the bilinear form making the distinguished basis orthonormal.
* `TauCeti.PSHAlgebra.inner_mul`: self-adjointness, `⟪x * y, z⟫ = ⟪x ⊗ y, Δ z⟫`.
* `TauCeti.PSHAlgebra.mul_comm`, `TauCeti.PSHAlgebra.isMulCommutative`: every PSH-algebra is
  commutative.
* `TauCeti.PSHAlgebra.isCocomm`: every PSH-algebra is cocommutative.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Definition 3.0.1
  and §3.1.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- A positive self-adjoint Hopf algebra (PSH-algebra) of finite type over `ℤ`: a `Bialgebra ℤ H`
with a distinguished `ℤ`-basis `basis : Module.Basis Ω ℤ H` and a degree function on `Ω` with
finite layers, connected (the only basis element of degree `0` is `1`), such that multiplication
is homogeneous with nonnegative structure constants, and comultiplication has the same structure
constants as multiplication with respect to the tensor-product basis. -/
structure PSHAlgebra (H : Type*) (Ω : Type*) [Semiring H] [Bialgebra ℤ H] where
  /-- The distinguished `ℤ`-basis `Ω` of `H`. -/
  basis : Module.Basis Ω ℤ H
  /-- The degree of each basis element. -/
  deg : Ω → ℕ
  /-- Finite type: there are finitely many basis elements of each degree. -/
  finite_setOf_deg_eq : ∀ n : ℕ, {α : Ω | deg α = n}.Finite
  /-- The basis element equal to `1 : H`. -/
  one : Ω
  /-- The basis element `one` is `1 : H`. -/
  basis_one : basis one = 1
  /-- Connectedness: `one` is the only basis element of degree `0`. -/
  eq_one_of_deg_eq_zero : ∀ {α : Ω}, deg α = 0 → α = one
  /-- Homogeneity of multiplication: `basis α * basis β` lies in degree `deg α + deg β`. -/
  mul_repr_eq_zero_of_deg_ne : ∀ {α β γ : Ω},
    deg α + deg β ≠ deg γ → basis.repr (basis α * basis β) γ = 0
  /-- Positivity: the structure constants of multiplication are nonnegative. -/
  mul_repr_nonneg : ∀ α β γ : Ω, 0 ≤ basis.repr (basis α * basis β) γ
  /-- Self-adjointness: the structure constants of comultiplication with respect to
  `basis.tensorProduct basis` agree with those of multiplication. -/
  comul_repr : ∀ α β γ : Ω,
    (basis.tensorProduct basis).repr (Coalgebra.comul (R := ℤ) (basis γ)) (α, β) =
      basis.repr (basis α * basis β) γ

namespace PSHAlgebra

variable {H Ω : Type*} [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-! ### Degrees and layers -/

/-- The finite set `Ω_n` of basis elements of degree `n`. -/
noncomputable def layer (n : ℕ) : Finset Ω :=
  (P.finite_setOf_deg_eq n).toFinset

@[simp]
theorem mem_layer {n : ℕ} {α : Ω} : α ∈ P.layer n ↔ P.deg α = n := by
  simp [layer]

/-- The basis element `1` has degree `0`. This follows from homogeneity of `1 * 1 = 1`. -/
@[simp]
theorem deg_one : P.deg P.one = 0 := by
  by_contra h
  have h' : P.deg P.one + P.deg P.one ≠ P.deg P.one := by omega
  have := P.mul_repr_eq_zero_of_deg_ne h'
  rw [P.basis_one, one_mul, ← P.basis_one, Module.Basis.repr_self] at this
  simp at this

/-- Connectedness: a basis element has degree `0` exactly when it is `1`. -/
@[simp]
theorem deg_eq_zero_iff {α : Ω} : P.deg α = 0 ↔ α = P.one :=
  ⟨P.eq_one_of_deg_eq_zero, fun h => h ▸ P.deg_one⟩

@[simp]
theorem deg_pos_iff {α : Ω} : 0 < P.deg α ↔ α ≠ P.one := by
  rw [Nat.pos_iff_ne_zero, Ne, P.deg_eq_zero_iff]

/-- The coordinates of `1` in the distinguished basis. -/
@[simp]
theorem repr_one : P.basis.repr 1 = Finsupp.single P.one 1 := by
  rw [← P.basis_one, Module.Basis.repr_self]

/-! ### Coordinates of products -/

/-- The coordinates of a product in terms of the structure constants of multiplication. -/
theorem repr_mul (x y : H) (γ : Ω) :
    P.basis.repr (x * y) γ = (P.basis.repr x).sum fun α a => (P.basis.repr y).sum fun β b =>
      a * b * P.basis.repr (P.basis α * P.basis β) γ := by
  simpa [mul_assoc] using (LinearMap.sum_repr_mul_repr_mul (b₁' := P.basis) (b₂' := P.basis)
    (B := (LinearMap.mul ℤ H).compr₂ (P.basis.coord γ)) x y).symm

/-- The product of two elements with nonnegative coordinates has nonnegative coordinates. -/
theorem repr_mul_nonneg {x y : H} (hx : ∀ α, 0 ≤ P.basis.repr x α)
    (hy : ∀ α, 0 ≤ P.basis.repr y α) (γ : Ω) : 0 ≤ P.basis.repr (x * y) γ := by
  rw [repr_mul]
  exact Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ =>
    mul_nonneg (mul_nonneg (hx α) (hy β)) (P.mul_repr_nonneg α β γ)

/-- On the positive cone no cancellation occurs in a product: if `α` occurs in `x`, `β` occurs in
`y` and `γ` occurs in `basis α * basis β`, then `γ` occurs in `x * y`. -/
theorem repr_mul_ne_zero {x y : H} (hx : ∀ α, 0 ≤ P.basis.repr x α)
    (hy : ∀ α, 0 ≤ P.basis.repr y α) {α β γ : Ω} (hα : P.basis.repr x α ≠ 0)
    (hβ : P.basis.repr y β ≠ 0) (hγ : P.basis.repr (P.basis α * P.basis β) γ ≠ 0) :
    P.basis.repr (x * y) γ ≠ 0 := by
  have h (α β : Ω) : 0 ≤ P.basis.repr x α * P.basis.repr y β *
      P.basis.repr (P.basis α * P.basis β) γ :=
    mul_nonneg (mul_nonneg (hx α) (hy β)) (P.mul_repr_nonneg α β γ)
  rw [repr_mul]
  refine (Finset.sum_pos' (fun α _ => Finset.sum_nonneg fun β _ => h α β)
    ⟨α, Finsupp.mem_support_iff.2 hα, Finset.sum_pos' (fun β _ => h α β)
      ⟨β, Finsupp.mem_support_iff.2 hβ, (h α β).lt_of_ne' ?_⟩⟩).ne'
  exact mul_ne_zero (mul_ne_zero hα hβ) hγ

/-- A basis element occurring in `x * y` occurs in `basis α * basis β` for some `α` occurring in
`x` and some `β` occurring in `y`. -/
theorem exists_repr_ne_zero_of_repr_mul_ne_zero {x y : H} {γ : Ω}
    (h : P.basis.repr (x * y) γ ≠ 0) :
    ∃ α β, P.basis.repr x α ≠ 0 ∧ P.basis.repr y β ≠ 0 ∧
      P.basis.repr (P.basis α * P.basis β) γ ≠ 0 := by
  rw [repr_mul] at h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hα
  exact ⟨α, β, left_ne_zero_of_mul (left_ne_zero_of_mul hβ),
    right_ne_zero_of_mul (left_ne_zero_of_mul hβ), right_ne_zero_of_mul hβ⟩

/-- Degrees add up in products of basis elements. -/
theorem deg_eq_add_of_repr_mul_ne_zero {α β γ : Ω}
    (h : P.basis.repr (P.basis α * P.basis β) γ ≠ 0) : P.deg γ = P.deg α + P.deg β :=
  not_not.1 fun hne => h (P.mul_repr_eq_zero_of_deg_ne (Ne.symm hne))

/-! ### The orthonormal forms -/

/-- The symmetric bilinear form `⟪x, y⟫` on `H` making `P.basis` orthonormal. -/
noncomputable def inner : H →ₗ[ℤ] H →ₗ[ℤ] ℤ :=
  letI := Classical.decEq Ω
  P.basis.toDual

/-- The symmetric bilinear form on `H ⊗[ℤ] H` making `P.basis.tensorProduct P.basis`
orthonormal: the tensor square of `inner`. -/
noncomputable def tensorInner : H ⊗[ℤ] H →ₗ[ℤ] H ⊗[ℤ] H →ₗ[ℤ] ℤ :=
  LinearMap.BilinForm.tmul P.inner P.inner

/-- Pairing with a basis element extracts a coordinate. -/
@[simp]
theorem inner_basis_left (α : Ω) (x : H) : P.inner (P.basis α) x = P.basis.repr x α := by
  classical
  simp only [inner]
  convert P.basis.toDual_apply_right α x

@[simp]
theorem inner_basis_right (x : H) (α : Ω) : P.inner x (P.basis α) = P.basis.repr x α := by
  classical
  simp only [inner]
  convert P.basis.toDual_apply_left x α

/-- The form `⟪-, -⟫` is symmetric. -/
theorem inner_comm (x y : H) : P.inner x y = P.inner y x :=
  letI := Classical.decEq Ω
  P.basis.toDual_comm x y

/-- `⟪x, y⟫` is the dot product of the coordinate vectors of `x` and `y`. -/
theorem inner_apply (x y : H) :
    P.inner x y = (P.basis.repr x).sum fun α c => c * P.basis.repr y α :=
  letI := Classical.decEq Ω
  P.basis.toDual_apply_eq_finsuppSum x y

/-- The form `⟪-, -⟫` is positive semidefinite: `⟪x, x⟫` is a sum of squares. -/
theorem inner_self_nonneg (x : H) : 0 ≤ P.inner x x :=
  letI := Classical.decEq Ω
  P.basis.posDef_toQuadraticMap_toDual.nonneg x

/-- The form `⟪-, -⟫` is positive definite: `⟪x, x⟫ = 0` only for `x = 0`. -/
@[simp]
theorem inner_self_eq_zero_iff {x : H} : P.inner x x = 0 ↔ x = 0 :=
  letI := Classical.decEq Ω
  ⟨P.basis.posDef_toQuadraticMap_toDual.anisotropic x, fun h => by simp [h]⟩

/-- Elements of a PSH-algebra are determined by their pairings. -/
theorem ext_inner_right {x y : H} (h : ∀ z, P.inner x z = P.inner y z) : x = y :=
  P.basis.ext_elem fun α => by simpa using h (P.basis α)

/-- Positivity of the form on the positive cone: if `x` and `y` have nonnegative coordinates and
share a basis element in their supports, then `⟪x, y⟫ > 0`. -/
theorem inner_pos {x y : H} (hx : ∀ α, 0 ≤ P.basis.repr x α) (hy : ∀ α, 0 ≤ P.basis.repr y α)
    {α : Ω} (hxα : 0 < P.basis.repr x α) (hyα : 0 < P.basis.repr y α) : 0 < P.inner x y :=
  letI := Classical.decEq Ω
  P.basis.toDual_pos hx hy hxα hyα

/-- An element with nonnegative coordinates and `⟪x, x⟫ = 1` is a basis element. -/
theorem exists_eq_basis_of_inner_self_eq_one {x : H} (hx : ∀ α, 0 ≤ P.basis.repr x α)
    (h : P.inner x x = 1) : ∃ α, x = P.basis α := by
  have hsq : ((P.basis.repr x).sum fun _ c => c ^ 2) = 1 := by
    simpa only [inner_apply, Finsupp.sum, sq] using h
  obtain ⟨α, hα | hα⟩ := finsuppSum_sq_eq_one_iff.1 hsq
  · exact ⟨α, P.basis.repr.injective (by rw [hα, Module.Basis.repr_self])⟩
  · have := hx α
    simp [hα] at this

/-- The form on `H ⊗[ℤ] H` is the tensor square of the form on `H`. The factors are in the order
of `Module.Basis.tensorProduct_repr_tmul_apply`. -/
@[simp]
theorem tensorInner_tmul (x y x' y' : H) :
    P.tensorInner (x ⊗ₜ y) (x' ⊗ₜ y') = P.inner y y' * P.inner x x' := by
  rw [tensorInner, LinearMap.BilinForm.tmul, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]

/-- The form on `H ⊗[ℤ] H` is symmetric. -/
theorem tensorInner_comm (w w' : H ⊗[ℤ] H) : P.tensorInner w w' = P.tensorInner w' w := by
  have hP := LinearMap.BilinForm.isSymm_iff.1 (LinearMap.BilinForm.isSymm_def.mpr P.inner_comm)
  rw [tensorInner]
  exact (hP.tmul hP).eq w w'

/-- Pairing with a tensor-product basis element extracts a coordinate. -/
@[simp]
theorem tensorInner_basis_tmul_left (α β : Ω) (w : H ⊗[ℤ] H) :
    P.tensorInner (P.basis α ⊗ₜ P.basis β) w = (P.basis.tensorProduct P.basis).repr w (α, β) := by
  induction w using TensorProduct.inductionOn with
  | tmul x y => simp [Module.Basis.tensorProduct_repr_tmul_apply]
  | add w w' hw hw' => simp [hw, hw']

/-- Pairing against a tensor-product basis element on the right extracts a coordinate. -/
@[simp]
theorem tensorInner_basis_tmul_right (w : H ⊗[ℤ] H) (α β : Ω) :
    P.tensorInner w (P.basis α ⊗ₜ P.basis β) = (P.basis.tensorProduct P.basis).repr w (α, β) := by
  rw [tensorInner_comm, tensorInner_basis_tmul_left]

/-- Self-adjointness of multiplication and comultiplication: `⟪x * y, z⟫ = ⟪x ⊗ y, Δ z⟫`. -/
theorem inner_mul (x y z : H) :
    P.inner (x * y) z = P.tensorInner (x ⊗ₜ y) (Coalgebra.comul (R := ℤ) z) := by
  have key (α β : Ω) : P.inner (P.basis α * P.basis β) =
      (P.tensorInner (P.basis α ⊗ₜ P.basis β)).comp (Coalgebra.comul (R := ℤ)) :=
    P.basis.ext fun γ => by simp [P.comul_repr]
  have : (LinearMap.mul ℤ H).compr₂ (P.inner.flip z) =
      (TensorProduct.mk ℤ H H).compr₂ (P.tensorInner.flip (Coalgebra.comul (R := ℤ) z)) :=
    LinearMap.ext_basis P.basis P.basis fun α β => by simpa using congr($(key α β) z)
  exact congr($this x y)

/-! ### Commutativity -/

/-- If all products of basis elements of total degree `< N` commute, then `⟪basis γ, x * y⟫` is
symmetric in `x` and `y` whenever `deg γ < N`. -/
private theorem inner_basis_mul_comm_of_lt {N : ℕ}
    (ih : ∀ ρ τ : Ω, P.deg ρ + P.deg τ < N → P.basis ρ * P.basis τ = P.basis τ * P.basis ρ)
    {γ : Ω} (hγ : P.deg γ < N) (x y : H) :
    P.inner (P.basis γ) (x * y) = P.inner (P.basis γ) (y * x) := by
  have : (LinearMap.mul ℤ H).compr₂ (P.inner (P.basis γ)) =
      (LinearMap.mul ℤ H).flip.compr₂ (P.inner (P.basis γ)) := by
    refine LinearMap.ext_basis P.basis P.basis fun ρ τ => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      inner_basis_left]
    by_cases h : P.deg ρ + P.deg τ < N
    · rw [ih ρ τ h]
    · rw [P.mul_repr_eq_zero_of_deg_ne (by omega), P.mul_repr_eq_zero_of_deg_ne (by omega)]
  exact congr($this x y)

/-- The tensor version of `inner_basis_mul_comm_of_lt`: `⟪basis α ⊗ basis β, X * Y⟫` is
symmetric in `X, Y ∈ H ⊗ H` when `deg α, deg β < N`. -/
private theorem tensorInner_basis_mul_comm_of_lt {N : ℕ}
    (ih : ∀ ρ τ : Ω, P.deg ρ + P.deg τ < N → P.basis ρ * P.basis τ = P.basis τ * P.basis ρ)
    {α β : Ω} (hα : P.deg α < N) (hβ : P.deg β < N) (X Y : H ⊗[ℤ] H) :
    P.tensorInner (P.basis α ⊗ₜ P.basis β) (X * Y) =
      P.tensorInner (P.basis α ⊗ₜ P.basis β) (Y * X) := by
  have : (LinearMap.mul ℤ (H ⊗[ℤ] H)).compr₂ (P.tensorInner (P.basis α ⊗ₜ P.basis β)) =
      (LinearMap.mul ℤ (H ⊗[ℤ] H)).flip.compr₂ (P.tensorInner (P.basis α ⊗ₜ P.basis β)) := by
    refine LinearMap.ext_basis (P.basis.tensorProduct P.basis) (P.basis.tensorProduct P.basis)
      fun i j => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.flip_apply,
      Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul, tensorInner_tmul,
      P.inner_basis_mul_comm_of_lt ih hα, P.inner_basis_mul_comm_of_lt ih hβ]
  exact congr($this X Y)

/-- If `x` and `y` pair with themselves and each other in the same way, they are equal: this is
the positive definiteness of `⟪-, -⟫` applied to `x - y = x + (-1) • y`. -/
private theorem eq_of_inner_eq {x y : H} (hx : P.inner x x = P.inner y x)
    (hy : P.inner x y = P.inner y y) : x = y := by
  have hz : P.inner (x + (-1 : ℤ) • y) (x + (-1 : ℤ) • y) = 0 := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hx, hy]
    ring
  have hy' : (-1 : ℤ) • y + y = 0 := by
    rw [← one_smul ℤ y, smul_smul, ← add_smul]
    simp
  rw [← add_zero x, ← hy', ← add_assoc, P.inner_self_eq_zero_iff.1 hz, zero_add]

/-- The product of two basis elements does not depend on their order. -/
private theorem basis_mul_comm (α β : Ω) : P.basis α * P.basis β = P.basis β * P.basis α := by
  induction hN : P.deg α + P.deg β using Nat.strong_induction_on generalizing α β with
  | _ N ih =>
  have ih' : ∀ ρ τ : Ω, P.deg ρ + P.deg τ < N → P.basis ρ * P.basis τ = P.basis τ * P.basis ρ :=
    fun ρ τ h => ih _ h ρ τ rfl
  rcases eq_or_ne α P.one with rfl | hα
  · simp [P.basis_one]
  rcases eq_or_ne β P.one with rfl | hβ
  · simp [P.basis_one]
  have hα' := P.deg_pos_iff.2 hα
  have hβ' := P.deg_pos_iff.2 hβ
  -- `basis α * basis β` and `basis β * basis α` pair identically with every product
  -- `basis γ * basis δ` of basis elements of degree `< N`, since `Δ` is multiplicative.
  have pair (γ δ : Ω) (hγ : P.deg γ < N) (hδ : P.deg δ < N) :
      P.inner (P.basis γ * P.basis δ) (P.basis α * P.basis β) =
        P.inner (P.basis γ * P.basis δ) (P.basis β * P.basis α) := by
    rw [inner_mul, inner_mul, Bialgebra.comul_mul, Bialgebra.comul_mul,
      P.tensorInner_basis_mul_comm_of_lt ih' hγ hδ]
  refine P.eq_of_inner_eq ?_ ?_
  · rw [pair α β (by omega) (by omega), P.inner_comm]
  · rw [P.inner_comm, pair β α (by omega) (by omega), P.inner_comm (P.basis β * P.basis α)]

/-- **Zelevinsky**: multiplication in a PSH-algebra is commutative. Only connectedness,
homogeneity and self-adjointness are used, not positivity of the structure constants. -/
protected theorem mul_comm (P : PSHAlgebra H Ω) (x y : H) : x * y = y * x := by
  have : LinearMap.mul ℤ H = (LinearMap.mul ℤ H).flip :=
    LinearMap.ext_basis P.basis P.basis fun α β => by simpa using P.basis_mul_comm α β
  exact congr($this x y)

/-- **Zelevinsky**: every PSH-algebra is commutative. -/
theorem isMulCommutative (P : PSHAlgebra H Ω) : IsMulCommutative H :=
  .of_comm P.mul_comm

/-- **Zelevinsky**: every PSH-algebra is cocommutative. -/
theorem isCocomm (P : PSHAlgebra H Ω) : Coalgebra.IsCocomm ℤ H := by
  classical
  refine ⟨P.basis.ext fun γ => (P.basis.tensorProduct P.basis).ext_elem fun ⟨α, β⟩ => ?_⟩
  -- Swapping the tensor factors of `Δ (basis γ)` swaps the pairing basis element.
  have hcomm : (P.tensorInner (P.basis α ⊗ₜ P.basis β)).comp
      (TensorProduct.comm ℤ H H).toLinearMap = P.tensorInner (P.basis β ⊗ₜ P.basis α) :=
    TensorProduct.ext' fun x y => by simp [mul_comm]
  have h := congr($hcomm (Coalgebra.comul (R := ℤ) (P.basis γ)))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, tensorInner_basis_tmul_left] at h ⊢
  rw [h, P.comul_repr, P.comul_repr, P.basis_mul_comm]

end PSHAlgebra

end TauCeti
