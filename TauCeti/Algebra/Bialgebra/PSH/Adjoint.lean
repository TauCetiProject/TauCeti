/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.Algebra.Bialgebra.PSH.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map

/-!
# Adjoint multiplication operators and primitive elements of a PSH-algebra

For an element `x` of a PSH-algebra `H`, the *adjoint multiplication operator*
`x* : H →ₗ[ℤ] H` is the adjoint of left multiplication by `x` with respect to the orthonormal form:
`⟪x* y, z⟫ = ⟪y, x * z⟫`. Since comultiplication is adjoint to multiplication, it is the
contraction `x* y = (⟪x, -⟫ ⊗ id) (Δ y)`, which is how it is defined here; in the language of
symmetric functions it is the skewing operator `x^⊥`.

The operators `ρ*` for the primitive basis elements `ρ` are the main tool of Zelevinsky's
structure theory. This file proves:

* a basis element `ρ` of positive degree is primitive exactly when no product of two basis
  elements of positive degree has `ρ` in its support;
* for a basis element `ρ`, the operator `ρ*` has nonnegative coordinates on basis elements and
  lowers degrees by `deg ρ`;
* there is no cancellation among nonnegative coordinates: if `x* y = 0` for elements `x` and `y`
  with nonnegative coordinates, then `α* y = 0` and `x* β = 0` for all basis elements `α` in the
  support of `x` and `β` in the support of `y`;
* the general Leibniz rule: `x* (y * z) = ∑ᵢ aᵢ* y * bᵢ* z` if `Δ x = ∑ᵢ aᵢ ⊗ bᵢ`;
* for a primitive element `p`, the operator `p*` is a derivation; in a commutative PSH-algebra it
  is a `Derivation ℤ H H`;
* for a primitive element `p` and every `x`, `x* (p * y) = p * x* y + (p* x)* y`;
* the Heisenberg (Weyl) relations: for primitive basis elements `ρ ≠ ρ'`, `ρ*` commutes with
  multiplication by `ρ'`, while `ρ* (ρ * x) = ρ * ρ* x + x`;
* every nonzero nonnegative combination of basis elements of positive degree is not killed by all
  the operators `ρ*` with `ρ` a primitive basis element.

Along the way we identify the counit with pairing against `1`.

## Main declarations

* `TauCeti.PSHAlgebra.adjoint`: the adjoint multiplication operators `x ↦ x*`.
* `TauCeti.PSHAlgebra.inner_adjoint`, `TauCeti.PSHAlgebra.inner_adjoint_right`:
  `⟪x* y, z⟫ = ⟪y, x * z⟫` and `⟪y, x* z⟫ = ⟪x * y, z⟫`.
* `TauCeti.PSHAlgebra.eq_adjoint_iff`: the first of these identities characterizes `x*`.
* `TauCeti.PSHAlgebra.inner_one_left`: the counit is `⟪1, -⟫`.
* `TauCeti.PSHAlgebra.isPrimitiveElem_basis_iff`: primitivity of a basis element in terms of the
  structure constants.
* `TauCeti.PSHAlgebra.primitives`: the set of primitive basis elements, and
  `TauCeti.PSHAlgebra.primitivesLE`: the finite set of those of degree at most `n`.
* `TauCeti.PSHAlgebra.adjoint_basis_apply_eq_zero_of_repr_ne_zero`,
  `TauCeti.PSHAlgebra.adjoint_apply_basis_eq_zero_of_repr_ne_zero`: the absence of cancellation.
* `TauCeti.PSHAlgebra.adjoint_apply_mul`: the general Leibniz rule.
* `TauCeti.PSHAlgebra.adjoint_mul_of_isPrimitiveElem`, `TauCeti.PSHAlgebra.derivation`: `p*` is
  a derivation for primitive `p`.
* `TauCeti.PSHAlgebra.adjoint_apply_mul_left_of_isPrimitiveElem`: the commutation of `x*` with
  multiplication by a primitive element.
* `TauCeti.PSHAlgebra.adjoint_basis_basis_mul_of_ne`,
  `TauCeti.PSHAlgebra.adjoint_basis_basis_mul_self`: the Heisenberg relations.
* `TauCeti.PSHAlgebra.exists_isPrimitiveElem_adjoint_basis_ne_zero`,
  `TauCeti.PSHAlgebra.exists_isPrimitiveElem_adjoint_ne_zero`: positive-degree elements are
  detected by the operators `ρ*`.

## References

* A. V. Zelevinsky, *Representations of Finite Classical Groups: A Hopf Algebra Approach*,
  Lecture Notes in Mathematics 869, Springer, 1981.
* D. Grinberg and V. Reiner, *Hopf Algebras in Combinatorics*, arXiv:1409.8356, Proposition 2.8.2
  and §3.2 (proof of Proposition 3.2.7).
-/

public section

open scoped TensorProduct

namespace TauCeti

namespace PSHAlgebra

variable {H Ω : Type*}

section Semiring

variable [Semiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-- The form on `H ⊗ H` against the contraction of `w` by `⟪x, -⟫` in the first factor. -/
private theorem inner_lid_rTensor (x z : H) (w : H ⊗[ℤ] H) :
    P.inner (TensorProduct.lid ℤ H ((P.inner x).rTensor H w)) z = P.tensorInner (x ⊗ₜ z) w := by
  induction w using TensorProduct.inductionOn with
  | tmul a b => simp [P.inner_comm x a, P.inner_comm z b, mul_comm]
  | add w w' hw hw' => simp [hw, hw']

/-! ### The adjoint multiplication operators -/

/-- The adjoint multiplication operator `x* = P.adjoint x`, characterized by
`⟪x* y, z⟫ = ⟪y, x * z⟫` (`inner_adjoint`). It is the contraction `(⟪x, -⟫ ⊗ id) ∘ Δ`, that is
the matrix coefficient of the regular comodule `H` attached to the functional `⟪x, -⟫`. -/
noncomputable def adjoint : H →ₗ[ℤ] Module.End ℤ H :=
  (Comodule.matrixCoefficientBilinear (R := ℤ) (C := H) (M := H)).comp P.inner

/-- `x* y` is the matrix coefficient of the regular comodule `H` at `⟪x, -⟫` and `y`. -/
theorem adjoint_apply_eq_matrixCoefficient (x y : H) :
    P.adjoint x y = Comodule.matrixCoefficient (R := ℤ) (C := H) (P.inner x) y :=
  (rfl)

/-- The definition of `x*` as a contraction of `Δ y`. -/
theorem adjoint_apply (x y : H) :
    P.adjoint x y = TensorProduct.lid ℤ H ((P.inner x).rTensor H (Coalgebra.comul (R := ℤ) y)) :=
  (rfl)

/-- The defining property of `x*`: it is the adjoint of left multiplication by `x`. -/
@[simp]
theorem inner_adjoint (x y z : H) : P.inner (P.adjoint x y) z = P.inner y (x * z) := by
  rw [adjoint_apply, inner_lid_rTensor, P.inner_comm y, inner_mul]

/-- The mirror image of `inner_adjoint`, with the operator `x*` on the second argument of the form:
`⟪y, x* z⟫ = ⟪x * y, z⟫`. -/
@[simp]
theorem inner_adjoint_right (x y z : H) : P.inner y (P.adjoint x z) = P.inner (x * y) z := by
  rw [P.inner_comm, inner_adjoint, P.inner_comm]

/-- `x*` is the unique operator adjoint to left multiplication by `x`. -/
theorem eq_adjoint_iff {x : H} {f : Module.End ℤ H} :
    f = P.adjoint x ↔ ∀ y z, P.inner (f y) z = P.inner y (x * z) := by
  refine ⟨fun h y z => h ▸ P.inner_adjoint x y z, fun h => LinearMap.ext fun y =>
    P.ext_inner_right fun z => by rw [h, inner_adjoint]⟩

/-- The coordinates of `x* y`. -/
theorem repr_adjoint (x y : H) (γ : Ω) :
    P.basis.repr (P.adjoint x y) γ = P.inner y (x * P.basis γ) := by
  rw [← inner_basis_right, inner_adjoint]

/-- `1*` is the identity. -/
@[simp]
theorem adjoint_one : P.adjoint 1 = LinearMap.id :=
  (P.eq_adjoint_iff.2 fun y z => by simp).symm

/-- `x ↦ x*` reverses products: `(x * y)* = y* ∘ x*`. -/
theorem adjoint_mul (x y : H) : P.adjoint (x * y) = P.adjoint y ∘ₗ P.adjoint x :=
  (P.eq_adjoint_iff.2 fun w z => by simp [inner_adjoint, mul_assoc]).symm

/-- The coordinates of `ρ* β` are the structure constants `c(ρ, γ, β)`. -/
theorem repr_adjoint_basis (ρ β γ : Ω) :
    P.basis.repr (P.adjoint (P.basis ρ) (P.basis β)) γ =
      P.basis.repr (P.basis ρ * P.basis γ) β := by
  rw [repr_adjoint, inner_basis_left]

/-- A basis element `β` is not killed by `x*` exactly when it occurs in `x * basis γ` for some basis
element `γ`. -/
theorem adjoint_apply_basis_ne_zero_iff {x : H} {β : Ω} :
    P.adjoint x (P.basis β) ≠ 0 ↔ ∃ γ, P.basis.repr (x * P.basis γ) β ≠ 0 := by
  rw [← map_ne_zero_iff _ P.basis.repr.injective, Finsupp.ne_iff]
  simp only [zero_apply, repr_adjoint, inner_basis_left]

/-- `ρ*` has nonnegative coordinates on basis elements. -/
theorem repr_adjoint_basis_nonneg (ρ β γ : Ω) :
    0 ≤ P.basis.repr (P.adjoint (P.basis ρ) (P.basis β)) γ := by
  rw [repr_adjoint_basis]
  exact P.mul_repr_nonneg ρ γ β

/-- `ρ*` is homogeneous of degree `-deg ρ` on basis elements. -/
theorem repr_adjoint_basis_eq_zero_of_deg_ne {ρ β γ : Ω} (h : P.deg ρ + P.deg γ ≠ P.deg β) :
    P.basis.repr (P.adjoint (P.basis ρ) (P.basis β)) γ = 0 := by
  rw [repr_adjoint_basis]
  exact P.mul_repr_eq_zero_of_deg_ne h

/-- The operators `x*` commute with each other: `x* (y* z) = y* (x* z)`. -/
theorem adjoint_adjoint_comm (x y z : H) :
    P.adjoint x (P.adjoint y z) = P.adjoint y (P.adjoint x z) := by
  rw [← LinearMap.comp_apply, ← adjoint_mul, P.mul_comm, adjoint_mul, LinearMap.comp_apply]

/-- If `x` and `y` have nonnegative coordinates, then so has `x* y`. -/
theorem repr_adjoint_nonneg {x y : H} (hx : ∀ α, 0 ≤ P.basis.repr x α)
    (hy : ∀ α, 0 ≤ P.basis.repr y α) (γ : Ω) : 0 ≤ P.basis.repr (P.adjoint x y) γ :=
  P.basis.repr_map_nonneg P.basis (P.adjoint.flip y)
    (fun α => P.basis.repr_map_nonneg P.basis (P.adjoint (P.basis α))
      (P.repr_adjoint_basis_nonneg α) hy) hx γ

/-- There is no cancellation among nonnegative coordinates: if `x` and `y` have nonnegative
coordinates and `x* y = 0`, then `x* α = 0` for every basis element `α` in the support of `y`. -/
theorem adjoint_apply_basis_eq_zero_of_repr_ne_zero {x y : H} (hx : ∀ α, 0 ≤ P.basis.repr x α)
    (hy : ∀ α, 0 ≤ P.basis.repr y α) (h : P.adjoint x y = 0) {α : Ω}
    (hα : P.basis.repr y α ≠ 0) : P.adjoint x (P.basis α) = 0 := by
  refine P.basis.ext_elem fun γ => ?_
  rw [map_zero, zero_apply, repr_adjoint, inner_basis_left]
  by_contra hne
  have hxγ := P.basis.repr_mul_nonneg P.mul_repr_nonneg hx (P.basis.repr_self_nonneg γ)
  have hpos := P.inner_pos hy hxγ ((hy α).lt_of_ne' hα) ((hxγ α).lt_of_ne' hne)
  rw [← inner_adjoint, h, map_zero, LinearMap.zero_apply] at hpos
  exact hpos.false

/-- There is no cancellation among nonnegative coordinates: if `x` and `y` have nonnegative
coordinates and `x* y = 0`, then `α* y = 0` for every basis element `α` in the support of `x`. -/
theorem adjoint_basis_apply_eq_zero_of_repr_ne_zero {x y : H} (hx : ∀ α, 0 ≤ P.basis.repr x α)
    (hy : ∀ α, 0 ≤ P.basis.repr y α) (h : P.adjoint x y = 0) {α : Ω}
    (hα : P.basis.repr x α ≠ 0) : P.adjoint (P.basis α) y = 0 := by
  refine P.basis.ext_elem fun γ => ?_
  -- The coordinate of `α* y` at `γ` is that of `γ* y` at `α`.
  rw [map_zero, zero_apply, repr_adjoint, P.mul_comm, ← repr_adjoint]
  by_contra hne
  have hγy := P.repr_adjoint_nonneg (P.basis.repr_self_nonneg γ) hy
  have hpos := P.inner_pos hγy hx ((hγy α).lt_of_ne' hne) ((hx α).lt_of_ne' hα)
  rw [inner_adjoint, P.mul_comm, ← inner_adjoint, h, map_zero, LinearMap.zero_apply] at hpos
  exact hpos.false

/-- If `x` and `y` have nonnegative coordinates and `x* y = 0`, then `x*` kills every basis element
`α` with `α* y ≠ 0`, that is every `α` such that `y` pairs nontrivially with a multiple of `α`. -/
theorem adjoint_apply_basis_eq_zero_of_adjoint_basis_apply_ne_zero {x y : H}
    (hx : ∀ α, 0 ≤ P.basis.repr x α) (hy : ∀ α, 0 ≤ P.basis.repr y α) (h : P.adjoint x y = 0)
    {α : Ω} (hα : P.adjoint (P.basis α) y ≠ 0) : P.adjoint x (P.basis α) = 0 := by
  contrapose! hα
  obtain ⟨γ, hγ⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff _ P.basis.repr.injective).2 hα)
  rw [zero_apply, repr_adjoint, inner_basis_left] at hγ
  refine P.adjoint_basis_apply_eq_zero_of_repr_ne_zero
    (P.basis.repr_mul_nonneg P.mul_repr_nonneg hx (P.basis.repr_self_nonneg γ)) hy ?_ hγ
  rw [adjoint_mul, LinearMap.comp_apply, h, map_zero]

/-! ### The counit -/

/-- The counit of a PSH-algebra is pairing against `1`. -/
theorem inner_one_left (x : H) : P.inner 1 x = Coalgebra.counit (R := ℤ) x := by
  -- The counit of the matrix coefficient `1* x = x` is `⟪1, x⟫`.
  have h := Comodule.counit_matrixCoefficient (R := ℤ) (C := H) (P.inner 1) x
  rwa [← adjoint_apply_eq_matrixCoefficient, adjoint_one, LinearMap.id_apply, eq_comm] at h

/-- The counit vanishes on basis elements other than `1`. -/
theorem counit_basis_of_ne {α : Ω} (hα : α ≠ P.one) :
    Coalgebra.counit (R := ℤ) (P.basis α) = 0 := by
  rw [← inner_one_left, ← P.basis_one, inner_basis_left, Module.Basis.repr_self,
    Finsupp.single_eq_of_ne hα.symm]

/-- `x* 1 = ε(x) • 1`. -/
@[simp]
theorem adjoint_apply_one (x : H) : P.adjoint x 1 = Coalgebra.counit (R := ℤ) x • 1 :=
  P.ext_inner_right fun z => by
    simp [inner_adjoint, inner_one_left, Bialgebra.counit_mul]

/-! ### Primitive basis elements -/

/-- A basis element `ρ` is primitive exactly when it has positive degree and no product of two
basis elements of positive degree has `ρ` in its support. -/
theorem isPrimitiveElem_basis_iff {ρ : Ω} :
    Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) ↔
      0 < P.deg ρ ∧ ∀ α β : Ω, 0 < P.deg α → 0 < P.deg β →
        P.basis.repr (P.basis α * P.basis β) ρ = 0 := by
  classical
  constructor
  · intro hρ
    have hρ1 : ρ ≠ P.one := by
      rintro rfl
      simpa [P.basis_one] using hρ.counit_eq_zero
    refine ⟨P.deg_pos_iff.2 hρ1, fun α β hα hβ => ?_⟩
    have h := congr((P.basis.tensorProduct P.basis).repr $(hρ.comul_eq_tmul_add_tmul) (α, β))
    rw [P.comul_repr] at h
    rw [h]
    simp [Module.Basis.tensorProduct_repr_tmul_apply, Finsupp.single_apply,
      P.deg_pos_iff.1 hα, P.deg_pos_iff.1 hβ]
  · rintro ⟨hρ, h⟩
    have hρ1 := P.deg_pos_iff.1 hρ
    refine ⟨P.counit_basis_of_ne hρ1, (P.basis.tensorProduct P.basis).ext_elem fun ⟨α, β⟩ => ?_⟩
    rw [P.comul_repr]
    simp only [map_add, add_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      repr_one, Module.Basis.repr_self]
    rcases eq_or_ne α P.one with rfl | hα
    · rw [P.basis_one, one_mul, Module.Basis.repr_self]
      simp [Finsupp.single_apply, hρ1, eq_comm]
    rcases eq_or_ne β P.one with rfl | hβ
    · rw [P.basis_one, mul_one, Module.Basis.repr_self]
      simp [Finsupp.single_apply, hρ1, eq_comm]
    rw [h α β (P.deg_pos_iff.2 hα) (P.deg_pos_iff.2 hβ)]
    simp [Finsupp.single_apply, hα, hβ, eq_comm]

/-- The set `𝒞` of primitive basis elements of a PSH-algebra. -/
def primitives : Set Ω :=
  {ρ | Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)}

@[simp]
theorem mem_primitives {ρ : Ω} :
    ρ ∈ P.primitives ↔ Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) :=
  Iff.rfl

/-- The members of `P.primitives` are primitive elements of `H`. -/
theorem isPrimitiveElem_basis (ρ : P.primitives) :
    Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) :=
  ρ.property

/-- Primitive basis elements have positive degree. -/
theorem deg_primitives_pos (ρ : P.primitives) : 0 < P.deg ρ :=
  (P.isPrimitiveElem_basis_iff.1 ρ.property).1

/-- There are finitely many primitive basis elements of degree at most `n`. -/
theorem finite_setOf_deg_primitives_le (n : ℕ) : {ρ : P.primitives | P.deg ρ ≤ n}.Finite :=
  ((Set.finite_Iic n).preimage' fun m _ => P.finite_setOf_deg_eq m).preimage
    Subtype.val_injective.injOn

/-- The finite set of primitive basis elements of degree at most `n`. -/
noncomputable def primitivesLE (n : ℕ) : Finset P.primitives :=
  (P.finite_setOf_deg_primitives_le n).toFinset

@[simp]
theorem mem_primitivesLE {n : ℕ} {ρ : P.primitives} : ρ ∈ P.primitivesLE n ↔ P.deg ρ ≤ n := by
  simp [primitivesLE]

/-- For a basis element `ρ` of positive degree and a primitive basis element `ρ' ≠ ρ`,
`ρ* ρ' = 0`. -/
theorem adjoint_basis_basis_of_ne {ρ ρ' : Ω} (hρ : 0 < P.deg ρ)
    (hρ' : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ')) (hne : ρ ≠ ρ') :
    P.adjoint (P.basis ρ) (P.basis ρ') = 0 := by
  obtain ⟨-, h⟩ := P.isPrimitiveElem_basis_iff.1 hρ'
  refine P.basis.ext_elem fun γ => ?_
  rw [repr_adjoint_basis, map_zero, zero_apply]
  rcases eq_or_ne γ P.one with rfl | hγ
  · rw [P.basis_one, mul_one, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]
  · exact h ρ γ hρ (P.deg_pos_iff.2 hγ)

/-- For a primitive basis element `ρ`, `ρ* ρ = 1`. -/
@[simp]
theorem adjoint_basis_basis_self {ρ : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ)) :
    P.adjoint (P.basis ρ) (P.basis ρ) = 1 := by
  obtain ⟨hρ0, h⟩ := P.isPrimitiveElem_basis_iff.1 hρ
  refine P.basis.ext_elem fun γ => ?_
  rw [repr_adjoint_basis, ← P.basis_one, Module.Basis.repr_self]
  rcases eq_or_ne γ P.one with rfl | hγ
  · rw [P.basis_one, mul_one, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_same]
  · rw [h ρ γ hρ0 (P.deg_pos_iff.2 hγ), Finsupp.single_eq_of_ne hγ]

/-! ### Primitive elements act by derivations -/

/-- The tensor version of `inner_adjoint`: `⟪a ⊗ b, (u ⊗ v) * W⟫ = ⟪u* a ⊗ v* b, W⟫`. -/
theorem tensorInner_tmul_mul (a b u v : H) (W : H ⊗[ℤ] H) :
    P.tensorInner (a ⊗ₜ b) ((u ⊗ₜ v) * W) = P.tensorInner (P.adjoint u a ⊗ₜ P.adjoint v b) W := by
  induction W using TensorProduct.inductionOn with
  | tmul w w' => simp [Algebra.TensorProduct.tmul_mul_tmul, inner_adjoint]
  | add W W' hW hW' => simp [mul_add, hW, hW']

/-- **The general Leibniz rule**: if `Δ x = ∑ᵢ aᵢ ⊗ bᵢ`, then `x* (y * z) = ∑ᵢ aᵢ* y * bᵢ* z`. -/
theorem adjoint_apply_mul {ι : Type*} {s : Finset ι} {x : H} {a b : ι → H}
    (hx : Coalgebra.comul (R := ℤ) x = ∑ i ∈ s, a i ⊗ₜ b i) (y z : H) :
    P.adjoint x (y * z) = ∑ i ∈ s, P.adjoint (a i) y * P.adjoint (b i) z :=
  P.ext_inner_right fun w => by
    simp [inner_mul, Bialgebra.comul_mul, hx, Finset.sum_mul, tensorInner_tmul_mul]

/-- **Leibniz rule.** For a primitive element `p`, the operator `p*` is a derivation. -/
theorem adjoint_mul_of_isPrimitiveElem {p : H} (hp : Bialgebra.IsPrimitiveElem ℤ p) (x y : H) :
    P.adjoint p (x * y) = P.adjoint p x * y + x * P.adjoint p y := by
  -- `Δ p = 1 ⊗ p + p ⊗ 1` is a sum of two pure tensors.
  have h : Coalgebra.comul (R := ℤ) p = ∑ i : Fin 2, ![1, p] i ⊗ₜ[ℤ] ![p, 1] i := by
    simp [hp.comul_eq_tmul_add_tmul, Fin.sum_univ_two]
  rw [P.adjoint_apply_mul h, Fin.sum_univ_two, add_comm]
  simp

/-- **Commutation relation** of the operator `x*` with multiplication by a primitive element `p`:
`x* (p * y) = p * x* y + (p* x)* y`. -/
theorem adjoint_apply_mul_left_of_isPrimitiveElem {p : H} (hp : Bialgebra.IsPrimitiveElem ℤ p)
    (x y : H) : P.adjoint x (p * y) = p * P.adjoint x y + P.adjoint (P.adjoint p x) y :=
  P.ext_inner_right fun z => by
    rw [inner_adjoint, ← inner_adjoint_right, P.adjoint_mul_of_isPrimitiveElem hp, map_add,
      map_add, LinearMap.add_apply, ← inner_adjoint_right, inner_adjoint, inner_adjoint, add_comm]

/-- **Heisenberg relation** for distinct primitive basis elements: `ρ*` commutes with
multiplication by `ρ'`. -/
theorem adjoint_basis_basis_mul_of_ne {ρ ρ' : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (hρ' : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ')) (hne : ρ ≠ ρ') (x : H) :
    P.adjoint (P.basis ρ) (P.basis ρ' * x) = P.basis ρ' * P.adjoint (P.basis ρ) x := by
  rw [P.adjoint_mul_of_isPrimitiveElem hρ,
    P.adjoint_basis_basis_of_ne (P.isPrimitiveElem_basis_iff.1 hρ).1 hρ' hne, zero_mul, zero_add]

/-- **Heisenberg relation** for a primitive basis element: `ρ* (ρ * x) = ρ * ρ* x + x`. -/
theorem adjoint_basis_basis_mul_self {ρ : Ω} (hρ : Bialgebra.IsPrimitiveElem ℤ (P.basis ρ))
    (x : H) : P.adjoint (P.basis ρ) (P.basis ρ * x) = P.basis ρ * P.adjoint (P.basis ρ) x + x := by
  rw [P.adjoint_mul_of_isPrimitiveElem hρ, P.adjoint_basis_basis_self hρ, one_mul, add_comm]

/-! ### Exhaustion by the primitive adjoint operators -/

/-- Every basis element of positive degree is moved by `ρ*` for some primitive basis element
`ρ`. -/
theorem exists_isPrimitiveElem_adjoint_basis_ne_zero {α : Ω} (hα : 0 < P.deg α) :
    ∃ ρ, Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) ∧ P.adjoint (P.basis ρ) (P.basis α) ≠ 0 := by
  induction hN : P.deg α using Nat.strong_induction_on generalizing α with
  | _ N ih =>
  by_cases hprim : Bialgebra.IsPrimitiveElem ℤ (P.basis α)
  · refine ⟨α, hprim, ?_⟩
    rw [P.adjoint_basis_basis_self hprim, ← P.basis_one]
    exact P.basis.ne_zero _
  -- Otherwise `α` occurs in a product `β * γ` of basis elements of positive degree.
  obtain ⟨β, γ, hβ, hγ, hβγ⟩ : ∃ β γ : Ω, 0 < P.deg β ∧ 0 < P.deg γ ∧
      P.basis.repr (P.basis β * P.basis γ) α ≠ 0 := by
    by_contra! h
    exact hprim (P.isPrimitiveElem_basis_iff.2 ⟨hα, h⟩)
  have hdeg := P.deg_eq_add_of_repr_mul_ne_zero hβγ
  -- By induction some `ρ*` moves `γ`, so `ρ * δ` contains `γ` for some basis element `δ`.
  obtain ⟨ρ, hρ, hργ⟩ := ih (P.deg γ) (by omega) hγ rfl
  obtain ⟨δ, hδ⟩ := P.adjoint_apply_basis_ne_zero_iff.1 hργ
  refine ⟨ρ, hρ, fun h0 => ?_⟩
  -- Then `⟪ρ* α, β * δ⟫ = ⟪β* α, ρ * δ⟫ > 0`, since both share `γ` in their supports.
  have hpos : 0 < P.inner (P.adjoint (P.basis β) (P.basis α)) (P.basis ρ * P.basis δ) :=
    P.inner_pos (P.repr_adjoint_basis_nonneg β α) (P.mul_repr_nonneg ρ δ)
      (α := γ) (by rw [repr_adjoint_basis]; exact (P.mul_repr_nonneg β γ α).lt_of_ne' hβγ)
      ((P.mul_repr_nonneg ρ δ γ).lt_of_ne' hδ)
  rw [inner_adjoint, ← mul_assoc, P.mul_comm (P.basis β), mul_assoc, ← inner_adjoint, h0,
    LinearMap.map_zero, LinearMap.zero_apply] at hpos
  exact hpos.false

/-- **Exhaustion.** A nonzero element with nonnegative coordinates supported in positive degrees
is moved by `ρ*` for some primitive basis element `ρ`. -/
theorem exists_isPrimitiveElem_adjoint_ne_zero {x : H} (hx : x ≠ 0)
    (hnonneg : ∀ α, 0 ≤ P.basis.repr x α) (hone : P.basis.repr x P.one = 0) :
    ∃ ρ, Bialgebra.IsPrimitiveElem ℤ (P.basis ρ) ∧ P.adjoint (P.basis ρ) x ≠ 0 := by
  obtain ⟨α, hα⟩ := Finsupp.ne_iff.1 ((map_ne_zero_iff _ P.basis.repr.injective).2 hx)
  rw [zero_apply] at hα
  have hα1 : α ≠ P.one := by rintro rfl; exact hα hone
  obtain ⟨ρ, hρ, hρα⟩ := P.exists_isPrimitiveElem_adjoint_basis_ne_zero (P.deg_pos_iff.2 hα1)
  obtain ⟨δ, hδ⟩ := P.adjoint_apply_basis_ne_zero_iff.1 hρα
  refine ⟨ρ, hρ, fun h0 => ?_⟩
  -- `⟪ρ* x, δ⟫ = ⟪x, ρ * δ⟫ > 0`, since both `x` and `ρ * δ` contain `α`.
  have hpos : 0 < P.inner x (P.basis ρ * P.basis δ) :=
    P.inner_pos hnonneg (P.mul_repr_nonneg ρ δ) ((hnonneg α).lt_of_ne' hα)
      ((P.mul_repr_nonneg ρ δ α).lt_of_ne' hδ)
  rw [← inner_adjoint, h0, LinearMap.map_zero, LinearMap.zero_apply] at hpos
  exact hpos.false

end Semiring

/-! ### The bundled derivation -/

section CommSemiring

variable [CommSemiring H] [Bialgebra ℤ H] (P : PSHAlgebra H Ω)

/-- For a primitive element `p` of a commutative PSH-algebra, `p*` as a `Derivation`. -/
noncomputable def derivation {p : H} (hp : Bialgebra.IsPrimitiveElem ℤ p) : Derivation ℤ H H where
  toLinearMap := P.adjoint p
  map_one_eq_zero' := by rw [adjoint_apply_one, hp.counit_eq_zero, zero_smul]
  leibniz' a b := by
    rw [P.adjoint_mul_of_isPrimitiveElem hp, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]

@[simp]
theorem derivation_apply {p : H} (hp : Bialgebra.IsPrimitiveElem ℤ p) (x : H) :
    P.derivation hp x = P.adjoint p x :=
  (rfl)

end CommSemiring

end PSHAlgebra

end TauCeti
