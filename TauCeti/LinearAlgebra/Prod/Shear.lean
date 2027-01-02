/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel
import TauCeti.Algebra.BigOperators.TriangularIterate

/-!
# Block upper triangular endomorphisms and shears of products

For modules `V` and `W` over a semiring `R`, this file defines the block upper triangular
endomorphism `(v, w) ↦ (a v + x w, b w)` of `V × W` (`Module.End.blockTriangular`), its unit
version when the diagonal blocks are units (`Module.End.blockTriangularUnit`), and the shear
automorphism `(v, w) ↦ (v + s w, w)` (`LinearMap.shear`), and records the composition and inverse
laws of block upper triangular maps, the group laws of shears, and how shears conjugate the upper
right block of a block upper triangular endomorphism. The block upper triangular endomorphisms with
first diagonal block `a` are those that extend the endomorphism `a` of `V`; this is recorded as an
equivalence, for any module identified with `V × W` (`LinearEquiv.endExtensionEquiv`).

## Main definitions

* `Module.End.blockTriangular a b x`: the block upper triangular endomorphism
  `(v, w) ↦ (a v + x w, b w)` of `V × W`.
* `Module.End.blockTriangularUnit a b x`: the unit of `Module.End R (V × W)` with unit diagonal
  blocks `a`, `b` and upper right block `x`.
* `LinearEquiv.endExtensionEquiv`: for `e : (V × W) ≃ₗ[R] M`, the endomorphisms of `M` extending a
  given endomorphism of `V` correspond to pairs of blocks `W → V` and `W → W`.
* `LinearMap.shear s`: the linear automorphism `(v, w) ↦ (v + s w, w)` of `V × W`.

## Main results

* `Module.End.blockTriangular_eq_one_iff`: `blockTriangular a b x = 1` if and only if `a = 1`,
  `b = 1`, and `x = 0`.
* `Module.End.blockTriangular_mul`: composition of block upper triangular endomorphisms is block
  upper triangular.
* `Module.End.blockTriangular_pow_succ` gives the upper right block of each positive power.
* `Module.End.coe_inv_blockTriangularUnit`: the inverse of `blockTriangularUnit a b x` has blocks
  `a⁻¹`, `b⁻¹`, and `-(a⁻¹ ∘ₗ x ∘ₗ b⁻¹)`.
* `LinearMap.shear_blockTriangular`: the shear by `s` conjugates the block map with upper right
  block `a ∘ s - s ∘ b + y` to the one with upper right block `y`.
* `LinearMap.shear_zero`, `LinearMap.shear_trans_shear`, `LinearMap.shear_symm`: the shear by `0`
  is the identity, shears compose by adding the maps, and the inverse of the shear by `s` is the
  shear by `-s`.

## References

* `Module.End.blockTriangular` is adapted from `New.blockTriangularEnd` of
  `src/Lib/LocalGL/Green/HallAlgebra.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), with the
  invariant block first.
-/

public section

namespace Module.End

section BlockTriangular

variable {R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- The block upper triangular endomorphism `(v, w) ↦ (a v + x w, b w)` of `V × W`, with diagonal
blocks `a` and `b` and upper right block `x`. -/
def blockTriangular (a : Module.End R V) (b : Module.End R W) (x : W →ₗ[R] V) :
    Module.End R (V × W) :=
  (a.coprod x).prod (b ∘ₗ LinearMap.snd R V W)

/-- The block map sends `(v, w)` to `(a v + x w, b w)`. -/
@[simp]
theorem blockTriangular_apply (a : Module.End R V) (b : Module.End R W) (x : W →ₗ[R] V)
    (p : V × W) : a.blockTriangular b x p = (a p.1 + x p.2, b p.2) := by
  simp [blockTriangular]

/-- A block upper triangular endomorphism `blockTriangular a b x` equals the identity if and only
if `a = 1`, `b = 1`, and `x = 0`. -/
@[simp]
theorem blockTriangular_eq_one_iff (a : Module.End R V) (b : Module.End R W) (x : W →ₗ[R] V) :
    a.blockTriangular b x = 1 ↔ a = 1 ∧ b = 1 ∧ x = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb, hx⟩ ↦ ?_⟩
  · have h' := LinearMap.ext_iff.mp h
    refine ⟨LinearMap.ext fun v ↦ ?_, LinearMap.ext fun w ↦ ?_, LinearMap.ext fun w ↦ ?_⟩
    · simpa [blockTriangular_apply] using congrArg Prod.fst (h' (v, 0))
    · simpa [blockTriangular_apply] using congrArg Prod.snd (h' (0, w))
    · simpa [blockTriangular_apply] using congrArg Prod.fst (h' (0, w))
  · subst ha hb hx
    exact LinearMap.ext fun ⟨v, w⟩ ↦ by simp [blockTriangular_apply]

/-- Composition of block upper triangular endomorphisms is block upper triangular. -/
@[simp]
theorem blockTriangular_mul (a a' : Module.End R V) (b b' : Module.End R W)
    (x x' : W →ₗ[R] V) :
    a.blockTriangular b x * a'.blockTriangular b' x' =
      (a * a').blockTriangular (b * b') (a ∘ₗ x' + x ∘ₗ b') :=
  LinearMap.ext fun ⟨v, w⟩ ↦ by simp [add_assoc]

/-- The power `blockTriangular a b x ^ (n + 1)` is block upper triangular with diagonal blocks
`a ^ (n + 1)` and `b ^ (n + 1)` and upper right block `∑ a ^ i ∘ₗ x ∘ₗ b ^ j` over `i + j = n`. -/
theorem blockTriangular_pow_succ (a : Module.End R V) (b : Module.End R W) (x : W →ₗ[R] V)
    (n : ℕ) :
    a.blockTriangular b x ^ (n + 1) =
      (a ^ (n + 1)).blockTriangular (b ^ (n + 1))
        (∑ i ∈ Finset.antidiagonal n, (a ^ i.1) ∘ₗ x ∘ₗ (b ^ i.2)) := by
  -- `Function.iterate_triangular` has the two coordinates in the other order.
  let T := fun z : W × V ↦ (b z.1, a z.2 + x z.1)
  have hs : Function.Semiconj Prod.swap T (a.blockTriangular b x) := by
    intro z
    simp only [T, blockTriangular_apply, Prod.fst_swap, Prod.snd_swap, Prod.swap_prod_mk]
  refine LinearMap.ext fun ⟨v, w⟩ ↦ ?_
  rw [blockTriangular_apply, LinearMap.sum_apply, pow_apply_eq_iterate]
  refine (hs.iterate_right (n + 1) (w, v)).symm.trans ?_
  simpa only [T, LinearMap.comp_apply, pow_apply_eq_iterate, LinearMap.toAddMonoidHom_coe,
    Prod.swap_prod_mk] using
    congrArg Prod.swap (Function.iterate_triangular b a.toAddMonoidHom x n w v)

/-- A block upper triangular endomorphism with unit diagonal blocks is a unit of
`Module.End R (V × W)`. -/
def blockTriangularUnit {R V W : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [AddCommMonoid W] [Module R W] (a : (Module.End R V)ˣ) (b : (Module.End R W)ˣ)
    (x : W →ₗ[R] V) : (Module.End R (V × W))ˣ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    (LinearEquiv.prodComm R V W ≪≫ₗ
      (LinearMap.GeneralLinearGroup.toLinearEquiv b).skewProd
        (LinearMap.GeneralLinearGroup.toLinearEquiv a) x ≪≫ₗ
      LinearEquiv.prodComm R W V)

/-- The underlying endomorphism of `blockTriangularUnit a b x` is `blockTriangular a b x`. -/
@[simp]
theorem coe_blockTriangularUnit {R V W : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [AddCommMonoid W] [Module R W] (a : (Module.End R V)ˣ) (b : (Module.End R W)ˣ)
    (x : W →ₗ[R] V) :
    (blockTriangularUnit a b x : Module.End R (V × W)) = blockTriangular a.val b.val x := by
  ext <;> simp [blockTriangularUnit]

/-- The underlying endomorphism of `(blockTriangularUnit a b x)⁻¹` has diagonal blocks `a⁻¹`, `b⁻¹`
and upper right block `-(a⁻¹ ∘ₗ x ∘ₗ b⁻¹)`. -/
@[simp]
theorem coe_inv_blockTriangularUnit {R V W : Type*} [Semiring R] [AddCommGroup V] [Module R V]
    [AddCommMonoid W] [Module R W] (a : (Module.End R V)ˣ) (b : (Module.End R W)ˣ)
    (x : W →ₗ[R] V) :
    (↑(blockTriangularUnit a b x)⁻¹ : Module.End R (V × W)) =
      blockTriangular a⁻¹.val b⁻¹.val (-(a⁻¹.val ∘ₗ x ∘ₗ b⁻¹.val)) := by
  refine left_inv_eq_right_inv (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) ?_
  rw [coe_blockTriangularUnit, blockTriangular_mul, blockTriangular_eq_one_iff]
  exact ⟨a.mul_inv, b.mul_inv, LinearMap.ext fun w ↦ by
    have hmul : a.val (a⁻¹.val (x (b⁻¹.val w))) = x (b⁻¹.val w) :=
      LinearMap.congr_fun a.mul_inv _
    simp [hmul]⟩

end BlockTriangular

end Module.End

namespace LinearEquiv

section Extension

open LinearMap

variable {R V W M : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] [AddCommMonoid M] [Module R M]

/-- **The block form of the extensions of an endomorphism.** Let `e` identify `V × W` with `M`. The
endomorphisms of `M` that extend an endomorphism `a` of the summand `V` correspond to their
remaining blocks, `W → V` and `W → W`: the pair `b` gives the conjugate by `e` of the block upper
triangular endomorphism `a.blockTriangular b.2 b.1`. -/
def endExtensionEquiv (e : (V × W) ≃ₗ[R] M) (a : Module.End R V) :
    ((W →ₗ[R] V) × Module.End R W) ≃
      {g : Module.End R M // g ∘ₗ e.toLinearMap ∘ₗ inl R V W =
        (e.toLinearMap ∘ₗ inl R V W) ∘ₗ a} where
  toFun b := ⟨e.conjRingEquiv (a.blockTriangular b.2 b.1), by ext; simp⟩
  invFun g := (fst R V W ∘ₗ e.symm.conjRingEquiv g.val ∘ₗ inr R V W,
    snd R V W ∘ₗ e.symm.conjRingEquiv g.val ∘ₗ inr R V W)
  left_inv b := by ext <;> simp
  right_inv g := by
    refine Subtype.ext (e.symm.conjRingEquiv.injective ?_)
    ext x
    · simpa [Prod.mk_zero_zero] using congr((e.symm ($(g.property) x)).1).symm
    · simpa [Prod.mk_zero_zero] using congr((e.symm ($(g.property) x)).2).symm
    · simp
    · simp

/-- The endomorphism with blocks `b.1 : W → V` and `b.2 : W → W` that extends `a` sends `(x, y)` to
`(a x + b.1 y, b.2 y)`, in the coordinates given by `e`. -/
@[simp]
theorem endExtensionEquiv_apply_apply (e : (V × W) ≃ₗ[R] M) (a : Module.End R V)
    (b : (W →ₗ[R] V) × Module.End R W) (x : V × W) :
    (e.endExtensionEquiv a b).val (e x) = e (a x.1 + b.1 x.2, b.2 x.2) := by
  simp [endExtensionEquiv]

/-- The blocks of an endomorphism `g` that extends `a` are the two components of the restriction of
`g` to the summand `W`, in the coordinates given by `e`. -/
@[simp]
theorem endExtensionEquiv_symm_apply (e : (V × W) ≃ₗ[R] M) (a : Module.End R V)
    (g : {g : Module.End R M // g ∘ₗ e.toLinearMap ∘ₗ inl R V W =
      (e.toLinearMap ∘ₗ inl R V W) ∘ₗ a}) :
    (e.endExtensionEquiv a).symm g = (fst R V W ∘ₗ e.symm.conjRingEquiv g.val ∘ₗ inr R V W,
      snd R V W ∘ₗ e.symm.conjRingEquiv g.val ∘ₗ inr R V W) :=
  (rfl)

end Extension

end LinearEquiv

namespace LinearMap

section Shear

variable {R V W : Type*} [Semiring R] [AddCommGroup V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- The shear `(v, w) ↦ (v + s w, w)` of `V × W`, with inverse the shear by `-s`. It is Mathlib's
`LinearEquiv.skewProd` of the identities and `s`, with the factors swapped. -/
def shear (s : W →ₗ[R] V) : (V × W) ≃ₗ[R] (V × W) :=
  LinearEquiv.prodComm R V W ≪≫ₗ (LinearEquiv.refl R W).skewProd (LinearEquiv.refl R V) s ≪≫ₗ
    LinearEquiv.prodComm R W V

/-- The shear by `s` sends `(v, w)` to `(v + s w, w)`. -/
@[simp]
theorem shear_apply (s : W →ₗ[R] V) (p : V × W) : s.shear p = (p.1 + s p.2, p.2) :=
  (rfl)

/-- The inverse of the shear by `s` sends `(v, w)` to `(v - s w, w)`. -/
@[simp]
theorem shear_symm_apply (s : W →ₗ[R] V) (p : V × W) : s.shear.symm p = (p.1 - s p.2, p.2) :=
  (rfl)

/-- The shear by `s` intertwines the block map with upper right block `a ∘ s - s ∘ b + y` with the
block map with upper right block `y`. -/
theorem shear_blockTriangular (a : Module.End R V) (b : Module.End R W) (s y : W →ₗ[R] V)
    (p : V × W) :
    s.shear (a.blockTriangular b (a ∘ₗ s - s ∘ₗ b + y) p) = a.blockTriangular b y (s.shear p) := by
  ext <;> simp; abel

/-- The shear by `0` is the identity. -/
@[simp]
theorem shear_zero : (0 : W →ₗ[R] V).shear = LinearEquiv.refl R (V × W) :=
  LinearEquiv.ext fun p ↦ by simp

/-- Shears compose by adding the maps. -/
theorem shear_trans_shear (s t : W →ₗ[R] V) : s.shear.trans t.shear = (s + t).shear :=
  LinearEquiv.ext fun p ↦ by simp [add_assoc]

/-- The inverse of the shear by `s` is the shear by `-s`. -/
theorem shear_symm (s : W →ₗ[R] V) : s.shear.symm = (-s).shear :=
  LinearEquiv.ext fun p ↦ by simp [sub_eq_add_neg]

end Shear

end LinearMap
