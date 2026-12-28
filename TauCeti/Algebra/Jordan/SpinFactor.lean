/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Jordan.Basic
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Module

/-!
# Spin factors

Let `b` be a bilinear form on a module `W` over a commutative ring `R`. The spin factor of `b`
is `R × W` with the product `(t, u) * (s, v) = (t * s + b u v, t • v + s • u)` and the unit
`(1, 0)`. It is a non-associative ring and an `R`-module for every `b`. It is commutative and
satisfies the Jordan identity when `b` is symmetric, and it is formally real when `R` is a
linearly ordered ring and `b u u > 0` for every `u ≠ 0`.

## Main definitions

* `TauCeti.Jordan.SpinFactor b`: the spin factor of the bilinear form `b`, a type synonym of
  `R × W`, with the projections `SpinFactor.fst`, `SpinFactor.snd` and the constructor
  `SpinFactor.mk`, and the linear equivalence `SpinFactor.toProd b` with `R × W`.
* `TauCeti.Jordan.IsSpinFactor J n`: a real linear equivalence of `J` with `ℝ × (Fin n → ℝ)`
  carries the product of `J` to the product of the spin factor of the dot product.

## Main statements

* `TauCeti.Jordan.SpinFactor.instNonAssocRing`: the spin factor of any `b` is a non-associative
  ring, with the scalar classes `SMulCommClass R` and `IsScalarTower R`.
* `TauCeti.Jordan.SpinFactor.instNonAssocCommRing`, `TauCeti.Jordan.SpinFactor.instIsCommJordan`:
  for a symmetric form (given as `Fact b.IsSymm`) the spin factor is a commutative Jordan ring.
* `TauCeti.Jordan.SpinFactor.isFormallyReal`: the spin factor of a form `b` over a linearly
  ordered ring is formally real when `b u u > 0` for every `u ≠ 0`.
* `TauCeti.Jordan.SpinFactor.not_isFormallyReal_of_mul_self_add_eq_zero`: if `s * s + b u u = 0`
  with `s * s ≠ 0`, the spin factor is not formally real. Two examples apply this to the form
  `u 0 * v 0 - u 1 * v 1` on `Fin 2 → ℝ`, whose spin factor is a commutative Jordan ring.
* `TauCeti.Jordan.isSpinFactor_iff`: the introduction and elimination rule of `IsSpinFactor`.
* `TauCeti.Jordan.isSpinFactor_of_linearEquiv`: the spin factor of a symmetric real form that a
  linear equivalence `W ≃ₗ[ℝ] (Fin n → ℝ)` carries to the dot product satisfies `IsSpinFactor`.
* `TauCeti.Jordan.isSpinFactor_dotProductBilin`: the spin factor of the dot product on
  `Fin n → ℝ` satisfies `IsSpinFactor`.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994.
-/

public section

namespace TauCeti.Jordan

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

/-- The spin factor of a bilinear form `b` on `W`: the module `R × W` with the product
`(t, u) * (s, v) = (t * s + b u v, t • v + s • u)` and the unit `(1, 0)`. -/
@[expose] def SpinFactor (_b : LinearMap.BilinForm R W) : Type _ := R × W

namespace SpinFactor

variable {b : LinearMap.BilinForm R W}

instance : AddCommGroup (SpinFactor b) := inferInstanceAs (AddCommGroup (R × W))

instance : Module R (SpinFactor b) := inferInstanceAs (Module R (R × W))

instance [Module.Finite R W] : Module.Finite R (SpinFactor b) :=
  inferInstanceAs (Module.Finite R (R × W))

/-- The scalar component of an element of a spin factor. -/
@[expose] def fst (x : SpinFactor b) : R := Prod.fst (α := R) (β := W) x

/-- The vector component of an element of a spin factor. -/
@[expose] def snd (x : SpinFactor b) : W := Prod.snd (α := R) (β := W) x

variable (b) in
/-- The element of the spin factor with scalar component `t` and vector component `u`. -/
@[expose] def mk (t : R) (u : W) : SpinFactor b := (t, u)

@[simp] theorem fst_mk (t : R) (u : W) : (mk b t u).fst = t := rfl

@[simp] theorem snd_mk (t : R) (u : W) : (mk b t u).snd = u := rfl

@[simp] theorem mk_fst_snd (x : SpinFactor b) : mk b x.fst x.snd = x := rfl

@[ext] theorem ext {x y : SpinFactor b} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  Prod.ext (α := R) (β := W) h₁ h₂

variable (b) in
/-- The spin factor of `b` is the product module `R × W`. -/
def toProd : SpinFactor b ≃ₗ[R] R × W := LinearEquiv.refl R (R × W)

@[simp] theorem toProd_apply (x : SpinFactor b) : toProd b x = (x.fst, x.snd) := (rfl)

@[simp] theorem toProd_symm_apply (p : R × W) : (toProd b).symm p = mk b p.1 p.2 := (rfl)

@[simp] theorem fst_zero : (0 : SpinFactor b).fst = 0 := rfl

@[simp] theorem snd_zero : (0 : SpinFactor b).snd = 0 := rfl

@[simp] theorem fst_add (x y : SpinFactor b) : (x + y).fst = x.fst + y.fst := rfl

@[simp] theorem snd_add (x y : SpinFactor b) : (x + y).snd = x.snd + y.snd := rfl

@[simp] theorem fst_neg (x : SpinFactor b) : (-x).fst = -x.fst := rfl

@[simp] theorem snd_neg (x : SpinFactor b) : (-x).snd = -x.snd := rfl

@[simp] theorem fst_sub (x y : SpinFactor b) : (x - y).fst = x.fst - y.fst := rfl

@[simp] theorem snd_sub (x y : SpinFactor b) : (x - y).snd = x.snd - y.snd := rfl

@[simp] theorem fst_smul (r : R) (x : SpinFactor b) : (r • x).fst = r * x.fst := rfl

@[simp] theorem snd_smul (r : R) (x : SpinFactor b) : (r • x).snd = r • x.snd := rfl

instance : One (SpinFactor b) where
  one := mk b 1 0

instance : Mul (SpinFactor b) where
  mul x y := mk b (x.fst * y.fst + b x.snd y.snd) (x.fst • y.snd + y.fst • x.snd)

@[simp] theorem fst_one : (1 : SpinFactor b).fst = 1 := rfl

@[simp] theorem snd_one : (1 : SpinFactor b).snd = 0 := rfl

@[simp] theorem fst_mul (x y : SpinFactor b) : (x * y).fst = x.fst * y.fst + b x.snd y.snd :=
  rfl

@[simp] theorem snd_mul (x y : SpinFactor b) : (x * y).snd = x.fst • y.snd + y.fst • x.snd :=
  rfl

instance instNonAssocRing : NonAssocRing (SpinFactor b) where
  left_distrib x y z := by
    ext
    · simp only [fst_mul, snd_add, fst_add, map_add]
      ring
    · simp only [snd_mul, snd_add, fst_add, smul_add, add_smul]
      abel
  right_distrib x y z := by
    ext
    · simp only [fst_mul, snd_add, fst_add, map_add, LinearMap.add_apply]
      ring
    · simp only [snd_mul, snd_add, fst_add, smul_add, add_smul]
      abel
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  natCast n := mk b n 0
  natCast_zero := ext Nat.cast_zero rfl
  natCast_succ n := ext (Nat.cast_succ n) (add_zero 0).symm
  intCast z := mk b z 0
  intCast_ofNat n := ext (Int.cast_natCast n) rfl
  intCast_negSucc n := ext (Int.cast_negSucc n) neg_zero.symm

@[simp] theorem fst_natCast (n : ℕ) : (n : SpinFactor b).fst = n := rfl

@[simp] theorem snd_natCast (n : ℕ) : (n : SpinFactor b).snd = 0 := rfl

@[simp] theorem fst_intCast (z : ℤ) : (z : SpinFactor b).fst = z := rfl

@[simp] theorem snd_intCast (z : ℤ) : (z : SpinFactor b).snd = 0 := rfl

instance : SMulCommClass R (SpinFactor b) (SpinFactor b) where
  smul_comm r x y := by
    ext
    · simp only [smul_eq_mul, fst_mul, fst_smul, snd_smul, map_smul]
      ring
    · simp only [smul_eq_mul, snd_mul, fst_smul, snd_smul]
      module

instance : IsScalarTower R (SpinFactor b) (SpinFactor b) where
  smul_assoc r x y := by
    ext
    · simp only [smul_eq_mul, fst_mul, fst_smul, snd_smul, map_smul, LinearMap.smul_apply]
      ring
    · simp only [smul_eq_mul, snd_mul, fst_smul, snd_smul]
      module

/-- The spin factor of a symmetric bilinear form is commutative. An instance cannot take a
hypothesis `b.IsSymm`, so the symmetry of `b` enters as `Fact b.IsSymm`. -/
instance instNonAssocCommRing [Fact b.IsSymm] : NonAssocCommRing (SpinFactor b) where
  mul_comm x y := by
    ext
    · rw [fst_mul, fst_mul, mul_comm, (Fact.out : b.IsSymm).eq]
    · rw [snd_mul, snd_mul, add_comm]

/-- The spin factor of a symmetric bilinear form satisfies the Jordan identity. -/
instance instIsCommJordan [Fact b.IsSymm] : IsCommJordan (SpinFactor b) where
  lmul_comm_rmul_rmul x y := by
    ext
    · simp only [fst_mul, snd_mul, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      ring
    · simp only [fst_mul, snd_mul, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.smul_right, (Fact.out : b.IsSymm).eq y.snd x.snd]
      module

/-- The scalar component of a sum of squares in the spin factor of a form that is nonnegative
on the diagonal is nonnegative. -/
theorem fst_nonneg_of_isSumSq [LinearOrder R] [IsOrderedRing R] (hb : b.IsNonneg)
    {s : SpinFactor b} (hs : IsSumSq s) : 0 ≤ s.fst := by
  induction hs with
  | zero => exact le_rfl
  | sq_add a _ ih =>
    rw [fst_add, fst_mul]
    exact add_nonneg (add_nonneg (mul_self_nonneg _) (hb.nonneg _)) ih

/-- The spin factor of a positive definite form over a linearly ordered ring is formally real. -/
theorem isFormallyReal [LinearOrder R] [IsStrictOrderedRing R]
    (hb : (LinearMap.BilinMap.toQuadraticMap b).PosDef) : IsFormallyReal (SpinFactor b) := by
  have hb' : b.IsNonneg := ⟨hb.nonneg⟩
  refine IsFormallyReal.of_eq_zero_of_mul_self_add fun {s a} hs h ↦ ?_
  have h₁ : a.fst * a.fst + b a.snd a.snd + s.fst = 0 := by
    rw [← fst_mul, ← fst_add, h, fst_zero]
  obtain ⟨h₂, -⟩ := (add_eq_zero_iff_of_nonneg_left
    (add_nonneg (mul_self_nonneg _) (hb'.nonneg _)) (fst_nonneg_of_isSumSq hb' hs)).mp h₁
  obtain ⟨h₃, h₄⟩ := (add_eq_zero_iff_of_nonneg_left (mul_self_nonneg _) (hb'.nonneg _)).mp h₂
  exact ext (mul_self_eq_zero.mp h₃) (hb.anisotropic _ h₄)

/-- If `s * s + b u u = 0` and `s * s ≠ 0`, the squares of `(s, 0)` and `(0, u)` are nonzero
with sum zero, so the spin factor of `b` is not formally real. -/
theorem not_isFormallyReal_of_mul_self_add_eq_zero {s : R} {u : W} (h : s * s + b u u = 0)
    (hs : s * s ≠ 0) : ¬ IsFormallyReal (SpinFactor b) := by
  intro hR
  have hsum : mk b s 0 * mk b s 0 + mk b 0 u * mk b 0 u = 0 := by
    ext <;> simp [h]
  have h₀ := IsFormallyReal.eq_zero_of_add_right (.mul_self _) (.mul_self _) hsum
  exact hs (by simpa using congrArg fst h₀)

/-- The spin factor of the indefinite form `b u v = u 0 * v 0 - u 1 * v 1` on `Fin 2 → ℝ` is a
commutative Jordan ring. -/
example :
    letI : Fact (Matrix.diagonal ![(1 : ℝ), -1]).toBilin'.IsSymm :=
      ⟨Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isSymm_diagonal _)⟩
    IsCommJordan (SpinFactor (Matrix.diagonal ![(1 : ℝ), -1]).toBilin') :=
  inferInstance

/-- The spin factor of the indefinite form `b u v = u 0 * v 0 - u 1 * v 1` on `Fin 2 → ℝ` is not
formally real: the squares of `(1, 0)` and `(0, (0, 1))` are nonzero with sum zero. -/
example : ¬ IsFormallyReal (SpinFactor (Matrix.diagonal ![(1 : ℝ), -1]).toBilin') :=
  not_isFormallyReal_of_mul_self_add_eq_zero (s := 1) (u := Pi.single 1 1)
    (by simp [Matrix.toBilin'_apply']) (by norm_num)

end SpinFactor

/-- `J` is isomorphic to the spin factor `ℝ × ℝⁿ` of the dot product: a real linear equivalence
`f : J ≃ₗ[ℝ] ℝ × (Fin n → ℝ)` carries the product of `J` to
`(t, u) * (s, v) = (t * s + ∑ i, u i * v i, t • v + s • u)`. -/
def IsSpinFactor (J : Type*) [NonAssocCommRing J] [Module ℝ J] (n : ℕ) : Prop :=
  ∃ f : J ≃ₗ[ℝ] ℝ × (Fin n → ℝ),
    ∀ x y : J,
      f (x * y) =
        ((f x).1 * (f y).1 + ∑ i, (f x).2 i * (f y).2 i,
          (f x).1 • (f y).2 + (f y).1 • (f x).2)

/-- `IsSpinFactor J n` holds if and only if a real linear equivalence
`f : J ≃ₗ[ℝ] ℝ × (Fin n → ℝ)` carries the product of `J` to the product of the spin factor of the
dot product. -/
theorem isSpinFactor_iff {J : Type*} [NonAssocCommRing J] [Module ℝ J] {n : ℕ} :
    IsSpinFactor J n ↔ ∃ f : J ≃ₗ[ℝ] ℝ × (Fin n → ℝ),
      ∀ x y : J,
        f (x * y) =
          ((f x).1 * (f y).1 + ∑ i, (f x).2 i * (f y).2 i,
            (f x).1 • (f y).2 + (f y).1 • (f x).2) :=
  Iff.rfl

/-- The spin factor of a symmetric bilinear form `b` on `W` is a spin factor `ℝ × ℝⁿ` when a
linear equivalence `e : W ≃ₗ[ℝ] (Fin n → ℝ)` carries `b` to the dot product. -/
theorem isSpinFactor_of_linearEquiv {W : Type*} [AddCommGroup W] [Module ℝ W]
    {b : LinearMap.BilinForm ℝ W} [Fact b.IsSymm] {n : ℕ} {e : W ≃ₗ[ℝ] (Fin n → ℝ)}
    (he : ∀ u v, b u v = ∑ i, e u i * e v i) : IsSpinFactor (SpinFactor b) n :=
  isSpinFactor_iff.mpr ⟨(SpinFactor.toProd b).trans ((LinearEquiv.refl ℝ ℝ).prodCongr e),
    fun x y ↦ by simp [he]⟩

/-- The spin factor of the dot product on `Fin n → ℝ` satisfies `IsSpinFactor`. -/
theorem isSpinFactor_dotProductBilin (n : ℕ) :
    IsSpinFactor (SpinFactor (dotProductBilin ℝ ℝ : LinearMap.BilinForm ℝ (Fin n → ℝ))) n :=
  isSpinFactor_of_linearEquiv (e := LinearEquiv.refl ℝ _) fun u v ↦ by simp [dotProduct]

end TauCeti.Jordan
