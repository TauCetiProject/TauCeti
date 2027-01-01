/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck, Wentao Li
-/
module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.QuadraticDiscriminant
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Binary quadratic forms and the action of `SL(2, R)`

A binary quadratic form over a commutative ring `R` is a polynomial `a x² + b x y + c y²`; here it
is recorded by its three coefficients, as `TauCeti.BinaryQuadraticForm R`. The group `SL(2, R)` acts
on such forms by linear change of variables, and over `ℤ` the forms that are positive definite of a
fixed discriminant `-D < 0` form a sub-action. Its orbits are the classes counted, with weights, by
the Hurwitz class number `H(D)` (`TauCeti.hurwitzClassNumber`). Through the form `v ↦ det(v, M v)`
attached to an integer matrix `M`, they also describe the `SL(2, ℤ)`-conjugacy classes of integer
matrices of fixed trace and determinant, which is how they enter the Eichler–Selberg trace formula.
This file supplies the action on which both descriptions are built.

The action is on the left, by `γ • f = f ∘ γ⁻¹`. For `γ = !![p, q; r, s]` the inverse is the
adjugate `!![s, -q; -r, p]` (Mathlib's `Matrix.SpecialLinearGroup.SL2_inv_expl`), so
`(γ • f)(x, y) = f(s x - q y, -r x + p y)` and the new coefficients are
```
a' = a s² - b r s + c r²
b' = b (p s + q r) - 2 a q s - 2 c p r
c' = a q² - b p q + c p².
```
Only the entries of the adjugate occur, so the action laws are polynomial identities and need no
determinant hypothesis. The substitution `f ↦ f ∘ γ` found in much of the classical literature is
a right action; composing with `γ⁻¹` instead gives the left action that `MulAction` expects, with
the same orbits. With this convention `T • ⟨a, b, c⟩ = ⟨a, b - 2 a, a - b + c⟩` and
`S • ⟨a, b, c⟩ = ⟨c, -b, a⟩`, where `S` and `T` are Mathlib's `ModularGroup.S = !![0, -1; 1, 0]`
and `ModularGroup.T = !![1, 1; 0, 1]` (`T_smul`, `S_smul`).
It is also the convention for which the root `(-b + √(-D)) / (2 a)` of a positive definite form
moves by the Möbius action of `γ` on the upper half-plane.

The discriminant `discrim a b c = b² - 4 a c` changes by the factor `(det γ)² = 1`. Positivity of
the leading coefficient is then preserved: `(γ • f).a = f(s, -r)` is a value of the non-negative
form `f`, and a form of negative discriminant with non-negative leading coefficient has positive
leading coefficient. This needs `D ≠ 0`: the form `⟨1, 2, 1⟩` of discriminant `0` is sent by
`!![1, 0; 1, 1]` to a form with leading coefficient `0`.

Mathlib's `QuadraticForm R (Fin 2 → R)` is not used, because its discriminant is built from the
associated bilinear form and so requires `2` to be invertible in `R`, which fails over `ℤ`.

## Main definitions

* `TauCeti.BinaryQuadraticForm R`: the binary quadratic form `a x² + b x y + c y²` over `R`.
* `TauCeti.BinaryQuadraticForm.equivProd`: a form is its triple of coefficients `(a, b, c)`.
* Binary quadratic forms inherit coefficientwise addition and scalar multiplication, including
  `Module S (TauCeti.BinaryQuadraticForm R)` whenever `R` is an `S`-module.
* `TauCeti.BinaryQuadraticForm.discrim`: its discriminant `b² - 4 a c`.
* `TauCeti.BinaryQuadraticForm.eval`: its value `a x² + b x y + c y²` at `(x, y)`.
* `TauCeti.BinaryQuadraticForm.map`: the form with coefficients mapped along a ring homomorphism,
  for instance an integral form read over `ℤ_p` or `ℚ`; `TauCeti.BinaryQuadraticForm.map_val_mk`
  says that the canonical integral lift of a form modulo `n` reduces back to it.
* The instance `MulAction SL(2, R) (TauCeti.BinaryQuadraticForm R)`: the action
  `γ • f = f ∘ γ⁻¹`, for a commutative ring `R`.
* `TauCeti.BinaryQuadraticForm.formsOfDiscrim D`: the binary quadratic forms over `R` of fixed
  discriminant `D`, as a sub-action of `SL(2, R)`.
* `TauCeti.BinaryQuadraticForm.posDef D`: for `D ≠ 0`, the positive definite integral forms of
  discriminant `-D`, as a sub-action of `SL(2, ℤ)`.

## Main results

* `TauCeti.BinaryQuadraticForm.smul_a`, `TauCeti.BinaryQuadraticForm.smul_b` and
  `TauCeti.BinaryQuadraticForm.smul_c`: the coefficients of `γ • f`.
* `TauCeti.BinaryQuadraticForm.eval_smul`: `γ • f` is `f ∘ γ⁻¹`.
* `TauCeti.BinaryQuadraticForm.exists_eval_smul_iff`: `γ • f` and `f` take the same values.
* `TauCeti.BinaryQuadraticForm.discrim_smul`: the discriminant is invariant under `SL(2, R)`.
* `TauCeti.BinaryQuadraticForm.smul_map`: mapping coefficients is equivariant for the entrywise
  map `SL(2, R) →* SL(2, S)`, so automorphs map to automorphs
  (`TauCeti.BinaryQuadraticForm.map_mem_stabilizer_map`).
* `TauCeti.BinaryQuadraticForm.T_zpow_smul`, `TauCeti.BinaryQuadraticForm.T_smul` and
  `TauCeti.BinaryQuadraticForm.S_smul`: the action of `T ^ k`, `T` and `S` on coefficients.
* `TauCeti.BinaryQuadraticForm.eval_add_mul_add_mul_of_sq_eq_zero`: the first-order coordinate
  change, which adds `ε * disc(f) * (x u + y v)` to `f(x, y)` when `ε ^ 2 = 0`.
* `TauCeti.BinaryQuadraticForm.eval_eq_mul_add_sq_sub`: completing the square,
  `f(x, y) = a (x + b y / (2 a))² - (disc(f) / (4 a)) y²` over a field of characteristic not `2`.
* `TauCeti.BinaryQuadraticForm.isUnit_det_of_quadratic_identity`: a coordinate change
  producing a unit discriminant has unit determinant over any commutative ring.
* `TauCeti.BinaryQuadraticForm.mem_formsOfDiscrim`: membership in `formsOfDiscrim D`.
* `TauCeti.BinaryQuadraticForm.mem_posDef`: membership in `posDef D`.

## Implementation notes

`discrim` and `equivProd` are exposed, so that the kernel can evaluate them, as `decide` does when
it counts the forms in `TauCeti.primitiveReducedForms D`. The additive coefficient equivalence
`addEquivProd` is also exposed to transport the module structure.

## References

* H. Cohen, *A Course in Computational Algebraic Number Theory*, Graduate Texts in Mathematics
  138, Springer, 1993, §5.2–5.3.
* D. A. Buell, *Binary Quadratic Forms: Classical Theory and Modern Computations*, Springer, 1989.
* A. Popa and D. Zagier, *An elementary proof of the Eichler–Selberg trace formula*,
  J. Reine Angew. Math. **762** (2020), 105–122, arXiv:1711.00327.
* F. F. Knudsen, *A closer look at the stacks of stable pointed curves*, arXiv:1106.1588v2
  (2012), Lemma 2.6 (the first-order coordinate change).
-/

public section

open Matrix
open scoped MatrixGroups

namespace TauCeti

/-- A binary quadratic form `a x² + b x y + c y²` over `R`, recorded by its three coefficients. -/
@[ext]
structure BinaryQuadraticForm (R : Type*) where
  /-- The coefficient of `x²`. -/
  a : R
  /-- The coefficient of `x y`. -/
  b : R
  /-- The coefficient of `y²`. -/
  c : R
  deriving DecidableEq

namespace BinaryQuadraticForm

/-- A binary quadratic form is its triple of coefficients `(a, b, c)`. -/
@[expose, simps]
def equivProd {R : Type*} : BinaryQuadraticForm R ≃ R × R × R where
  toFun f := (f.a, f.b, f.c)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩

/-- The zero binary quadratic form has zero coefficients. -/
instance instZero {R : Type*} [Zero R] : Zero (BinaryQuadraticForm R) where
  zero := ⟨0, 0, 0⟩

/-- Addition of binary quadratic forms is coefficientwise. -/
instance instAdd {R : Type*} [Add R] : Add (BinaryQuadraticForm R) where
  add f g := ⟨f.a + g.a, f.b + g.b, f.c + g.c⟩

/-- Negation of binary quadratic forms is coefficientwise. -/
instance instNeg {R : Type*} [Neg R] : Neg (BinaryQuadraticForm R) where
  neg f := ⟨-f.a, -f.b, -f.c⟩

/-- Subtraction of binary quadratic forms is coefficientwise. -/
instance instSub {R : Type*} [Sub R] : Sub (BinaryQuadraticForm R) where
  sub f g := ⟨f.a - g.a, f.b - g.b, f.c - g.c⟩

/-- Scalar multiplication acts coefficientwise on binary quadratic forms. -/
instance instSMul {S R : Type*} [SMul S R] : SMul S (BinaryQuadraticForm R) where
  smul s f := ⟨s • f.a, s • f.b, s • f.c⟩

/-- Addition of binary quadratic forms is coefficientwise. -/
instance instAddCommMonoid {R : Type*} [AddCommMonoid R] :
    AddCommMonoid (BinaryQuadraticForm R) :=
  Function.Injective.addCommMonoid equivProd equivProd.injective rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Binary quadratic forms over an additive group form an additive group. -/
instance instAddCommGroup {R : Type*} [AddCommGroup R] :
    AddCommGroup (BinaryQuadraticForm R) :=
  Function.Injective.addCommGroup equivProd equivProd.injective rfl
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- The additive coefficient equivalence used to transport the module structure. -/
@[expose, simps!]
def addEquivProd {R : Type*} [AddCommMonoid R] :
    BinaryQuadraticForm R ≃+ R × R × R :=
  { equivProd with map_add' := fun _ _ ↦ rfl }

/-- A module structure on the coefficients induces one on binary quadratic forms. -/
instance instModule {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (BinaryQuadraticForm R) :=
  Function.Injective.module S (addEquivProd (R := R)).toAddMonoidHom
    equivProd.injective (fun _ _ ↦ rfl)

/-- Regular scalars act injectively on binary quadratic forms. -/
instance instModuleIsTorsionFree {S R : Type*} [Semiring S] [AddCommMonoid R] [Module S R]
    [Module.IsTorsionFree S R] : Module.IsTorsionFree S (BinaryQuadraticForm R) :=
  Function.Injective.moduleIsTorsionFree equivProd equivProd.injective (fun _ _ ↦ rfl)

/-- The leading coefficient of the zero form is zero. -/
@[simp] theorem zero_a {R : Type*} [Zero R] : (0 : BinaryQuadraticForm R).a = 0 := (rfl)

/-- The middle coefficient of the zero form is zero. -/
@[simp] theorem zero_b {R : Type*} [Zero R] : (0 : BinaryQuadraticForm R).b = 0 := (rfl)

/-- The last coefficient of the zero form is zero. -/
@[simp] theorem zero_c {R : Type*} [Zero R] : (0 : BinaryQuadraticForm R).c = 0 := (rfl)

section Add

variable {R : Type*} [Add R]

/-- Addition adds the leading coefficients. -/
@[simp] theorem add_a (f g : BinaryQuadraticForm R) : (f + g).a = f.a + g.a := (rfl)

/-- Addition adds the middle coefficients. -/
@[simp] theorem add_b (f g : BinaryQuadraticForm R) : (f + g).b = f.b + g.b := (rfl)

/-- Addition adds the last coefficients. -/
@[simp] theorem add_c (f g : BinaryQuadraticForm R) : (f + g).c = f.c + g.c := (rfl)

end Add

section Neg

variable {R : Type*} [Neg R]

/-- Negation negates the leading coefficient. -/
@[simp] theorem neg_a (f : BinaryQuadraticForm R) : (-f).a = -f.a := (rfl)

/-- Negation negates the middle coefficient. -/
@[simp] theorem neg_b (f : BinaryQuadraticForm R) : (-f).b = -f.b := (rfl)

/-- Negation negates the last coefficient. -/
@[simp] theorem neg_c (f : BinaryQuadraticForm R) : (-f).c = -f.c := (rfl)

end Neg

section Sub

variable {R : Type*} [Sub R]

/-- Subtraction subtracts the leading coefficients. -/
@[simp] theorem sub_a (f g : BinaryQuadraticForm R) : (f - g).a = f.a - g.a := (rfl)

/-- Subtraction subtracts the middle coefficients. -/
@[simp] theorem sub_b (f g : BinaryQuadraticForm R) : (f - g).b = f.b - g.b := (rfl)

/-- Subtraction subtracts the last coefficients. -/
@[simp] theorem sub_c (f g : BinaryQuadraticForm R) : (f - g).c = f.c - g.c := (rfl)

end Sub

section SMul

variable {R S : Type*} [SMul S R]

/-- Scalar multiplication multiplies the leading coefficient. -/
@[simp] theorem smul_a' (r : S) (f : BinaryQuadraticForm R) :
    (r • f).a = r • f.a := (rfl)

/-- Scalar multiplication multiplies the middle coefficient. -/
@[simp] theorem smul_b' (r : S) (f : BinaryQuadraticForm R) :
    (r • f).b = r • f.b := (rfl)

/-- Scalar multiplication multiplies the last coefficient. -/
@[simp] theorem smul_c' (r : S) (f : BinaryQuadraticForm R) :
    (r • f).c = r • f.c := (rfl)

end SMul

section Semiring

variable {R : Type*} [Semiring R]

/-- The value `a x² + b x y + c y²` of the form `f` at `(x, y)`. -/
def eval (f : BinaryQuadraticForm R) (x y : R) : R :=
  f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2

/-- The value of `f` at `(x, y)` is `a x² + b x y + c y²`. -/
theorem eval_def (f : BinaryQuadraticForm R) (x y : R) :
    f.eval x y = f.a * x ^ 2 + f.b * x * y + f.c * y ^ 2 :=
  (rfl)

/-- The value of the form `⟨a, b, c⟩` at `(x, y)` is `a x² + b x y + c y²`. -/
@[simp]
theorem eval_mk (a b c x y : R) :
    (⟨a, b, c⟩ : BinaryQuadraticForm R).eval x y = a * x ^ 2 + b * x * y + c * y ^ 2 :=
  (rfl)

/-- The value of `f` at `(1, 0)` is its first coefficient `a`. -/
@[simp]
theorem eval_one_zero (f : BinaryQuadraticForm R) : f.eval 1 0 = f.a := by
  simp [eval_def]

/-- The value of `f` at `(0, 1)` is its last coefficient `c`. -/
@[simp]
theorem eval_zero_one (f : BinaryQuadraticForm R) : f.eval 0 1 = f.c := by
  simp [eval_def]

/-- The zero form represents only zero. -/
@[simp] theorem eval_zero (x y : R) : (0 : BinaryQuadraticForm R).eval x y = 0 := by
  simp [eval_def]

/-- Evaluation respects addition of forms. -/
@[simp] theorem eval_add (f g : BinaryQuadraticForm R) (x y : R) :
    (f + g).eval x y = f.eval x y + g.eval x y := by
  simp only [eval_def, add_a, add_b, add_c, add_mul]
  abel

/-- Scaling a form multiplies every represented value by the scalar. -/
@[simp] theorem eval_smul' (r : R) (f : BinaryQuadraticForm R) (x y : R) :
    (r • f).eval x y = r * f.eval x y := by
  simp only [eval_def, smul_a', smul_b', smul_c', smul_eq_mul, mul_add, mul_assoc]

/-- Evaluation at fixed coordinates is linear in the coefficients of the form. -/
def evalLinearMap (x y : R) : BinaryQuadraticForm R →ₗ[R] R where
  toFun f := f.eval x y
  map_add' f g := eval_add f g x y
  map_smul' r f := by simpa only [smul_eq_mul, RingHom.id_apply] using eval_smul' r f x y

/-- The evaluation linear map evaluates the form at its fixed coordinates. -/
@[simp] theorem evalLinearMap_apply (x y : R) (f : BinaryQuadraticForm R) :
    evalLinearMap x y f = f.eval x y := (rfl)

/-- Evaluation respects natural scalar multiplication. -/
@[simp] theorem eval_nsmul (n : ℕ) (f : BinaryQuadraticForm R) (x y : R) :
    (n • f).eval x y = n • f.eval x y :=
  map_nsmul (evalLinearMap x y) n f

section Map

variable {S T : Type*} [Semiring S] [Semiring T]

/-- The form `φ(a) x² + φ(b) x y + φ(c) y²` obtained by applying `φ : R →+* S` to the
coefficients of `f = a x² + b x y + c y²`. -/
def map (φ : R →+* S) (f : BinaryQuadraticForm R) : BinaryQuadraticForm S :=
  ⟨φ f.a, φ f.b, φ f.c⟩

@[simp]
theorem map_a (φ : R →+* S) (f : BinaryQuadraticForm R) : (f.map φ).a = φ f.a :=
  (rfl)

@[simp]
theorem map_b (φ : R →+* S) (f : BinaryQuadraticForm R) : (f.map φ).b = φ f.b :=
  (rfl)

@[simp]
theorem map_c (φ : R →+* S) (f : BinaryQuadraticForm R) : (f.map φ).c = φ f.c :=
  (rfl)

@[simp]
theorem map_id (f : BinaryQuadraticForm R) : f.map (RingHom.id R) = f :=
  (rfl)

@[simp]
theorem map_map (φ : R →+* S) (ψ : S →+* T) (f : BinaryQuadraticForm R) :
    (f.map φ).map ψ = f.map (ψ.comp φ) :=
  (rfl)

/-- Mapping the coefficients along an injective ring homomorphism is injective. -/
theorem map_injective {φ : R →+* S} (hφ : Function.Injective φ) :
    Function.Injective (map φ : BinaryQuadraticForm R → BinaryQuadraticForm S) :=
  fun _ _ h ↦ BinaryQuadraticForm.ext (hφ congr(($h).a)) (hφ congr(($h).b)) (hφ congr(($h).c))

/-- Mapping the coefficients maps the values: `(f.map φ)(φ x, φ y) = φ (f(x, y))`. -/
@[simp]
theorem eval_map (φ : R →+* S) (f : BinaryQuadraticForm R) (x y : R) :
    (f.map φ).eval (φ x) (φ y) = φ (f.eval x y) := by
  simp [eval_def]

/-- The integral form with the canonical lifts `ZMod.val` of the coefficients of a form modulo
`n` reduces back to that form. -/
theorem map_val_mk {n : ℕ} [NeZero n] (f : BinaryQuadraticForm (ZMod n)) :
    (⟨f.a.val, f.b.val, f.c.val⟩ : BinaryQuadraticForm ℤ).map (Int.castRingHom _) = f := by
  ext <;> simp

end Map

end Semiring

section Ring

variable {R : Type*} [Ring R]

/-- Evaluation respects negation of forms. -/
@[simp] theorem eval_neg (f : BinaryQuadraticForm R) (x y : R) :
    (-f).eval x y = -f.eval x y :=
  map_neg (evalLinearMap x y) f

/-- Evaluation respects subtraction of forms. -/
@[simp] theorem eval_sub (f g : BinaryQuadraticForm R) (x y : R) :
    (f - g).eval x y = f.eval x y - g.eval x y :=
  map_sub (evalLinearMap x y) f g

/-- Evaluation respects integer scalar multiplication. -/
@[simp] theorem eval_zsmul (n : ℤ) (f : BinaryQuadraticForm R) (x y : R) :
    (n • f).eval x y = n • f.eval x y :=
  map_zsmul (evalLinearMap x y) n f

/-- A binary quadratic form is determined by its values: `a` and `c` are the values at `(1, 0)`
and `(0, 1)`, and `a + b + c` is the value at `(1, 1)`. -/
theorem eval_injective : Function.Injective (eval : BinaryQuadraticForm R → R → R → R) := by
  intro f g h
  have h₁ := congrFun (congrFun h 1) 0
  have h₂ := congrFun (congrFun h 0) 1
  have h₃ := congrFun (congrFun h 1) 1
  rw [eval_one_zero, eval_one_zero] at h₁
  rw [eval_zero_one, eval_zero_one] at h₂
  simp only [eval_def, one_pow, mul_one] at h₃
  ext
  · exact h₁
  · rw [h₁, h₂] at h₃
    exact add_left_cancel (add_right_cancel h₃)
  · exact h₂

end Ring

variable {R : Type*} [CommRing R]

/-- If the binary form `am² + umn + bn²` becomes `Am² + Cmn + Bn²` under the
coordinate change with matrix `!![e₁, f₁; e₂, f₂]`, and `4AB - C²` is a unit, then that matrix
has unit determinant: the discriminants satisfy `4AB - C² = (e₁f₂ - f₁e₂)² (4ab - u²)`. -/
theorem isUnit_det_of_quadratic_identity {a b u e₁ e₂ f₁ f₂ A B C : R}
    (hdisc : IsUnit (4 * A * B - C ^ 2))
    (h : ∀ m n, a * (m * e₁ + n * f₁) ^ 2 + u * (m * e₁ + n * f₁) * (m * e₂ + n * f₂) +
      b * (m * e₂ + n * f₂) ^ 2 = A * m ^ 2 + C * m * n + B * n ^ 2) :
    IsUnit (e₁ * f₂ - f₁ * e₂) := by
  have hdet : (e₁ * f₂ - f₁ * e₂) ^ 2 * (4 * a * b - u ^ 2) = 4 * A * B - C ^ 2 := by
    linear_combination 4 * (a * e₁ ^ 2 + u * e₁ * e₂ + b * e₂ ^ 2) * h 0 1 + 4 * B * h 1 0 -
      (2 * a * e₁ * f₁ + u * (e₁ * f₂ + f₁ * e₂) + 2 * b * e₂ * f₂ + C) *
        (h 1 1 - h 1 0 - h 0 1)
  rw [← hdet] at hdisc
  exact (isUnit_pow_iff two_ne_zero).1 (isUnit_of_mul_isUnit_left hdisc)


/-- The discriminant `b² - 4 a c` of the form `a x² + b x y + c y²`. -/
@[expose]
protected def discrim (f : BinaryQuadraticForm R) : R :=
  discrim f.a f.b f.c

/-- The discriminant of a form is Mathlib's `discrim` of its coefficients. -/
theorem discrim_def (f : BinaryQuadraticForm R) : f.discrim = discrim f.a f.b f.c :=
  rfl

/-- The first-order coordinate change of a binary quadratic form: when `ε ^ 2 = 0`, moving the
coordinates by `ε * (-2 * c * u + b * v)` and `ε * (b * u - 2 * a * v)` adds
`ε * (disc(f) * (x * u + y * v))` to `f(x, y)`. No division by `2` is involved. When the
discriminant is a unit, every first-order perturbation `ε * (α * x + β * y)` linear in `(x, y)` is
thus absorbed by a coordinate change (Knudsen, arXiv:1106.1588v2, Lemma 2.6). -/
theorem eval_add_mul_add_mul_of_sq_eq_zero (f : BinaryQuadraticForm R) {ε : R} (hε : ε ^ 2 = 0)
    (x y u v : R) :
    f.eval (x + ε * (-2 * f.c * u + f.b * v)) (y + ε * (f.b * u - 2 * f.a * v)) =
      f.eval x y + ε * (f.discrim * (x * u + y * v)) := by
  rw [eval_def, eval_def, discrim_def, discrim]
  linear_combination (f.a * (-2 * f.c * u + f.b * v) ^ 2 +
    f.b * (-2 * f.c * u + f.b * v) * (f.b * u - 2 * f.a * v) +
    f.c * (f.b * u - 2 * f.a * v) ^ 2) * hε

/-- Completing the square: over a field of characteristic not `2`, a form with `a ≠ 0` is
`f(x, y) = a (x + b y / (2 a))² - (disc(f) / (4 a)) y²`. -/
theorem eval_eq_mul_add_sq_sub {K : Type*} [Field K] [NeZero (2 : K)]
    (f : BinaryQuadraticForm K) (ha : f.a ≠ 0) (x y : K) :
    f.eval x y = f.a * (x + f.b * y / (2 * f.a)) ^ 2 - f.discrim / (4 * f.a) * y ^ 2 := by
  have h4 : (4 : K) = 2 * 2 := by norm_num
  rw [eval_def, discrim_def, discrim, h4]
  field_simp
  ring

/-- The discriminant of an integral binary form is zero or one modulo four. -/
theorem discrim_emod_four_eq_zero_or_one (f : BinaryQuadraticForm ℤ) :
    f.discrim % 4 = 0 ∨ f.discrim % 4 = 1 := by
  rw [discrim_def, Int.discrim_emod_four]
  exact Int.emod_two_eq_zero_or_one f.b

/-- The discriminant of an integral binary form has the parity of its middle coefficient. -/
theorem discrim_emod_two (f : BinaryQuadraticForm ℤ) : f.discrim % 2 = f.b % 2 := by
  have := Int.discrim_emod_four f.a f.b f.c
  rw [discrim_def]
  omega

/-- A form of nonsquare discriminant has nonzero leading coefficient. -/
theorem a_ne_zero_of_not_isSquare_discrim {f : BinaryQuadraticForm ℤ}
    (hf : ¬ IsSquare f.discrim) : f.a ≠ 0 := by
  intro ha
  apply hf
  exact ⟨f.b, by simp [discrim_def, _root_.discrim, ha, pow_two]⟩

/-- A form of nonsquare discriminant has nonzero last coefficient. -/
theorem c_ne_zero_of_not_isSquare_discrim {f : BinaryQuadraticForm ℤ}
    (hf : ¬ IsSquare f.discrim) : f.c ≠ 0 := by
  intro hc
  apply hf
  exact ⟨f.b, by simp [discrim_def, _root_.discrim, hc, pow_two]⟩

/-- A nonsquare discriminant is nonzero, since `0 = 0 * 0` is a square. This lets results stated
under `[NeZero D]` apply under the standing assumption `[Fact (¬ IsSquare D)]`. -/
instance neZero_of_fact_not_isSquare {D : ℤ} [Fact (¬ IsSquare D)] : NeZero D :=
  ⟨by rintro rfl; exact (Fact.out : ¬ IsSquare (0 : ℤ)) ⟨0, by simp⟩⟩

/-- `γ • f` is the form `f ∘ γ⁻¹` (`eval_smul`). The coefficients are written through the entries
of the adjugate `γ⁻¹ = !![s, -q; -r, p]` of `γ = !![p, q; r, s]`, so each is a polynomial in the
entries of `γ`. -/
instance : SMul SL(2, R) (BinaryQuadraticForm R) where
  smul γ f :=
    { a := f.a * γ 1 1 ^ 2 - f.b * γ 1 0 * γ 1 1 + f.c * γ 1 0 ^ 2
      b := f.b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) - 2 * f.a * γ 0 1 * γ 1 1 -
        2 * f.c * γ 0 0 * γ 1 0
      c := f.a * γ 0 1 ^ 2 - f.b * γ 0 0 * γ 0 1 + f.c * γ 0 0 ^ 2 }

/-- The `x²`-coefficient of `γ • f` is `f(s, -r) = a s² - b r s + c r²`, for
`γ = !![p, q; r, s]`. -/
@[simp]
theorem smul_a (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    (γ • f).a = f.a * γ 1 1 ^ 2 - f.b * γ 1 0 * γ 1 1 + f.c * γ 1 0 ^ 2 :=
  rfl

/-- The `x y`-coefficient of `γ • f` is `b (p s + q r) - 2 a q s - 2 c p r`, for
`γ = !![p, q; r, s]`. -/
@[simp]
theorem smul_b (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    (γ • f).b = f.b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) - 2 * f.a * γ 0 1 * γ 1 1 -
      2 * f.c * γ 0 0 * γ 1 0 :=
  rfl

/-- The `y²`-coefficient of `γ • f` is `f(-q, p) = a q² - b p q + c p²`, for
`γ = !![p, q; r, s]`. -/
@[simp]
theorem smul_c (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    (γ • f).c = f.a * γ 0 1 ^ 2 - f.b * γ 0 0 * γ 0 1 + f.c * γ 0 0 ^ 2 :=
  rfl

/-- `γ • f` is `f ∘ γ⁻¹`: its value at `(x, y)` is `f(s x - q y, -r x + p y)`, for
`γ = !![p, q; r, s]`. -/
@[simp]
theorem eval_smul (γ : SL(2, R)) (f : BinaryQuadraticForm R) (x y : R) :
    (γ • f).eval x y = f.eval (γ 1 1 * x - γ 0 1 * y) (-γ 1 0 * x + γ 0 0 * y) := by
  simp only [eval_def, smul_a, smul_b, smul_c]
  ring

/-- `γ • f` takes at `γ (x, y) = (p x + q y, r x + s y)` the value of `f` at `(x, y)`, for
`γ = !![p, q; r, s]`. -/
theorem eval_smul_apply (γ : SL(2, R)) (f : BinaryQuadraticForm R) (x y : R) :
    (γ • f).eval (γ 0 0 * x + γ 0 1 * y) (γ 1 0 * x + γ 1 1 * y) = f.eval x y := by
  have hdet := γ.fin_two_mul_sub_mul_eq_one
  rw [eval_smul]
  congr 1
  · linear_combination x * hdet
  · linear_combination y * hdet

/-- A form and its translate `γ • f` take the same values: some value of `γ • f` satisfies `P`
exactly when some value of `f` does. -/
theorem exists_eval_smul_iff (γ : SL(2, R)) (f : BinaryQuadraticForm R) (P : R → Prop) :
    (∃ x y, P ((γ • f).eval x y)) ↔ ∃ x y, P (f.eval x y) :=
  ⟨fun ⟨_, _, h⟩ ↦ ⟨_, _, by rwa [eval_smul] at h⟩,
    fun ⟨x, y, h⟩ ↦ ⟨_, _, by rwa [eval_smul_apply γ f x y]⟩⟩

/-- `f ↦ f ∘ γ⁻¹` is a left action of `SL(2, R)` on binary quadratic forms. -/
instance : MulAction SL(2, R) (BinaryQuadraticForm R) where
  one_smul f := by simp [BinaryQuadraticForm.ext_iff]
  mul_smul γ δ f := by
    simp only [BinaryQuadraticForm.ext_iff, smul_a, smul_b, smul_c, SpecialLinearGroup.coe_mul,
      Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩ <;> ring

/-- Proper changes of variables act additively on forms. -/
instance instDistribMulAction : DistribMulAction SL(2, R) (BinaryQuadraticForm R) where
  __ := (inferInstance : MulAction SL(2, R) (BinaryQuadraticForm R))
  smul_zero γ := by ext <;> simp
  smul_add γ f g := by ext <;> simp <;> ring

/-- Scaling the coefficients commutes with a proper change of variables. -/
instance instSMulCommClass : SMulCommClass R SL(2, R) (BinaryQuadraticForm R) where
  smul_comm r γ f := by ext <;> simp [smul_eq_mul] <;> ring

/-- A primitively represented value can be moved to the leading coefficient by a proper change. -/
theorem exists_smul_a_eq_eval (f : BinaryQuadraticForm R) {x y : R} (hxy : IsCoprime x y) :
    ∃ γ : SL(2, R), (γ • f).a = f.eval x y := by
  obtain ⟨ρ, hρ₀, hρ₁⟩ := hxy.exists_SL2_col 0
  refine ⟨ρ⁻¹, ?_⟩
  rw [← eval_one_zero, eval_smul]
  simp [SpecialLinearGroup.SL2_inv_expl, hρ₀, hρ₁]

/-- The discriminant `b² - 4 a c` of a binary quadratic form is invariant under `SL(2, R)`. -/
@[simp]
theorem discrim_smul (γ : SL(2, R)) (f : BinaryQuadraticForm R) : (γ • f).discrim = f.discrim := by
  simp only [discrim_def, discrim, smul_a, smul_b, smul_c]
  linear_combination (f.b ^ 2 - 4 * f.a * f.c) * congr($(γ.fin_two_mul_sub_mul_eq_one) ^ 2)

/-- Scaling a form multiplies its discriminant by the squared scalar. -/
@[simp] theorem discrim_smul' (r : R) (f : BinaryQuadraticForm R) :
    (r • f).discrim = r ^ 2 * f.discrim := by
  simp only [discrim_def, discrim, smul_a', smul_b', smul_c', smul_eq_mul]
  ring

/-- A form `g • f` has discriminant `-D` exactly when `f` has discriminant `-D / g²`. -/
theorem discrim_natCast_smul_eq_neg_iff {D g : ℕ} (hg : g ^ 2 ∣ D) (hg0 : g ≠ 0)
    (f : BinaryQuadraticForm ℤ) :
    ((g : ℤ) • f).discrim = -D ↔ f.discrim = -(D / g ^ 2 : ℕ) := by
  obtain ⟨m, rfl⟩ := hg
  rw [Nat.mul_div_cancel_left _ (by positivity), discrim_smul', Nat.cast_mul, Nat.cast_pow,
    ← mul_neg, mul_right_inj' (by positivity)]

section Map

variable {S : Type*} [CommRing S]

/-- Mapping the coefficients maps the discriminant. -/
@[simp]
theorem discrim_map (φ : R →+* S) (f : BinaryQuadraticForm R) :
    (f.map φ).discrim = φ f.discrim := by
  simp [discrim_def, discrim, map_ofNat]

/-- Mapping the coefficients is equivariant for the action of `SL(2, R)` on forms, through the
entrywise map `SL(2, R) →* SL(2, S)`. -/
@[simp]
theorem smul_map (φ : R →+* S) (γ : SL(2, R)) (f : BinaryQuadraticForm R) :
    SpecialLinearGroup.map φ γ • f.map φ = (γ • f).map φ := by
  ext <;> simp [map_ofNat]

/-- The action of a mapped determinant-one matrix preserves and reflects membership in the
image of coefficient change. -/
theorem smul_mem_range_map_iff (φ : R →+* S) (γ : SL(2, R)) (Q : BinaryQuadraticForm S) :
    SpecialLinearGroup.map φ γ • Q ∈ Set.range (map φ) ↔ Q ∈ Set.range (map φ) := by
  have preserve (δ : SL(2, R)) {P : BinaryQuadraticForm S}
      (hP : P ∈ Set.range (map φ)) :
      SpecialLinearGroup.map φ δ • P ∈ Set.range (map φ) := by
    obtain ⟨P₀, rfl⟩ := hP
    rw [smul_map]
    exact Set.mem_range_self _
  exact ⟨fun h ↦ by simpa using preserve γ⁻¹ h, preserve γ⟩

/-- An automorph of `f` over `R` maps to an automorph of `f.map φ` over `S`. -/
theorem map_mem_stabilizer_map (φ : R →+* S) {f : BinaryQuadraticForm R} {γ : SL(2, R)}
    (hγ : γ ∈ MulAction.stabilizer SL(2, R) f) :
    SpecialLinearGroup.map φ γ ∈ MulAction.stabilizer SL(2, S) (f.map φ) := by
  rw [MulAction.mem_stabilizer_iff] at hγ ⊢
  rw [smul_map, hγ]

end Map

/-- The binary quadratic forms over `R` of fixed discriminant `D`, as a sub-action of
`SL(2, R)`. -/
def formsOfDiscrim (D : R) : SubMulAction SL(2, R) (BinaryQuadraticForm R) where
  carrier := {f | f.discrim = D}
  smul_mem' γ f hf := (discrim_smul γ f).trans hf

/-- A form lies in `formsOfDiscrim D` exactly when its discriminant is `D`. -/
@[simp]
theorem mem_formsOfDiscrim {D : R} {f : BinaryQuadraticForm R} :
    f ∈ formsOfDiscrim D ↔ f.discrim = D :=
  Iff.rfl

/-- The positive definite integral binary quadratic forms of discriminant `-D`, for `D ≠ 0`, as a
sub-action of `SL(2, ℤ)`: the forms of discriminant `-D` whose leading coefficient is positive. -/
def posDef (D : ℕ) [NeZero D] : SubMulAction SL(2, ℤ) (BinaryQuadraticForm ℤ) where
  carrier := {f | f.discrim = -D ∧ 0 < f.a}
  smul_mem' γ f := by
    rintro ⟨hD, ha⟩
    have hd : f.discrim < 0 := by simp [hD, NeZero.pos]
    refine ⟨(discrim_smul γ f).trans hD, pos_of_nonneg_of_discrim_lt_zero ?_ <|
      (discrim_def (γ • f)).symm.trans_lt <| (discrim_smul γ f).trans_lt hd⟩
    -- `(γ • f).a` is the value of `γ • f` at `(1, 0)`, that is the value of `f` at `(s, -r)`
    calc
      0 ≤ f.eval (γ 1 1) (-γ 1 0) := by
        rw [eval_def]
        exact nonneg_of_discrim_le_zero ha ((discrim_def f).symm.trans_lt hd).le _ _
      _ = (γ • f).eval 1 0 := by
        rw [eval_smul]
        simp
      _ = (γ • f).a := eval_one_zero _

/-- A form lies in `posDef D` exactly when its discriminant is `-D` and its leading coefficient is
positive. -/
@[simp]
theorem mem_posDef {D : ℕ} [NeZero D] {f : BinaryQuadraticForm ℤ} :
    f ∈ posDef D ↔ f.discrim = -D ∧ 0 < f.a :=
  Iff.rfl

/-- The translation `T ^ k` sends `a x² + b x y + c y²` to
`a x² + (b - 2 a k) x y + (a k² - b k + c) y²`, the form `f(x - k y, y)`. -/
@[simp]
theorem T_zpow_smul (k : ℤ) (f : BinaryQuadraticForm ℤ) :
    ModularGroup.T ^ k • f = ⟨f.a, f.b - 2 * f.a * k, f.a * k ^ 2 - f.b * k + f.c⟩ := by
  ext <;> simp [ModularGroup.coe_T_zpow]

/-- The translation `T` sends `a x² + b x y + c y²` to `a x² + (b - 2 a) x y + (a - b + c) y²`. -/
@[simp]
theorem T_smul (f : BinaryQuadraticForm ℤ) :
    ModularGroup.T • f = ⟨f.a, f.b - 2 * f.a, f.a - f.b + f.c⟩ := by
  ext <;> simp [ModularGroup.coe_T]

/-- The rotation `S` sends `a x² + b x y + c y²` to `c x² - b x y + a y²`. -/
@[simp]
theorem S_smul (f : BinaryQuadraticForm ℤ) : ModularGroup.S • f = ⟨f.c, -f.b, f.a⟩ := by
  ext <;> simp [ModularGroup.coe_S]

/-- Exchanging the outer coefficients of `a x² + b x y + c y²` preserves the discriminant. -/
theorem discrim_swap (f : BinaryQuadraticForm R) :
    (⟨f.c, f.b, f.a⟩ : BinaryQuadraticForm R).discrim = f.discrim := by
  simp only [discrim_def, discrim]
  ring

end BinaryQuadraticForm

end TauCeti
