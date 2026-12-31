/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.ModularForm
public import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.Weight
public import TauCeti.AlgebraicGeometry.ModularCurve.MultiplicativeLevel.Weierstrass
public import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.VariableChange.HopfAlgebroid

/-!
# Weak arithmetic modular forms on `Γ₁(N)`

Let `K` be a commutative ring, `N ≥ 1` and `k ∈ ℤ`. Following Katz, a modular form of weight `k` on
`Γ₁(N)` over `K` is a rule which assigns to every elliptic curve `E` over a `K`-algebra `A`, with a
closed immersion of group schemes `α : μ_N ↪ E[N]`, a section of `ω_{E/A}^{⊗k}`, compatibly with
isomorphisms and with every base change. Locally on the base `E` has a Weierstrass equation, whose
invariant differential trivializes `ω`. On curves with an equation the rule becomes a function `f`
of marked Weierstrass curves with values in `A`, and compatibility with isomorphisms becomes the
weight law `f(C • (E, α)) = u⁻ᵏ f(E, α)` for the changes of variables `C = (u, r, s, t)`. This is
the definition used here (`TauCeti.IsWeakArithmeticForm`); for `k ≥ 0` it is equivalent
to the definition by rules valued in `ω^{⊗k}` on all elliptic curves
(`TauCeti.AlgebraicGeometry.ModuliProblem.weaklyHolomorphicForms.weakArithmeticFormsEquiv`).

No condition is imposed at the cusps: the values on Tate curves are not required to be integral
power series in `q`. The word *weak* records this, as it does for `TauCeti.IsWeakForm` over the
upper half-plane.

The weak arithmetic modular forms of weight `k` form a `K`-module
`TauCeti.weakArithmeticForms K N k`, and weights add under multiplication. Evaluation at a marked
curve is the linear map `TauCeti.MuMarkedWeierstrassCurve.eval`; at a marked curve over Laurent
series `A⸨X⸩` it is also linear for the action of `K` on the coefficients
(`TauCeti.MuMarkedWeierstrassCurve.evalLaurentSeries`), and it commutes with homomorphisms applied
to the coefficients (`TauCeti.IsWeakArithmeticForm.apply_map_mapRingHom`). Every integral modular
form of weight `k`, a polynomial in the coefficients of the curve, is an example
(`WeierstrassCurve.IsIntegralModularForm.isWeakArithmeticForm`); so are `c₄`, `c₆` and `Δ`, of
weights `4`, `6` and `12`.

## Implementation notes

The algebras are quantified over as objects of `CommAlgCat K`, in the universe of `K`, so that rules
form a product of rings and inherit its algebraic structure.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular functions of
  one variable III*, Lecture Notes in Math. 350, Springer, 1973, §1.
-/

public section

open TauCeti.WeierstrassCurve WeierstrassCurve
open scoped LaurentSeries

universe u

namespace TauCeti

variable {K : Type u} [CommRing K] {N : ℕ} [NeZero N] {k l : ℤ}

/-- A rule `f`, assigning an element of `A` to every `μ_N`-marked Weierstrass curve over a
`K`-algebra `A`, is a **weak arithmetic modular form** of weight `k` on `Γ₁(N)` over `K` if it
scales by `u⁻ᵏ` under changes of variables and commutes with every base change. No condition is
imposed at the cusps. -/
structure IsWeakArithmeticForm (k : ℤ)
    (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) : Prop where
  /-- The value scales by `u⁻ᵏ` under a change of variables. -/
  hasWeight : ∀ A : CommAlgCat.{u} K, HasWeight k (f A)
  /-- The value commutes with every base change. -/
  apply_map : ∀ {A B : CommAlgCat.{u} K} (φ : A →ₐ[K] B)
    (X : MuMarkedWeierstrassCurve A N), f B (X.map φ) = φ (f A X)

namespace IsWeakArithmeticForm

variable {f g : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A}

/-- The value of a weak arithmetic modular form commutes with every ring homomorphism which is
compatible with the structure maps of the `K`-algebras. -/
theorem apply_map_of_comp_algebraMap (hf : IsWeakArithmeticForm k f) {A B : Type u} [CommRing A]
    [CommRing B] [Algebra K A] [Algebra K B] (φ : A →+* B)
    (hφ : φ.comp (algebraMap K A) = algebraMap K B) (X : MuMarkedWeierstrassCurve A N) :
    f (.of K B) (X.map φ) = φ (f (.of K A) X) :=
  hf.apply_map (A := .of K A) (B := .of K B)
    { toRingHom := φ, commutes' := fun a ↦ congr($hφ a) } X

/-- The zero rule has every weight. -/
theorem zero : IsWeakArithmeticForm (K := K) (N := N) k 0 where
  hasWeight _ := hasWeight_zero k
  apply_map φ _ := (map_zero φ).symm

/-- The rule with constant value `1` has weight `0`. -/
theorem one : IsWeakArithmeticForm (K := K) (N := N) 0 1 where
  hasWeight _ := hasWeight_one
  apply_map φ _ := (map_one φ).symm

/-- The sum of two weak arithmetic modular forms of the same weight. -/
theorem add (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm k g) :
    IsWeakArithmeticForm k (f + g) where
  hasWeight A := (hf.hasWeight A).add (hg.hasWeight A)
  apply_map φ X := by simp [hf.apply_map, hg.apply_map]

/-- A scalar multiple of a weak arithmetic modular form. -/
theorem smul (hf : IsWeakArithmeticForm k f) (a : K) : IsWeakArithmeticForm k (a • f) where
  hasWeight A := (hf.hasWeight A).smul a
  apply_map φ X := by simp [hf.apply_map]

/-- The product of weak arithmetic modular forms of weights `k` and `l` has weight `k + l`. -/
theorem mul (hf : IsWeakArithmeticForm k f) (hg : IsWeakArithmeticForm l g) :
    IsWeakArithmeticForm (k + l) (f * g) where
  hasWeight A := (hf.hasWeight A).mul (hg.hasWeight A)
  apply_map φ X := by simp [hf.apply_map, hg.apply_map]

/-- If a weak arithmetic modular form `f` of weight `k` has invertible values, a rule `g` is a weak
arithmetic modular form of weight `l` if and only if `f * g` is one of weight `k + l`. -/
theorem mul_iff_of_isUnit_left (hf : IsWeakArithmeticForm k f) (hu : IsUnit f) :
    IsWeakArithmeticForm (k + l) (f * g) ↔ IsWeakArithmeticForm l g := by
  have hu' (A : CommAlgCat.{u} K) (X : MuMarkedWeierstrassCurve A N) : IsUnit (f A X) :=
    Pi.isUnit_iff.mp (Pi.isUnit_iff.mp hu A) X
  refine ⟨fun h ↦ ⟨fun A ↦ hasWeight_iff.mpr fun C X ↦ ?_, fun {A B} φ X ↦ ?_⟩, hf.mul⟩
  · refine (hu' A (C • X)).mul_left_cancel ?_
    have h1 := (h.hasWeight A).apply_smul C X
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, neg_add, zpow_add, Units.val_mul] at h1
    rw [h1, (hf.hasWeight A).apply_smul C X]
    ring
  · refine (hu' B (X.map (φ : A →+* B))).mul_left_cancel ?_
    have h1 := h.apply_map φ X
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, map_mul] at h1
    rw [h1, hf.apply_map]

end IsWeakArithmeticForm

variable (K N) in
/-- The `K`-module of weak arithmetic modular forms of weight `k`. -/
def weakArithmeticForms (k : ℤ) :
    Submodule K (∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) where
  carrier := {f | IsWeakArithmeticForm k f}
  add_mem' := .add
  zero_mem' := .zero
  smul_mem' a _ hf := hf.smul a

@[simp]
theorem mem_weakArithmeticForms
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A} :
    f ∈ weakArithmeticForms K N k ↔ IsWeakArithmeticForm k f :=
  Iff.rfl

namespace MuMarkedWeierstrassCurve

variable {A : Type u} [CommRing A] [Algebra K A]

variable (K k) in
/-- **Evaluation at a marked curve** `X` over a `K`-algebra `A`, on the weak arithmetic modular
forms of weight `k` over `K`. -/
def eval (X : MuMarkedWeierstrassCurve A N) : weakArithmeticForms K N k →ₗ[K] A where
  toFun f := f.val (.of K A) X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The defining equation of evaluation at a marked curve. -/
theorem eval_apply (X : MuMarkedWeierstrassCurve A N) (f : weakArithmeticForms K N k) :
    X.eval K k f = f.val (.of K A) X :=
  (rfl)

/-- The value of a weak arithmetic modular form commutes with base change. -/
@[simp]
theorem eval_map {B : Type u} [CommRing B] [Algebra K B] (X : MuMarkedWeierstrassCurve A N)
    (φ : A →ₐ[K] B) (f : weakArithmeticForms K N k) :
    (X.map (φ : A →+* B)).eval K k f = φ (X.eval K k f) :=
  (mem_weakArithmeticForms.mp f.property).apply_map (A := .of K A) (B := .of K B) φ X

/-- The value of a weak arithmetic modular form of weight `k` scales by `u⁻ᵏ` under changes of
variables. -/
@[simp]
theorem eval_smul (C : VariableChange A) (X : MuMarkedWeierstrassCurve A N)
    (f : weakArithmeticForms K N k) : (C • X).eval K k f = ↑(C.u ^ (-k)) * X.eval K k f :=
  ((mem_weakArithmeticForms.mp f.property).hasWeight (.of K A)).apply_smul C X

end MuMarkedWeierstrassCurve

instance : SetLike.GradedMonoid (weakArithmeticForms K N) where
  one_mem := .one
  mul_mem _ _ _ _ := .mul

/-! ### Values in Laurent series -/

/-- On values of rules in Laurent series over `A`, scalars act on the coefficients. The scalar
action on the left is given by the algebra structure of `A⸨X⸩`, the one on the right is
coefficientwise. -/
theorem smul_apply_laurentSeries {A : Type u} [CommRing A] [Algebra K A] (a : K)
    (f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A)
    (X : MuMarkedWeierstrassCurve A⸨X⸩ N) :
    (a • f) (.of K A⸨X⸩) X = a • (f (.of K A⸨X⸩) X : A⸨X⸩) := by
  have h (B : CommAlgCat.{u} K) (Y : MuMarkedWeierstrassCurve B N) :
      (a • f) B Y = algebraMap K B a * f B Y := by
    rw [Pi.smul_apply, Pi.smul_apply, Algebra.smul_def]
  exact (h (.of K A⸨X⸩) X).trans
    (laurentSeries_algebraMap_mul_eq_smul a (f (.of K A⸨X⸩) X : A⸨X⸩))

variable (K k) in
/-- Evaluation of weak arithmetic modular forms at a marked curve over `A⸨X⸩`, as a linear map for
the coefficientwise action of `K` on `A⸨X⸩`. The linear map `MuMarkedWeierstrassCurve.eval` has the
same values, and is linear for the action of `K` through the algebra structure of `A⸨X⸩`. -/
noncomputable def MuMarkedWeierstrassCurve.evalLaurentSeries {A : Type u} [CommRing A] [Algebra K A]
    (X : MuMarkedWeierstrassCurve A⸨X⸩ N) : weakArithmeticForms K N k →ₗ[K] A⸨X⸩ where
  toFun f := f.val (.of K A⸨X⸩) X
  map_add' _ _ := rfl
  map_smul' a f := smul_apply_laurentSeries a f.val X

@[simp]
theorem MuMarkedWeierstrassCurve.evalLaurentSeries_apply {A : Type u} [CommRing A] [Algebra K A]
    (X : MuMarkedWeierstrassCurve A⸨X⸩ N) (f : weakArithmeticForms K N k) :
    X.evalLaurentSeries K k f = f.val (.of K A⸨X⸩) X :=
  (rfl)

/-- A weak arithmetic modular form commutes with the application of a homomorphism `σ : A → B` of
`K`-algebras to the coefficients of Laurent series. -/
theorem IsWeakArithmeticForm.apply_map_mapRingHom
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A} (hf : IsWeakArithmeticForm k f)
    {A B : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] (σ : A →ₐ[K] B)
    (X : MuMarkedWeierstrassCurve A⸨X⸩ N) :
    f (.of K B⸨X⸩) (X.map (HahnSeries.mapRingHom (σ : A →+* B))) =
      HahnSeries.mapRingHom (σ : A →+* B) (f (.of K A⸨X⸩) X) :=
  hf.apply_map_of_comp_algebraMap _
    (RingHom.ext fun a ↦ by simp [LaurentSeries.algebraMap_eq_C_comp]) X

/-! ### Forms of level one -/

/-- A rule on elliptic Weierstrass curves which scales by `u⁻ᵏ` under changes of variables and
commutes with base change gives a weak arithmetic modular form of every level `N`, which forgets the
marking. -/
theorem IsWeakArithmeticForm.of_curve
    {f : ∀ (A : CommAlgCat.{u} K) (W : WeierstrassCurve A) [W.IsElliptic], A}
    (hf : ∀ (A : CommAlgCat.{u} K) (C : VariableChange A) (W : WeierstrassCurve A) [W.IsElliptic],
      f A (C • W) = ↑(C.u ^ (-k)) * f A W)
    (hmap : ∀ {A B : CommAlgCat.{u} K} (φ : A →ₐ[K] B) (W : WeierstrassCurve A) [W.IsElliptic],
      f B (W.map (φ : A →+* B)) = φ (f A W)) :
    IsWeakArithmeticForm (N := N) k fun A X ↦ f A X.curve where
  hasWeight A := hasWeight_iff.mpr fun C X ↦ by
    simp only [MuMarkedWeierstrassCurve.smul_curve, hf]
  apply_map φ X := by simp only [MuMarkedWeierstrassCurve.map_curve, hmap]

/-- **Integral modular forms are weak arithmetic modular forms** of the same weight and of every
level `N`: the value at a marked curve is the value at the underlying curve. -/
theorem _root_.WeierstrassCurve.IsIntegralModularForm.isWeakArithmeticForm {m : ℕ}
    {p : MvPolynomial Coeff ℤ} (hp : IsIntegralModularForm m p) :
    IsWeakArithmeticForm (K := K) (N := N) m fun _ X ↦ X.curve.specialize p :=
  .of_curve (f := fun _ W _ ↦ W.specialize p) (fun _ C W _ ↦ hp.hasWeight_specialize.apply_smul C W)
    fun _ _ _ ↦ by simp

/-- The coefficient `c₄` is a weak arithmetic modular form of weight `4`. -/
theorem isWeakArithmeticForm_c₄ :
    IsWeakArithmeticForm (K := K) (N := N) 4 fun _ X ↦ X.curve.c₄ := by
  simpa using isIntegralModularForm_c₄.isWeakArithmeticForm (K := K) (N := N)

/-- The coefficient `c₆` is a weak arithmetic modular form of weight `6`. -/
theorem isWeakArithmeticForm_c₆ :
    IsWeakArithmeticForm (K := K) (N := N) 6 fun _ X ↦ X.curve.c₆ := by
  simpa using isIntegralModularForm_c₆.isWeakArithmeticForm (K := K) (N := N)

/-- The discriminant is a weak arithmetic modular form of weight `12`. -/
theorem isWeakArithmeticForm_Δ :
    IsWeakArithmeticForm (K := K) (N := N) 12 fun _ X ↦ X.curve.Δ := by
  simpa using isIntegralModularForm_Δ.isWeakArithmeticForm (K := K) (N := N)

variable (K N) in
/-- The rule `Δ` is invertible, as `Δ` is invertible at every curve. -/
theorem isUnit_fun_Δ :
    IsUnit (fun _ X ↦ X.curve.Δ : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) :=
  Pi.isUnit_iff.mpr fun _ ↦ Pi.isUnit_iff.mpr fun X ↦ X.curve.isUnit_Δ

/-- A rule is a weak arithmetic modular form of weight `k` if and only if its product with `Δ ^ n`
is one of weight `k + 12n`. -/
theorem isWeakArithmeticForm_Δ_pow_mul_iff {n : ℕ}
    {f : ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A} :
    IsWeakArithmeticForm (k + 12 * n) ((fun _ X ↦ X.curve.Δ) ^ n * f) ↔
      IsWeakArithmeticForm k f := by
  have h : IsWeakArithmeticForm (12 * n) ((fun _ X ↦ X.curve.Δ) ^ n :
      ∀ A : CommAlgCat.{u} K, MuMarkedWeierstrassCurve A N → A) := by
    simpa [mul_comm] using SetLike.pow_mem_graded n
      (mem_weakArithmeticForms.mpr (isWeakArithmeticForm_Δ (K := K) (N := N)))
  rw [add_comm, h.mul_iff_of_isUnit_left ((isUnit_fun_Δ K N).pow n)]

end TauCeti
