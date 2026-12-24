/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.RingTheory.TensorProduct.PointSeparation
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Zariski density for the complexified Deligne torus

The real points have the form `(z, conj z)`. Substituting the invertible
linear change of variables `(x + i y, x − i y)` reduces their density to
polynomial identity on a product of two infinite sets. We clear
a monomial denominator to use the same argument for Laurent polynomials.
It follows that a morphism from the split torus to any affine complex
group is determined by its restriction to the real points.

See LanglandsParametersAndPacketsDictionary §3.4.
-/

public section

noncomputable section

open MvPolynomial Complex TauCeti
open scoped TensorProduct
open scoped ComplexConjugate

/-- A complex polynomial is determined by its values on the nonzero real
points of the Deligne torus in its complex splitting. -/
theorem MvPolynomial.eq_of_eval_conj {p q : MvPolynomial Bool ℂ}
    (h : ∀ z : ℂ, z ≠ 0 →
      eval (fun b : Bool ↦ if b then conj z else z) p =
      eval (fun b : Bool ↦ if b then conj z else z) q) : p = q := by
  let f : Bool → MvPolynomial Bool ℂ := fun b =>
    if b then X false - C I * X true else X false + C I * X true
  let S := Set.range Complex.ofReal \ {0}
  have hS : S.Infinite :=
    (Set.infinite_range_of_injective Complex.ofReal_injective).sdiff (Set.finite_singleton 0)
  have he : aeval f p = aeval f q := by
    apply MvPolynomial.funext_set (fun _ ↦ S) (fun _ ↦ hS)
    intro x hx
    obtain ⟨⟨u, hu⟩, h0⟩ := hx false (Set.mem_univ _)
    obtain ⟨⟨v, hv⟩, _⟩ := hx true (Set.mem_univ _)
    have hn : (u : ℂ) + I * v ≠ 0 := by
      intro hzero
      have hreal : u = 0 := by simpa using congrArg Complex.re hzero
      exact h0 (show x false = 0 by rw [← hu, hreal, ofReal_zero])
    have e : (fun b ↦ aeval x (f b)) =
        (fun b : Bool ↦ if b then conj ((u : ℂ) + I * v) else (u : ℂ) + I * v) := by
      funext b
      cases b <;> simp [f, ← hu, ← hv, sub_eq_add_neg]
    change aeval x (aeval f p) = aeval x (aeval f q)
    rw [comp_aeval_apply, comp_aeval_apply, e]
    exact h _ hn
  apply MvPolynomial.funext
  intro y
  let x : Bool → ℂ := fun b =>
    if b then (y false - y true) / (2 * I) else (y false + y true) / 2
  have e : (fun b ↦ aeval x (f b)) = y := by
    funext b
    cases b <;> simp [x, f] <;> field_simp [I_ne_zero] <;> ring
  have hh := congrArg (aeval x) he
  rw [comp_aeval_apply, comp_aeval_apply, e] at hh
  exact hh

namespace TauCeti.DeligneTorus

/-- A function on the split two-torus given by a polynomial after clearing
one monomial denominator. -/
private def HasLaurentExpression (f : ℂˣ → ℂˣ → ℂ) : Prop :=
  ∃ (m n : ℕ) (p : MvPolynomial Bool ℂ), ∀ x y : ℂˣ,
    x.val ^ m * y.val ^ n * f x y =
      aeval (fun b : Bool ↦ if b then y.val else x.val) p

/-- Restriction to the nonzero real points detects vanishing of a regular function. -/
private theorem laurent_zero {f : ℂˣ → ℂˣ → ℂ} (hr : HasLaurentExpression f)
    (h : ∀ x y : ℂˣ, y.val = conj x.val → f x y = 0) (u v : ℂˣ) : f u v = 0 := by
  obtain ⟨m, n, p, hp⟩ := hr
  have hz : p = 0 := by
    apply MvPolynomial.eq_of_eval_conj
    intro z hne
    let x := Units.mk0 z hne
    let y := Units.mk0 (conj z) (by simpa using hne)
    rw [map_zero]
    change aeval (fun b : Bool ↦ if b then y.val else x.val) p = 0
    rw [← hp x y, h x y rfl, mul_zero]
  have huv := hp u v
  rw [hz, map_zero] at huv
  exact (mul_eq_zero.mp huv).resolve_left
    (mul_ne_zero (pow_ne_zero _ u.ne_zero) (pow_ne_zero _ v.ne_zero))

private theorem HasLaurentExpression.add {f g : ℂˣ → ℂˣ → ℂ}
    (hf : HasLaurentExpression f) (hg : HasLaurentExpression g) :
    HasLaurentExpression (fun x y ↦ f x y + g x y) := by
  obtain ⟨a, b, p, hp⟩ := hf
  obtain ⟨c, d, q, hq⟩ := hg
  refine ⟨a + c, b + d, X false ^ c * X true ^ d * p + X false ^ a * X true ^ b * q,
    fun x y ↦ ?_⟩
  simp only [map_add, map_mul, map_pow, aeval_X, Bool.false_eq_true, ↓reduceIte,
    ← hp x y, ← hq x y, pow_add]
  ring

local notation "B" => LaurentPolynomial ℂ ⊗[ℂ] LaurentPolynomial ℂ

private theorem regular_expression (f : B) :
    HasLaurentExpression (fun x y ↦
      Algebra.TensorProduct.productMap (laurentEval x) (laurentEval y) f) := by
  induction f using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | tmul a b =>
    obtain ⟨m, p, hp⟩ := LaurentPolynomial.exists_T_pow a
    obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow b
    refine ⟨m, n, Polynomial.aeval (X false) p * Polynomial.aeval (X true) q, fun x y ↦ ?_⟩
    simp only [Algebra.TensorProduct.productMap_apply_tmul, map_mul,
      ← Polynomial.aeval_algHom_apply, aeval_X, Bool.false_eq_true, ↓reduceIte,
      ← laurentEval_toLaurent, hp, hq, laurentEval_T, zpow_natCast, Units.val_pow_eq_pow_val]
    ring

/-- Zariski density of the real points in the full coordinate ring. -/
theorem eq_zero_of_eval_conj (a : B)
    (h : ∀ z : ℂˣ, Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z)) a = 0) :
    a = 0 := by
  have hd (p : LaurentPolynomial ℂ) (hp : ∀ z : ℂˣ, laurentEval z p = 0) : p = 0 := by
    let u (n : ℕ) := Units.mk0 ((n.succ : ℕ) : ℂ) (by exact_mod_cast n.succ_ne_zero)
    have hu : Function.Injective u := fun _ _ h' ↦
      Nat.succ.inj (Nat.cast_injective (R := ℂ) (congrArg Units.val h'))
    apply RingHom.laurent_eval₂_family_injective (algebraMap ℂ ℂ) (algebraMap ℂ ℂ).injective
      u (Set.infinite_range_of_injective hu)
    funext n
    simpa only [map_zero, laurentEval_eq_eval₂] using hp (u n)
  apply tensor_eq_zero_of_forall_productMap_eq_zero _ _ hd hd
  apply laurent_zero (regular_expression a)
  intro x y hy
  have hy' : y = star x := Units.ext (by rw [hy, Units.coe_star, Complex.star_def])
  rw [hy']
  exact h x

/-- Equality of affine morphisms, with no assumption on the target besides affineness. -/
theorem algHom_ext_of_eval_conj {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : A →ₐ[ℂ] B}
    (h : ∀ z : ℂˣ,
      (Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z))).comp f =
      (Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z))).comp g) :
    f = g := by
  ext a
  apply sub_eq_zero.mp
  apply eq_zero_of_eval_conj
  intro z
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h z) a)

end TauCeti.DeligneTorus
