/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.Coordinate
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.GroupWithZero.Units.Basic
import TauCeti.Algebra.MvPolynomial.Conjugation
import TauCeti.Algebra.Polynomial.Laurent.Detection
import TauCeti.RingTheory.TensorProduct.PointSeparation
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Tactic.Ring

/-!
# Zariski density of the real points of the Deligne torus

In the split coordinates of the Deligne torus over `ℂ`, the real points are the pairs
`(z, conj z)` for `z : ℂˣ`. The isomorphism `laurentSplitting` identifies the complexified
coordinate ring `ℂ ⊗[ℝ] S` with the tensor product of two Laurent polynomial rings.

* `eq_zero_of_forall_eval_conj_eq_zero` and `algHom_ext_eval_conj` give density and
  extensionality in Laurent coordinates.
* `eq_zero_of_forall_realPoint_eq_zero` and `algHom_ext_realPoint` give the same results
  directly on `ℂ ⊗[ℝ] S`. In particular a morphism to an affine complex group is determined
  by its restriction to the real points.
-/

public section

noncomputable section

open MvPolynomial Complex TauCeti
open scoped TensorProduct ComplexConjugate

namespace TauCeti.DeligneTorus

/-- A function on the split two-torus given by a polynomial after clearing
one monomial denominator. -/
private def HasLaurentExpression (f : ℂˣ → ℂˣ → ℂ) : Prop :=
  ∃ (m n : ℕ) (p : MvPolynomial Bool ℂ), ∀ x y : ℂˣ,
    x.val ^ m * y.val ^ n * f x y =
      aeval (fun b : Bool ↦ if b then y.val else x.val) p

/-- Restriction to the nonzero real points detects vanishing of a regular function. -/
private theorem HasLaurentExpression.eq_zero_of_forall_conj {f : ℂˣ → ℂˣ → ℂ}
    (hr : HasLaurentExpression f) (h : ∀ x y : ℂˣ, y.val = conj x.val → f x y = 0)
    (u v : ℂˣ) : f u v = 0 := by
  obtain ⟨m, n, p, hp⟩ := hr
  have hz : p = 0 := by
    apply MvPolynomial.eq_of_forall_eval_conj_eq
    intro z hne
    let x := Units.mk0 z hne
    let y := Units.mk0 (conj z) (by simpa using hne)
    rw [map_zero]
    have hxy := hp x y
    rw [h x y rfl, mul_zero, aeval_eq_eval] at hxy
    simpa only [x, y, Units.val_mk0] using hxy.symm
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

private theorem hasLaurentExpression_productMap (f : B) :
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

/-- An element of the tensor product of two Laurent polynomial rings over `ℂ` is zero
if it vanishes at every pair `(z, conj z)` with `z : ℂˣ`. -/
theorem eq_zero_of_forall_eval_conj_eq_zero (a : B)
    (h : ∀ z : ℂˣ, Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z)) a = 0) :
    a = 0 := by
  have hd (p : LaurentPolynomial ℂ) (hp : ∀ z : ℂˣ, laurentEval z p = 0) : p = 0 := by
    apply RingHom.laurent_eval₂_family_injective (algebraMap ℂ ℂ) (algebraMap ℂ ℂ).injective
      id (Set.infinite_range_of_injective Function.injective_id)
    funext z
    simpa only [map_zero, laurentEval_eq_eval₂, id] using hp z
  apply tensor_eq_zero_of_forall_productMap_eq_zero _ _ hd hd
  apply HasLaurentExpression.eq_zero_of_forall_conj (hasLaurentExpression_productMap a)
  intro x y hy
  have hy' : y = star x := Units.ext (by rw [hy, Units.coe_star, Complex.star_def])
  rw [hy']
  exact h x

/-- Two `ℂ`-algebra maps to the tensor product of two Laurent polynomial rings are equal
if they agree after evaluation at `(z, conj z)` for every `z : ℂˣ`. -/
theorem algHom_ext_eval_conj {A : Type*} [Semiring A] [Algebra ℂ A]
    {f g : A →ₐ[ℂ] B}
    (h : ∀ z : ℂˣ,
      (Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z))).comp f =
      (Algebra.TensorProduct.productMap (laurentEval z) (laurentEval (star z))).comp g) :
    f = g := by
  ext a
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_eval_conj_eq_zero
  intro z
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h z) a)

/-- The complexified coordinate ring of the Deligne torus in the two Laurent coordinates
of its complex splitting. -/
def laurentSplitting : ℂ ⊗[ℝ] S ≃ₐ[ℂ] B :=
  splittingBialgEquiv.toAlgEquiv.trans <|
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (ℤ × ℤ)).symm.trans <|
      .ofLinearEquiv (AddMonoidAlgebra.tensorEquiv ℂ).symm
        ((LinearMap.map_mul_iff _).2 <| by
          ext
          simp only [LinearMap.comp_apply, AddMonoidAlgebra.lsingle_apply,
            LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.mul_apply',
            LinearEquiv.coe_toLinearMap,
            AddMonoidAlgebra.tensorEquiv_symm_single_eq_single_zero_tmul,
            Prod.fst_add, Prod.snd_add, Algebra.TensorProduct.tmul_mul_tmul,
            AddMonoidAlgebra.single_mul_single, one_mul])

/-- The character of bidegree `(p, q)` becomes the Laurent monomial `T^p ⊗ T^q`. -/
@[simp↓]
theorem laurentSplitting_symm_single (p q : ℤ) :
    laurentSplitting (splittingBialgEquiv.symm (MonoidAlgebra.single (.ofAdd (p, q)) 1)) =
      LaurentPolynomial.T p ⊗ₜ[ℂ] LaurentPolynomial.T q := by
  rw [laurentSplitting, AlgEquiv.trans_apply, BialgEquiv.coe_toAlgEquiv,
    BialgEquiv.apply_symm_apply, AlgEquiv.trans_apply,
    ← AddMonoidAlgebra.toMultiplicativeAlgEquiv_single (R := ℂ),
    AlgEquiv.symm_apply_apply]
  exact AddMonoidAlgebra.tensorEquiv_symm_single_eq_single_zero_tmul (p, q) (1 : ℂ)

/-- Evaluation in Laurent coordinates at a complex point recovers its scalar extension. -/
theorem productMap_comp_laurentSplitting (g : WithConv (S →ₐ[ℝ] ℂ)) :
    (Algebra.TensorProduct.productMap (laurentEval (complexSplitting ℂ g).1)
      (laurentEval (complexSplitting ℂ g).2)).comp laurentSplitting.toAlgHom =
      AlgHom.liftEquiv ℝ ℂ S ℂ g.ofConv := by
  apply (AlgHom.cancel_right (f := splittingBialgEquiv.symm.toBialgHom.toAlgHom)
    splittingBialgEquiv.symm.surjective).mp
  refine MonoidAlgebra.algHom_ext (fun pq ↦ ?_) (Subsingleton.elim _ _)
  obtain ⟨⟨p, q⟩, rfl⟩ : ∃ a : ℤ × ℤ, Multiplicative.ofAdd a = pq := ⟨pq.toAdd, rfl⟩
  simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom, BialgEquiv.coe_toBialgHom,
    AlgEquiv.coe_toAlgHom, laurentSplitting_symm_single,
    Algebra.TensorProduct.productMap_apply_tmul, laurentEval_T,
    liftEquiv_splittingBialgEquiv_symm_single, characterGroup_apply, Units.val_mul]

/-- The real points are Zariski dense in the complexification of the Deligne torus.
A regular function vanishing on all of them is zero. -/
theorem eq_zero_of_forall_realPoint_eq_zero (x : ℂ ⊗[ℝ] S)
    (h : ∀ f : WithConv (S →ₐ[ℝ] ℝ),
      AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv x = 0) :
    x = 0 := by
  apply laurentSplitting.injective
  rw [map_zero]
  apply eq_zero_of_forall_eval_conj_eq_zero
  intro z
  obtain ⟨f, rfl⟩ := realPointsMulEquiv.surjective z
  have hf := h f
  rw [← productMap_comp_laurentSplitting, complexSplitting_real] at hf
  exact hf

/-- Two `ℂ`-algebra maps to the complexified coordinate ring of the Deligne torus are equal
if their specializations at every real point agree. For commutative `A` this determines an
affine morphism to `Spec A` by its restriction to the real points. -/
theorem algHom_ext_realPoint {A : Type*} [Semiring A] [Algebra ℂ A]
    {φ ψ : A →ₐ[ℂ] ℂ ⊗[ℝ] S}
    (h : ∀ f : WithConv (S →ₐ[ℝ] ℝ),
      (AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv).comp φ =
      (AlgHom.liftEquiv ℝ ℂ S ℂ (AlgHom.mapValue (Algebra.ofId ℝ ℂ) f).ofConv).comp ψ) :
    φ = ψ := by
  ext a
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_realPoint_eq_zero
  intro f
  rw [map_sub]
  exact sub_eq_zero.mpr (DFunLike.congr_fun (h f) a)

end TauCeti.DeligneTorus
