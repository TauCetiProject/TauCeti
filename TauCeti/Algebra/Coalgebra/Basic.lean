/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.RingTheory.Coalgebra.Basic

/-!
# Coalgebra extensionality and counit identities

Coalgebra structures are determined by their comultiplication and counit.
The counit recovers an element from either leg of a finite representation of its coproduct.

If the comultiplication of an element `a` of a coalgebra is a pure tensor `b ⊗ c`, then the
counit law `(ε ⊗ id) ∘ Δ = id` determines `a` from it: applying it to `Δ a = b ⊗ c` gives
`a = ε(b) • c`. In particular `Δ a = a ⊗ c` gives `a = ε(a) • c`, so in a bialgebra an element
fixed by the regular coaction, `Δ a = a ⊗ 1`, is the scalar multiple `ε(a) • 1` of the identity.
The same holds after a linear map `g` is applied to one leg: `(id ⊗ g) (Δ a) = b ⊗ m` gives
`g a = ε(b) • m`, and `(g ⊗ id) (Δ a) = m ⊗ b` gives the same conclusion.

## Main declarations

* `Coalgebra.ext`: equality of coalgebras from equality of comultiplication and counit.
* `Coalgebra.sum_smul_counit`: the right counit identity in a finite coproduct representation.
* `Coalgebra.sum_tmul_tmul_tmul_eq`: four-fold coassociativity in finite coproduct
  representations.
* `Coalgebra.mul'_map_counit_counit_comul`: `ε(a₁) ε(a₂) = ε(a)`.
* `Coalgebra.mul'_map_counit_comp_comul`: `(ε ∘ f)(a₁) (ε ∘ g)(a₂) = s t ε(a)` when
  `ε ∘ f = s ε` and `ε ∘ g = t ε`.
* `Coalgebra.comul_eq_lTensor_lift_lTensor_comul`: `a₁ ⊗ a₂ = a₁ ⊗ ε(a₂) a₃`.
* `Coalgebra.map_comul_sub_counit`: the coproduct after subtracting the counit term in each factor.
* `TauCeti.Coalgebra.eq_counit_smul_of_comul_eq_tmul`: `Δ a = b ⊗ c` implies `a = ε(b) • c`.
* `TauCeti.Coalgebra.apply_eq_counit_smul_of_lTensor_comul_eq_tmul` and
  `TauCeti.Coalgebra.apply_eq_counit_smul_of_rTensor_comul_eq_tmul`: for a linear map `g`,
  `(id ⊗ g) (Δ a) = b ⊗ m` or `(g ⊗ id) (Δ a) = m ⊗ b` implies `g a = ε(b) • m`.
* `TauCeti.Coalgebra.injective_lTensor_comul`: the comultiplication stays injective after the tensor
  product with any module.
* `TauCeti.Coalgebra.injective_rTensor_of_injective_rTensor_tensorProduct`: if `f ⊗ (A ⊗ A)` is
  injective, then so is `f ⊗ A`.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 1.
-/

public section

open scoped TensorProduct

namespace Coalgebra

section Semiring

variable {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

omit [Coalgebra R A] in
/-- Coalgebra structures with the same comultiplication and counit are equal. -/
@[ext] theorem ext {c d : Coalgebra R A} (hcomul : c.comul = d.comul)
    (hcounit : c.counit = d.counit) : c = d := by
  cases c with
  | @mk cs _ _ _ =>
    cases d with
    | @mk ds _ _ _ =>
      cases cs
      cases ds
      cases hcomul
      cases hcounit
      rfl

/-- Applying the counit to the second leg of a finite coproduct representation recovers
its represented element. -/
lemma sum_smul_counit {a : A} (𝓡 : Repr R a ι) :
    ∑ i ∈ 𝓡.index, counit (R := R) (𝓡.right i) • 𝓡.left i = a := by
  simpa only [map_sum, TensorProduct.rid_tmul, one_smul] using
    congrArg (TensorProduct.rid R A) (sum_tmul_counit_eq 𝓡)

/-- Four-fold coassociativity in finite coproduct representations: `Σ a₁ ⊗ a₂ ⊗ a₃ ⊗ a₄`,
computed by splitting both legs of `Δ a` (representations `s i` and `u i`), or by splitting the
left leg and then the right half of its coproduct (representations `s i` and `v i j`). -/
theorem sum_tmul_tmul_tmul_eq {a : A} (r : Repr R a ι) {κ : ι → Type*}
    (s : ∀ i, Repr R (r.left i) (κ i)) {ν : ι → Type*} (u : ∀ i, Repr R (r.right i) (ν i))
    {ρ : ∀ i, κ i → Type*} (v : ∀ i j, Repr R ((s i).right j) (ρ i j)) :
    ∑ i ∈ r.index, ∑ j ∈ (s i).index, ∑ k ∈ (u i).index,
        (s i).left j ⊗ₜ[R] ((s i).right j ⊗ₜ[R] ((u i).left k ⊗ₜ[R] (u i).right k)) =
      ∑ i ∈ r.index, ∑ j ∈ (s i).index, ∑ m ∈ (v i j).index,
        (s i).left j ⊗ₜ[R] ((v i j).left m ⊗ₜ[R] ((v i j).right m ⊗ₜ[R] r.right i)) := by
  let w := fun i j ↦ ℛ R ((s i).left j)
  let P₁ : A ⊗[R] (A ⊗[R] A) →ₗ[R] A ⊗[R] (A ⊗[R] (A ⊗[R] A)) :=
    (TensorProduct.assoc R A A (A ⊗[R] A)).toLinearMap ∘ₗ comul.rTensor (A ⊗[R] A)
  have h₁ := congrArg P₁ (sum_tmul_tmul_eq r s u)
  simp only [P₁, map_sum, LinearMap.comp_apply, LinearMap.rTensor_tmul, ← (s _).eq,
    ← (w _ _).eq, TensorProduct.sum_tmul, LinearEquiv.coe_toLinearMap,
    TensorProduct.assoc_tmul] at h₁
  have h₂ : ∀ i ∈ r.index, ∑ j ∈ (s i).index, ∑ n ∈ (w i j).index,
      (w i j).left n ⊗ₜ[R] ((w i j).right n ⊗ₜ[R] ((s i).right j ⊗ₜ[R] r.right i)) =
      ∑ j ∈ (s i).index, ∑ m ∈ (v i j).index,
        (s i).left j ⊗ₜ[R] ((v i j).left m ⊗ₜ[R] ((v i j).right m ⊗ₜ[R] r.right i)) := by
    intro i _
    have h := congrArg (((TensorProduct.mk R A A).flip (r.right i)).lTensor A |>.lTensor A)
      (sum_tmul_tmul_eq (s i) (w i) (v i))
    simpa only [map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply,
      TensorProduct.mk_apply] using h
  rw [← Finset.sum_congr rfl h₂, h₁]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Applying the counit to both legs of the comultiplication and multiplying gives the counit:
`ε(a₁) ε(a₂) = ε(a)`. -/
theorem mul'_map_counit_counit_comul (a : A) :
    LinearMap.mul' R R (TensorProduct.map counit counit (comul (R := R) a)) = counit a := by
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, lTensor_counit_comul]
  simp

/-- If the functionals `ε ∘ f` and `ε ∘ g` are the multiples `s ε` and `t ε` of the counit, then
`(ε ∘ f)(a₁) (ε ∘ g)(a₂) = s t ε(a)`. -/
theorem mul'_map_counit_comp_comul {f g : A →ₗ[R] A} {s t : R}
    (hf : counit ∘ₗ f = s • counit) (hg : counit ∘ₗ g = t • counit) (a : A) :
    LinearMap.mul' R R (TensorProduct.map (counit ∘ₗ f) (counit ∘ₗ g) (comul a)) =
      s * t * counit (R := R) a := by
  simp [hf, hg, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
    mul'_map_counit_counit_comul, mul_assoc, mul_left_comm]

/-- The comultiplication is recovered from the iterated comultiplication `(id ⊗ Δ) ∘ Δ` by
contracting its middle leg with the counit: `a₁ ⊗ a₂ = a₁ ⊗ ε(a₂) a₃`. -/
theorem comul_eq_lTensor_lift_lTensor_comul (a : A) :
    comul (R := R) a = (TensorProduct.lift (LinearMap.lsmul R A ∘ₗ counit)).lTensor A
      (comul.lTensor A (comul a)) := by
  rw [← LinearMap.lTensor_comp_apply, lift_lsmul_comp_counit_comp_comul, LinearMap.lTensor_id,
    LinearMap.id_apply]

/-- `Σ ε(y₁) p(x₁) ε(x₂) q(y₂) = p(x) q(y)`. -/
theorem sum_counit_mul_map_mul_counit_mul_map {B κ : Type*}
    [AddCommMonoid B] [Module R B] [Coalgebra R B]
    {x : A} {y : B} (rx : Repr R x ι) (ry : Repr R y κ)
    (p : A →ₗ[R] R) (q : B →ₗ[R] R) :
    ∑ i ∈ rx.index, ∑ j ∈ ry.index, counit (R := R) (ry.left j) * p (rx.left i) *
      (counit (R := R) (rx.right i) * q (ry.right j)) = p x * q y := by
  conv_rhs => rw [← sum_smul_counit rx, ← sum_counit_smul ry]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end Semiring

/-- Applying `a ↦ a - counit a • g` to both factors of the coproduct gives the reduced
coproduct formula relative to `g`. -/
theorem map_comul_sub_counit {R A : Type*} [CommSemiring R] [AddCommGroup A] [Module R A]
    [Coalgebra R A] (g x : A) :
    TensorProduct.map (LinearMap.id - (counit (R := R)).smulRight g)
        (LinearMap.id - counit.smulRight g) (comul x) =
      comul x - g ⊗ₜ[R] x - x ⊗ₜ[R] g + counit (R := R) x • (g ⊗ₜ[R] g) := by
  let η : R →ₗ[R] A := (LinearMap.id : R →ₗ[R] R).smulRight g
  set q : A →ₗ[R] A := counit.smulRight g with hq
  have hη : q = η ∘ₗ counit := LinearMap.ext fun a => by simp [q, η]
  have hleft : q.rTensor A (comul x) = g ⊗ₜ[R] x := by
    simp [hη, η, LinearMap.rTensor_comp_apply]
  have hright : q.lTensor A (comul x) = x ⊗ₜ[R] g := by
    simp [hη, η, LinearMap.lTensor_comp_apply]
  rw [← LinearMap.lTensor_comp_rTensor]
  simp only [LinearMap.comp_apply, LinearMap.rTensor_sub, LinearMap.lTensor_sub,
    LinearMap.rTensor_id, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply,
    hleft, map_sub, hright, LinearMap.lTensor_tmul]
  rw [hq, LinearMap.smulRight_apply, TensorProduct.tmul_smul]
  abel

end Coalgebra

namespace TauCeti.Coalgebra

universe u v

variable {R : Type u} {A : Type v}
variable [CommSemiring R] [AddCommMonoid A] [Module R A] [Coalgebra R A]

/-- An element whose comultiplication is the pure tensor `b ⊗ c` is the scalar multiple of `c` by
the counit of `b`. -/
theorem eq_counit_smul_of_comul_eq_tmul {a b c : A}
    (h : Coalgebra.comul (R := R) a = b ⊗ₜ[R] c) :
    a = Coalgebra.counit (R := R) b • c := by
  simpa [h] using congr(TensorProduct.lid R A $(Coalgebra.rTensor_counit_comul (R := R) a)).symm

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- If a linear map `g`, applied to the second leg of the comultiplication of `a`, gives the pure
tensor `b ⊗ m`, then `g a = ε(b) • m`: apply `ε ⊗ id` to `(id ⊗ g) (Δ a) = b ⊗ m`. -/
theorem apply_eq_counit_smul_of_lTensor_comul_eq_tmul {g : A →ₗ[R] M} {a b : A} {m : M}
    (h : g.lTensor A (Coalgebra.comul (R := R) a) = b ⊗ₜ[R] m) :
    g a = Coalgebra.counit (R := R) b • m := by
  have h' := congr(TensorProduct.lid R M ((Coalgebra.counit (R := R) (A := A)).rTensor M $h))
  -- `ε ⊗ id` commutes with `id ⊗ g`, and `(ε ⊗ id) (Δ a) = 1 ⊗ a`.
  rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor,
    LinearMap.comp_apply, Coalgebra.rTensor_counit_comul] at h'
  simpa using h'

/-- If a linear map `g`, applied to the first leg of the comultiplication of `a`, gives the pure
tensor `m ⊗ b`, then `g a = ε(b) • m`: apply `id ⊗ ε` to `(g ⊗ id) (Δ a) = m ⊗ b`. -/
theorem apply_eq_counit_smul_of_rTensor_comul_eq_tmul {g : A →ₗ[R] M} {a b : A} {m : M}
    (h : g.rTensor A (Coalgebra.comul (R := R) a) = m ⊗ₜ[R] b) :
    g a = Coalgebra.counit (R := R) b • m := by
  have h' := congr(TensorProduct.rid R M ((Coalgebra.counit (R := R) (A := A)).lTensor M $h))
  -- `id ⊗ ε` commutes with `g ⊗ id`, and `(id ⊗ ε) (Δ a) = a ⊗ 1`.
  rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, Coalgebra.lTensor_counit_comul] at h'
  simpa using h'

variable (R A) in
/-- The comultiplication `A → A ⊗ A` stays injective after the tensor product with any module `N`,
since the counit gives a linear retraction of it. -/
theorem injective_lTensor_comul (N : Type*) [AddCommMonoid N] [Module R N] :
    Function.Injective ((Coalgebra.comul (R := R) (A := A)).lTensor N) :=
  LinearMap.injective_of_comp_eq_id _
    (((TensorProduct.lid R A).toLinearMap ∘ₗ Coalgebra.counit.rTensor A).lTensor N) <| by
      rw [← LinearMap.lTensor_comp, LinearMap.comp_assoc, Coalgebra.rTensor_counit_comp_comul]
      exact TensorProduct.ext' fun n a ↦ by simp

/-- If a linear map `f` stays injective after the tensor product with `A ⊗ A`, then also after the
tensor product with the coalgebra `A`. -/
theorem injective_rTensor_of_injective_rTensor_tensorProduct {N : Type*} [AddCommMonoid N]
    [Module R N] {f : N →ₗ[R] M} (hf : Function.Injective (f.rTensor (A ⊗[R] A))) :
    Function.Injective (f.rTensor A) := by
  refine .of_comp (f := Coalgebra.comul.lTensor M) ?_
  rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor]
  exact hf.comp (injective_lTensor_comul R A N)

end TauCeti.Coalgebra
