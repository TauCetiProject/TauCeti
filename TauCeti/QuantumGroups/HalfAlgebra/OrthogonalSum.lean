/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.TensorProduct
public import TauCeti.QuantumGroups.HalfAlgebra.Rename
import TauCeti.Algebra.Algebra.Subalgebra.Commute
import TauCeti.Algebra.FreeAlgebra

/-!
# The half algebra of an orthogonal sum

Let `χ` be a symmetric matrix of scalars indexed by a disjoint union `I ⊕ J`, with `χ i j = 1` for
`i ∈ I` and `j ∈ J`. Lusztig's half algebra of `χ` is then the tensor product of the half algebras
of the two diagonal blocks. We prove this over a commutative ring over which the second factor is
projective, in particular over every field, without any condition on the entries of the blocks.

The point is that, under this hypothesis, the relations of `χ`, the radical of Lusztig's form on the
free algebra, follow from those of the blocks and the commutation of the `θᵢ` with the `θⱼ`. Let `S`
be the map from the free algebra on `I ⊕ J` to the tensor product. Then `B(x, z w)` is the pairing
of `S x` with `z ⊗ w` for the product of the two forms, so `S` kills the radical because the product
of the forms is nondegenerate.

Projectivity cannot be dropped. Over `R = k[ε]` with `ε² = 0`, take one index in each block and
`χ i i = ε - 1`. The square of each generator spans `R ⧸ (ε)`, so `θ₁² ⊗ θ₂²` is not zero, but
`θ₁² θ₂²` is in the radical of `χ`, because its pairing with every word is `0` or `ε² = 0`.

## Main definitions

* `TauCeti.halfSumEquiv`: the half algebra of an orthogonal sum is the tensor product of the half
  algebras of the summands.

## Main results

* `TauCeti.tmul_halfPairing_halfSumEquiv`: the isomorphism preserves Lusztig's forms.
* `TauCeti.lift_sumElim_eq_zero_of_mem_halfRadical`: two commuting families that satisfy the
  relations of the two blocks satisfy together the relations of the orthogonal sum.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, 1.2.
-/

public section

noncomputable section

open FreeAlgebra TensorProduct

namespace TauCeti

variable {R I J : Type*} [DecidableEq I] [DecidableEq J] [CommRing R]

variable (χ : I ⊕ J → I ⊕ J → R) (hχ : ∀ a b, χ a b = χ b a)

local notation "χₗ" => fun a b : I => χ (Sum.inl a) (Sum.inl b)
local notation "χᵣ" => fun a b : J => χ (Sum.inr a) (Sum.inr b)
local notation "hₗ" => fun a b : I => hχ (Sum.inl a) (Sum.inl b)
local notation "hᵣ" => fun a b : J => hχ (Sum.inr a) (Sum.inr b)
local notation "Hₗ" => Half (fun a b : I => χ (Sum.inl a) (Sum.inl b)) hₗ
local notation "Hᵣ" => Half (fun a b : J => χ (Sum.inr a) (Sum.inr b)) hᵣ

/-- The map from the free algebra on `I ⊕ J` to the tensor product of the two half algebras. -/
private def toTensor : FreeAlgebra R (I ⊕ J) →ₐ[R] Hₗ ⊗[R] Hᵣ :=
  lift R (Sum.elim (fun i => halfGenerator χₗ hₗ i ⊗ₜ 1) fun j => 1 ⊗ₜ halfGenerator χᵣ hᵣ j)

private theorem toTensor_ι_inl (i : I) :
    toTensor χ hχ (ι R (.inl i)) = halfGenerator χₗ hₗ i ⊗ₜ 1 := lift_ι_apply _ _

private theorem toTensor_ι_inr (j : J) :
    toTensor χ hχ (ι R (.inr j)) = 1 ⊗ₜ halfGenerator χᵣ hᵣ j := lift_ι_apply _ _

/-- Multiplication by `θᵢ ⊗ 1` is adjoint to the left skew derivative of the first factor. -/
private theorem tmul_generator_tmul_one_mul (i : I) (t : Hₗ ⊗[R] Hᵣ) (z : Hₗ) (w : Hᵣ) :
    ((halfPairing χₗ hₗ).tmul (halfPairing χᵣ hᵣ)) (halfGenerator χₗ hₗ i ⊗ₜ 1 * t) (z ⊗ₜ w) =
      ((halfPairing χₗ hₗ).tmul (halfPairing χᵣ hᵣ)) t (halfRemove χₗ hₗ i z ⊗ₜ w) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]
  | tmul a b => simp [halfPairing_generator_mul_left]

/-- Multiplication by `1 ⊗ θⱼ` is adjoint to the left skew derivative of the second factor. -/
private theorem tmul_one_tmul_generator_mul (j : J) (t : Hₗ ⊗[R] Hᵣ) (z : Hₗ) (w : Hᵣ) :
    ((halfPairing χₗ hₗ).tmul (halfPairing χᵣ hᵣ)) (1 ⊗ₜ halfGenerator χᵣ hᵣ j * t) (z ⊗ₜ w) =
      ((halfPairing χₗ hₗ).tmul (halfPairing χᵣ hᵣ)) t (z ⊗ₜ halfRemove χᵣ hᵣ j w) := by
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [mul_add, map_add, LinearMap.add_apply, hs, ht]
  | tmul a b => simp [halfPairing_generator_mul_left]

/-- `B(x, z w)` is the pairing of the image of `x` in the tensor product with `z ⊗ w`. -/
private theorem tmul_toTensor (h : ∀ i j, χ (.inl i) (.inr j) = 1) (x : FreeAlgebra R (I ⊕ J))
    (z : FreeAlgebra R I) (w : FreeAlgebra R J) :
    ((halfPairing χₗ hₗ).tmul (halfPairing χᵣ hᵣ))
        (toTensor χ hχ x) (halfMk χₗ hₗ z ⊗ₜ halfMk χᵣ hᵣ w) =
      freePairing χ x (lift R (ι R ∘ Sum.inl) z * lift R (ι R ∘ Sum.inr) w) := by
  induction x using FreeAlgebra.induction_ι_mul generalizing z w with
  | one =>
    rw [map_one, Algebra.TensorProduct.one_def, LinearMap.BilinForm.tmul_apply_tmul]
    simp
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | ι_mul k x hx =>
    rw [map_mul, freePairing_ι_mul_left, SigmaDerivation.leibniz]
    cases k with
    | inl i =>
      rw [toTensor_ι_inl, tmul_generator_tmul_one_mul, halfRemove_halfMk, hx,
        freeRemove_lift_ι_comp_of_ne χ (fun _ => Sum.inr_ne_inl),
        freeRemove_lift_ι_comp χ Sum.inl_injective, mul_zero, zero_add]
    | inr j =>
      rw [toTensor_ι_inr, tmul_one_tmul_generator_mul, halfRemove_halfMk, hx,
        freeRemove_lift_ι_comp_of_ne χ (fun _ => Sum.inl_ne_inr),
        freeRemove_lift_ι_comp χ Sum.inr_injective, zero_mul, add_zero,
        diagScale_lift_ι_comp_of_eq_one fun i => (hχ _ _).trans (h i j)]

/-- The images of the half algebras of the two blocks commute. -/
theorem commute_halfRename (h : ∀ i j, χ (.inl i) (.inr j) = 1) (x : Hₗ) (y : Hᵣ) :
    Commute (halfRename χ hχ Sum.inl_injective x) (halfRename χ hχ Sum.inr_injective y) := by
  refine AlgHom.commute_of_adjoin_eq_top (adjoin_range_halfGenerator _ _)
    (adjoin_range_halfGenerator _ _) ?_ x y
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  have := (halfMk_eq_zero_iff χ hχ _).2
    (ι_mul_ι_sub_mem_halfRadical (h i j) ((hχ _ _).trans (h i j)))
  rw [halfRename_generator, halfRename_generator]
  exact (commute_iff_eq _ _).2 (by simpa [sub_eq_zero] using this)

variable [Module.Projective R
  (Half (fun a b : J => χ (.inr a) (.inr b)) fun a b => hχ (.inr a) (.inr b))]

private theorem toTensor_eq_zero (h : ∀ i j, χ (.inl i) (.inr j) = 1)
    {x : FreeAlgebra R (I ⊕ J)} (hx : x ∈ halfRadical χ) : toTensor χ hχ x = 0 := by
  refine ((halfPairing_nondegenerate χₗ hₗ).tmul
    (halfPairing_nondegenerate χᵣ hᵣ)).1 _ fun t => ?_
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => rw [map_add, hs, ht, add_zero]
  | tmul z w =>
    obtain ⟨z, rfl⟩ := halfMk_surjective χₗ hₗ z
    obtain ⟨w, rfl⟩ := halfMk_surjective χᵣ hᵣ w
    rw [tmul_toTensor χ hχ h]
    exact mem_halfRadical.1 hx _

include hχ in
/-- **Relations of an orthogonal sum.** Let `χ` be symmetric with `χ i j = 1` for `i ∈ I` and
`j ∈ J`. If the families `a` and `b` satisfy the relations of the half algebras of the two diagonal
blocks, and every `aᵢ` commutes with every `bⱼ`, then together they satisfy the relations of the
half algebra of `χ`. The half algebra of the second block is assumed projective, which is automatic
over a field. -/
theorem lift_sumElim_eq_zero_of_mem_halfRadical (h : ∀ i j, χ (.inl i) (.inr j) = 1)
    {A : Type*} [Semiring A] [Algebra R A] {a : I → A} {b : J → A}
    (hab : ∀ i j, Commute (a i) (b j))
    (ha : ∀ x ∈ halfRadical χₗ, lift R a x = 0) (hb : ∀ x ∈ halfRadical χᵣ, lift R b x = 0)
    {x : FreeAlgebra R (I ⊕ J)} (hx : x ∈ halfRadical χ) : lift R (Sum.elim a b) x = 0 := by
  let φ := halfLift χₗ hₗ (lift R a) ha
  let ψ := halfLift χᵣ hᵣ (lift R b) hb
  have hφψ : ∀ x y, Commute (φ x) (ψ y) := by
    refine AlgHom.commute_of_adjoin_eq_top (adjoin_range_halfGenerator _ _)
      (adjoin_range_halfGenerator _ _) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simpa [φ, ψ] using hab i j
  have hS : (Algebra.TensorProduct.lift φ ψ hφψ).comp (toTensor χ hχ) = lift R (Sum.elim a b) := by
    ext (i | j) <;> simp [toTensor_ι_inl, toTensor_ι_inr, φ, ψ]
  rw [← hS, AlgHom.comp_apply, toTensor_eq_zero χ hχ h hx, map_zero]

/-- **The half algebra of an orthogonal sum.** Let `χ` be symmetric with `χ i j = 1` for `i ∈ I` and
`j ∈ J`, and let the half algebra of the second diagonal block be projective, which is automatic
over a field. Then the half algebra of `χ` is the tensor product of the half algebras of the two
diagonal blocks: `θᵢ ↦ θᵢ ⊗ 1` for `i ∈ I` and `θⱼ ↦ 1 ⊗ θⱼ` for `j ∈ J`. -/
def halfSumEquiv (h : ∀ i j, χ (.inl i) (.inr j) = 1) : Half χ hχ ≃ₐ[R] Hₗ ⊗[R] Hᵣ :=
  AlgEquiv.ofAlgHom (halfLift χ hχ (toTensor χ hχ) fun _ => toTensor_eq_zero χ hχ h)
    (Algebra.TensorProduct.lift (halfRename χ hχ Sum.inl_injective)
      (halfRename χ hχ Sum.inr_injective) (commute_halfRename χ hχ h))
    (by
      apply Algebra.TensorProduct.ext <;> refine half_algHom_ext_generators _ _ fun k => ?_ <;>
        simp [toTensor_ι_inl, toTensor_ι_inr])
    (half_algHom_ext_generators _ _ fun k => by
      rcases k with i | j <;> simp [toTensor_ι_inl, toTensor_ι_inr])

@[simp]
theorem halfSumEquiv_generator_inl (h : ∀ i j, χ (.inl i) (.inr j) = 1) (i : I) :
    halfSumEquiv χ hχ h (halfGenerator χ hχ (.inl i)) = halfGenerator χₗ hₗ i ⊗ₜ 1 := by
  simp [halfSumEquiv, toTensor_ι_inl]

@[simp]
theorem halfSumEquiv_generator_inr (h : ∀ i j, χ (.inl i) (.inr j) = 1) (j : J) :
    halfSumEquiv χ hχ h (halfGenerator χ hχ (.inr j)) = 1 ⊗ₜ halfGenerator χᵣ hᵣ j := by
  simp [halfSumEquiv, toTensor_ι_inr]

@[simp]
theorem halfSumEquiv_symm_tmul (h : ∀ i j, χ (.inl i) (.inr j) = 1) (x : Hₗ) (y : Hᵣ) :
    (halfSumEquiv χ hχ h).symm (x ⊗ₜ y) =
      halfRename χ hχ Sum.inl_injective x * halfRename χ hχ Sum.inr_injective y :=
  Algebra.TensorProduct.lift_tmul _ _ (commute_halfRename χ hχ h) x y

@[simp]
theorem halfSumEquiv_halfRename_inl (h : ∀ i j, χ (.inl i) (.inr j) = 1) (x : Hₗ) :
    halfSumEquiv χ hχ h (halfRename χ hχ Sum.inl_injective x) = x ⊗ₜ 1 :=
  (AlgEquiv.eq_symm_apply _).1 (by simp)

@[simp]
theorem halfSumEquiv_halfRename_inr (h : ∀ i j, χ (.inl i) (.inr j) = 1) (y : Hᵣ) :
    halfSumEquiv χ hχ h (halfRename χ hχ Sum.inr_injective y) = 1 ⊗ₜ y :=
  (AlgEquiv.eq_symm_apply _).1 (by simp)

/-- The value of `halfSumEquiv` on the class of an element of the free algebra. -/
theorem halfSumEquiv_halfMk (h : ∀ i j, χ (.inl i) (.inr j) = 1) (x : FreeAlgebra R (I ⊕ J)) :
    halfSumEquiv χ hχ h (halfMk χ hχ x) =
      lift R (Sum.elim (fun i => halfGenerator χₗ hₗ i ⊗ₜ 1) fun j => 1 ⊗ₜ halfGenerator χᵣ hᵣ j)
        x :=
  halfLift_halfMk ..

/-- The isomorphism `halfSumEquiv` carries Lusztig's form of `χ` to the product of the forms of the
two diagonal blocks. As there, `χ i j = 1` for `i ∈ I` and `j ∈ J`, and the half algebra of the
second block is projective. -/
@[simp]
theorem tmul_halfPairing_halfSumEquiv (h : ∀ i j, χ (.inl i) (.inr j) = 1) (x y : Half χ hχ) :
    ((halfPairing χₗ hₗ).tmul (halfPairing χᵣ hᵣ))
        (halfSumEquiv χ hχ h x) (halfSumEquiv χ hχ h y) = halfPairing χ hχ x y := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χ hχ x
  obtain ⟨t, rfl⟩ := (halfSumEquiv χ hχ h).symm.surjective y
  rw [AlgEquiv.apply_symm_apply, halfSumEquiv_halfMk, ← toTensor]
  induction t using TensorProduct.inductionOn with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul z w =>
    obtain ⟨z, rfl⟩ := halfMk_surjective χₗ hₗ z
    obtain ⟨w, rfl⟩ := halfMk_surjective χᵣ hᵣ w
    rw [tmul_toTensor χ hχ h, halfSumEquiv_symm_tmul, halfRename_halfMk, halfRename_halfMk,
      ← map_mul, halfPairing_halfMk]

end TauCeti
