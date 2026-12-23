/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Prod
public import TauCeti.QuantumGroups.HalfAlgebra.OrthogonalSum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Basic
import TauCeti.Algebra.FreeAlgebra

/-!
# The quantized enveloping algebra of a product of Cartan data

The quantized enveloping algebra of a product of two Cartan data is the tensor product of the
quantized enveloping algebras of the factors, over every field and for every parameter `q`, roots of
unity included.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.prodInl`, `TauCeti.QuantizedEnvelopingAlgebra.prodInr`: the
  algebra maps from the quantized enveloping algebras of the two factors.
* `TauCeti.QuantizedEnvelopingAlgebra.prodEquiv`: the isomorphism with the tensor product, with
  `Eᵢ ↦ Eᵢ ⊗ 1` for `i` in the first factor, `Eⱼ ↦ 1 ⊗ Eⱼ` for `j` in the second, the same for the
  `F`, and `K_(y, y') ↦ K_y ⊗ K_y'`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §3.1.
-/

public section

noncomputable section

open TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι κ X Y X' Y' K : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [Field K] [DecidableEq ι] [DecidableEq κ]
  (D : CartanDatum ι X Y) (D' : CartanDatum κ X' Y') (q : K)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem cartanBraiding_prod_inl :
    (fun i j => cartanBraiding (D.prod D') q (.inl i) (.inl j)) = cartanBraiding D q := by
  ext i j
  simp

omit [DecidableEq ι] [DecidableEq κ] in
private theorem cartanBraiding_prod_inr :
    (fun i j => cartanBraiding (D.prod D') q (.inr i) (.inr j)) = cartanBraiding D' q := by
  ext i j
  simp

/-! ### The maps from the two factors -/

/-- The algebra map from the quantized enveloping algebra of the first factor. -/
def prodInl : QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra (D.prod D') q :=
  lift
    { e i := e _ q (.inl i)
      f i := f _ q (.inl i)
      k y := k _ q (y, 0)
      k_zero := k_zero _ q
      k_mul_k y z := by simp
      conjugate_e y i := by simpa using k_mul_e_mul_k_neg (D.prod D') q (y, 0) (.inl i)
      conjugate_f y i := by simpa using k_mul_f_mul_k_neg (D.prod D') q (y, 0) (.inl i)
      commutator_self i := by
        simpa [simpleK_def, simpleKInv_def] using
          e_mul_f_sub_f_mul_e_self (D.prod D') q (.inl i)
      commutator_ne hij :=
        e_mul_f_sub_f_mul_e_of_ne (D.prod D') q (Sum.inl_injective.ne hij)
      radical_e x hx := by
        rw [← cartanBraiding_prod_inl D D' q] at hx
        simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
          freeAlgebraLift_e_eq_zero_of_mem_halfRadical
            ((lift_ι_comp_mem_halfRadical_iff Sum.inl_injective).2 hx)
      radical_f x hx := by
        rw [← cartanBraiding_prod_inl D D' q] at hx
        simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
          freeAlgebraLift_f_eq_zero_of_mem_halfRadical
            ((lift_ι_comp_mem_halfRadical_iff Sum.inl_injective).2 hx) }

/-- The algebra map from the quantized enveloping algebra of the second factor. -/
def prodInr : QuantizedEnvelopingAlgebra D' q →ₐ[K] QuantizedEnvelopingAlgebra (D.prod D') q :=
  lift
    { e j := e _ q (.inr j)
      f j := f _ q (.inr j)
      k y := k _ q (0, y)
      k_zero := k_zero _ q
      k_mul_k y z := by simp
      conjugate_e y j := by simpa using k_mul_e_mul_k_neg (D.prod D') q (0, y) (.inr j)
      conjugate_f y j := by simpa using k_mul_f_mul_k_neg (D.prod D') q (0, y) (.inr j)
      commutator_self j := by
        simpa [simpleK_def, simpleKInv_def] using
          e_mul_f_sub_f_mul_e_self (D.prod D') q (.inr j)
      commutator_ne hij :=
        e_mul_f_sub_f_mul_e_of_ne (D.prod D') q (Sum.inr_injective.ne hij)
      radical_e x hx := by
        rw [← cartanBraiding_prod_inr D D' q] at hx
        simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
          freeAlgebraLift_e_eq_zero_of_mem_halfRadical
            ((lift_ι_comp_mem_halfRadical_iff Sum.inr_injective).2 hx)
      radical_f x hx := by
        rw [← cartanBraiding_prod_inr D D' q] at hx
        simpa [FreeAlgebra.hom_map_lift, Function.comp_def] using
          freeAlgebraLift_f_eq_zero_of_mem_halfRadical
            ((lift_ι_comp_mem_halfRadical_iff Sum.inr_injective).2 hx) }

@[simp] theorem prodInl_e (i : ι) : prodInl D D' q (e D q i) = e _ q (.inl i) := lift_e _ i
@[simp] theorem prodInl_f (i : ι) : prodInl D D' q (f D q i) = f _ q (.inl i) := lift_f _ i
@[simp] theorem prodInl_k (y : Y) : prodInl D D' q (k D q y) = k _ q (y, 0) := lift_k _ y
@[simp] theorem prodInr_e (j : κ) : prodInr D D' q (e D' q j) = e _ q (.inr j) := lift_e _ j
@[simp] theorem prodInr_f (j : κ) : prodInr D D' q (f D' q j) = f _ q (.inr j) := lift_f _ j
@[simp] theorem prodInr_k (y : Y') : prodInr D D' q (k D' q y) = k _ q (0, y) := lift_k _ y

omit [DecidableEq ι] [DecidableEq κ] in
private theorem cartanBraiding_inl_inr (i : ι) (j : κ) :
    cartanBraiding (D.prod D') q (.inl i) (.inr j) = 1 := by simp

private theorem commute_of_forall_mem_halfRadical {A : Type*} [Ring A] [Algebra K A]
    {x : ι ⊕ κ → A}
    (hx : ∀ a ∈ halfRadical (cartanBraiding (D.prod D') q), FreeAlgebra.lift K x a = 0) (i : ι)
    (j : κ) : Commute (x (.inl i)) (x (.inr j)) := by
  have h := hx _ (ι_mul_ι_sub_mem_halfRadical (cartanBraiding_inl_inr D D' q i j)
    ((cartanBraiding_symm _ q _ _).trans (cartanBraiding_inl_inr D D' q i j)))
  exact (commute_iff_eq _ _).2 (by simpa [sub_eq_zero] using h)

/-- The images of the two factors commute. -/
theorem commute_prodInl_prodInr (u : QuantizedEnvelopingAlgebra D q)
    (w : QuantizedEnvelopingAlgebra D' q) : Commute (prodInl D D' q u) (prodInr D D' q w) := by
  induction u using QuantizedEnvelopingAlgebra.induction with
  | algebraMap' c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left c _
  | add a b ha hb => simpa using ha.add_left hb
  | mul a b ha hb => simpa using ha.mul_left hb
  | e i =>
    induction w using QuantizedEnvelopingAlgebra.induction with
    | algebraMap' c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _
    | add a b ha hb => simpa using ha.add_right hb
    | mul a b ha hb => simpa using ha.mul_right hb
    | e j =>
      simpa using commute_of_forall_mem_halfRadical D D' q
        (fun _ => freeAlgebraLift_e_eq_zero_of_mem_halfRadical) i j
    | f j => simpa using commute_e_f _ q Sum.inl_ne_inr
    | k y => simpa [Commute, SemiconjBy] using e_mul_k (D.prod D') q (0, y) (.inl i)
  | f i =>
    induction w using QuantizedEnvelopingAlgebra.induction with
    | algebraMap' c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _
    | add a b ha hb => simpa using ha.add_right hb
    | mul a b ha hb => simpa using ha.mul_right hb
    | e j => simpa using (commute_e_f _ q Sum.inr_ne_inl).symm
    | f j =>
      simpa using commute_of_forall_mem_halfRadical D D' q
        (fun _ => freeAlgebraLift_f_eq_zero_of_mem_halfRadical) i j
    | k y => simpa [Commute, SemiconjBy] using f_mul_k (D.prod D') q (0, y) (.inl i)
  | k y =>
    induction w using QuantizedEnvelopingAlgebra.induction with
    | algebraMap' c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right c _
    | add a b ha hb => simpa using ha.add_right hb
    | mul a b ha hb => simpa using ha.mul_right hb
    | e j => simpa [Commute, SemiconjBy] using k_mul_e (D.prod D') q (y, 0) (.inr j)
    | f j => simpa [Commute, SemiconjBy] using k_mul_f (D.prod D') q (y, 0) (.inr j)
    | k z => simpa using commute_k_k (D.prod D') q (y, 0) (0, z)

/-! ### The isomorphism with the tensor product -/

private theorem lift_sumElim_tmul_eq_zero {A B : Type*} [Ring A] [Algebra K A] [Ring B]
    [Algebra K B] {a : ι → A} {b : κ → B}
    (ha : ∀ x ∈ halfRadical (cartanBraiding D q), FreeAlgebra.lift K a x = 0)
    (hb : ∀ x ∈ halfRadical (cartanBraiding D' q), FreeAlgebra.lift K b x = 0)
    {x : FreeAlgebra K (ι ⊕ κ)} (hx : x ∈ halfRadical (cartanBraiding (D.prod D') q)) :
    FreeAlgebra.lift K (Sum.elim (fun i => a i ⊗ₜ[K] (1 : B)) fun j => (1 : A) ⊗ₜ[K] b j) x =
      0 := by
  refine lift_sumElim_eq_zero_of_mem_halfRadical (cartanBraiding (D.prod D') q)
    (cartanBraiding_symm _ q) (cartanBraiding_inl_inr D D' q) (fun i j => ?_) (fun y hy => ?_)
    (fun y hy => ?_) hx
  · simp [Commute, SemiconjBy]
  · rw [cartanBraiding_prod_inl] at hy
    have h : FreeAlgebra.lift K (fun i => a i ⊗ₜ[K] (1 : B)) =
        Algebra.TensorProduct.includeLeft.comp (FreeAlgebra.lift K a) := by ext; simp
    rw [h, AlgHom.comp_apply, ha y hy, map_zero]
  · rw [cartanBraiding_prod_inr] at hy
    have h : FreeAlgebra.lift K (fun j => (1 : A) ⊗ₜ[K] b j) =
        Algebra.TensorProduct.includeRight.comp (FreeAlgebra.lift K b) := by ext; simp
    rw [h, AlgHom.comp_apply, hb y hy, map_zero]

/-- The images of the generators in the tensor product. -/
private def prodTuple : GeneratorTuple (D.prod D') q
    (QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D' q) where
  e := Sum.elim (fun i => e D q i ⊗ₜ 1) fun j => 1 ⊗ₜ e D' q j
  f := Sum.elim (fun i => f D q i ⊗ₜ 1) fun j => 1 ⊗ₜ f D' q j
  k y := k D q y.1 ⊗ₜ k D' q y.2
  k_zero := by simp [Algebra.TensorProduct.one_def]
  k_mul_k y z := by simp
  conjugate_e := by
    rintro ⟨y, y'⟩ (i | j) <;>
      simp [k_mul_e_mul_k_neg, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  conjugate_f := by
    rintro ⟨y, y'⟩ (i | j) <;>
      simp [k_mul_f_mul_k_neg, TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  commutator_self := by
    rintro (i | j)
    · simp [← TensorProduct.sub_tmul, e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def,
        TensorProduct.smul_tmul']
    · simp [← TensorProduct.tmul_sub, e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def,
        TensorProduct.tmul_smul]
  commutator_ne := by
    rintro (i | i) (j | j) hij
    · simp [← TensorProduct.sub_tmul, e_mul_f_sub_f_mul_e_of_ne D q (ne_of_apply_ne Sum.inl hij)]
    · simp
    · simp
    · simp [← TensorProduct.tmul_sub, e_mul_f_sub_f_mul_e_of_ne D' q (ne_of_apply_ne Sum.inr hij)]
  radical_e _ := lift_sumElim_tmul_eq_zero D D' q
    (fun _ => freeAlgebraLift_e_eq_zero_of_mem_halfRadical)
    (fun _ => freeAlgebraLift_e_eq_zero_of_mem_halfRadical)
  radical_f _ := lift_sumElim_tmul_eq_zero D D' q
    (fun _ => freeAlgebraLift_f_eq_zero_of_mem_halfRadical)
    (fun _ => freeAlgebraLift_f_eq_zero_of_mem_halfRadical)

/-- **The quantized enveloping algebra of a product of Cartan data** is the tensor product of the
quantized enveloping algebras of the factors, for every `q`. -/
def prodEquiv : QuantizedEnvelopingAlgebra (D.prod D') q ≃ₐ[K]
    QuantizedEnvelopingAlgebra D q ⊗[K] QuantizedEnvelopingAlgebra D' q :=
  AlgEquiv.ofAlgHom (lift (prodTuple D D' q))
    (Algebra.TensorProduct.lift (prodInl D D' q) (prodInr D D' q) (commute_prodInl_prodInr D D' q))
    (by
      apply Algebra.TensorProduct.ext <;> apply hom_ext <;> intro <;>
        simp [prodTuple])
    (by
      apply hom_ext
      · rintro (i | j) <;> simp [prodTuple]
      · rintro (i | j) <;> simp [prodTuple]
      · intro y; simp [prodTuple])

@[simp]
theorem prodEquiv_e_inl (i : ι) : prodEquiv D D' q (e _ q (.inl i)) = e D q i ⊗ₜ 1 :=
  lift_e (prodTuple D D' q) (.inl i)

@[simp]
theorem prodEquiv_e_inr (j : κ) : prodEquiv D D' q (e _ q (.inr j)) = 1 ⊗ₜ e D' q j :=
  lift_e (prodTuple D D' q) (.inr j)

@[simp]
theorem prodEquiv_f_inl (i : ι) : prodEquiv D D' q (f _ q (.inl i)) = f D q i ⊗ₜ 1 :=
  lift_f (prodTuple D D' q) (.inl i)

@[simp]
theorem prodEquiv_f_inr (j : κ) : prodEquiv D D' q (f _ q (.inr j)) = 1 ⊗ₜ f D' q j :=
  lift_f (prodTuple D D' q) (.inr j)

@[simp]
theorem prodEquiv_k (y : Y × Y') : prodEquiv D D' q (k _ q y) = k D q y.1 ⊗ₜ k D' q y.2 :=
  lift_k (prodTuple D D' q) y

/-- The inverse of the isomorphism multiplies the images of the two factors. -/
@[simp]
theorem prodEquiv_symm_tmul (u : QuantizedEnvelopingAlgebra D q)
    (w : QuantizedEnvelopingAlgebra D' q) :
    (prodEquiv D D' q).symm (u ⊗ₜ w) = prodInl D D' q u * prodInr D D' q w :=
  Algebra.TensorProduct.lift_tmul _ _ (commute_prodInl_prodInr D D' q) u w

@[simp]
theorem prodEquiv_prodInl (u : QuantizedEnvelopingAlgebra D q) :
    prodEquiv D D' q (prodInl D D' q u) = u ⊗ₜ 1 := by
  rw [← AlgEquiv.eq_symm_apply, prodEquiv_symm_tmul, map_one, mul_one]

@[simp]
theorem prodEquiv_prodInr (w : QuantizedEnvelopingAlgebra D' q) :
    prodEquiv D D' q (prodInr D D' q w) = 1 ⊗ₜ w := by
  rw [← AlgEquiv.eq_symm_apply, prodEquiv_symm_tmul, map_one, one_mul]

end TauCeti.QuantizedEnvelopingAlgebra
