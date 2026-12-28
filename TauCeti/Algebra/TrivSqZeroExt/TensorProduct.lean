/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Tensor products with a trivial square-zero extension

Let `A` be an `R`-algebra, not necessarily commutative, `I` an `A`-bimodule and `M` an `R`-module.
The left and right actions of `R` on `I` through `A` are assumed to agree with a given action of `R`
on `I`, so that `A ⊕ I` is an `R`-algebra. As an `R`-module, `(A ⊕ I) ⊗[R] M` is then the direct sum
of `A ⊗[R] M` and `I ⊗[R] M`. This file describes the splitting through the maps induced by the two
inclusions and the two projections of `A ⊕ I`, and the action of `A ⊕ I` on the two components.

The first component is semilinear along `A ⊕ I → A`: the first component of `b • w` is `b.fst` times
that of `w`. This is `AlgHom.rTensor_toLinearMap_apply_smul`, in
`TauCeti.LinearAlgebra.TensorProduct.Tower`. The second component of `b • w` has a correction term,
which involves the first component of `w` and the right action of `A` on `b.snd`.

The maps `inrHom A I` and `sndHom A I` are `A`-linear, and the results use their restriction of
scalars to `R`. For `R = A` no restriction is needed, and the lemmas whose names end in `_self`
state the components of the two inclusions with `inrHom A I` and `sndHom A I` themselves.

For dual numbers, where `I = A`, see also `TauCeti.Algebra.DualNumber.TensorProduct`, which writes
the second component as a multiple of `ε`.

## Main results

* `TrivSqZeroExt.rTensor_inlAlgHom_fstHom_add_rTensor_inrHom_sndHom`: an element is the sum of the
  images of its two components.
* `TrivSqZeroExt.rTensor_ext`: an element is determined by its two components.
* `TrivSqZeroExt.rTensor_sndHom_smul`: the second component of a scalar multiple, for a bimodule
  `I`.
* `TrivSqZeroExt.rTensor_sndHom_smul_eq_add_tmul_lid`: the same for `R = A`, where the first
  component is an element of the module.
* `TrivSqZeroExt.rTensor_rTensor_inlAlgHom` and `TrivSqZeroExt.rTensor_rTensor_inrHom`: a map
  `A ⊕ I → B ⊕ J` that restricts to `f : A → B` acts on the image of `A ⊗[R] M` through `f`, and one
  that restricts to `g : I → J` acts on the image of `I ⊗[R] M` through `g`.
-/

public section

open TensorProduct

namespace TrivSqZeroExt

section Bimodule

variable {R A I M : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [AddCommMonoid I]
  [Module A I] [Module Aᵐᵒᵖ I] [SMulCommClass A Aᵐᵒᵖ I] [Module R I] [IsScalarTower R A I]
  [IsScalarTower R Aᵐᵒᵖ I] [AddCommMonoid M] [Module R M]

/-- The first component of the image of `v : A ⊗[R] M` is `v`. -/
@[simp]
theorem rTensor_fstHom_rTensor_inlAlgHom (v : A ⊗[R] M) :
    (fstHom R A I).toLinearMap.rTensor M ((inlAlgHom R A I).toLinearMap.rTensor M v) = v := by
  induction v with
  | tmul a m => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The first component of the image of `I ⊗[R] M` vanishes. -/
@[simp]
theorem rTensor_fstHom_rTensor_inrHom (t : I ⊗[R] M) :
    (fstHom R A I).toLinearMap.rTensor M (((inrHom A I).restrictScalars R).rTensor M t) = 0 := by
  induction t with
  | tmul i m => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

/-- The second component of the image of `A ⊗[R] M` vanishes. -/
@[simp]
theorem rTensor_sndHom_rTensor_inlAlgHom (v : A ⊗[R] M) :
    ((sndHom A I).restrictScalars R).rTensor M ((inlAlgHom R A I).toLinearMap.rTensor M v) = 0 := by
  induction v with
  | tmul a m => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]

omit [Module Aᵐᵒᵖ I] [SMulCommClass A Aᵐᵒᵖ I] [IsScalarTower R Aᵐᵒᵖ I] in
/-- The second component of the image of `t : I ⊗[R] M` is `t`. -/
@[simp]
theorem rTensor_sndHom_rTensor_inrHom (t : I ⊗[R] M) :
    ((sndHom A I).restrictScalars R).rTensor M
      (((inrHom A I).restrictScalars R).rTensor M t) = t := by
  induction t with
  | tmul i m => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- An element of `(A ⊕ I) ⊗[R] M` is the sum of the images of its two components. -/
theorem rTensor_inlAlgHom_fstHom_add_rTensor_inrHom_sndHom (w : TrivSqZeroExt A I ⊗[R] M) :
    (inlAlgHom R A I).toLinearMap.rTensor M ((fstHom R A I).toLinearMap.rTensor M w) +
      ((inrHom A I).restrictScalars R).rTensor M
        (((sndHom A I).restrictScalars R).rTensor M w) = w := by
  induction w with
  | tmul b m => simp [← add_tmul, inl_fst_add_inr_snd_eq]
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]

/-- An element of `(A ⊕ I) ⊗[R] M` is determined by its components in `A ⊗[R] M` and
`I ⊗[R] M`. -/
@[ext]
theorem rTensor_ext {x y : TrivSqZeroExt A I ⊗[R] M}
    (h₁ : (fstHom R A I).toLinearMap.rTensor M x = (fstHom R A I).toLinearMap.rTensor M y)
    (h₂ : ((sndHom A I).restrictScalars R).rTensor M x =
      ((sndHom A I).restrictScalars R).rTensor M y) : x = y := by
  rw [← rTensor_inlAlgHom_fstHom_add_rTensor_inrHom_sndHom x, h₁, h₂,
    rTensor_inlAlgHom_fstHom_add_rTensor_inrHom_sndHom]

-- Not `simp`: for `R = A` the correction term has the simpler form in
-- `rTensor_sndHom_smul_eq_add_tmul_lid`, and for `b = ε` the action has its own rule.
/-- The second component of `b • w` is `b.fst` times the second component of `w`, plus the image of
the first component of `w` under the map `A → I` sending `a` to `b.snd` multiplied by `a` on the
right. -/
theorem rTensor_sndHom_smul (b : TrivSqZeroExt A I) (w : TrivSqZeroExt A I ⊗[R] M) :
    ((sndHom A I).restrictScalars R).rTensor M (b • w) =
      b.fst • ((sndHom A I).restrictScalars R).rTensor M w +
        ((LinearMap.toSpanSingleton Aᵐᵒᵖ I b.snd).restrictScalars R ∘ₗ
          (MulOpposite.opLinearEquiv R).toLinearMap).rTensor M
            ((fstHom R A I).toLinearMap.rTensor M w) := by
  induction w with
  | tmul c m => simp [smul_tmul', add_tmul]
  | add x y hx hy =>
    simp only [smul_add, map_add, hx, hy]
    rw [add_add_add_comm]

section Map

variable {B J : Type*} [Semiring B] [Algebra R B] [AddCommMonoid J] [Module B J] [Module Bᵐᵒᵖ J]
  [SMulCommClass B Bᵐᵒᵖ J] [Module R J] [IsScalarTower R B J] [IsScalarTower R Bᵐᵒᵖ J]

/-- Let `F : A ⊕ I → B ⊕ J` be an `R`-linear map that restricts to `f : A → B`. Then the map induced
by `F` on tensor products with `M` acts on the image of `A ⊗[R] M` through `f`. -/
theorem rTensor_rTensor_inlAlgHom (F : TrivSqZeroExt A I →ₗ[R] TrivSqZeroExt B J) (f : A →ₗ[R] B)
    (hf : ∀ a, F (inl a) = inl (f a)) (v : A ⊗[R] M) :
    F.rTensor M ((inlAlgHom R A I).toLinearMap.rTensor M v) =
      (inlAlgHom R B J).toLinearMap.rTensor M (f.rTensor M v) := by
  have h : F ∘ₗ (inlAlgHom R A I).toLinearMap = (inlAlgHom R B J).toLinearMap ∘ₗ f :=
    LinearMap.ext fun a ↦ by simp [hf]
  rw [← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_comp_apply]

omit [Module Aᵐᵒᵖ I] [SMulCommClass A Aᵐᵒᵖ I] [IsScalarTower R Aᵐᵒᵖ I] [Module Bᵐᵒᵖ J]
  [SMulCommClass B Bᵐᵒᵖ J] [IsScalarTower R Bᵐᵒᵖ J] in
/-- Let `F : A ⊕ I → B ⊕ J` be an `R`-linear map that restricts to `g : I → J`. Then the map induced
by `F` on tensor products with `M` acts on the image of `I ⊗[R] M` through `g`. -/
theorem rTensor_rTensor_inrHom (F : TrivSqZeroExt A I →ₗ[R] TrivSqZeroExt B J) (g : I →ₗ[R] J)
    (hg : ∀ i, F (inr i) = inr (g i)) (t : I ⊗[R] M) :
    F.rTensor M (((inrHom A I).restrictScalars R).rTensor M t) =
      ((inrHom B J).restrictScalars R).rTensor M (g.rTensor M t) := by
  have h : F ∘ₗ (inrHom A I).restrictScalars R = (inrHom B J).restrictScalars R ∘ₗ g :=
    LinearMap.ext fun i ↦ by simp [hg]
  rw [← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_comp_apply]

end Map

end Bimodule

section Central

/-! ### The case `R = A` -/

variable {A I Q : Type*} [CommSemiring A] [AddCommMonoid I] [Module A I] [Module Aᵐᵒᵖ I]
  [IsCentralScalar A I] [AddCommMonoid Q] [Module A Q]

/-- The first component of the image of `I ⊗[A] Q` vanishes. This is
`rTensor_fstHom_rTensor_inrHom` for `R = A`. -/
@[simp]
theorem rTensor_fstHom_rTensor_inrHom_self (t : I ⊗[A] Q) :
    (fstHom A A I).toLinearMap.rTensor Q ((inrHom A I).rTensor Q t) = 0 := by
  rw [← LinearMap.restrictScalars_self A (inrHom A I)]
  exact rTensor_fstHom_rTensor_inrHom t

/-- The second component of the image of `A ⊗[A] Q` vanishes. This is
`rTensor_sndHom_rTensor_inlAlgHom` for `R = A`. -/
@[simp]
theorem rTensor_sndHom_rTensor_inlAlgHom_self (v : A ⊗[A] Q) :
    (sndHom A I).rTensor Q ((inlAlgHom A A I).toLinearMap.rTensor Q v) = 0 := by
  rw [← LinearMap.restrictScalars_self A (sndHom A I)]
  exact rTensor_sndHom_rTensor_inlAlgHom v

omit [Module Aᵐᵒᵖ I] [IsCentralScalar A I] in
/-- The second component of the image of `t : I ⊗[A] Q` is `t`. This is
`rTensor_sndHom_rTensor_inrHom` for `R = A`. -/
@[simp]
theorem rTensor_sndHom_rTensor_inrHom_self (t : I ⊗[A] Q) :
    (sndHom A I).rTensor Q ((inrHom A I).rTensor Q t) = t := by
  rw [← LinearMap.restrictScalars_self A (sndHom A I),
    ← LinearMap.restrictScalars_self A (inrHom A I)]
  exact rTensor_sndHom_rTensor_inrHom t

/-- Let `A` be commutative, with equal left and right actions on `I`, and let `Q` be an `A`-module.
Identify `A ⊗[A] Q` with `Q`, so that the first component `q` of `x : (A ⊕ I) ⊗[A] Q` lies in `Q`.
Then the second component of `b • x` is `b.fst` times the second component of `x`, plus
`b.snd ⊗ₜ q`. -/
theorem rTensor_sndHom_smul_eq_add_tmul_lid (b : TrivSqZeroExt A I) (x : TrivSqZeroExt A I ⊗[A] Q) :
    (sndHom A I).rTensor Q (b • x) =
      b.fst • (sndHom A I).rTensor Q x +
        b.snd ⊗ₜ TensorProduct.lid A Q ((fstHom A A I).toLinearMap.rTensor Q x) := by
  obtain ⟨q, hq⟩ := (TensorProduct.lid A Q).symm.surjective
    ((fstHom A A I).toLinearMap.rTensor Q x)
  rw [← LinearMap.restrictScalars_self A (sndHom A I), rTensor_sndHom_smul, ← hq,
    LinearEquiv.apply_symm_apply, TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul]
  simp

end Central

end TrivSqZeroExt
