/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Tactic.Ring

/-!
# Multiplication of graded pieces under a finite unity decomposition

Let `A` be a commutative ring graded by an additive group `G`, with graded pieces `𝒜 g`.
The hypothesis `hmul` says that a product of a degree `g` element and a degree `h` element
has degree `g + h`.
Let `R` be a commutative semiring. The equivalence needs that the image of `R` in `A`
is all of `𝒜 0`.
Suppose that finitely many elements `e j ∈ 𝒜 g` and `f j ∈ 𝒜 (-g)` satisfy
`∑ j, e j * f j = 1`. Then the multiplication map
`𝒜 g ⊗[R] 𝒜 h → 𝒜 (g + h)` is a linear equivalence for every `h`.
Its inverse sends `z` to `∑ j, e j ⊗ₜ (f j * z)`.

## Main definitions

* `TauCeti.GradedMul.mulTensorMap`: the multiplication map `𝒜 g ⊗[R] 𝒜 h → 𝒜 (g + h)`.
* `TauCeti.GradedMul.mulTensorInverse`: the map `z ↦ ∑ j, e j ⊗ₜ (f j * z)`.
* `TauCeti.GradedMul.mulTensorEquiv`: the multiplication map as a linear equivalence.

## Main results

* `TauCeti.GradedMul.mulTensorMap_apply_tmul`: the multiplication map on a pure tensor.
* `TauCeti.GradedMul.mul_mem_of_neg_add`: a product of degree `-g` and degree `g + h` has
  degree `h`.
* `TauCeti.GradedMul.exists_algebraMap_eq_mul`: a product of degree `-g` and degree `g` lies in
  the image of `R`.
* `TauCeti.GradedMul.mulTensorInverse_apply`: the value of the inverse map.
* `TauCeti.GradedMul.mulTensorMap_comp_mulTensorInverse`: the multiplication map after the
  inverse map is the identity.
* `TauCeti.GradedMul.mulTensorInverse_comp_mulTensorMap`: the inverse map after the
  multiplication map is the identity.
* `TauCeti.GradedMul.mulTensorEquiv_apply`: the value of the equivalence.
* `TauCeti.GradedMul.mulTensorEquiv_apply_tmul`: the value of the equivalence on a pure tensor.

## References

No external reference. The argument uses only the definitions of graded multiplication and of
tensor products over a commutative ring.
-/

@[expose] public section

open scoped TensorProduct

namespace TauCeti.GradedMul

/-- The multiplication map `𝒜 g ⊗[R] 𝒜 h → 𝒜 (g + h)`.
It sends `x ⊗ₜ y` to `x * y`. -/
noncomputable def mulTensorMap
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    (g h : G) : 𝒜 g ⊗[R] 𝒜 h →ₗ[R] 𝒜 (g + h) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y =>
            ⟨(x : A) * (y : A), hmul x.property y.property⟩
          map_add' := fun y y' => Subtype.ext (mul_add (x : A) (y : A) (y' : A))
          map_smul' := fun c y => Subtype.ext (by
            simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
            ring) }
      map_add' := fun x x' => LinearMap.ext fun y => Subtype.ext (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add]
        ring)
      map_smul' := fun c x => LinearMap.ext fun y => Subtype.ext (by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Submodule.coe_smul,
          Algebra.smul_def, RingHom.id_apply]
        ring) }

/-- The multiplication map sends a pure tensor `x ⊗ₜ y` to the product `x * y`. -/
@[simp]
theorem mulTensorMap_apply_tmul
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    (g h : G) (x : 𝒜 g) (y : 𝒜 h) :
    ((mulTensorMap 𝒜 hmul g h (x ⊗ₜ[R] y) : 𝒜 (g + h)) : A) = (x : A) * (y : A) := by
  simp [mulTensorMap]

/-- A product of an element of degree `-g` and an element of degree `g + h` has degree `h`. -/
theorem mul_mem_of_neg_add
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {g h : G} {a z : A} (ha : a ∈ 𝒜 (-g)) (hz : z ∈ 𝒜 (g + h)) : a * z ∈ 𝒜 h := by
  have hm := hmul ha hz
  rwa [neg_add_cancel_left] at hm

/-- If `𝒜 0` is the image of `R`, a product of degrees `-g` and `g` lies in that image. -/
theorem exists_algebraMap_eq_mul
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    (hsurj : ∀ x ∈ 𝒜 0, ∃ r : R, algebraMap R A r = x) {g : G} {a x : A}
    (ha : a ∈ 𝒜 (-g)) (hx : x ∈ 𝒜 g) : ∃ r : R, algebraMap R A r = a * x := by
  refine hsurj (a * x) ?_
  have hm := hmul ha hx
  rwa [neg_add_cancel] at hm

/-- The inverse map `z ↦ ∑ j, e j ⊗ₜ (f j * z)`, from `𝒜 (g + h)` to
`𝒜 g ⊗[R] 𝒜 h`. -/
noncomputable def mulTensorInverse
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {κ : Type*} [Fintype κ] {g h : G} (e f : κ → A)
    (he : ∀ j, e j ∈ 𝒜 g) (hf : ∀ j, f j ∈ 𝒜 (-g)) :
    𝒜 (g + h) →ₗ[R] 𝒜 g ⊗[R] 𝒜 h where
  toFun z := ∑ j, (⟨e j, he j⟩ : 𝒜 g) ⊗ₜ[R]
    (⟨f j * (z : A), mul_mem_of_neg_add 𝒜 hmul (hf j) z.property⟩ : 𝒜 h)
  map_add' z z' := by
    simp only [← Finset.sum_add_distrib, ← TensorProduct.tmul_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    apply Subtype.ext
    simp [mul_add]
  map_smul' c z := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← TensorProduct.tmul_smul]
    congr 1
    apply Subtype.ext
    simp only [Submodule.coe_smul, Algebra.smul_def]
    ring

/-- The inverse map evaluates to the sum `∑ j, e j ⊗ₜ (f j * z)`. -/
@[simp]
theorem mulTensorInverse_apply
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {κ : Type*} [Fintype κ] {g h : G} (e f : κ → A)
    (he : ∀ j, e j ∈ 𝒜 g) (hf : ∀ j, f j ∈ 𝒜 (-g)) (z : 𝒜 (g + h)) :
    mulTensorInverse 𝒜 hmul e f he hf z = ∑ j, (⟨e j, he j⟩ : 𝒜 g) ⊗ₜ[R]
      (⟨f j * (z : A), mul_mem_of_neg_add 𝒜 hmul (hf j) z.property⟩ : 𝒜 h) :=
  rfl

/-- The multiplication map after the inverse map is the identity on `𝒜 (g + h)`. -/
theorem mulTensorMap_comp_mulTensorInverse
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {κ : Type*} [Fintype κ] {g h : G} (e f : κ → A)
    (he : ∀ j, e j ∈ 𝒜 g) (hf : ∀ j, f j ∈ 𝒜 (-g)) (hef : ∑ j, e j * f j = 1) :
    mulTensorMap 𝒜 hmul g h ∘ₗ mulTensorInverse 𝒜 hmul e f he hf = LinearMap.id := by
  refine LinearMap.ext fun z => Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, mulTensorInverse_apply, map_sum,
    Submodule.coe_sum]
  simp only [mulTensorMap_apply_tmul, ← mul_assoc, ← Finset.sum_mul, hef, one_mul]

/-- The inverse map after the multiplication map is the identity on `𝒜 g ⊗[R] 𝒜 h`. -/
theorem mulTensorInverse_comp_mulTensorMap
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {κ : Type*} [Fintype κ] {g h : G} (e f : κ → A)
    (he : ∀ j, e j ∈ 𝒜 g) (hf : ∀ j, f j ∈ 𝒜 (-g)) (hef : ∑ j, e j * f j = 1)
    (hsurj : ∀ x ∈ 𝒜 0, ∃ r : R, algebraMap R A r = x) :
    mulTensorInverse 𝒜 hmul e f he hf ∘ₗ mulTensorMap 𝒜 hmul g h = LinearMap.id := by
  refine TensorProduct.ext' fun x y => ?_
  choose r hr using fun j => exists_algebraMap_eq_mul 𝒜 hmul hsurj (hf j) x.property
  have hsum : ∑ j, r j • (⟨e j, he j⟩ : 𝒜 g) = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul, Algebra.smul_def, hr]
    calc ∑ j, f j * (x : A) * e j = (x : A) * ∑ j, e j * f j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = (x : A) := by rw [hef, mul_one]
  have hxy := hmul x.property y.property
  have hz : mulTensorMap 𝒜 hmul g h (x ⊗ₜ[R] y) =
      (⟨(x : A) * (y : A), hxy⟩ : 𝒜 (g + h)) :=
    Subtype.ext (mulTensorMap_apply_tmul 𝒜 hmul g h x y)
  rw [LinearMap.comp_apply, LinearMap.id_apply, hz, mulTensorInverse_apply]
  conv_rhs => rw [← hsum]
  rw [TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_smul, Algebra.smul_def]
  rw [hr j]
  ring

/-- Under a finite unity decomposition, the multiplication map
`𝒜 g ⊗[R] 𝒜 h → 𝒜 (g + h)` is a linear equivalence.
Its inverse is `mulTensorInverse`. -/
noncomputable def mulTensorEquiv
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {κ : Type*} [Fintype κ] {g h : G} (e f : κ → A)
    (he : ∀ j, e j ∈ 𝒜 g) (hf : ∀ j, f j ∈ 𝒜 (-g)) (hef : ∑ j, e j * f j = 1)
    (hsurj : ∀ x ∈ 𝒜 0, ∃ r : R, algebraMap R A r = x) :
    𝒜 g ⊗[R] 𝒜 h ≃ₗ[R] 𝒜 (g + h) :=
  LinearEquiv.ofLinearMap (mulTensorMap 𝒜 hmul g h) (mulTensorInverse 𝒜 hmul e f he hf)
    (mulTensorMap_comp_mulTensorInverse 𝒜 hmul e f he hf hef)
    (mulTensorInverse_comp_mulTensorMap 𝒜 hmul e f he hf hef hsurj)

/-- The equivalence `mulTensorEquiv` is the multiplication map. -/
@[simp]
theorem mulTensorEquiv_apply
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {κ : Type*} [Fintype κ] {g h : G} (e f : κ → A)
    (he : ∀ j, e j ∈ 𝒜 g) (hf : ∀ j, f j ∈ 𝒜 (-g)) (hef : ∑ j, e j * f j = 1)
    (hsurj : ∀ x ∈ 𝒜 0, ∃ r : R, algebraMap R A r = x) (t : 𝒜 g ⊗[R] 𝒜 h) :
    mulTensorEquiv 𝒜 hmul e f he hf hef hsurj t = mulTensorMap 𝒜 hmul g h t :=
  rfl

/-- The equivalence `mulTensorEquiv` sends `x ⊗ₜ y` to the product `x * y`. -/
theorem mulTensorEquiv_apply_tmul
    {R : Type*} [CommSemiring R] {A : Type*} [CommRing A] [Algebra R A] {G : Type*} [AddGroup G]
    (𝒜 : G → Submodule R A)
    (hmul : ∀ {g h : G} {x y : A}, x ∈ 𝒜 g → y ∈ 𝒜 h → x * y ∈ 𝒜 (g + h))
    {κ : Type*} [Fintype κ] {g h : G} (e f : κ → A)
    (he : ∀ j, e j ∈ 𝒜 g) (hf : ∀ j, f j ∈ 𝒜 (-g)) (hef : ∑ j, e j * f j = 1)
    (hsurj : ∀ x ∈ 𝒜 0, ∃ r : R, algebraMap R A r = x) (x : 𝒜 g) (y : 𝒜 h) :
    ((mulTensorEquiv 𝒜 hmul e f he hf hef hsurj (x ⊗ₜ[R] y) : 𝒜 (g + h)) : A) =
      (x : A) * (y : A) := by
  rw [mulTensorEquiv_apply, mulTensorMap_apply_tmul]

end TauCeti.GradedMul
