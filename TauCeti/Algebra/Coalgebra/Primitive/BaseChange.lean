/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Base change of skew-primitive elements

If `a` is a `(g, h)`-skew-primitive element of an `R`-coalgebra `C`, then `1 ⊗ a` is a
`(1 ⊗ g, 1 ⊗ h)`-skew-primitive element of the scalar extension `A ⊗[R] C`, for any commutative
`R`-algebra `A`. In particular primitive elements of a bialgebra stay primitive after extension
of scalars. No flatness is needed.

When `A` is flat over `R`, every `(1 ⊗ g, 1 ⊗ h)`-skew-primitive element of `A ⊗[R] C` is an
`A`-linear combination of elements `1 ⊗ a` of this form. When `A` is moreover faithfully flat,
`C` has no nonzero `(g, h)`-skew-primitive element exactly when `A ⊗[R] C` has no nonzero
`(1 ⊗ g, 1 ⊗ h)`-skew-primitive element.

## Main declarations

* `Coalgebra.IsSkewPrimitiveElem.one_tmul`: base change of a skew-primitive element.
* `Bialgebra.IsPrimitiveElem.one_tmul`: base change of a primitive element.
* `Coalgebra.skewPrimitive_one_tmul`: skew-primitive elements commute with flat base change.
* `Coalgebra.skewPrimitive_one_tmul_eq_bot_iff`: vanishing of the skew-primitive elements descends
  along a faithfully flat base change.
-/

public section

open scoped TensorProduct

variable {R A C : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

namespace Coalgebra.IsSkewPrimitiveElem

variable [AddCommMonoid C] [Module R C] [Coalgebra R C] {g h a : C}

/-- A `(g, h)`-skew-primitive element `a` of an `R`-coalgebra gives the
`(1 ⊗ g, 1 ⊗ h)`-skew-primitive element `1 ⊗ a` of its scalar extension. -/
theorem one_tmul (ha : IsSkewPrimitiveElem R g h a) :
    IsSkewPrimitiveElem A ((1 : A) ⊗ₜ[R] g) ((1 : A) ⊗ₜ[R] h) ((1 : A) ⊗ₜ[R] a) where
  counit_eq_zero := by simp [ha.counit_eq_zero]
  comul_eq_tmul_add_tmul := by
    simp [ha.comul_eq_tmul_add_tmul, TensorProduct.tmul_add]

end Coalgebra.IsSkewPrimitiveElem

namespace Bialgebra.IsPrimitiveElem

variable [Semiring C] [Bialgebra R C] {a : C}

/-- A primitive element `a` of an `R`-bialgebra gives the primitive element `1 ⊗ a` of its scalar
extension. -/
theorem one_tmul (ha : IsPrimitiveElem R a) : IsPrimitiveElem A ((1 : A) ⊗ₜ[R] a) :=
  Coalgebra.IsSkewPrimitiveElem.one_tmul ha

end Bialgebra.IsPrimitiveElem

namespace Coalgebra

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup C] [Module R C] [Coalgebra R C] {g h : C}

/-- **Skew-primitive elements commute with flat base change.** For elements `g` and `h` of an
`R`-coalgebra `C` and a flat commutative `R`-algebra `A`, the `(1 ⊗ g, 1 ⊗ h)`-skew-primitive
elements of `A ⊗[R] C` are the `A`-span of the `(g, h)`-skew-primitive elements of `C`. -/
theorem skewPrimitive_one_tmul [Module.Flat R A] :
    skewPrimitive A ((1 : A) ⊗ₜ[R] g) ((1 : A) ⊗ₜ[R] h) = (skewPrimitive R g h).baseChange A := by
  -- The skew-primitive elements are the kernel of `a ↦ (Δ a - (g ⊗ a + a ⊗ h), ε a)`.
  let δ : C →ₗ[R] C ⊗[R] C := comul - (TensorProduct.mk R C C g + (TensorProduct.mk R C C).flip h)
  have hker : skewPrimitive R g h = LinearMap.ker (δ.prod counit) := by
    ext a
    simp [δ, isSkewPrimitiveElem_iff, sub_eq_zero, and_comm]
  let e := TensorProduct.AlgebraTensorModule.distribBaseChange R A C C
  have hδ (z : A ⊗[R] C) : e (δ.baseChange A z) =
      comul z - (((1 : A) ⊗ₜ[R] g) ⊗ₜ[A] z + z ⊗ₜ[A] ((1 : A) ⊗ₜ[R] h)) := by
    induction z using TensorProduct.inductionOn with
    | tmul a c =>
      -- Over `A`, the scalar `a` moves across the tensor product.
      have hmove : (a ⊗ₜ[R] g) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] c) =
          ((1 : A) ⊗ₜ[R] g) ⊗ₜ[A] (a ⊗ₜ[R] c) :=
        calc (a ⊗ₜ[R] g) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] c)
            = (a • ((1 : A) ⊗ₜ[R] g)) ⊗ₜ[A] ((1 : A) ⊗ₜ[R] c) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          _ = ((1 : A) ⊗ₜ[R] g) ⊗ₜ[A] (a • ((1 : A) ⊗ₜ[R] c)) := TensorProduct.smul_tmul _ _ _
          _ = ((1 : A) ⊗ₜ[R] g) ⊗ₜ[A] (a ⊗ₜ[R] c) := by
              rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [δ, e, LinearMap.baseChange_tmul, LinearMap.sub_apply, LinearMap.add_apply,
        TensorProduct.mk_apply, LinearMap.flip_apply, TensorProduct.tmul_sub,
        TensorProduct.tmul_add, map_sub, map_add,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
      rw [TauCeti.Coalgebra.baseChange_comul_tmul, hmove]
    | add x y hx hy =>
      simp only [map_add, hx, hy, TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
  have hε (z : A ⊗[R] C) : TensorProduct.AlgebraTensorModule.rid R A A
      ((counit (R := R) (A := C)).baseChange A z) = counit (R := A) z := by
    induction z using TensorProduct.inductionOn with
    | tmul a c => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  -- Base change of the pair of maps is the pair of base changes.
  have hprod (z : A ⊗[R] C) : TensorProduct.prodRight R A A (C ⊗[R] C) R
      ((δ.prod counit).baseChange A z) = (δ.baseChange A z, counit.baseChange A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a c => simp
    | add x y hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]
  have hkerA : skewPrimitive A ((1 : A) ⊗ₜ[R] g) ((1 : A) ⊗ₜ[R] h) =
      LinearMap.ker ((δ.prod counit).baseChange A) := by
    ext z
    rw [mem_skewPrimitive, isSkewPrimitiveElem_iff, LinearMap.mem_ker,
      ← (TensorProduct.prodRight R A A (C ⊗[R] C) R).map_eq_zero_iff, hprod, Prod.mk_eq_zero,
      ← e.map_eq_zero_iff, hδ, sub_eq_zero,
      ← (TensorProduct.AlgebraTensorModule.rid R A A).map_eq_zero_iff, hε, and_comm]
  rw [hkerA, LinearMap.ker_baseChange, hker]

/-- **Vanishing of skew-primitive elements descends along a faithfully flat base change.** For
elements `g` and `h` of an `R`-coalgebra `C` and a faithfully flat commutative `R`-algebra `A`,
the coalgebra `A ⊗[R] C` has no nonzero `(1 ⊗ g, 1 ⊗ h)`-skew-primitive element exactly when `C`
has no nonzero `(g, h)`-skew-primitive element. -/
theorem skewPrimitive_one_tmul_eq_bot_iff [Module.FaithfullyFlat R A] :
    skewPrimitive A ((1 : A) ⊗ₜ[R] g) ((1 : A) ⊗ₜ[R] h) = ⊥ ↔ skewPrimitive R g h = ⊥ := by
  refine ⟨fun hA ↦ (Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_, fun hR ↦ ?_⟩
  · have h0 : (1 : A) ⊗ₜ[R] a = 0 := by
      rw [← Submodule.mem_bot A, ← hA]
      exact (mem_skewPrimitive.mp ha).one_tmul
    exact Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := A) C
      (h0.trans (map_zero _).symm)
  · rw [skewPrimitive_one_tmul, hR, Submodule.baseChange_bot]

end Coalgebra
