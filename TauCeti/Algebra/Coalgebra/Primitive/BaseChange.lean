/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Bialgebra.Primitive
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import TauCeti.Algebra.Coalgebra.BaseChange

/-!
# Base change of skew-primitive elements

If `a` is a `(g, h)`-skew-primitive element of an `R`-coalgebra `C`, then `1 ⊗ a` is a
`(1 ⊗ g, 1 ⊗ h)`-skew-primitive element of the scalar extension `A ⊗[R] C`, for any commutative
`R`-algebra `A`. In particular primitive elements of a bialgebra stay primitive after extension
of scalars. No flatness is needed for this.

If `A` is flat over the ring `R`, every skew-primitive element of `A ⊗[R] C` arises in this way:
the map `A ⊗[R] P → A ⊗[R] C`, for `P` the module of skew-primitive elements, is injective with
image the skew-primitive elements of `A ⊗[R] C`. The skew-primitive elements are the equalizer of
two linear maps, and base change along a flat algebra preserves equalizers. When the counits of
`g` and `h` are one and addition in `C` is cancellative, they are already the equalizer of the
comultiplication and of `x ↦ g ⊗ x + x ⊗ h`. For a commutative Hopf algebra `H` over a field `k`,
this says that the homomorphisms to `𝔾ₐ` of the group with coordinate ring `H` are compatible with
extension of the ground field: `A ⊗[k] P(H) = P(A ⊗[k] H)` for every `k`-algebra `A`.

## Main declarations

* `Coalgebra.IsSkewPrimitiveElem.one_tmul`: base change of a skew-primitive element.
* `Bialgebra.IsPrimitiveElem.one_tmul`: base change of a primitive element.
* `Coalgebra.skewPrimitive_eq_eqLocus_prod`: the skew-primitive elements as an equalizer, for
  arbitrary `g` and `h`.
* `Coalgebra.skewPrimitive_eq_eqLocus`: a simpler equalizer when the counits of `g` and `h` are
  one and addition in `C` is cancellative.
* `Coalgebra.baseChange_skewPrimitive`, `Coalgebra.skewPrimitiveBaseChangeEquiv`: flat base change
  of the module of skew-primitive elements.
* `Bialgebra.baseChange_primitive`, `Bialgebra.primitiveBaseChangeEquiv`: flat base change of the
  module of primitive elements of a bialgebra.

## References

* B. Conrad, *The structure of solvable groups over general fields*, Autour des schémas en
  groupes II, Panoramas et Synthèses 46, Soc. Math. France (2015), 159–192, proof of
  Proposition 4.1.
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

/-! ### Flat base change -/

namespace Coalgebra

section Equalizer

variable {R C : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]

/-- The `(g, h)`-skew-primitive elements are the equalizer of the linear maps `x ↦ (ε x, Δ x)` and
`x ↦ (0, g ⊗ x + x ⊗ h)`. If the counits of `g` and `h` are one and addition in `C` is
cancellative, the first components can be omitted: see `Coalgebra.skewPrimitive_eq_eqLocus`. -/
theorem skewPrimitive_eq_eqLocus_prod (g h : C) :
    skewPrimitive R g h = LinearMap.eqLocus ((counit (R := R) (A := C)).prod comul)
      ((0 : C →ₗ[R] R).prod (TensorProduct.mk R C C g + (TensorProduct.mk R C C).flip h)) := by
  ext a
  simp [isSkewPrimitiveElem_iff]

variable [IsCancelAdd C] {g h : C}

/-- If the counits of `g` and `h` are one and addition in `C` is cancellative, the
`(g, h)`-skew-primitive elements form the equalizer of the comultiplication and of the linear map
`x ↦ g ⊗ x + x ⊗ h`. -/
theorem skewPrimitive_eq_eqLocus (hg : counit (R := R) g = 1) (hh : counit (R := R) h = 1) :
    skewPrimitive R g h = LinearMap.eqLocus (comul (R := R) (A := C))
      (TensorProduct.mk R C C g + (TensorProduct.mk R C C).flip h) := by
  ext a
  simp [isSkewPrimitiveElem_iff_comul_eq_tmul_add_tmul hg hh]

end Equalizer

variable {R A C : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup C] [Module R C]
  [Coalgebra R C] {g h : C}

variable (A) in
/-- **Flat base change of skew-primitive elements.** If `A` is a flat `R`-algebra, the
`(1 ⊗ g, 1 ⊗ h)`-skew-primitive elements of `A ⊗[R] C` are the `A`-linear combinations of the
`1 ⊗ a` for `(g, h)`-skew-primitive `a`. -/
theorem baseChange_skewPrimitive [Module.Flat R A] :
    (skewPrimitive R g h).baseChange A = skewPrimitive A ((1 : A) ⊗ₜ[R] g) ((1 : A) ⊗ₜ[R] h) := by
  set e := TensorProduct.AlgebraTensorModule.distribBaseChange R A C C
  -- Up to the identification `e'`, the two maps for `A ⊗[R] C` are the base changes of those
  -- for `C`.
  set e' := (TensorProduct.prodRight R A A R (C ⊗[R] C)).trans
    ((TensorProduct.AlgebraTensorModule.rid R A A).prodCongr e)
  have h₁ : (counit (R := A) (A := A ⊗[R] C)).prod comul =
      e'.toLinearMap ∘ₗ ((counit (R := R) (A := C)).prod comul).baseChange A := by
    rw [TauCeti.Coalgebra.baseChange_comul A]
    ext x
    · simp [e', TauCeti.Coalgebra.baseChange_counit_eq_rid]
    · simp [e', e]
  have h₂ : (0 : A ⊗[R] C →ₗ[A] A).prod
      (TensorProduct.mk A (A ⊗[R] C) (A ⊗[R] C) ((1 : A) ⊗ₜ[R] g) +
        (TensorProduct.mk A (A ⊗[R] C) (A ⊗[R] C)).flip ((1 : A) ⊗ₜ[R] h)) =
      e'.toLinearMap ∘ₗ ((0 : C →ₗ[R] R).prod
        (TensorProduct.mk R C C g + (TensorProduct.mk R C C).flip h)).baseChange A := by
    ext x
    · simp [e']
    · simp [e', e, TensorProduct.tmul_add]
  rw [skewPrimitive_eq_eqLocus_prod, LinearMap.eqLocus_eq_ker_sub, ← LinearMap.ker_baseChange,
    skewPrimitive_eq_eqLocus_prod, h₁, h₂, LinearMap.baseChange_sub]
  ext y
  simp [sub_eq_zero, - map_add, e'.injective.eq_iff]

variable (A) in
/-- **Flat base change of skew-primitive elements**, as a linear equivalence: if `A` is a flat
`R`-algebra, then `a ⊗ x ↦ a ⊗ x` identifies `A ⊗[R] P` with the
`(1 ⊗ g, 1 ⊗ h)`-skew-primitive elements of `A ⊗[R] C`, where `P` is the module of
`(g, h)`-skew-primitive elements of `C`. -/
noncomputable def skewPrimitiveBaseChangeEquiv [Module.Flat R A] :
    A ⊗[R] skewPrimitive R g h ≃ₗ[A] skewPrimitive A ((1 : A) ⊗ₜ[R] g) ((1 : A) ⊗ₜ[R] h) :=
  (Submodule.toBaseChange.toLinearEquiv A _).trans
    (LinearEquiv.ofEq _ _ (baseChange_skewPrimitive A))

@[simp]
theorem coe_skewPrimitiveBaseChangeEquiv_tmul [Module.Flat R A] (a : A)
    (x : skewPrimitive R g h) :
    (skewPrimitiveBaseChangeEquiv A (a ⊗ₜ x) : A ⊗[R] C) = a ⊗ₜ (x : C) :=
  (rfl)

end Coalgebra

namespace Bialgebra

variable {R A H : Type*} [CommRing R] [CommRing A] [Algebra R A] [Ring H] [Bialgebra R H]

variable (A) in
/-- **Flat base change of primitive elements.** If `A` is a flat `R`-algebra, for instance any
algebra over a field, the primitive elements of the scalar extension `A ⊗[R] H` of a bialgebra are
the `A`-linear combinations of the `1 ⊗ a` for primitive `a`. -/
theorem baseChange_primitive [Module.Flat R A] :
    (Coalgebra.skewPrimitive R (1 : H) 1).baseChange A =
      Coalgebra.skewPrimitive A (1 : A ⊗[R] H) 1 :=
  Coalgebra.baseChange_skewPrimitive A

variable (A) in
/-- **Flat base change of primitive elements**, as a linear equivalence: if `A` is a flat
`R`-algebra, then `a ⊗ x ↦ a ⊗ x` identifies `A ⊗[R] P(H)` with the primitive elements of
`A ⊗[R] H`, where `P(H)` is the module of primitive elements of the bialgebra `H`. -/
noncomputable def primitiveBaseChangeEquiv [Module.Flat R A] :
    A ⊗[R] Coalgebra.skewPrimitive R (1 : H) 1 ≃ₗ[A]
      Coalgebra.skewPrimitive A (1 : A ⊗[R] H) 1 :=
  Coalgebra.skewPrimitiveBaseChangeEquiv A

@[simp]
theorem coe_primitiveBaseChangeEquiv_tmul [Module.Flat R A] (a : A)
    (x : Coalgebra.skewPrimitive R (1 : H) 1) :
    (primitiveBaseChangeEquiv A (a ⊗ₜ x) : A ⊗[R] H) = a ⊗ₜ (x : H) :=
  (rfl)

end Bialgebra
