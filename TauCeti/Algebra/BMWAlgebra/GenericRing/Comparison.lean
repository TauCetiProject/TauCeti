/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BMWAlgebra.GenericRing.Basic

/-!
# Other normalizations of the generic ring of the Birman–Murakami–Wenzl algebras

The generic ring `Λ = ℤ[λ^{±1}, z, δ] / (λ⁻¹ - λ - z (δ - 1))` of Morton and Wassermann appears in
the literature with other names for its parameters, and with the skein parameter written as
`q - q⁻¹`. This file compares `Λ` with two such rings.

* Hu's ring `ℤ[r^{±1}, z, x] / ((1 - x) z + (r - r⁻¹))` is isomorphic to `Λ`, with `r = λ⁻¹` and
  `x = δ`.
* The ring `ℤ[ζ^{±1}, q^{±1}, δ] / (ζ⁻¹ - ζ - (q⁻¹ - q) (δ - 1))` of Enyang and Goodman is an
  algebra over `Λ`, with `λ = ζ⁻¹` and `z = q - q⁻¹`. It is the universal one in which `z` has the
  form `q - q⁻¹` for a unit `q`: giving a homomorphism from it is the same as giving a homomorphism
  from `Λ` and such a unit. The Birman–Murakami–Wenzl algebra has a cellular basis over these
  parameters, and maps onto the Hecke algebra with parameter `q`.

## Main definitions

* `TauCeti.BMWAlgebra.HuRing` and `TauCeti.BMWAlgebra.EnyangGoodmanRing`: the two rings, each with
  its parameters and its universal property `lift` and `hom_ext`.
* `TauCeti.BMWAlgebra.GenericRing.equivHuRing`: the isomorphism of `Λ` with Hu's ring.
* `TauCeti.BMWAlgebra.GenericRing.toEnyangGoodmanRing`: the homomorphism from `Λ` to the ring of
  Enyang and Goodman.

## Main results

* `TauCeti.BMWAlgebra.GenericRing.existsUnique_comp_toEnyangGoodmanRing`: for a unit `v` with
  `f z = v - v⁻¹`, a homomorphism `f` from `Λ` extends uniquely to a homomorphism from the ring of
  Enyang and Goodman with `q ↦ v`.

## References

* J. Hu, *BMW algebra, quantized coordinate algebra and type C Schur–Weyl duality*,
  Represent. Theory 15 (2011), [arXiv:0708.3009](https://arxiv.org/abs/0708.3009), Definition 3.1.
* J. Enyang and F. M. Goodman, *Cellular bases for algebras with a Jones basic construction*,
  Algebr. Represent. Theory 20 (2017), [arXiv:1106.5339](https://arxiv.org/abs/1106.5339), §6.2.1.
-/

public section

open LaurentPolynomial (T genericUnit)
open scoped LaurentPolynomial Polynomial

namespace TauCeti.BMWAlgebra

/-! ### Hu's ring -/

/-- The defining relation `(1 - x) z + (r - r⁻¹)` of Hu's ring, as a polynomial in `x` over the
polynomials in `z` over the Laurent polynomials in `r`. -/
private noncomputable def huRelation : ℤ[T;T⁻¹][X][X] :=
  (1 - .X) * .C .X + .C (.C (T 1 - T (-1)))

/-- **Hu's ring** `ℤ[r^{±1}, z, x] / ((1 - x) z + (r - r⁻¹))` of parameters of the
Birman–Murakami–Wenzl algebras. -/
def HuRing : Type :=
  AdjoinRoot huRelation

namespace HuRing

@[no_expose] noncomputable instance : CommRing HuRing :=
  inferInstanceAs (CommRing (AdjoinRoot huRelation))

/-- The quotient map onto Hu's ring. -/
private noncomputable def mk : ℤ[T;T⁻¹][X][X] →+* HuRing :=
  AdjoinRoot.mk huRelation

private theorem mk_surjective : Function.Surjective mk :=
  AdjoinRoot.mk_surjective

private theorem mk_huRelation : mk huRelation = 0 :=
  AdjoinRoot.mk_self

/-- The parameter `r` of Hu's ring, a unit. -/
noncomputable def r : HuRingˣ :=
  Units.map (mk.comp (Polynomial.C.comp Polynomial.C)).toMonoidHom (genericUnit ℤ)

/-- The parameter `z` of Hu's ring. -/
noncomputable def z : HuRing :=
  mk (.C .X)

/-- The parameter `x` of Hu's ring. -/
noncomputable def x : HuRing :=
  mk .X

private theorem val_r : (r : HuRing) = mk (.C (.C (T 1))) := by
  simp [r]

private theorem val_inv_r : (↑r⁻¹ : HuRing) = mk (.C (.C (T (-1)))) := by
  simp [r, ← map_inv]

private theorem z_eq_mk : z = mk (.C .X) := by
  simp [z]

private theorem x_eq_mk : x = mk .X := by
  simp [x]

/-- **The defining relation of Hu's ring**: `(1 - x) z + (r - r⁻¹) = 0`. -/
theorem one_sub_x_mul_z_add_r_sub_inv_r_eq_zero : (1 - x) * z + (↑r - ↑r⁻¹) = 0 := by
  have h := mk_huRelation
  simp only [huRelation, map_add, map_sub, map_mul, map_one] at h
  rwa [val_r, val_inv_r, z_eq_mk, x_eq_mk]

section Lift

variable {R : Type*} [CommRing R] (u : Rˣ) (s d : R) (h : (1 - d) * s + (↑u - ↑u⁻¹ : R) = 0)

/-- **The universal property of Hu's ring**: parameters `u`, `s` and `d` of a commutative ring, with
`u` a unit and `(1 - d) s + (u - u⁻¹) = 0`, define a ring homomorphism with `r ↦ u`, `z ↦ s` and
`x ↦ d`. -/
noncomputable def lift : HuRing →+* R :=
  AdjoinRoot.lift
      (Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) u) s) d <| by
    simpa [huRelation] using h

private theorem lift_mk (f : ℤ[T;T⁻¹][X][X]) : lift u s d h (mk f) =
    f.eval₂ (Polynomial.eval₂RingHom (LaurentPolynomial.eval₂ (Int.castRingHom R) u) s) d :=
  AdjoinRoot.lift_mk _ _

@[simp]
theorem lift_r : lift u s d h r = u := by
  simp [val_r, lift_mk]

@[simp]
theorem lift_inv_r : lift u s d h ↑r⁻¹ = ↑u⁻¹ := by
  simp [val_inv_r, lift_mk]

@[simp]
theorem lift_z : lift u s d h z = s := by
  simp [z_eq_mk, lift_mk]

@[simp]
theorem lift_x : lift u s d h x = d := by
  simp [x_eq_mk, lift_mk]

end Lift

/-- Ring homomorphisms out of Hu's ring that agree at `r`, `z` and `x` are equal. -/
@[ext]
theorem hom_ext {R : Type*} [Semiring R] {f g : HuRing →+* R} (hr : f r = g r) (hz : f z = g z)
    (hx : f x = g x) : f = g := by
  rw [← RingHom.cancel_right mk_surjective]
  refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext'
    (LaurentPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) hz) hx
  simpa [val_r] using hr

end HuRing

/-! ### The ring of Enyang and Goodman -/

/-- The defining relation `(q⁻¹ - q) (δ - 1) - (ζ⁻¹ - ζ)` of the ring of Enyang and Goodman, as a
polynomial in `δ` over the Laurent polynomials in `q` over the Laurent polynomials in `ζ`. -/
private noncomputable def enyangGoodmanRelation : ℤ[T;T⁻¹][T;T⁻¹][X] :=
  .C (T (-1) - T 1) * (.X - 1) - .C (.C (T (-1) - T 1))

/-- **The ring of Enyang and Goodman** `ℤ[ζ^{±1}, q^{±1}, δ] / (ζ⁻¹ - ζ - (q⁻¹ - q) (δ - 1))` of
parameters of the Birman–Murakami–Wenzl algebras. They write `z` for `ζ`. -/
def EnyangGoodmanRing : Type :=
  AdjoinRoot enyangGoodmanRelation

namespace EnyangGoodmanRing

@[no_expose] noncomputable instance : CommRing EnyangGoodmanRing :=
  inferInstanceAs (CommRing (AdjoinRoot enyangGoodmanRelation))

/-- The quotient map onto the ring of Enyang and Goodman. -/
private noncomputable def mk : ℤ[T;T⁻¹][T;T⁻¹][X] →+* EnyangGoodmanRing :=
  AdjoinRoot.mk enyangGoodmanRelation

private theorem mk_surjective : Function.Surjective mk :=
  AdjoinRoot.mk_surjective

private theorem mk_enyangGoodmanRelation : mk enyangGoodmanRelation = 0 :=
  AdjoinRoot.mk_self

/-- The parameter `ζ` of the ring of Enyang and Goodman, a unit. -/
noncomputable def ζ : EnyangGoodmanRingˣ :=
  Units.map (mk.comp (Polynomial.C.comp LaurentPolynomial.C)).toMonoidHom (genericUnit ℤ)

/-- The parameter `q` of the ring of Enyang and Goodman, a unit. -/
noncomputable def q : EnyangGoodmanRingˣ :=
  Units.map (mk.comp Polynomial.C).toMonoidHom (genericUnit ℤ[T;T⁻¹])

/-- The loop parameter `δ` of the ring of Enyang and Goodman. -/
noncomputable def δ : EnyangGoodmanRing :=
  mk .X

private theorem val_ζ : (ζ : EnyangGoodmanRing) = mk (.C (.C (T 1))) := by
  simp [ζ]

private theorem val_inv_ζ : (↑ζ⁻¹ : EnyangGoodmanRing) = mk (.C (.C (T (-1)))) := by
  simp [ζ, ← map_inv]

private theorem val_q : (q : EnyangGoodmanRing) = mk (.C (T 1)) := by
  simp [q]

private theorem val_inv_q : (↑q⁻¹ : EnyangGoodmanRing) = mk (.C (T (-1))) := by
  simp [q, ← map_inv]

private theorem δ_eq_mk : δ = mk .X := by
  simp [δ]

/-- **The defining relation of the ring of Enyang and Goodman**: `ζ⁻¹ - ζ = (q⁻¹ - q) (δ - 1)`. -/
theorem inv_ζ_sub_ζ : (↑ζ⁻¹ - ↑ζ : EnyangGoodmanRing) = (↑q⁻¹ - ↑q) * (δ - 1) := by
  have h := mk_enyangGoodmanRelation
  simp only [enyangGoodmanRelation, map_sub, map_mul, map_one] at h
  rw [val_ζ, val_inv_ζ, val_q, val_inv_q, δ_eq_mk]
  exact (sub_eq_zero.mp h).symm

section Lift

variable {R : Type*} [CommRing R] (u v : Rˣ) (d : R)
  (h : (↑u⁻¹ - ↑u : R) = (↑v⁻¹ - ↑v) * (d - 1))

/-- **The universal property of the ring of Enyang and Goodman**: units `u` and `v` and an element
`d` of a commutative ring, with `u⁻¹ - u = (v⁻¹ - v) (d - 1)`, define a ring homomorphism with
`ζ ↦ u`, `q ↦ v` and `δ ↦ d`. -/
noncomputable def lift : EnyangGoodmanRing →+* R :=
  AdjoinRoot.lift
      (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom R) u) v) d <| by
    simp [enyangGoodmanRelation, ← h]

private theorem lift_mk (f : ℤ[T;T⁻¹][T;T⁻¹][X]) : lift u v d h (mk f) =
    f.eval₂ (LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom R) u) v) d :=
  AdjoinRoot.lift_mk _ _

@[simp]
theorem lift_ζ : lift u v d h ζ = u := by
  simp [val_ζ, lift_mk]

@[simp]
theorem lift_inv_ζ : lift u v d h ↑ζ⁻¹ = ↑u⁻¹ := by
  simp [val_inv_ζ, lift_mk]

@[simp]
theorem lift_q : lift u v d h q = v := by
  simp [val_q, lift_mk]

@[simp]
theorem lift_inv_q : lift u v d h ↑q⁻¹ = ↑v⁻¹ := by
  simp [val_inv_q, lift_mk]

@[simp]
theorem lift_δ : lift u v d h δ = d := by
  simp [δ_eq_mk, lift_mk]

end Lift

/-- Ring homomorphisms out of the ring of Enyang and Goodman that agree at `ζ`, `q` and `δ` are
equal. -/
@[ext]
theorem hom_ext {R : Type*} [Semiring R] {f g : EnyangGoodmanRing →+* R} (hζ : f ζ = g ζ)
    (hq : f q = g q) (hδ : f δ = g δ) : f = g := by
  rw [← RingHom.cancel_right mk_surjective]
  refine Polynomial.ringHom_ext' (LaurentPolynomial.ringHom_ext'
    (LaurentPolynomial.ringHom_ext' (Subsingleton.elim _ _) ?_) ?_) hδ
  · simpa [val_ζ] using hζ
  · simpa [val_q] using hq

end EnyangGoodmanRing

/-! ### Comparison with the generic ring -/

namespace GenericRing

/-- **The generic ring is Hu's ring**, by the isomorphism with `λ ↦ r⁻¹`, `z ↦ z` and `δ ↦ x`. -/
noncomputable def equivHuRing : GenericRing ≃+* HuRing :=
  .ofRingHom
    (lift HuRing.r⁻¹ HuRing.z HuRing.x <| by
      rw [inv_inv]
      linear_combination HuRing.one_sub_x_mul_z_add_r_sub_inv_r_eq_zero)
    (HuRing.lift lam⁻¹ z δ <| by
      rw [inv_inv]
      linear_combination inv_lam_sub_lam)
    (by ext <;> simp) (by ext <;> simp)

@[simp]
theorem equivHuRing_lam : equivHuRing lam = ↑HuRing.r⁻¹ := by
  simp [equivHuRing]

@[simp]
theorem equivHuRing_inv_lam : equivHuRing ↑lam⁻¹ = HuRing.r := by
  simp [equivHuRing]

@[simp]
theorem equivHuRing_z : equivHuRing z = HuRing.z := by
  simp [equivHuRing]

@[simp]
theorem equivHuRing_δ : equivHuRing δ = HuRing.x := by
  simp [equivHuRing]

@[simp]
theorem equivHuRing_symm_r : equivHuRing.symm HuRing.r = ↑lam⁻¹ := by
  simp [RingEquiv.symm_apply_eq]

@[simp]
theorem equivHuRing_symm_inv_r : equivHuRing.symm ↑HuRing.r⁻¹ = lam := by
  simp [RingEquiv.symm_apply_eq]

@[simp]
theorem equivHuRing_symm_z : equivHuRing.symm HuRing.z = z := by
  simp [RingEquiv.symm_apply_eq]

@[simp]
theorem equivHuRing_symm_x : equivHuRing.symm HuRing.x = δ := by
  simp [RingEquiv.symm_apply_eq]

/-- The homomorphism from the generic ring to the ring of Enyang and Goodman, with `λ ↦ ζ⁻¹`,
`z ↦ q - q⁻¹` and `δ ↦ δ`. -/
noncomputable def toEnyangGoodmanRing : GenericRing →+* EnyangGoodmanRing :=
  lift EnyangGoodmanRing.ζ⁻¹ (EnyangGoodmanRing.q - ↑EnyangGoodmanRing.q⁻¹)
      EnyangGoodmanRing.δ <| by
    rw [inv_inv]
    linear_combination -EnyangGoodmanRing.inv_ζ_sub_ζ

@[simp]
theorem toEnyangGoodmanRing_lam : toEnyangGoodmanRing lam = ↑EnyangGoodmanRing.ζ⁻¹ := by
  simp [toEnyangGoodmanRing]

@[simp]
theorem toEnyangGoodmanRing_inv_lam : toEnyangGoodmanRing ↑lam⁻¹ = EnyangGoodmanRing.ζ := by
  simp [toEnyangGoodmanRing]

@[simp]
theorem toEnyangGoodmanRing_z :
    toEnyangGoodmanRing z = EnyangGoodmanRing.q - ↑EnyangGoodmanRing.q⁻¹ := by
  simp [toEnyangGoodmanRing]

@[simp]
theorem toEnyangGoodmanRing_δ : toEnyangGoodmanRing δ = EnyangGoodmanRing.δ := by
  simp [toEnyangGoodmanRing]

/-- **The ring of Enyang and Goodman adjoins a unit `q` with `z = q - q⁻¹`**: a homomorphism `f`
from the generic ring to a commutative ring, together with a unit `v` such that `f z = v - v⁻¹`,
extends uniquely to a homomorphism from the ring of Enyang and Goodman with `q ↦ v`. -/
theorem existsUnique_comp_toEnyangGoodmanRing {R : Type*} [CommRing R] (f : GenericRing →+* R)
    (v : Rˣ) (hv : f z = v - ↑v⁻¹) :
    ∃! g : EnyangGoodmanRing →+* R,
      g.comp toEnyangGoodmanRing = f ∧ g EnyangGoodmanRing.q = v := by
  have hrel := congr(f $inv_lam_sub_lam)
  rw [map_sub, map_mul, map_sub, map_one, hv] at hrel
  refine ⟨EnyangGoodmanRing.lift (Units.map f.toMonoidHom lam⁻¹) v (f δ) ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [← map_inv, inv_inv]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    linear_combination -hrel
  · ext <;> simp [← map_inv, hv]
  · simp
  · rintro g ⟨hg, hq⟩
    ext
    · simp [← hg]
    · simp [hq]
    · simp [← hg]

end GenericRing

end TauCeti.BMWAlgebra
