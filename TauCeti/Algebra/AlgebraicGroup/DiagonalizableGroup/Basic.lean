/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Group.Hom.Lift

/-!
# The diagonalizable group and its character functor of points

For a commutative group `G`, the group algebra `R[G]` is a commutative Hopf algebra in which
every group element `g` is group-like (`Δ(single g 1) = single g 1 ⊗ single g 1`,
`ε(single g 1) = 1`, antipode `single g 1 ↦ single g⁻¹ 1`). The associated affine group
scheme `Spec R[G]` is the *diagonalizable group* `D(G)`.

This file records the functor-of-points calculation for `D(G)`: for every commutative
`R`-algebra `A`, the convolution group of `R`-algebra homomorphisms `R[G] →ₐ[R] A` is the
**character group** `G →* Aˣ`, with convolution corresponding to the pointwise product of
characters. The point-character correspondence and its compatibility with convolution over
commutative value algebras hold for any group `G`. A point `f` is sent to the character
`g ↦ f (single g 1)` (a unit of `A` with inverse `f (single g⁻¹ 1)`), and a character `χ` is
sent to the algebra map extending it via
`MonoidAlgebra.lift`.

Specializing to `G = Multiplicative ℤ` recovers the multiplicative group `𝔾ₘ` on the
group-algebra presentation `R[Multiplicative ℤ]`. A character is determined by its value on
the generator. For an algebra map, this unit agrees with the one read by
`TauCeti.laurentEvalEquiv` from `TauCeti.Algebra.Polynomial.Laurent.Basic` after precomposition
by `AddMonoidAlgebra.toMultiplicativeAlgEquiv`.

## Main definitions

* `TauCeti.DiagonalizableGroup.point`: the `R[G]`-point extending a character of `G` (from
  `TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Defs`).
* `TauCeti.DiagonalizableGroup.charOfPoint`: the character of `G` read off from a point.
* `TauCeti.DiagonalizableGroup.pointEquiv`: algebra maps `R[G] →ₐ[R] A` are equivalent to
  characters `G →* Aˣ`.
* `TauCeti.DiagonalizableGroup.pointsMulEquiv`: the same equivalence as a multiplicative
  equivalence from the convolution group of points to the character group.
* `TauCeti.DiagonalizableGroup.mem_mrange_mapValue_iff_forall_pointsMulEquiv`: for an
  injective `A → B`, a point over `B` comes from a point over `A` exactly when its values at the
  characters are images of units of `A`.
* `TauCeti.DiagonalizableGroup.pointsMulEquiv_toConv_id_apply_coe`: for commutative `X`, the
  identity point of `D(X)` is the universal character `w ↦ single w 1`.
* `TauCeti.DiagonalizableGroup.charOfPoint_ofAdd_one`: the bridge from the
  `G = Multiplicative ℤ` specialization to the Laurent evaluation equivalence
  `TauCeti.laurentEvalEquiv`.

## References

The Hopf algebra structure on a group algebra is Mathlib's
`Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra` (with the bialgebra structure of Amelia
Livingston's monoid-algebra formalization), and `MonoidAlgebra.lift` is its universal
property. The convolution group of points and its antipode-driven inverse are Tau Ceti's
`TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints`, built on the Mathlib convolution monoid of
Yaël Dillies, Michał Mrugała and Yunzhou Xie.
-/

public section

open WithConv

namespace TauCeti

universe u v w

namespace DiagonalizableGroup

variable {R : Type u} {A : Type v} {G : Type w}
variable [CommSemiring R] [Group G]

section PointCharacter

variable [Semiring A] [Algebra R A]

/-- The character of `G` read off from an `R[G]`-point: it sends `g` to the unit
`f (single g 1)` of `A`, whose inverse is `f (single g⁻¹ 1)`. It is the monoid hom
`(MonoidAlgebra.lift R A G).symm f : G →* A` made unit-valued through `MonoidHom.toHomUnits`,
using that `G` is a group. -/
@[expose] noncomputable def charOfPoint (f : MonoidAlgebra R G →ₐ[R] A) : G →* Aˣ :=
  ((MonoidAlgebra.lift R A G).symm f).toHomUnits

/-- The character read off from a point sends `g` to the value of the point on `single g 1`. -/
@[simp]
theorem charOfPoint_apply_coe (f : MonoidAlgebra R G →ₐ[R] A) (g : G) :
    (charOfPoint f g : A) = f (MonoidAlgebra.single g 1) :=
  rfl

/-- The inverse of the unit `charOfPoint f g` is the value of the point on `single g⁻¹ 1`. -/
@[simp]
theorem charOfPoint_apply_inv_coe (f : MonoidAlgebra R G →ₐ[R] A) (g : G) :
    (↑(charOfPoint f g)⁻¹ : A) = f (MonoidAlgebra.single g⁻¹ 1) :=
  (congrArg (fun u : Aˣ => (u : A)) ((charOfPoint f).map_inv g)).symm.trans
    (charOfPoint_apply_coe f g⁻¹)

/-- Reading off the character of the point of `χ` recovers `χ`. -/
@[simp]
theorem charOfPoint_point (χ : G →* Aˣ) :
    charOfPoint (point (R := R) χ) = χ := by
  ext g
  rw [charOfPoint_apply_coe, point_single_one]

/-- The point of the character read off from `f` recovers `f`. -/
@[simp]
theorem point_charOfPoint (f : MonoidAlgebra R G →ₐ[R] A) :
    point (R := R) (charOfPoint f) = f := by
  apply MonoidAlgebra.algHom_ext
  · intro g
    rw [point_single_one, charOfPoint_apply_coe]
  · ext

/-- Algebra maps out of `R[G]` are the same as characters `G →* Aˣ` of `G`. -/
noncomputable def pointEquiv : (MonoidAlgebra R G →ₐ[R] A) ≃ (G →* Aˣ) :=
  { toFun := charOfPoint
    invFun := point
    left_inv := point_charOfPoint
    right_inv := charOfPoint_point }

/-- The equivalence sends a point to the character read off from it. -/
@[simp]
theorem pointEquiv_apply (f : MonoidAlgebra R G →ₐ[R] A) :
    pointEquiv (R := R) (A := A) (G := G) f = charOfPoint f :=
  (rfl)

/-- The inverse equivalence sends a character to the point extending it. -/
@[simp]
theorem pointEquiv_symm_apply (χ : G →* Aˣ) :
    (pointEquiv (R := R) (A := A) (G := G)).symm χ = point χ :=
  (pointEquiv (R := R) (A := A) (G := G)).symm_apply_eq.mpr (charOfPoint_point χ).symm

end PointCharacter

variable [CommSemiring A] [Algebra R A]

/-- Reading off characters turns the convolution product of points into the pointwise
product of characters. -/
@[simp]
theorem charOfPoint_convMul (f g : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    charOfPoint ((f * g).ofConv) = charOfPoint f.ofConv * charOfPoint g.ofConv := by
  ext x
  rw [charOfPoint_apply_coe, mul_apply, Units.val_mul, charOfPoint_apply_coe,
    charOfPoint_apply_coe, MonoidAlgebra.convMul_algHom_single_one]

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- Reading off characters is natural in the value algebra: post-composing a point with an
`R`-algebra map sends the associated character through the induced map on units. -/
theorem charOfPoint_mapValue (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    charOfPoint ((AlgHom.mapValue (H := MonoidAlgebra R G) φ f).ofConv) =
      (Units.map φ.toMonoidHom).comp (charOfPoint f.ofConv) := by
  ext x
  simp

/-- The functor of points of the diagonalizable group `D(G)` is the character group `G →* Aˣ`.

The source is the convolution group of `R`-algebra maps out of `R[G]`; the target is the
group of characters of `G` valued in the units of `A`, under pointwise multiplication. -/
@[expose] noncomputable def pointsMulEquiv : WithConv (MonoidAlgebra R G →ₐ[R] A) ≃* (G →* Aˣ) where
  toFun f := charOfPoint f.ofConv
  invFun χ := toConv (point (R := R) χ)
  left_inv f := congrArg toConv (point_charOfPoint f.ofConv)
  right_inv := charOfPoint_point
  map_mul' := charOfPoint_convMul

/-- The multiplicative equivalence sends a convolution point to the character read off from it. -/
@[simp]
theorem pointsMulEquiv_apply (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := A) (G := G) f = charOfPoint f.ofConv :=
  rfl

/-- The character read off from the unit of the convolution group of points is trivial. -/
@[simp]
theorem charOfPoint_convOne :
    charOfPoint (1 : WithConv (MonoidAlgebra R G →ₐ[R] A)).ofConv = 1 := by
  rw [← pointsMulEquiv_apply, map_one]

/-- Reading off characters turns the convolution inverse of a point into the pointwise inverse of
its character. -/
@[simp]
theorem charOfPoint_convInv (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    charOfPoint f⁻¹.ofConv = (charOfPoint f.ofConv)⁻¹ := by
  simp only [← pointsMulEquiv_apply, map_inv]

/-- Reading off characters turns the convolution powers of a point into the pointwise powers of its
character. -/
@[simp]
theorem charOfPoint_convPow (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) (n : ℕ) :
    charOfPoint (f ^ n).ofConv = charOfPoint f.ofConv ^ n := by
  simp only [← pointsMulEquiv_apply, map_pow]

/-- The multiplicative point equivalence is natural in the value algebra. -/
theorem pointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (f : WithConv (MonoidAlgebra R G →ₐ[R] A)) :
    pointsMulEquiv (R := R) (A := B) (G := G)
        (AlgHom.mapValue (H := MonoidAlgebra R G) φ f) =
      (Units.map φ.toMonoidHom).comp
        (pointsMulEquiv (R := R) (A := A) (G := G) f) := by
  rw [pointsMulEquiv_apply, pointsMulEquiv_apply, charOfPoint_mapValue]

/-- For an injective homomorphism `φ` of value algebras, a point of `D(G)` comes from a point valued
in the source of `φ` exactly when its value at every character is the image of a unit. -/
theorem mem_mrange_mapValue_iff_forall_pointsMulEquiv {φ : A →ₐ[R] B} (hφ : Function.Injective φ)
    {f : WithConv (MonoidAlgebra R G →ₐ[R] B)} :
    f ∈ MonoidHom.mrange (AlgHom.mapValue (H := MonoidAlgebra R G) φ) ↔
      ∀ g, ∃ a : Aˣ, φ a = pointsMulEquiv f g := by
  constructor
  · rintro ⟨p, rfl⟩ g
    exact ⟨pointsMulEquiv p g, by simp⟩
  · intro h
    -- Lift the character of `f` along the injective homomorphism of units.
    have h' (g : G) : pointsMulEquiv f g ∈ Set.range (Units.map φ.toMonoidHom) :=
      (h g).imp fun a ha ↦ Units.ext ha
    refine ⟨pointsMulEquiv.symm ((pointsMulEquiv f).codLift _ (Units.map_injective hφ) h'),
      pointsMulEquiv.injective ?_⟩
    rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, MonoidHom.comp_codLift]

/-- The inverse multiplicative equivalence sends a character to the point extending it. -/
@[simp]
theorem pointsMulEquiv_symm_apply (χ : G →* Aˣ) :
    (pointsMulEquiv (R := R) (A := A) (G := G)).symm χ = toConv (point χ) :=
  rfl

/-- **The universal character**: the identity point of `D(X)` with values in `R[X]` is the
character sending `w` to the monomial `single w 1`. It is not tagged `@[simp]`, since
`pointsMulEquiv_apply`, `charOfPoint_apply_coe` and `AlgHom.id_apply` already reduce it. -/
theorem pointsMulEquiv_toConv_id_apply_coe {X : Type*} [CommGroup X] (w : X) :
    ((pointsMulEquiv (toConv (AlgHom.id R (MonoidAlgebra R X))) w :
        (MonoidAlgebra R X)ˣ) : MonoidAlgebra R X) = MonoidAlgebra.single w 1 := by
  rw [pointsMulEquiv_apply, charOfPoint_apply_coe, ofConv_toConv, AlgHom.id_apply]

/-! ### The multiplicative group `𝔾ₘ` as `D(Multiplicative ℤ)`

Specializing to `G = Multiplicative ℤ` recovers the multiplicative group on the group-algebra
presentation `R[Multiplicative ℤ]`. The equivalence `TauCeti.laurentEvalEquiv` in
`TauCeti.Algebra.Polynomial.Laurent.Basic` identifies Laurent algebra maps with units.
The theorem below compares these presentations through
`AddMonoidAlgebra.toMultiplicativeAlgEquiv`. -/

/-- Evaluating `AddMonoidAlgebra.toMultiplicativeAlgEquiv` on the Laurent generator `T n`:
it sends `T n` to the group-like `single (ofAdd n) 1` of `R[Multiplicative ℤ]`. -/
private theorem toMultiplicativeAlgEquiv_T (n : ℤ) :
    AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := R) R ℤ (LaurentPolynomial.T n) =
      MonoidAlgebra.single (Multiplicative.ofAdd n) 1 := by
  simp only [AddMonoidAlgebra.toMultiplicativeAlgEquiv, AlgEquiv.coe_mk,
    AddMonoidAlgebra.toMultiplicative, Equiv.coe_fn_mk, LaurentPolynomial.T,
    AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single, MonoidAlgebra.ofCoeff_single]

/-- Reading the unit from a `D(Multiplicative ℤ)`-point at `single (ofAdd 1) 1` agrees with
`TauCeti.laurentEvalEquiv.symm` after precomposition by
`AddMonoidAlgebra.toMultiplicativeAlgEquiv`. -/
theorem charOfPoint_ofAdd_one
    (f : MonoidAlgebra R (Multiplicative ℤ) →ₐ[R] A) :
    charOfPoint f (Multiplicative.ofAdd 1) =
      laurentEvalEquiv.symm
        (f.comp (AddMonoidAlgebra.toMultiplicativeAlgEquiv (R := R) R ℤ).toAlgHom) := by
  ext
  rw [charOfPoint_apply_coe, laurentEvalEquiv_symm_apply, AlgHom.comp_apply]
  congr 1
  exact (toMultiplicativeAlgEquiv_T 1).symm

end DiagonalizableGroup

end TauCeti
