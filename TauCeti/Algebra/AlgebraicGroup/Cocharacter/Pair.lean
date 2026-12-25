/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Points
public import TauCeti.Algebra.AlgebraicGroup.Product
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism

/-!
# The two cocharacters of a map from a split two-dimensional torus

A morphism from 𝔾ₘ × 𝔾ₘ gives two commuting cocharacters by restriction
to the two coordinate axes. On points over any algebra they multiply back
to the original map. In the application to the split Deligne torus the
two cocharacters give the two exponents of a real parameter.
-/

public section

noncomputable section

open scoped TensorProduct
open TauCeti.Bialgebra.TensorProduct WithConv

namespace TauCeti.Cocharacter

variable {R H A : Type*} [CommSemiring R] [Semiring H] [_root_.Bialgebra R H]
  [CommSemiring A] [Algebra R A]

variable (A) in
/-- Points of the product of two multiplicative groups, in split coordinates. -/
def pairPointsMulEquiv :
    Aˣ × Aˣ ≃* WithConv ((LaurentPolynomial R ⊗[R] LaurentPolynomial R) →ₐ[R] A) :=
  (MulEquiv.prodCongr MultiplicativeGroup.pointsMulEquiv.symm
    MultiplicativeGroup.pointsMulEquiv.symm).trans AffineGroup.Product.pointsMulEquiv.symm

private theorem pairPointsMulEquiv_eq (x y : Aˣ) :
    pairPointsMulEquiv (R := R) A (x, y) =
      AffineGroup.Product.pointsMulEquiv.symm
        ((MultiplicativeGroup.pointsMulEquiv (R := R)).symm x,
          (MultiplicativeGroup.pointsMulEquiv (R := R)).symm y) := rfl

@[simp]
theorem pairPointsMulEquiv_apply (x y : Aˣ) :
    (pairPointsMulEquiv (R := R) A (x, y)).ofConv =
      Algebra.TensorProduct.productMap (laurentEval (R := R) x) (laurentEval (R := R) y) := by
  simp only [pairPointsMulEquiv_eq,
    AffineGroup.Product.pointsMulEquiv_symm_apply, MultiplicativeGroup.pointsMulEquiv_symm_apply,
    ofConv_toConv]

/-- The two units are recovered from a point by restricting to the two coordinate rings. -/
@[simp]
theorem pairPointsMulEquiv_symm_apply
    (p : WithConv ((LaurentPolynomial R ⊗[R] LaurentPolynomial R) →ₐ[R] A)) :
    (pairPointsMulEquiv A).symm p =
      (MultiplicativeGroup.pointsMulEquiv (BialgHom.mapDomain includeLeft p),
        MultiplicativeGroup.pointsMulEquiv (BialgHom.mapDomain includeRight p)) := by
  change (MultiplicativeGroup.pointsMulEquiv (AffineGroup.Product.pointsMulEquiv p).1,
    MultiplicativeGroup.pointsMulEquiv (AffineGroup.Product.pointsMulEquiv p).2) = _
  rw [AffineGroup.Product.pointsMulEquiv_apply]

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- Extending values on split torus points applies the map of units in each factor. -/
theorem mapValue_pairPointsMulEquiv (φ : A →ₐ[R] B) (x y : Aˣ) :
    AlgHom.mapValue φ (pairPointsMulEquiv (R := R) A (x, y)) =
      pairPointsMulEquiv B (Units.map (φ : A →* B) x, Units.map (φ : A →* B) y) := by
  simp only [pairPointsMulEquiv_eq,
    AffineGroup.Product.mapValue_pointsMulEquiv_symm_apply,
    MultiplicativeGroup.mapValue_pointsMulEquiv_symm_apply]

variable (A) in
/-- The action on points of a morphism out of 𝔾ₘ × 𝔾ₘ. -/
def pairPointsHom (f : H →ₐc[R] LaurentPolynomial R ⊗[R] LaurentPolynomial R) :
    Aˣ × Aˣ →* WithConv (H →ₐ[R] A) :=
  f.mapDomain.comp (pairPointsMulEquiv A).toMonoidHom

variable (f : H →ₐc[R] LaurentPolynomial R ⊗[R] LaurentPolynomial R)

theorem pairPointsHom_apply (x y : Aˣ) :
    (pairPointsHom A f (x, y)).ofConv =
      (Algebra.TensorProduct.productMap (laurentEval (R := R) x) (laurentEval y)).comp
        f.toAlgHom := by
  rw [pairPointsHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, BialgHom.mapDomain_apply,
    ofConv_toConv, pairPointsMulEquiv_apply]

/-- Functoriality of the split two-dimensional torus formula in its target. -/
theorem pairPointsHom_comp {K : Type*} [Semiring K] [_root_.Bialgebra R K]
    (g : K →ₐc[R] H) (z : Aˣ × Aˣ) :
    pairPointsHom A (f.comp g) z = g.mapDomain (pairPointsHom A f z) := by
  rw [pairPointsHom, pairPointsHom, BialgHom.mapDomain_comp]
  rfl

/-- Evaluation of a morphism out of the split two-dimensional torus is natural
in the algebra of values. -/
theorem mapValue_pairPointsHom (φ : A →ₐ[R] B) (x y : Aˣ) :
    AlgHom.mapValue φ (pairPointsHom A f (x, y)) =
      pairPointsHom B f (Units.map (φ : A →* B) x, Units.map (φ : A →* B) y) := by
  simp only [pairPointsHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    ← BialgHom.mapDomain_mapValue_apply, mapValue_pairPointsMulEquiv]

/-- The cocharacter obtained by restricting to the first axis takes `x` to the image
of `(x, 1)`. -/
theorem pointsHom_projectLeft_comp (x : Aˣ) :
    pointsHom A (projectLeft.comp f) x = pairPointsHom A f (x, 1) := by
  simp only [pointsHom_apply, pairPointsHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    pairPointsMulEquiv_eq, map_one,
    MultiplicativeGroup.pointsMulEquiv_symm_apply]
  exact AffineGroup.Product.mapDomain_projectLeft_comp f _

/-- The cocharacter obtained by restricting to the second axis takes `y` to the image
of `(1, y)`. -/
theorem pointsHom_projectRight_comp (y : Aˣ) :
    pointsHom A (projectRight.comp f) y = pairPointsHom A f (1, y) := by
  simp only [pointsHom_apply, pairPointsHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    pairPointsMulEquiv_eq, map_one,
    MultiplicativeGroup.pointsMulEquiv_symm_apply]
  exact AffineGroup.Product.mapDomain_projectRight_comp f _

/-- The two restrictions commute even when the target monoid is noncommutative. -/
theorem commute_pointsHom_projectLeft_projectRight (x y : Aˣ) :
    Commute (pointsHom A (projectLeft.comp f) x) (pointsHom A (projectRight.comp f) y) := by
  simp only [pointsHom_apply]
  exact AffineGroup.Product.commute_mapDomain_projectLeft_projectRight f _ _

/-- Reconstruct the image of a point from the two cocharacters. -/
theorem pairPointsHom_eq_mul (x y : Aˣ) :
    pairPointsHom A f (x, y) =
      pointsHom A (projectLeft.comp f) x * pointsHom A (projectRight.comp f) y := by
  simp only [pointsHom_apply, pairPointsHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    pairPointsMulEquiv_eq,
    MultiplicativeGroup.pointsMulEquiv_symm_apply]
  let u := toConv (laurentEval (R := R) x)
  let v := toConv (laurentEval (R := R) y)
  let p := AffineGroup.Product.pointsMulEquiv.symm (u, v)
  have hp : (BialgHom.mapDomain includeLeft p, BialgHom.mapDomain includeRight p) = (u, v) := by
    simp only [← AffineGroup.Product.pointsMulEquiv_apply, p, MulEquiv.apply_symm_apply]
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj hp
  simpa only [h₁, h₂] using
    (AffineGroup.Product.mapDomain_projectLeft_mul_projectRight f p).symm

end TauCeti.Cocharacter
