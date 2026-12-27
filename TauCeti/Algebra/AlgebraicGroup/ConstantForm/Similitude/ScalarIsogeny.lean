/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.Algebra.Group.Prod

/-!
# Similitudes as a quotient of scalars times isometries

Fix a commutative ring `R` and a constant matrix `C` over it. Write `G_C` for the group scheme of
invertible matrices `h` preserving `C`, `h C hᵀ = C` (`TauCeti.ConstantForm`), and `GSim(C)` for
the group scheme of similitudes of `C`: pairs `(h, r)` of an invertible matrix and a unit with
`h C hᵀ = r C` (`TauCeti.ConstantFormSimilitude`), with multiplier character `ν : (h, r) ↦ r`.
A scalar `c` scales the form by `c²`, so there is a homomorphism of group schemes

```text
𝔾_m × G_C → GSim(C),   (c, h) ↦ (c • h, c²).
```

It is `c ↦ c²` on multipliers, and its kernel is `μ₂`, embedded antidiagonally as
`c ↦ (c, c • 1)` (for `c² = 1`, the scalar matrix `c = c⁻¹` preserves `C`). This file constructs
its coordinate morphism `scalarMulMap` and proves that it is a central isogeny over every
commutative ring and exhibits `GSim(C)` as the fppf quotient `(𝔾_m × G_C)/μ₂`.

For the standard alternating form this is the statement that multiplication
`(𝔾_m × Sp₂ₘ)/μ₂ → GSp₂ₘ` is an isomorphism of group schemes over any base, in particular over
`ℤ`; for a symmetric matrix it is the analogous statement for the similitudes of a symmetric
bilinear form. No hypothesis on `C`, on `2` or on the rank is used.

## The double cover

The homomorphism need not be surjective on points: a similitude with values in an `R`-algebra `A`
lies in the image exactly when its multiplier is a square (`mem_range_scalarMulPoints_iff`), the
preimages of `(g, r)` being the pairs `(c, c⁻¹ • g)` for the square roots `c` of `r`. So it is
surjective on `A`-points exactly when the multiplier of every similitude with values in `A` is a
square (`scalarMulPoints_surjective_iff`); that holds over every `A` for the one-dimensional form
`C = [1]`, and fails for `A = ℚ` and the standard alternating form. In all cases a similitude
lifts as soon as a square root of its multiplier is adjoined, and applying this to the universal
point shows that the coordinate algebra of the source is obtained from that of the target by
adjoining a square root of the multiplier coordinate `ν`:

```text
O(GSim(C))[X]/(X² - ν) ≃ O(𝔾_m × G_C),   X ↦ c
```

(`adjoinSqrtMultiplierEquiv`), where `c` is the coordinate of `𝔾_m`. The source is therefore
free of rank two over the target, on the basis `1, c`. Finiteness, faithful flatness and finite
presentation of the coordinate morphism all follow, with no smoothness or reducedness input, and
the fppf quotient statement is then the first isomorphism theorem for affine group schemes.

## Main definitions

* `TauCeti.ConstantFormSimilitude.scalarMulPoints`: the homomorphism `(c, h) ↦ (c • h, c²)` on
  points with values in any `R`-algebra.
* `TauCeti.ConstantFormSimilitude.scalarProductHopfAlgebra`: the coordinate Hopf algebra
  `R[T;T⁻¹] ⊗[R] O(G_C)` of `𝔾_m × G_C`, with its points identification
  `scalarProductPointsMulEquiv` and scalar coordinate `scalarCoord`.
* `TauCeti.ConstantFormSimilitude.scalarMulMap`: the coordinate morphism
  `O(GSim(C)) ⟶ O(𝔾_m × G_C)` of multiplication by scalars.
* `TauCeti.ConstantFormSimilitude.adjoinSqrtMultiplierEquiv`: the double-cover isomorphism
  `O(GSim(C))[X]/(X² - ν) ≃ₐ[R] O(𝔾_m × G_C)`.

## Main results

* `TauCeti.ConstantFormSimilitude.mem_ker_scalarMulPoints_iff` and
  `TauCeti.ConstantFormSimilitude.mem_range_scalarMulPoints_iff`: on points, the kernel is the
  antidiagonal `μ₂` and the image is the similitudes with square multiplier.
* `TauCeti.ConstantFormSimilitude.pointsMulEquiv_toConv_comp_scalarMulMap`: on points, in any
  universe, the coordinate morphism is `(c, h) ↦ (c • h, c²)`.
* `TauCeti.ConstantFormSimilitude.scalarMulMap_multiplierCoordinateMap_T`: it sends the
  multiplier coordinate to the square of the scalar coordinate.
* `TauCeti.ConstantFormSimilitude.finite_scalarMulMap`,
  `TauCeti.ConstantFormSimilitude.faithfullyFlat_scalarMulMap` and
  `TauCeti.ConstantFormSimilitude.finitePresentation_scalarMulMap`: the coordinate morphism is
  finite, faithfully flat and of finite presentation.
* `TauCeti.ConstantFormSimilitude.mem_quotientPointsSubgroup_kernelHopfIdeal_scalarMulMap_iff`
  and `TauCeti.ConstantFormSimilitude.isCentral_kernelHopfIdeal_scalarMulMap`: the
  scheme-theoretic kernel is the antidiagonal `μ₂`, and it is central.
* `TauCeti.ConstantFormSimilitude.isCentralPoint_of_pointsMulEquiv_fst_eq_scalar`: a similitude
  whose matrix is scalar is a central point.
* `TauCeti.ConstantFormSimilitude.isCentralIsogeny_scalarMulMap`: multiplication by scalars is a
  central isogeny.
* `TauCeti.ConstantFormSimilitude.isIso_kernelFppfQuotientHom_scalarMulMap`: `GSim(C)` is the
  fppf quotient of `𝔾_m × G_C` by the kernel.

## References

* M.-A. Knus, A. Merkurjev, M. Rost, J.-P. Tignol, *The Book of Involutions* (1998), Chapter III,
  for similitudes and their multipliers, and Chapter VI for the corresponding group schemes.
* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the group-valued functors cut out of `GLₙ`
  by a constant form, and Chapter 5 for the isomorphism theorems.

The coordinate morphism is recovered from its natural action on points through
`TauCeti.CommHopfAlgCat.homOfPointsMap`, as for
`TauCeti.GeneralLinear.inverseTransposeCoordinateIso`; the isogeny statements follow the pattern
of `TauCeti.SpecialLinear.isCentralIsogeny_conjugationMap` for `SLₙ → PGLₙ`.
-/

public section

open CategoryTheory Matrix WithConv TensorProduct
open scoped LaurentPolynomial

namespace TauCeti.ConstantFormSimilitude

universe u w

variable (R : Type u) [CommRing R] (n : ℕ) (C : Matrix (Fin n) (Fin n) R)

/-! ### Scalar multiples of matrices preserving the form -/

section MatrixPoints

variable (A : Type w) [CommRing A] [Algebra R A]

/-- **Multiplication by scalars, on points**: the homomorphism
`Aˣ × G_C(A) → GSim(C)(A)`, `(c, h) ↦ (c • h, c²)`, from the units and the matrices preserving
`C` to the similitudes of `C`. -/
def scalarMulPoints :
    Aˣ × ConstantForm.pointsSubgroup (C.map (algebraMap R A)) →* pointsSubgroup R n C A where
  toFun p := ⟨(Matrix.GeneralLinearGroup.scalar (Fin n) p.1 * p.2, p.1 ^ 2), by
    have h := (ConstantForm.mem_pointsSubgroup_iff _).mp p.2.property
    rw [mem_pointsSubgroup_iff, Matrix.GeneralLinearGroup.coe_scalar_mul_mul_mul_transpose, h,
      Units.val_pow_eq_pow_val]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' p q := by
    apply Subtype.ext
    refine Prod.ext ?_ (mul_pow _ _ 2)
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (p.2 : GL (Fin n) A),
      Matrix.GeneralLinearGroup.scalar_commute q.1, mul_assoc]

variable {A}

/-- The matrix of `scalarMulPoints (c, h)` is `c • h`. -/
@[simp]
theorem coe_scalarMulPoints_fst (p : Aˣ × ConstantForm.pointsSubgroup (C.map (algebraMap R A))) :
    (scalarMulPoints R n C A p : GL (Fin n) A × Aˣ).1 =
      Matrix.GeneralLinearGroup.scalar (Fin n) p.1 * p.2 := by
  unfold scalarMulPoints
  rfl

/-- The unit of `scalarMulPoints (c, h)` is `c²`. -/
@[simp]
theorem coe_scalarMulPoints_snd (p : Aˣ × ConstantForm.pointsSubgroup (C.map (algebraMap R A))) :
    (scalarMulPoints R n C A p : GL (Fin n) A × Aˣ).2 = p.1 ^ 2 := by
  unfold scalarMulPoints
  rfl

/-- **Multiplication by scalars squares the multiplier**: the multiplier of
`scalarMulPoints (c, h)` is `c²`. -/
theorem multiplierPoints_scalarMulPoints
    (p : Aˣ × ConstantForm.pointsSubgroup (C.map (algebraMap R A))) :
    multiplierPoints R n C A (scalarMulPoints R n C A p) = p.1 ^ 2 := by
  rw [multiplierPoints_apply, coe_scalarMulPoints_snd]

/-- **The kernel of multiplication by scalars is the antidiagonal `μ₂`**: the pair `(c, h)` is
sent to the identity exactly when `c² = 1` and `h` is the scalar matrix of `c = c⁻¹`. -/
theorem mem_ker_scalarMulPoints_iff
    (p : Aˣ × ConstantForm.pointsSubgroup (C.map (algebraMap R A))) :
    p ∈ (scalarMulPoints R n C A).ker ↔
      p.1 ^ 2 = 1 ∧ (p.2 : GL (Fin n) A) = Matrix.GeneralLinearGroup.scalar (Fin n) p.1 := by
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, Prod.ext_iff, coe_scalarMulPoints_fst,
    coe_scalarMulPoints_snd, OneMemClass.coe_one, Prod.fst_one, Prod.snd_one]
  rw [and_comm]
  refine and_congr_right fun hc ↦ ?_
  -- The scalar matrix of a square root of `1` is its own inverse.
  have hs : Matrix.GeneralLinearGroup.scalar (Fin n) p.1 *
      Matrix.GeneralLinearGroup.scalar (Fin n) p.1 = 1 := by
    rw [← map_mul, ← sq, hc, map_one]
  rw [← hs, mul_right_inj]

/-- A pair `(c, h)` is determined by its unit `c` and its image `(c • h, c²)`. -/
theorem eq_of_fst_eq_of_scalarMulPoints_eq
    {p q : Aˣ × ConstantForm.pointsSubgroup (C.map (algebraMap R A))} (h₁ : p.1 = q.1)
    (h : scalarMulPoints R n C A p = scalarMulPoints R n C A q) : p = q := by
  refine Prod.ext h₁ (Subtype.ext ?_)
  have hfst := congrArg (fun x : pointsSubgroup R n C A ↦ (x : GL (Fin n) A × Aˣ).1) h
  simp only [coe_scalarMulPoints_fst, h₁] at hfst
  exact mul_left_cancel hfst

/-- **Similitudes whose multiplier is a square are scalar multiples of matrices preserving the
form**: if `r²` is the multiplier of the similitude `p`, then `p = (r • h, r²)` for a matrix `h`
preserving `C`, namely `h = r⁻¹ • p`. -/
theorem exists_scalarMulPoints_eq (p : pointsSubgroup R n C A) {r : Aˣ}
    (hr : r ^ 2 = multiplierPoints R n C A p) :
    ∃ h : ConstantForm.pointsSubgroup (C.map (algebraMap R A)),
      scalarMulPoints R n C A (r, h) = p := by
  have hp := (mem_pointsSubgroup_iff R n C _).mp p.property
  rw [multiplierPoints_apply] at hr
  refine ⟨⟨Matrix.GeneralLinearGroup.scalar (Fin n) r⁻¹ * (p : GL (Fin n) A × Aˣ).1, ?_⟩,
    Subtype.ext (Prod.ext ?_ hr)⟩
  · rw [ConstantForm.mem_pointsSubgroup_iff,
      Matrix.GeneralLinearGroup.coe_scalar_mul_mul_mul_transpose, hp, smul_smul, ← hr]
    simp [← mul_pow]
  · rw [coe_scalarMulPoints_fst, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- **The image of multiplication by scalars** consists of the similitudes whose multiplier is a
square. -/
theorem mem_range_scalarMulPoints_iff (p : pointsSubgroup R n C A) :
    p ∈ (scalarMulPoints R n C A).range ↔ IsSquare (multiplierPoints R n C A p) := by
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.1, by rw [multiplierPoints_scalarMulPoints, sq]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨h, hh⟩ := exists_scalarMulPoints_eq R n C p (r := r) (by rw [hr, sq])
    exact ⟨(r, h), hh⟩

/-- Multiplication by scalars is surjective on points exactly when every multiplier is a
square. -/
theorem scalarMulPoints_surjective_iff :
    Function.Surjective (scalarMulPoints R n C A) ↔
      ∀ p : pointsSubgroup R n C A, IsSquare (multiplierPoints R n C A p) := by
  simp_rw [← mem_range_scalarMulPoints_iff, MonoidHom.mem_range]
  rfl

end MatrixPoints

/-! ### The product `𝔾_m × G_C` and its points -/

/-- The coordinate Hopf algebra `R[T;T⁻¹] ⊗[R] O(G_C)` of the product `𝔾_m × G_C` of the
multiplicative group and the group scheme `G_C` of matrices preserving `C`. -/
noncomputable abbrev scalarProductHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R (R[T;T⁻¹] ⊗[R] ConstantForm.coordinateHopfAlgebra R n C)

section Points

variable {A : Type w} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- **The points of `𝔾_m × G_C`**: pairs `(c, h)` of a unit and an invertible matrix preserving
`C`. This is the product-points equivalence followed by the points equivalences of the two
factors. -/
noncomputable def scalarProductPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A) ≃*
      Aˣ × ConstantForm.pointsSubgroup (C.map (algebraMap R A)) :=
  (AffineGroup.Product.pointsMulEquiv (H₁ := R[T;T⁻¹])
    (H₂ := ConstantForm.coordinateHopfAlgebra R n C) (A := A)).trans
    (MulEquiv.prodCongr MultiplicativeGroup.pointsMulEquiv
      ((GeneralLinear.hopfIdealPointsSubgroupMulEquiv n (ConstantForm.definingHopfIdeal R n C)
          (CommAlgCat.of R A)).trans
        (MulEquiv.subgroupCongr
          (ConstantForm.hopfIdealPointsSubgroup_definingHopfIdeal R n C A))))

/-- The unit of a point of `𝔾_m × G_C` is the unit of its restriction to the `𝔾_m` factor. -/
theorem scalarProductPointsMulEquiv_apply_fst
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    (scalarProductPointsMulEquiv R n C A q).1 =
      MultiplicativeGroup.pointsMulEquiv
        (AffineGroup.Product.pointsMulEquiv (H₁ := R[T;T⁻¹])
          (H₂ := ConstantForm.coordinateHopfAlgebra R n C) (A := A) q).1 := by
  rw [scalarProductPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.prodCongr_apply]

/-- The matrix of a point of `𝔾_m × G_C` is the matrix of its restriction to the `G_C` factor,
read in `GLₙ`. -/
theorem coe_scalarProductPointsMulEquiv_snd
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    ((scalarProductPointsMulEquiv R n C A q).2 : GL (Fin n) A) =
      GeneralLinear.pointsMulEquiv n
        (CommHopfAlgCat.quotientPointsHom (GeneralLinear.coordinateHopfAlgebra R n)
          (ConstantForm.definingHopfIdeal R n C) (CommAlgCat.of R A)
          (AffineGroup.Product.pointsMulEquiv (H₁ := R[T;T⁻¹])
            (H₂ := ConstantForm.coordinateHopfAlgebra R n C) (A := A) q).2) := by
  rw [← GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply, scalarProductPointsMulEquiv,
    MulEquiv.trans_apply, MulEquiv.prodCongr_apply, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply]

/-- The points equivalence of `𝔾_m × G_C` is natural in the value algebra, on units. -/
theorem scalarProductPointsMulEquiv_mapValue_fst (phi : A →ₐ[R] B)
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    (scalarProductPointsMulEquiv R n C B
        (AlgHom.mapValue (H := scalarProductHopfAlgebra R n C) phi q)).1 =
      Units.map (phi : A →* B) (scalarProductPointsMulEquiv R n C A q).1 := by
  rw [scalarProductPointsMulEquiv_apply_fst, scalarProductPointsMulEquiv_apply_fst]
  exact (congrArg MultiplicativeGroup.pointsMulEquiv
    (AffineGroup.Product.pointsMulEquiv_mapValue_fst phi q)).trans
      (MultiplicativeGroup.pointsMulEquiv_mapValue phi _)

/-- The points equivalence of `𝔾_m × G_C` is natural in the value algebra, on matrices. -/
theorem coe_scalarProductPointsMulEquiv_mapValue_snd (phi : A →ₐ[R] B)
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    ((scalarProductPointsMulEquiv R n C B
        (AlgHom.mapValue (H := scalarProductHopfAlgebra R n C) phi q)).2 : GL (Fin n) B) =
      Matrix.GeneralLinearGroup.map (phi : A →+* B)
        ((scalarProductPointsMulEquiv R n C A q).2 : GL (Fin n) A) := by
  rw [coe_scalarProductPointsMulEquiv_snd, coe_scalarProductPointsMulEquiv_snd,
    ← GeneralLinear.pointsMulEquiv_mapValue, CommHopfAlgCat.mapValue_quotientPointsHom]
  exact congrArg (fun x ↦ GeneralLinear.pointsMulEquiv n (CommHopfAlgCat.quotientPointsHom
    (GeneralLinear.coordinateHopfAlgebra R n) (ConstantForm.definingHopfIdeal R n C)
    (CommAlgCat.of R B) x)) (AffineGroup.Product.pointsMulEquiv_mapValue_snd phi q)

/-- Multiplication by scalars on points commutes with change of the value algebra. -/
theorem pointsSubgroupMap_scalarMulPoints (phi : A →ₐ[R] B)
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    pointsSubgroupMap R n C phi
        (scalarMulPoints R n C A (scalarProductPointsMulEquiv R n C A q)) =
      scalarMulPoints R n C B (scalarProductPointsMulEquiv R n C B
        (AlgHom.mapValue (H := scalarProductHopfAlgebra R n C) phi q)) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · rw [coe_scalarMulPoints_fst, scalarProductPointsMulEquiv_mapValue_fst,
      coe_scalarProductPointsMulEquiv_mapValue_snd]
    simp [Matrix.GeneralLinearGroup.map_scalar]
  · rw [coe_scalarMulPoints_snd, scalarProductPointsMulEquiv_mapValue_fst]
    simp

end Points

/-! ### The coordinate morphism of multiplication by scalars -/

section CoordinateMap

/-- Multiplication by scalars on the points of `𝔾_m × G_C` with values in a fixed algebra. -/
private noncomputable def scalarMulPointsHom (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C) (CommAlgCat.of R A) :=
  (pointsMulEquiv R n C (A := A)).symm.toMonoidHom.comp
    ((scalarMulPoints R n C A).comp (scalarProductPointsMulEquiv R n C A).toMonoidHom)

/-- Under the points identifications, `scalarMulPointsHom` is `scalarMulPoints`. -/
private theorem pointsMulEquiv_scalarMulPointsHom (A : Type w) [CommRing A] [Algebra R A]
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    pointsMulEquiv R n C (A := A) (scalarMulPointsHom R n C A q) =
      scalarMulPoints R n C A (scalarProductPointsMulEquiv R n C A q) :=
  (pointsMulEquiv R n C (A := A)).apply_symm_apply _

/-- Multiplication by scalars on Hopf-algebra points commutes with change of the value algebra. -/
private theorem mapValue_scalarMulPointsHom {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (phi : A →ₐ[R] B)
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R n C) phi (scalarMulPointsHom R n C A q) =
      scalarMulPointsHom R n C B
        (AlgHom.mapValue (H := scalarProductHopfAlgebra R n C) phi q) := by
  apply (pointsMulEquiv R n C (A := B)).injective
  rw [pointsMulEquiv_mapValue, pointsMulEquiv_scalarMulPointsHom,
    pointsMulEquiv_scalarMulPointsHom, pointsSubgroupMap_scalarMulPoints]

/-- Multiplication by scalars, naturally on the functor of points of `𝔾_m × G_C`. -/
private noncomputable def scalarMulPointsMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := scalarProductHopfAlgebra R n C) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n C) where
  app A := GrpCat.ofHom (scalarMulPointsHom R n C A)
  naturality {A B} f := by
    ext q
    -- Evaluate categorical composition before rewriting the functor's action on points.
    change scalarMulPointsHom R n C B ((HopfAlgebra.pointsFunctor.map f) q) =
      (HopfAlgebra.pointsFunctor.map f) (scalarMulPointsHom R n C A q)
    exact (congrArg (scalarMulPointsHom R n C B)
      (HopfAlgebra.pointsFunctor_map_eq_mapValue f q)).trans
      ((mapValue_scalarMulPointsHom R n C f.hom q).symm.trans
        (HopfAlgebra.pointsFunctor_map_eq_mapValue f (scalarMulPointsHom R n C A q)).symm)

/-- **Multiplication by scalars, in coordinates.** The morphism of coordinate Hopf algebras
`O(GSim(C)) ⟶ O(𝔾_m × G_C)` of the homomorphism `𝔾_m × G_C → GSim(C)`, `(c, h) ↦ (c • h, c²)`,
from the product of the scalars and the group scheme of matrices preserving `C` to the group
scheme of similitudes of `C`. -/
noncomputable def scalarMulMap : coordinateHopfAlgebra R n C ⟶ scalarProductHopfAlgebra R n C :=
  CommHopfAlgCat.homOfPointsMap (scalarMulPointsMap R n C)

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **Precomposing a point of `𝔾_m × G_C` with the coordinate morphism multiplies its matrix by
its scalar**: the point `(c, h)` goes to the similitude `(c • h, c²)`, over a value algebra in any
universe. -/
theorem pointsMulEquiv_toConv_comp_scalarMulMap
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    pointsMulEquiv R n C (A := A)
        (toConv (q.ofConv.comp ((scalarMulMap R n C).hom :
          coordinateHopfAlgebra R n C →ₐ[R] scalarProductHopfAlgebra R n C))) =
      scalarMulPoints R n C A (scalarProductPointsMulEquiv R n C A q) := by
  -- Every point is the image of the universal point `AlgHom.id` under its own value map, so the
  -- formula follows from the natural transformation at the universal point.
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app (scalarMulPointsMap R n C)
    (CommAlgCat.of R A) q
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  -- The component of `scalarMulPointsMap` is `GrpCat.ofHom (scalarMulPointsHom R n C _)`. The
  -- lemma `GrpCat.ofHom_apply` is given as a term: neither `rw` nor `simp` finds its left-hand
  -- side, because the goal spells the source and target groups as
  -- `HopfAlgebra.pointsFunctor.obj _` rather than as `GrpCat.of _`.
  have happ : (scalarMulPointsMap R n C).app
      (CommAlgCat.of R (scalarProductHopfAlgebra R n C))
      (toConv (AlgHom.id R (scalarProductHopfAlgebra R n C))) =
      scalarMulPointsHom R n C (scalarProductHopfAlgebra R n C)
        (toConv (AlgHom.id R (scalarProductHopfAlgebra R n C))) :=
    GrpCat.ofHom_apply (scalarMulPointsHom R n C (scalarProductHopfAlgebra R n C)) _
  rw [scalarMulMap, h, happ, mapValue_scalarMulPointsHom, pointsMulEquiv_scalarMulPointsHom]
  simp

end CoordinateMap

/-! ### The scalar coordinate and the multiplier -/

section ScalarCoord

/-- The scalar coordinate `c = T ⊗ 1` of `𝔾_m × G_C`. -/
noncomputable def scalarCoord : scalarProductHopfAlgebra R n C :=
  LaurentPolynomial.T 1 ⊗ₜ 1

/-- The scalar coordinate is `T ⊗ 1`. -/
theorem scalarCoord_def : scalarCoord R n C = LaurentPolynomial.T 1 ⊗ₜ 1 := by
  rw [scalarCoord]

variable {A : Type w} [CommRing A] [Algebra R A]

/-- The unit of a point of `𝔾_m × G_C` is its value on the scalar coordinate. -/
@[simp]
theorem coe_scalarProductPointsMulEquiv_fst
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    ((scalarProductPointsMulEquiv R n C A q).1 : A) = q.ofConv (scalarCoord R n C) := by
  rw [scalarProductPointsMulEquiv_apply_fst]
  simp [scalarCoord_def]

/-- **Multiplication by scalars squares the multiplier, in coordinates**: the coordinate morphism
sends the multiplier coordinate `ν` of `GSim(C)` to the square `c²` of the scalar coordinate. -/
@[simp]
theorem scalarMulMap_multiplierCoordinateMap_T :
    (scalarMulMap R n C).hom ((multiplierCoordinateMap R n C).hom (LaurentPolynomial.T 1)) =
      scalarCoord R n C ^ 2 := by
  -- Read off the multiplier of the image of the universal point of `𝔾_m × G_C`.
  have h := multiplierPoints_pointsMulEquiv R n C (A := scalarProductHopfAlgebra R n C)
    (toConv ((toConv (AlgHom.id R (scalarProductHopfAlgebra R n C))).ofConv.comp
      ((scalarMulMap R n C).hom :
        coordinateHopfAlgebra R n C →ₐ[R] scalarProductHopfAlgebra R n C)))
  rw [pointsMulEquiv_toConv_comp_scalarMulMap, multiplierPoints_scalarMulPoints,
    Units.val_pow_eq_pow_val, coe_scalarProductPointsMulEquiv_fst] at h
  simpa [ofConv_toConv] using h.symm

end ScalarCoord

/-! ### The double cover -/

section DoubleCover

open Polynomial in
/-- The polynomial `X² - ν` over the coordinate Hopf algebra of `GSim(C)`, for `ν` the multiplier
coordinate: the scalar coordinate of `𝔾_m × G_C` is a root of it. -/
noncomputable def sqrtMultiplierPolynomial : (coordinateHopfAlgebra R n C)[X] :=
  X ^ 2 - Polynomial.C ((multiplierCoordinateMap R n C).hom (LaurentPolynomial.T 1))

open Polynomial in
/-- The polynomial `sqrtMultiplierPolynomial` is `X² - ν`, for `ν` the multiplier coordinate. -/
theorem sqrtMultiplierPolynomial_def :
    sqrtMultiplierPolynomial R n C =
      X ^ 2 - Polynomial.C ((multiplierCoordinateMap R n C).hom (LaurentPolynomial.T 1)) := by
  rw [sqrtMultiplierPolynomial]

/-- The polynomial `X² - ν` is monic. -/
theorem monic_sqrtMultiplierPolynomial : (sqrtMultiplierPolynomial R n C).Monic :=
  Polynomial.monic_X_pow_sub_C _ two_ne_zero

/-- The polynomial `X² - ν` has degree two. -/
theorem natDegree_sqrtMultiplierPolynomial [Nontrivial (coordinateHopfAlgebra R n C)] :
    (sqrtMultiplierPolynomial R n C).natDegree = 2 := by
  rw [sqrtMultiplierPolynomial_def, Polynomial.natDegree_X_pow_sub_C]

/-- The scalar coordinate is a root of `X² - ν`, through the coordinate morphism. -/
private theorem eval₂_scalarCoord_sqrtMultiplierPolynomial :
    (sqrtMultiplierPolynomial R n C).eval₂
      ((scalarMulMap R n C).hom : coordinateHopfAlgebra R n C →ₐ[R] scalarProductHopfAlgebra R n C)
      (scalarCoord R n C) = 0 := by
  rw [sqrtMultiplierPolynomial_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_C]
  exact sub_eq_zero.mpr (scalarMulMap_multiplierCoordinateMap_T R n C).symm

/-- **Adjoining a square root of the multiplier.** The algebra homomorphism
`O(GSim(C))[X]/(X² - ν) → O(𝔾_m × G_C)` extending the coordinate morphism of multiplication by
scalars and sending the adjoined root to the scalar coordinate. -/
noncomputable def adjoinSqrtMultiplierHom :
    AdjoinRoot (sqrtMultiplierPolynomial R n C) →ₐ[R] scalarProductHopfAlgebra R n C :=
  AdjoinRoot.liftAlgHom _
    ((scalarMulMap R n C).hom : coordinateHopfAlgebra R n C →ₐ[R] scalarProductHopfAlgebra R n C)
    (scalarCoord R n C) (eval₂_scalarCoord_sqrtMultiplierPolynomial R n C)

/-- The homomorphism from the adjoined square root restricts to the coordinate morphism of
multiplication by scalars. -/
@[simp]
theorem adjoinSqrtMultiplierHom_of (x : coordinateHopfAlgebra R n C) :
    adjoinSqrtMultiplierHom R n C (AdjoinRoot.of _ x) = (scalarMulMap R n C).hom x := by
  rw [adjoinSqrtMultiplierHom]
  exact AdjoinRoot.liftAlgHom_of _ _ _ _ x

/-- The homomorphism from the adjoined square root sends the root to the scalar coordinate. -/
@[simp]
theorem adjoinSqrtMultiplierHom_root :
    adjoinSqrtMultiplierHom R n C (AdjoinRoot.root _) = scalarCoord R n C := by
  rw [adjoinSqrtMultiplierHom]
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- The coordinate morphism of multiplication by scalars factors through the adjoined square
root. -/
theorem adjoinSqrtMultiplierHom_comp_toAlgHom :
    (adjoinSqrtMultiplierHom R n C).comp
        (IsScalarTower.toAlgHom R (coordinateHopfAlgebra R n C)
          (AdjoinRoot (sqrtMultiplierPolynomial R n C))) =
      ((scalarMulMap R n C).hom :
        coordinateHopfAlgebra R n C →ₐ[R] scalarProductHopfAlgebra R n C) :=
  AlgHom.ext fun x ↦ adjoinSqrtMultiplierHom_of R n C x

/-- The universal point of `GSim(C)` lifts to `𝔾_m × G_C` once a square root of its multiplier is
adjoined: there is a point of `𝔾_m × G_C` over `O(GSim(C))[X]/(X² - ν)` with scalar the adjoined
root whose image in `GSim(C)` is the universal point. -/
private theorem exists_lift_adjoinRoot :
    ∃ z : scalarProductHopfAlgebra R n C →ₐ[R] AdjoinRoot (sqrtMultiplierPolynomial R n C),
      z.comp ((scalarMulMap R n C).hom :
          coordinateHopfAlgebra R n C →ₐ[R] scalarProductHopfAlgebra R n C) =
        IsScalarTower.toAlgHom R (coordinateHopfAlgebra R n C)
          (AdjoinRoot (sqrtMultiplierPolynomial R n C)) ∧
      z (scalarCoord R n C) = AdjoinRoot.root (sqrtMultiplierPolynomial R n C) := by
  let B := AdjoinRoot (sqrtMultiplierPolynomial R n C)
  let ι : coordinateHopfAlgebra R n C →ₐ[R] B := IsScalarTower.toAlgHom R _ B
  let σ := pointsMulEquiv R n C (A := B) (toConv ι)
  -- The adjoined root squares to the multiplier of the universal point, so it is a unit.
  have hroot : AdjoinRoot.root (sqrtMultiplierPolynomial R n C) ^ 2 =
      ((multiplierPoints R n C B σ : Bˣ) : B) := by
    have h := AdjoinRoot.eval₂_root (sqrtMultiplierPolynomial R n C)
    rw [sqrtMultiplierPolynomial_def, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, sub_eq_zero] at h
    rw [multiplierPoints_pointsMulEquiv, ofConv_toConv]
    exact h
  have hunit : IsUnit (AdjoinRoot.root (sqrtMultiplierPolynomial R n C)) :=
    (isUnit_pow_iff two_ne_zero).1 (hroot ▸ Units.isUnit _)
  obtain ⟨h₀, hh⟩ := exists_scalarMulPoints_eq R n C σ (r := hunit.unit)
    (Units.ext (by rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hroot]))
  refine ⟨((scalarProductPointsMulEquiv R n C B).symm (hunit.unit, h₀)).ofConv, ?_, ?_⟩
  · apply toConv_injective
    apply (pointsMulEquiv R n C (A := B)).injective
    rw [pointsMulEquiv_toConv_comp_scalarMulMap, MulEquiv.apply_symm_apply, hh]
  · rw [← coe_scalarProductPointsMulEquiv_fst, MulEquiv.apply_symm_apply, IsUnit.unit_spec]

/-- **`𝔾_m × G_C` is the double cover of `GSim(C)` adjoining a square root of the multiplier.**
The homomorphism `O(GSim(C))[X]/(X² - ν) → O(𝔾_m × G_C)` is bijective. -/
theorem bijective_adjoinSqrtMultiplierHom :
    Function.Bijective (adjoinSqrtMultiplierHom R n C) := by
  obtain ⟨z, hz, hzc⟩ := exists_lift_adjoinRoot R n C
  -- The lift `z` of the universal point is a two-sided inverse.
  have hzw : z.comp (adjoinSqrtMultiplierHom R n C) = AlgHom.id R _ := by
    refine AdjoinRoot.algHom_ext' (AlgHom.ext fun x ↦ ?_) ?_
    · rw [AlgHom.id_comp, AlgHom.comp_apply, AlgHom.comp_apply, AdjoinRoot.coe_ofAlgHom,
        adjoinSqrtMultiplierHom_of]
      exact DFunLike.congr_fun hz x
    · rw [AlgHom.comp_apply, adjoinSqrtMultiplierHom_root, hzc, AlgHom.id_apply]
  have hwz : (adjoinSqrtMultiplierHom R n C).comp z = AlgHom.id R _ := by
    -- A point of `𝔾_m × G_C` is determined by its scalar and its image in `GSim(C)`.
    apply toConv_injective
    apply (scalarProductPointsMulEquiv R n C (scalarProductHopfAlgebra R n C)).injective
    refine eq_of_fst_eq_of_scalarMulPoints_eq R n C (Units.ext ?_) ?_
    · rw [coe_scalarProductPointsMulEquiv_fst, coe_scalarProductPointsMulEquiv_fst]
      simpa [hzc] using adjoinSqrtMultiplierHom_root R n C
    · rw [← pointsMulEquiv_toConv_comp_scalarMulMap, ← pointsMulEquiv_toConv_comp_scalarMulMap]
      simpa [AlgHom.comp_assoc, hz] using adjoinSqrtMultiplierHom_comp_toAlgHom R n C
  exact Function.bijective_iff_has_inverse.mpr
    ⟨z, DFunLike.congr_fun hzw, DFunLike.congr_fun hwz⟩

/-- **The double cover, as an algebra isomorphism**:
`O(GSim(C))[X]/(X² - ν) ≃ O(𝔾_m × G_C)`, sending the adjoined root to the scalar coordinate. -/
noncomputable def adjoinSqrtMultiplierEquiv :
    AdjoinRoot (sqrtMultiplierPolynomial R n C) ≃ₐ[R] scalarProductHopfAlgebra R n C :=
  AlgEquiv.ofBijective (adjoinSqrtMultiplierHom R n C) (bijective_adjoinSqrtMultiplierHom R n C)

/-- The double-cover isomorphism is the homomorphism from the adjoined square root. -/
@[simp]
theorem adjoinSqrtMultiplierEquiv_apply (x : AdjoinRoot (sqrtMultiplierPolynomial R n C)) :
    adjoinSqrtMultiplierEquiv R n C x = adjoinSqrtMultiplierHom R n C x := by
  rw [adjoinSqrtMultiplierEquiv, AlgEquiv.ofBijective_apply]

/-- The inverse of the double-cover isomorphism sends the scalar coordinate to the adjoined
root. -/
@[simp]
theorem adjoinSqrtMultiplierEquiv_symm_scalarCoord :
    (adjoinSqrtMultiplierEquiv R n C).symm (scalarCoord R n C) = AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, adjoinSqrtMultiplierEquiv_apply, adjoinSqrtMultiplierHom_root]

/-- The inverse of the double-cover isomorphism sends the pullback of a coordinate function of
`GSim(C)` along multiplication by scalars back to that function. -/
@[simp]
theorem adjoinSqrtMultiplierEquiv_symm_scalarMulMap (x : coordinateHopfAlgebra R n C) :
    (adjoinSqrtMultiplierEquiv R n C).symm ((scalarMulMap R n C).hom x) =
      AdjoinRoot.of _ x := by
  rw [AlgEquiv.symm_apply_eq, adjoinSqrtMultiplierEquiv_apply, adjoinSqrtMultiplierHom_of]

end DoubleCover

/-! ### Multiplication by scalars is a central isogeny -/

section Isogeny

/-- The ring homomorphism underlying the coordinate morphism of multiplication by scalars is the
inclusion of `O(GSim(C))` into `O(GSim(C))[X]/(X² - ν)` followed by the double-cover
isomorphism. -/
private theorem toRingHom_scalarMulMap :
    (scalarMulMap R n C).hom.toAlgHom.toRingHom =
      (adjoinSqrtMultiplierHom R n C : AdjoinRoot (sqrtMultiplierPolynomial R n C) →+*
        scalarProductHopfAlgebra R n C).comp
        (algebraMap (coordinateHopfAlgebra R n C)
          (AdjoinRoot (sqrtMultiplierPolynomial R n C))) :=
  RingHom.ext fun x ↦ (adjoinSqrtMultiplierHom_of R n C x).symm

/-- **Multiplication by scalars `𝔾_m × G_C → GSim(C)` is finite**: its source is free of rank two
over its target, on the basis `1, c`. -/
theorem finite_scalarMulMap : (scalarMulMap R n C).hom.toAlgHom.Finite := by
  have := (monic_sqrtMultiplierPolynomial R n C).finite_adjoinRoot
  -- Finiteness of an algebra homomorphism is that of its underlying ring homomorphism.
  change (scalarMulMap R n C).hom.toAlgHom.toRingHom.Finite
  rw [toRingHom_scalarMulMap]
  exact (RingHom.Finite.of_surjective _ (bijective_adjoinSqrtMultiplierHom R n C).surjective).comp
    (RingHom.finite_algebraMap.2 inferInstance)

/-- **Multiplication by scalars `𝔾_m × G_C → GSim(C)` is faithfully flat.** -/
theorem faithfullyFlat_scalarMulMap :
    (scalarMulMap R n C).hom.toAlgHom.toRingHom.FaithfullyFlat := by
  rw [toRingHom_scalarMulMap]
  by_cases hP : Subsingleton (coordinateHopfAlgebra R n C)
  · -- Over the zero ring every algebra is zero, and the composite is bijective.
    have : Subsingleton (AdjoinRoot (sqrtMultiplierPolynomial R n C)) :=
      Module.subsingleton (coordinateHopfAlgebra R n C) _
    have : Subsingleton (scalarProductHopfAlgebra R n C) :=
      (bijective_adjoinSqrtMultiplierHom R n C).surjective.subsingleton
    exact .of_bijective ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  have : Nontrivial (coordinateHopfAlgebra R n C) := not_subsingleton_iff_nontrivial.mp hP
  -- A nonzero free module is faithfully flat.
  have := (monic_sqrtMultiplierPolynomial R n C).free_adjoinRoot
  have : Nontrivial (AdjoinRoot (sqrtMultiplierPolynomial R n C)) :=
    (AdjoinRoot.nontrivial_iff_of_monic (monic_sqrtMultiplierPolynomial R n C)).2
      (Polynomial.natDegree_pos_iff_degree_pos.mp
        (by rw [natDegree_sqrtMultiplierPolynomial]; exact two_pos))
  exact RingHom.FaithfullyFlat.stableUnderComposition _ _
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)
    (.of_bijective (bijective_adjoinSqrtMultiplierHom R n C))

/-- **Multiplication by scalars `𝔾_m × G_C → GSim(C)` is of finite presentation.** -/
theorem finitePresentation_scalarMulMap :
    (scalarMulMap R n C).hom.toAlgHom.toRingHom.FinitePresentation := by
  rw [toRingHom_scalarMulMap]
  exact RingHom.FinitePresentation.comp
    (.of_bijective (bijective_adjoinSqrtMultiplierHom R n C))
    (RingHom.finitePresentation_algebraMap.2 inferInstance)

/-- **`𝔾_m × G_C → GSim(C)` is schematically dominant**: its coordinate morphism is injective. -/
theorem injective_scalarMulMap : Function.Injective (scalarMulMap R n C).hom :=
  (faithfullyFlat_scalarMulMap R n C).injective

/-- **The kernel of multiplication by scalars, on points.** A point `(c, h)` of `𝔾_m × G_C` lies
in the scheme-theoretic kernel exactly when `c² = 1` and `h` is the scalar matrix `c`: the kernel
is `μ₂`, embedded antidiagonally (as `c = c⁻¹`). -/
theorem mem_quotientPointsSubgroup_kernelHopfIdeal_scalarMulMap_iff
    {A : Type w} [CommRing A] [Algebra R A]
    (q : HopfAlgebra.points (R := R) (H := scalarProductHopfAlgebra R n C) (CommAlgCat.of R A)) :
    q ∈ CommHopfAlgCat.quotientPointsSubgroup _
        (CommHopfAlgCat.kernelHopfIdeal (scalarMulMap R n C)) (CommAlgCat.of R A) ↔
      (scalarProductPointsMulEquiv R n C A q).1 ^ 2 = 1 ∧
        ((scalarProductPointsMulEquiv R n C A q).2 : GL (Fin n) A) =
          Matrix.GeneralLinearGroup.scalar (Fin n) (scalarProductPointsMulEquiv R n C A q).1 := by
  rw [← CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff, ← mem_ker_scalarMulPoints_iff,
    MonoidHom.mem_ker, ← pointsMulEquiv_toConv_comp_scalarMulMap, MulEquiv.map_eq_one_iff]

/-- **The kernel of `𝔾_m × G_C → GSim(C)` is central**, over every commutative ring: its points
are pairs of a scalar and the corresponding scalar matrix, which commute with everything. -/
theorem isCentral_kernelHopfIdeal_scalarMulMap :
    (CommHopfAlgCat.kernelHopfIdeal (scalarMulMap R n C)).IsCentral := by
  rw [CommHopfAlgCat.isCentral_iff_forall_isCentralPoint]
  intro A g hg
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ χ h
  have hχ := CommHopfAlgCat.mapValue_mem_quotientPointsSubgroup _ _ χ hg
  rw [mem_quotientPointsSubgroup_kernelHopfIdeal_scalarMulMap_iff] at hχ
  apply (scalarProductPointsMulEquiv R n C B).injective
  rw [map_mul, map_mul]
  refine Prod.ext (mul_comm _ _) (Subtype.ext ?_)
  rw [Prod.snd_mul, Prod.snd_mul, Subgroup.coe_mul, Subgroup.coe_mul, hχ.2]
  exact Matrix.GeneralLinearGroup.scalar_commute _ _

variable {R n C} in
/-- A similitude whose matrix is scalar is a central point of `GSim(C)`. -/
theorem isCentralPoint_of_pointsMulEquiv_fst_eq_scalar {A : Type w} [CommRing A] [Algebra R A]
    {g : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C) (CommAlgCat.of R A)}
    {c : Aˣ} (hc : (pointsMulEquiv R n C (A := A) g : GL (Fin n) A × Aˣ).1 =
      Matrix.GeneralLinearGroup.scalar (Fin n) c) :
    HopfAlgebra.IsCentralPoint g := by
  rw [HopfAlgebra.isCentralPoint_def]
  intro B _ _ φ h
  apply (pointsMulEquiv R n C (A := B)).injective
  rw [map_mul, map_mul, pointsMulEquiv_mapValue]
  refine Subtype.ext (Prod.ext ?_ (mul_comm _ _))
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Prod.fst_mul, Prod.fst_mul, coe_pointsSubgroupMap,
    Prod.map_fst, hc, Matrix.GeneralLinearGroup.map_scalar]
  exact Matrix.GeneralLinearGroup.scalar_commute _ _

/-- **`𝔾_m × G_C → GSim(C)` is a central isogeny**, over every commutative ring and for every
constant matrix `C`: it is finite and faithfully flat, being the double cover adjoining a square
root of the multiplier, and its kernel `μ₂` is central. -/
theorem isCentralIsogeny_scalarMulMap :
    CommHopfAlgCat.IsCentralIsogeny (scalarMulMap R n C) :=
  (CommHopfAlgCat.isCentralIsogeny_iff _).mpr ⟨finite_scalarMulMap R n C,
    faithfullyFlat_scalarMulMap R n C, isCentral_kernelHopfIdeal_scalarMulMap R n C⟩

/-- **`GSim(C)` is the fppf quotient `(𝔾_m × G_C)/μ₂`**: over any commutative ring, the comparison
from the fppf quotient of `𝔾_m × G_C` by the kernel of multiplication by scalars to `GSim(C)` is
an isomorphism of group objects in fppf sheaves. -/
instance isIso_kernelFppfQuotientHom_scalarMulMap :
    IsIso (CommHopfAlgCat.kernelFppfQuotientHom (scalarMulMap R n C)) :=
  CommHopfAlgCat.isIso_kernelFppfQuotientHom _ (faithfullyFlat_scalarMulMap R n C)
    (finitePresentation_scalarMulMap R n C)

end Isogeny

end TauCeti.ConstantFormSimilitude
