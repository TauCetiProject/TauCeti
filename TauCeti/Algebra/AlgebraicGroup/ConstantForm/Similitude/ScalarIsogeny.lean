/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Basic
public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude.MultiplierKernel
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Kernel
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Functor
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.KernelCover
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Product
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

This is the case `n = 2` of `TauCeti.MultiplicativeGroup.kernelCover`, for the character `ν` and the
central cocharacter `c ↦ (c • 1, c²)` of `GSim(C)`: the kernel of `ν` is `G_C`, and `ν` takes the
value `c²` at the scalar `c`.

## Main definitions

* `TauCeti.ConstantFormSimilitude.scalarMulPoints`: the homomorphism `(c, h) ↦ (c • h, c²)` on
  points with values in any `R`-algebra.
* `TauCeti.ConstantFormSimilitude.scalarProductHopfAlgebra`: the coordinate Hopf algebra
  `R[T;T⁻¹] ⊗[R] O(G_C)` of `𝔾_m × G_C`, with its points identification
  `scalarProductPointsMulEquiv` and scalar coordinate `scalarCoord`.
* `TauCeti.ConstantFormSimilitude.scalarMap`: the coordinate morphism of the central cocharacter
  `𝔾_m → GSim(C)`, `c ↦ (c • 1, c²)`.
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
* `TauCeti.ConstantFormSimilitude.isCentralPoint_scalarMap`: the scalars are central in `GSim(C)`.
* `TauCeti.ConstantFormSimilitude.isCentralIsogeny_scalarMulMap`: multiplication by scalars is a
  central isogeny.
* `TauCeti.ConstantFormSimilitude.isIso_kernelFppfQuotientHom_scalarMulMap`: `GSim(C)` is the
  fppf quotient of `𝔾_m × G_C` by the kernel.

## References

* M.-A. Knus, A. Merkurjev, M. Rost, J.-P. Tignol, *The Book of Involutions* (1998), Chapter III,
  for similitudes and their multipliers, and Chapter VI for the corresponding group schemes.
* J. S. Milne, *Algebraic Groups* (2017), 2.10, for the group-valued functors cut out of `GLₙ`
  by a constant form, and Chapter 5 for the isomorphism theorems.

The coordinate morphism of the scalars is recovered from its natural action on points through
`TauCeti.CommHopfAlgCat.homOfPoints`, in the way
`TauCeti.GeneralLinear.inverseTransposeCoordinateIso` is recovered from its own.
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

/-! ### The scalars as a central cocharacter -/

section Scalar

/-- The scalars are natural in the value algebra, in the form used by
`CommHopfAlgCat.homOfPoints`. -/
private theorem scalarMulPoints_one_mapValue_eq {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (phi : A →ₐ[R] B)
    (c : HopfAlgebra.points (R := R) (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
      (CommAlgCat.of R A))
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n C) (CommAlgCat.of R A))
    (h : scalarMulPoints R n C A (MultiplicativeGroup.pointsMulEquiv c, 1) =
      pointsMulEquiv R n C (A := A) p) :
    scalarMulPoints R n C B
        (MultiplicativeGroup.pointsMulEquiv (AlgHom.mapValue (H := R[T;T⁻¹]) phi c), 1) =
      pointsMulEquiv R n C (A := B) (AlgHom.mapValue (H := coordinateHopfAlgebra R n C) phi p) := by
  rw [pointsMulEquiv_mapValue, ← h, MultiplicativeGroup.pointsMulEquiv_mapValue]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · simp [coe_pointsSubgroupMap, Matrix.GeneralLinearGroup.map_scalar]
  · simp [coe_pointsSubgroupMap]

/-- **The scalars `𝔾_m → GSim(C)`, in coordinates**: the coordinate morphism of
`c ↦ (c • 1, c²)`. -/
noncomputable def scalarMap : coordinateHopfAlgebra R n C ⟶ _root_.CommHopfAlgCat.of R R[T;T⁻¹] :=
  CommHopfAlgCat.homOfPoints (fun A ↦ pointsSubgroup R n C A)
    (fun A ↦ ((scalarMulPoints R n C A).comp ((MonoidHom.inl _ _).comp
      (MultiplicativeGroup.pointsMulEquiv (R := R) (A := A)).toMonoidHom)).toMulHom)
    (fun A ↦ pointsMulEquiv R n C (A := A))
    fun f ↦ scalarMulPoints_one_mapValue_eq R n C f.hom

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **The scalars on points** with values in an `R`-algebra in any universe: the unit `c` goes to
the similitude `(c • 1, c²)`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem pointsMulEquiv_mapDomain_scalarMap (c : WithConv (R[T;T⁻¹] →ₐ[R] A)) :
    pointsMulEquiv R n C (A := A) (BialgHom.mapDomain (scalarMap R n C).hom c) =
      scalarMulPoints R n C A (MultiplicativeGroup.pointsMulEquiv c, 1) := by
  rw [BialgHom.mapDomain_apply]
  unfold scalarMap
  exact CommHopfAlgCat.apply_comp_homOfPoints (H := _root_.CommHopfAlgCat.of R R[T;T⁻¹])
    (A := CommAlgCat.of R A) _ _ _ (fun f ↦ scalarMulPoints_one_mapValue_eq R n C f.hom)
    (fun c ↦ scalarMulPoints R n C A (MultiplicativeGroup.pointsMulEquiv c, 1))
    (pointsMulEquiv R n C (A := A)) (fun _ φ ↦ scalarMulPoints_one_mapValue_eq R n C φ) c

/-- **The multiplier of the scalar `c` is `c²`**, in coordinates. -/
@[simp]
theorem scalarMap_multiplierCoordinateMap_T :
    (scalarMap R n C).hom ((multiplierCoordinateMap R n C).hom (LaurentPolynomial.T 1)) =
      (LaurentPolynomial.T (2 : ℕ) : R[T;T⁻¹]) :=
  MultiplicativeGroup.apply_apply_T_of_mapDomain_pointsHom_eq_pow _ _ fun A _ _ c ↦ by
    obtain ⟨c, rfl⟩ := (MultiplicativeGroup.pointsMulEquiv (R := R)).surjective c
    rw [MulEquiv.eq_symm_apply, Cocharacter.pointsHom_pointsMulEquiv, Units.ext_iff,
      ← MultiplicativeGroup.ofConv_T_one, BialgHom.mapDomain_apply_apply,
      ← multiplierPoints_pointsMulEquiv, pointsMulEquiv_mapDomain_scalarMap,
      multiplierPoints_scalarMulPoints]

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

/-- **The scalars are central in `GSim(C)`.** -/
theorem isCentralPoint_scalarMap :
    HopfAlgebra.IsCentralPoint (toConv (scalarMap R n C).hom.toAlgHom) := by
  have h := congrArg (fun p : pointsSubgroup R n C R[T;T⁻¹] ↦
      (p : GL (Fin n) R[T;T⁻¹] × R[T;T⁻¹]ˣ).1)
    (pointsMulEquiv_mapDomain_scalarMap R n C (toConv (AlgHom.id R R[T;T⁻¹])))
  rw [coe_scalarMulPoints_fst, OneMemClass.coe_one, mul_one, BialgHom.mapDomain_apply,
    ofConv_toConv, AlgHom.id_comp] at h
  exact isCentralPoint_of_pointsMulEquiv_fst_eq_scalar h

end Scalar

/-! ### The coordinate morphism of multiplication by scalars -/

section CoordinateMap

/-- **Multiplication by scalars, in coordinates.** The morphism of coordinate Hopf algebras
`O(GSim(C)) ⟶ O(𝔾_m × G_C)` of the homomorphism `𝔾_m × G_C → GSim(C)`, `(c, h) ↦ (c • h, c²)`,
from the product of the scalars and the group scheme of matrices preserving `C` to the group
scheme of similitudes of `C`. -/
noncomputable def scalarMulMap : coordinateHopfAlgebra R n C ⟶ scalarProductHopfAlgebra R n C :=
  CommHopfAlgCat.noncommCoprod (scalarMap R n C) (kernelInclusionCoordinateMap R n C)
    (isCentralPoint_scalarMap R n C)

/-- Multiplication by scalars is the product of the scalars and the inclusion of `G_C`. -/
theorem scalarMulMap_def :
    scalarMulMap R n C = CommHopfAlgCat.noncommCoprod (scalarMap R n C)
      (kernelInclusionCoordinateMap R n C) (isCentralPoint_scalarMap R n C) :=
  (rfl)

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
  rw [← BialgHom.mapDomain_apply, scalarMulMap_def, CommHopfAlgCat.mapDomain_noncommCoprod, map_mul,
    pointsMulEquiv_mapDomain_scalarMap]
  refine Subtype.ext (Prod.ext ?_ ?_)
  · rw [Subgroup.coe_mul, Prod.fst_mul, coe_scalarMulPoints_fst, coe_scalarMulPoints_fst,
      coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap, OneMemClass.coe_one, mul_one,
      scalarProductPointsMulEquiv_apply_fst, coe_scalarProductPointsMulEquiv_snd,
      GeneralLinear.coe_hopfIdealPointsSubgroupMulEquiv_apply]
  · rw [Subgroup.coe_mul, Prod.snd_mul, coe_scalarMulPoints_snd, coe_scalarMulPoints_snd,
      coe_pointsMulEquiv_mapDomain_kernelInclusionCoordinateMap, mul_one,
      scalarProductPointsMulEquiv_apply_fst]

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
  rw [scalarProductPointsMulEquiv_apply_fst, scalarCoord_def,
    MultiplicativeGroup.val_pointsMulEquiv_fst_pointsMulEquiv]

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

/-- The identification of the kernel of the multiplier with `G_C`, for the kernel cut out by
`CommHopfAlgCat.kernelHopfIdeal`. -/
private noncomputable def kernelIso :
    _root_.CommHopfAlgCat.quotient (coordinateHopfAlgebra R n C)
        (CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C)) ≅
      ConstantForm.coordinateHopfAlgebra R n C :=
  eqToIso (congrArg (_root_.CommHopfAlgCat.quotient _)
      (multiplierKernelHopfIdeal_def R n C).symm) ≪≫
    (multiplierKernelCoordinateIso R n C).symm

private theorem mkQuotient_comp_kernelIso_hom :
    _root_.CommHopfAlgCat.mkQuotient (coordinateHopfAlgebra R n C)
        (CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C)) ≫ (kernelIso R n C).hom =
      kernelInclusionCoordinateMap R n C := by
  rw [kernelIso, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, ← Category.assoc,
    CommHopfAlgCat.mkQuotient_comp_eqToHom (multiplierKernelHopfIdeal_def R n C),
    kernelInclusionCoordinateMap_def]

/-- The isomorphism `O(𝔾_m × ker ν) ≅ O(𝔾_m × G_C)` induced by the identification of `G_C` with
the kernel of the multiplier. -/
private noncomputable def kernelProductIso :
    _root_.CommHopfAlgCat.of R (R[T;T⁻¹] ⊗[R] _root_.CommHopfAlgCat.quotient
        (coordinateHopfAlgebra R n C)
        (CommHopfAlgCat.kernelHopfIdeal (multiplierCoordinateMap R n C))) ≅
      scalarProductHopfAlgebra R n C :=
  _root_.CommHopfAlgCat.tensorProductCongr (Iso.refl (_root_.CommHopfAlgCat.of R R[T;T⁻¹]))
    (kernelIso R n C)

private theorem bijective_kernelProductIso_hom :
    Function.Bijective (kernelProductIso R n C).hom.hom.toAlgHom :=
  ConcreteCategory.bijective_of_isIso (kernelProductIso R n C).hom

/-- Multiplication by scalars is the cover of `GSim(C)` by `𝔾_m × ker ν` attached to the multiplier
and the scalars. -/
private theorem kernelCover_comp_kernelProductIso_hom :
    MultiplicativeGroup.kernelCover (multiplierCoordinateMap R n C) (scalarMap R n C)
        (isCentralPoint_scalarMap R n C) ≫ (kernelProductIso R n C).hom = scalarMulMap R n C := by
  rw [MultiplicativeGroup.kernelCover_def, kernelProductIso,
    CommHopfAlgCat.noncommCoprod_comp_tensorProductCongr_refl_hom,
    mkQuotient_comp_kernelIso_hom, scalarMulMap_def]

open Polynomial in
/-- **`𝔾_m × G_C` is the double cover of `GSim(C)` adjoining a square root of the multiplier**:
`O(GSim(C))[X]/(X² - ν) ≃ O(𝔾_m × G_C)`, sending the adjoined root to the scalar coordinate. -/
noncomputable def adjoinSqrtMultiplierEquiv :
    AdjoinRoot (X ^ 2 - Polynomial.C ((multiplierCoordinateMap R n C).hom (LaurentPolynomial.T 1)) :
      (coordinateHopfAlgebra R n C)[X]) ≃ₐ[R] scalarProductHopfAlgebra R n C :=
  (MultiplicativeGroup.kernelCoverEquiv (multiplierCoordinateMap R n C) (scalarMap R n C)
    (scalarMap_multiplierCoordinateMap_T R n C) (isCentralPoint_scalarMap R n C) two_ne_zero).trans
    (AlgEquiv.ofBijective _ (bijective_kernelProductIso_hom R n C))

/-- On `O(GSim(C))`, the double-cover isomorphism is the coordinate morphism of multiplication by
scalars. -/
@[simp]
theorem adjoinSqrtMultiplierEquiv_of (x : coordinateHopfAlgebra R n C) :
    adjoinSqrtMultiplierEquiv R n C (AdjoinRoot.of _ x) = (scalarMulMap R n C).hom x := by
  rw [adjoinSqrtMultiplierEquiv, AlgEquiv.trans_apply, MultiplicativeGroup.kernelCoverEquiv_of,
    ← kernelCover_comp_kernelProductIso_hom]
  exact AlgEquiv.ofBijective_apply _ _ _

/-- The double-cover isomorphism sends the adjoined root to the scalar coordinate. -/
@[simp]
theorem adjoinSqrtMultiplierEquiv_root :
    adjoinSqrtMultiplierEquiv R n C (AdjoinRoot.root _) = scalarCoord R n C := by
  rw [adjoinSqrtMultiplierEquiv, AlgEquiv.trans_apply, MultiplicativeGroup.kernelCoverEquiv_root,
    AlgEquiv.ofBijective_apply, scalarCoord_def, kernelProductIso, BialgHom.coe_toAlgHom,
    _root_.CommHopfAlgCat.tensorProductCongr_hom_hom, Bialgebra.TensorProduct.map_tmul, map_one,
    Iso.refl_hom, CommHopfAlgCat.hom_id_eq_bialgHom_id, BialgHom.id_apply]

/-- The inverse of the double-cover isomorphism sends the scalar coordinate to the adjoined
root. -/
@[simp]
theorem adjoinSqrtMultiplierEquiv_symm_scalarCoord :
    (adjoinSqrtMultiplierEquiv R n C).symm (scalarCoord R n C) = AdjoinRoot.root _ := by
  rw [AlgEquiv.symm_apply_eq, adjoinSqrtMultiplierEquiv_root]

/-- The inverse of the double-cover isomorphism sends the pullback of a coordinate function of
`GSim(C)` along multiplication by scalars back to that function. -/
@[simp]
theorem adjoinSqrtMultiplierEquiv_symm_scalarMulMap (x : coordinateHopfAlgebra R n C) :
    (adjoinSqrtMultiplierEquiv R n C).symm ((scalarMulMap R n C).hom x) =
      AdjoinRoot.of _ x := by
  rw [AlgEquiv.symm_apply_eq, adjoinSqrtMultiplierEquiv_of]

end DoubleCover

/-! ### Multiplication by scalars is a central isogeny -/

section Isogeny

/-- Multiplication by scalars `𝔾_m × G_C → GSim(C)` is an isogeny. -/
private theorem isIsogeny_scalarMulMap : CommHopfAlgCat.IsIsogeny (scalarMulMap R n C) := by
  rw [← kernelCover_comp_kernelProductIso_hom]
  exact (MultiplicativeGroup.isCentralIsogeny_kernelCover _ _
    (scalarMap_multiplierCoordinateMap_T R n C) _ two_ne_zero).isIsogeny.comp
      (CommHopfAlgCat.isIsogeny_of_isIso _)

/-- **Multiplication by scalars `𝔾_m × G_C → GSim(C)` is finite**: its source is free of rank two
over its target, on the basis `1, c`. -/
theorem finite_scalarMulMap : (scalarMulMap R n C).hom.toAlgHom.Finite :=
  (isIsogeny_scalarMulMap R n C).finite

/-- **Multiplication by scalars `𝔾_m × G_C → GSim(C)` is faithfully flat.** -/
theorem faithfullyFlat_scalarMulMap :
    (scalarMulMap R n C).hom.toAlgHom.toRingHom.FaithfullyFlat :=
  (isIsogeny_scalarMulMap R n C).faithfullyFlat

/-- **Multiplication by scalars `𝔾_m × G_C → GSim(C)` is of finite presentation.** -/
theorem finitePresentation_scalarMulMap :
    (scalarMulMap R n C).hom.toAlgHom.toRingHom.FinitePresentation := by
  rw [← kernelCover_comp_kernelProductIso_hom, _root_.CommHopfAlgCat.hom_comp]
  exact RingHom.FinitePresentation.comp (.of_bijective (bijective_kernelProductIso_hom R n C))
    (MultiplicativeGroup.finitePresentation_kernelCover _ _
      (scalarMap_multiplierCoordinateMap_T R n C) _ two_ne_zero)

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
  rw [scalarMulMap_def]
  exact CommHopfAlgCat.isCentral_kernelHopfIdeal_noncommCoprod _ _ _
    (kernelInclusionCoordinateMap_surjective R n C)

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
