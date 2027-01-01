/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralSpin.Scalar.Spin

/-!
# `GSpin(q)` as the quotient of `𝔾_m × Spin(q)` by `μ₂`

Let `q` be a nondegenerate quadratic form on `R^n`, over any commutative ring `R`. The scalars are
central in `GSpin(q)`, so `(c, s) ↦ c s` is a homomorphism `𝔾_m × Spin(q) → GSpin(q)`. The Clifford
norm of `c s` is `c²`. So an element `g` of `GSpin(q)` is of the form `c s` exactly when its norm is
a square, and `𝔾_m × Spin(q)` is the double cover of `GSpin(q)` which adjoins a square root of the
norm. This file proves that multiplication is a central isogeny and that there is a short exact
sequence of group schemes

```text
1 → μ₂ → 𝔾_m × Spin(q) → GSpin(q) → 1,
```

with `μ₂` embedded antidiagonally, `ζ ↦ (ζ⁻¹, ζ)`. Equivalently, `GSpin(q)` is the quotient
`(𝔾_m × Spin(q)) / μ₂` for the fppf topology. There is no assumption on `2` or on the rank. On
points with values in `R` the map need not be surjective: its image consists of the elements whose
norm is a square.

## Main declarations

* `TauCeti.GeneralSpin.scalarMulMap`, `TauCeti.GeneralSpin.scalarMul`: the coordinate morphism and
  the morphism of group schemes `𝔾_m × Spin(q) ⟶ GSpin(q)`.
* `TauCeti.GeneralSpin.coe_pointsMulEquiv_mapDomain_scalarMulMap`: on points it is `(c, s) ↦ c s`.
* `TauCeti.GeneralSpin.specialCliffordGroupNorm_mapDomain_scalarMulMap` and
  `TauCeti.GeneralSpin.scalarMulMap_normMap_T`: the norm of `c s` is `c²`, on points and in
  coordinates.
* `TauCeti.GeneralSpin.exists_mapDomain_scalarMulMap_eq_iff`: its image on points.
* `TauCeti.GeneralSpin.adjoinSqrtNormEquiv`: the isomorphism
  `O(GSpin(q))[X]/(X² - ν) ≃ O(𝔾_m × Spin(q))`.
* `TauCeti.GeneralSpin.isCentralIsogeny_scalarMulMap`: multiplication is a central isogeny.
* `TauCeti.GeneralSpin.isShortExact_scalarMulMap`: the short exact sequence.
* `TauCeti.GeneralSpin.isIso_kernelFppfQuotientHom_scalarMulMap`: `GSpin(q)` is the fppf quotient of
  `𝔾_m × Spin(q)` by the kernel of multiplication.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, §C.4, for the spin group, the special Clifford
  group and the spinor norm.
-/

public section

open CategoryTheory CliffordAlgebra TensorProduct WithConv
open QuadraticForm (baseChangeForm IsDiscrNondegenerate)
open scoped LaurentPolynomial

namespace TauCeti.GeneralSpin

universe u w

variable {R : Type u} [CommRing R] {n N : ℕ} {q : QuadraticForm R (Fin n → R)}
  (hq : IsDiscrNondegenerate q) (b : Module.Basis (Fin N) R (CliffordAlgebra q))

/-- The coordinate Hopf algebra `R[T;T⁻¹] ⊗[R] O(Spin(q))` of `𝔾_m × Spin(q)`. -/
noncomputable abbrev scalarProductHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R (R[T;T⁻¹] ⊗[R] spinCoordinateHopfAlgebra hq b)

/-- **The coordinate morphism `O(GSpin(q)) ⟶ O(𝔾_m × Spin(q))`** of multiplication. -/
noncomputable def scalarMulMap : coordinateHopfAlgebra b ⟶ scalarProductHopfAlgebra hq b :=
  MultiplicativeGroup.kernelCover (normMap hq b) (scalarMap b) (isCentralPoint_scalarMap b)

/-- The coordinate morphism of multiplication is that of a character and a central cocharacter, for
the Clifford norm and the scalars. -/
theorem scalarMulMap_def :
    scalarMulMap hq b =
      MultiplicativeGroup.kernelCover (normMap hq b) (scalarMap b) (isCentralPoint_scalarMap b) :=
  (rfl)

/-- **Multiplication `𝔾_m × Spin(q) ⟶ GSpin(q)`, `(c, s) ↦ c s`**, a morphism of group schemes over
`R`. -/
noncomputable def scalarMul :
    (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (Opposite.op (scalarProductHopfAlgebra hq b)) ⟶ groupScheme b :=
  (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (scalarMulMap hq b).op

/-- Multiplication is the image under `hopfSpec` of its coordinate morphism. -/
theorem scalarMul_def :
    scalarMul hq b =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).map (scalarMulMap hq b).op :=
  (rfl)

section Points

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **Multiplication on points** with values in an `R`-algebra in any universe: the pair `(c, s)` of
a unit of `A` and an element of `Spin(q_A)` goes to the product `c s` in `C(q_A)`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem coe_pointsMulEquiv_mapDomain_scalarMulMap
    (x : WithConv (R[T;T⁻¹] ⊗[R] spinCoordinateHopfAlgebra hq b →ₐ[R] A)) :
    (pointsMulEquiv b A (BialgHom.mapDomain (scalarMulMap hq b).hom x) :
        (CliffordAlgebra (baseChangeForm q A))ˣ) =
      Units.map (algebraMap A (CliffordAlgebra (baseChangeForm q A)) :
          A →* CliffordAlgebra (baseChangeForm q A))
          (MultiplicativeGroup.pointsMulEquiv (AffineGroup.Product.pointsMulEquiv x).1) *
        spinPointsMulEquiv hq b A (AffineGroup.Product.pointsMulEquiv x).2 := by
  rw [scalarMulMap_def, MultiplicativeGroup.mapDomain_kernelCover, map_mul, Subgroup.coe_mul,
    pointsMulEquiv_pointsHom_scalarMap, coe_spinPointsMulEquiv,
    CommHopfAlgCat.coe_quotientPointsHom]
  congr 1
  exact Units.ext (coe_scalarSpecialCliffordGroup _)

/-- **The Clifford norm of `c s` is `c²`**, for `c` a unit and `s` in `Spin(q)`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem specialCliffordGroupNorm_mapDomain_scalarMulMap
    (x : WithConv (R[T;T⁻¹] ⊗[R] spinCoordinateHopfAlgebra hq b →ₐ[R] A)) :
    (hq.baseChangeForm A).specialCliffordGroupNorm
        (pointsMulEquiv b A (BialgHom.mapDomain (scalarMulMap hq b).hom x)) =
      MultiplicativeGroup.pointsMulEquiv (AffineGroup.Product.pointsMulEquiv x).1 ^ 2 := by
  rw [← multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap hq b, ← BialgHom.mapDomain_apply,
    scalarMulMap_def, MultiplicativeGroup.mapDomain_mapDomain_kernelCover _ _
      (scalarMap_normMap_T b hq), map_pow]

/-- **The points of `GSpin(q)` in the image of `𝔾_m × Spin(q)`** are those whose Clifford norm is a
square. -/
theorem exists_mapDomain_scalarMulMap_eq_iff
    (g : WithConv (coordinateHopfAlgebra b →ₐ[R] A)) :
    (∃ x, BialgHom.mapDomain (scalarMulMap hq b).hom x = g) ↔
      IsSquare ((hq.baseChangeForm A).specialCliffordGroupNorm (pointsMulEquiv b A g)) := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [specialCliffordGroupNorm_mapDomain_scalarMulMap]
    exact IsSquare.sq _
  · rintro ⟨c, hc⟩
    obtain ⟨x, -, hx⟩ := MultiplicativeGroup.exists_mapDomain_kernelCover_eq (normMap hq b)
      (scalarMap b) (scalarMap_normMap_T b hq) (isCentralPoint_scalarMap b) g
      (MultiplicativeGroup.pointsMulEquiv.symm c) <| MultiplicativeGroup.pointsMulEquiv.injective <|
        by rw [BialgHom.mapDomain_apply, multiplicativeGroup_pointsMulEquiv_toConv_comp_normMap, hc,
          map_pow, MulEquiv.apply_symm_apply, sq]
    exact ⟨x, hx⟩

end Points

/-! ### The double cover -/

/-- **The Clifford norm of `c s` is `c²`, in coordinates**: multiplication pulls the Clifford norm
back to the square of the coordinate of `𝔾_m`. -/
@[simp]
theorem scalarMulMap_normMap_T :
    (scalarMulMap hq b).hom ((normMap hq b).hom (LaurentPolynomial.T 1)) =
      ((LaurentPolynomial.T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1) ^ 2 :=
  MultiplicativeGroup.kernelCover_apply_apply_T _ _ (scalarMap_normMap_T b hq) _

/-- **`𝔾_m × Spin(q)` adjoins a square root of the Clifford norm to `GSpin(q)`**: the isomorphism
`O(GSpin(q))[X]/(X² - ν) ≃ O(𝔾_m × Spin(q))`, which sends `X` to the coordinate of `𝔾_m`. -/
noncomputable def adjoinSqrtNormEquiv :
    AdjoinRoot (.X ^ 2 - .C ((normMap hq b).hom (LaurentPolynomial.T 1)) :
      Polynomial (coordinateHopfAlgebra b)) ≃ₐ[R] scalarProductHopfAlgebra hq b :=
  MultiplicativeGroup.kernelCoverEquiv (normMap hq b) (scalarMap b) (scalarMap_normMap_T b hq)
    (isCentralPoint_scalarMap b) two_ne_zero

/-- On `O(GSpin(q))`, the isomorphism `adjoinSqrtNormEquiv` is the coordinate morphism of
multiplication. -/
@[simp]
theorem adjoinSqrtNormEquiv_of (x : coordinateHopfAlgebra b) :
    adjoinSqrtNormEquiv hq b (AdjoinRoot.of _ x) = (scalarMulMap hq b).hom x :=
  MultiplicativeGroup.kernelCoverEquiv_of _ _ _ _ _ x

/-- The isomorphism `adjoinSqrtNormEquiv` sends the adjoined root to the coordinate of `𝔾_m`. -/
@[simp]
theorem adjoinSqrtNormEquiv_root :
    adjoinSqrtNormEquiv hq b (AdjoinRoot.root _) = (LaurentPolynomial.T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1 :=
  MultiplicativeGroup.kernelCoverEquiv_root _ _ _ _ _

/-- The inverse of `adjoinSqrtNormEquiv` sends the pullback of a function on `GSpin(q)` along
multiplication back to that function. -/
@[simp]
theorem adjoinSqrtNormEquiv_symm_scalarMulMap (x : coordinateHopfAlgebra b) :
    (adjoinSqrtNormEquiv hq b).symm ((scalarMulMap hq b).hom x) = AdjoinRoot.of _ x :=
  MultiplicativeGroup.kernelCoverEquiv_symm_kernelCover _ _ _ _ _ x

/-- The inverse of `adjoinSqrtNormEquiv` sends the coordinate of `𝔾_m` to the adjoined root. -/
@[simp]
theorem adjoinSqrtNormEquiv_symm_T_tmul_one :
    (adjoinSqrtNormEquiv hq b).symm ((LaurentPolynomial.T 1 : R[T;T⁻¹]) ⊗ₜ[R] 1) =
      AdjoinRoot.root _ :=
  MultiplicativeGroup.kernelCoverEquiv_symm_T_tmul_one _ _ _ _ _

/-- **Multiplication `𝔾_m × Spin(q) ⟶ GSpin(q)` is a central isogeny**, over every commutative
ring. -/
theorem isCentralIsogeny_scalarMulMap :
    CommHopfAlgCat.IsCentralIsogeny (scalarMulMap hq b) :=
  MultiplicativeGroup.isCentralIsogeny_kernelCover _ _ (scalarMap_normMap_T b hq) _ two_ne_zero

/-- Multiplication `𝔾_m × Spin(q) ⟶ GSpin(q)` is of finite presentation. -/
theorem finitePresentation_scalarMulMap :
    (scalarMulMap hq b).hom.toAlgHom.toRingHom.FinitePresentation :=
  MultiplicativeGroup.finitePresentation_kernelCover _ _ (scalarMap_normMap_T b hq) _ two_ne_zero

/-! ### The short exact sequence -/

/-- **The coordinate morphism of the antidiagonal embedding `μ₂ ⟶ 𝔾_m × Spin(q)`**,
`ζ ↦ (ζ⁻¹, ζ)`. -/
noncomputable def antidiagonalMap :
    scalarProductHopfAlgebra hq b ⟶
      _root_.CommHopfAlgCat.of R (MonoidAlgebra R (Multiplicative (ZMod 2))) :=
  MultiplicativeGroup.kernelAntidiagonal (normMap hq b) (scalarMap b) (scalarMap_normMap_T b hq)

/-- The antidiagonal embedding of `μ₂` is that of a character and a central cocharacter, for the
Clifford norm and the scalars. -/
theorem antidiagonalMap_def :
    antidiagonalMap hq b =
      MultiplicativeGroup.kernelAntidiagonal (normMap hq b) (scalarMap b)
        (scalarMap_normMap_T b hq) :=
  (rfl)

/-- **The antidiagonal embedding on points**: the square root of unity `ζ` goes to the pair of `ζ⁻¹`
and the scalar `ζ` of `Spin(q)`. -/
@[simp↓] -- Apply before `BialgHom.mapDomain_apply` unfolds the left side.
theorem pointsMulEquiv_mapDomain_antidiagonalMap {A : Type w} [CommRing A] [Algebra R A]
    (ζ : rootsOfUnity 2 A) :
    AffineGroup.Product.pointsMulEquiv (BialgHom.mapDomain (antidiagonalMap hq b).hom
        ((RootsOfUnityGroup.pointsMulEquiv 2).symm ζ)) =
      ((MultiplicativeGroup.pointsMulEquiv (R := R)).symm (ζ : Aˣ)⁻¹,
        BialgHom.mapDomain (spinScalarMap hq b).hom
          ((RootsOfUnityGroup.pointsMulEquiv 2).symm ζ)) := by
  rw [antidiagonalMap_def, spinScalarMap_def,
    MultiplicativeGroup.pointsMulEquiv_mapDomain_kernelAntidiagonal]

/-- **The short exact sequence `1 → μ₂ → 𝔾_m × Spin(q) → GSpin(q) → 1`** of group schemes over `R`,
for `q` nondegenerate of any rank and with no assumption on `2`. The first map is the antidiagonal
embedding `ζ ↦ (ζ⁻¹, ζ)` and the second is multiplication. -/
theorem isShortExact_scalarMulMap :
    CommHopfAlgCat.IsShortExact (scalarMulMap hq b) (antidiagonalMap hq b) :=
  MultiplicativeGroup.isShortExact_kernelCover _ _ _ _ two_ne_zero

/-- **`GSpin(q)` is the quotient `(𝔾_m × Spin(q)) / μ₂`**: the comparison from the fppf quotient of
`𝔾_m × Spin(q)` by the kernel of multiplication, which is the antidiagonal `μ₂` by
`TauCeti.GeneralSpin.isShortExact_scalarMulMap`, to `GSpin(q)` is an isomorphism of group objects in
fppf sheaves. -/
instance isIso_kernelFppfQuotientHom_scalarMulMap :
    IsIso (CommHopfAlgCat.kernelFppfQuotientHom (scalarMulMap hq b)) :=
  MultiplicativeGroup.isIso_kernelFppfQuotientHom_kernelCover _ _ (scalarMap_normMap_T b hq) _
    two_ne_zero

end TauCeti.GeneralSpin
