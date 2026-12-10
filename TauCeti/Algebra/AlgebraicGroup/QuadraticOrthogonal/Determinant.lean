/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.Product
public import TauCeti.Algebra.AlgebraicGroup.QuadraticOrthogonal.DetKernel
public import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Basic
public import TauCeti.Algebra.Group.Prod
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Scalar
public import TauCeti.LinearAlgebra.QuadraticForm.DiscrNondegenerate

/-!
# The determinant on an orthogonal group scheme, and `O(q) = μ₂ × SO(q)` in odd rank

Fix a commutative ring `R` and a quadratic form `q` on `Rⁿ`, with orthogonal group scheme `O(q)`
(`TauCeti.QuadraticOrthogonal`) and its determinant-one subgroup scheme `ker(det) ⊆ O(q)`
(`TauCeti.QuadraticOrthogonal.detKernelCoordinateHopfAlgebra`). Nothing is assumed of `2`.

## The determinant

If `q` is nondegenerate (`QuadraticForm.IsDiscrNondegenerate`: the discriminant is a unit in even
rank, the half-discriminant in odd rank), then every point `g` of `O(q)` with values in an
`R`-algebra has `det g ^ 2 = 1`, so the determinant is a character `O(q) → μ₂`
(`det_sq_eq_one_of_mem_pointsSubgroup`). In even rank or with `2` invertible this is the classical
argument with the polar form; in odd rank over a ring where `2` is not invertible the polar form
is degenerate, and the statement comes from the half-discriminant, which a linear endomorphism `f`
scales by `det f ^ 2` (`QuadraticForm.halfDiscr_comp`).

## Multiplication by signs

A scalar `ζ` with `ζ ^ 2 = 1` preserves every quadratic form, so there is a homomorphism of group
schemes

```text
μ₂ × ker(det) → O(q),   (ζ, g) ↦ ζ • g,
```

for every `q` and every `n`. This file constructs it on points (`scalarMulPoints`) and as a
morphism of coordinate Hopf algebras (`scalarMulMap`). Its kernel consists of the pairs
`(ζ, ζ • 1)` with `ζ ^ n = 1` (`mem_ker_scalarMulPoints_iff`), and it multiplies the determinant
by `ζ ^ n` (`det_scalarMulPoints`).

For `n` odd, `ζ ^ n = ζ`. The sign is then the determinant of the product, and when `q` is
nondegenerate the point `p` of `O(q)` is the image of `(det p, det p • p)`. So multiplication is
bijective on points with values in every `R`-algebra (`scalarMulPoints_bijective`,
`scalarMulPointsEquiv`), and therefore an isomorphism of group schemes: `isIso_scalarMulMap` and
`scalarMulIso`. For `n` odd and `q` nondegenerate, `ker(det) ⊆ O(q)` is the special orthogonal
group scheme `SO(q)`, and this is the isomorphism `μ₂ × SO(q) ≅ O(q)`. For `n` even the kernel is
the antidiagonal `μ₂`, so there is no such decomposition.

In rank one `ker(det)` is trivial (`detKernelPointsSubgroup_fin_one`), and the orthogonal group
of a nondegenerate form is `μ₂` (`mem_pointsSubgroup_fin_one_iff`). For `q = x²` over `𝔽₂` this
exhibits an orthogonal group scheme of a nondegenerate form that is not smooth.

## Main definitions

* `TauCeti.QuadraticOrthogonal.scalarMulPoints`: the homomorphism `(ζ, g) ↦ ζ • g` on points with
  values in any `R`-algebra, and `TauCeti.QuadraticOrthogonal.scalarMulPointsEquiv`, the
  isomorphism of groups it gives for `n` odd and `q` nondegenerate.
* `TauCeti.QuadraticOrthogonal.muTwoProductHopfAlgebra`: the coordinate Hopf algebra
  `R[ℤ/2] ⊗[R] O(ker(det))` of `μ₂ × ker(det)`, with its points identification
  `TauCeti.QuadraticOrthogonal.muTwoProductPointsMulEquiv`.
* `TauCeti.QuadraticOrthogonal.scalarMulMap`: the coordinate morphism
  `O(O(q)) ⟶ O(μ₂ × ker(det))` of multiplication.
* `TauCeti.QuadraticOrthogonal.scalarMulIso`: for `n` odd and `q` nondegenerate, the isomorphism
  of coordinate Hopf algebras `O(O(q)) ≅ O(μ₂ × SO(q))`.

## Main results

* `TauCeti.QuadraticOrthogonal.det_sq_eq_one_of_mem_pointsSubgroup`: the determinant of a point
  of the orthogonal group scheme of a nondegenerate form squares to one.
* `TauCeti.QuadraticOrthogonal.mem_ker_scalarMulPoints_iff`,
  `TauCeti.QuadraticOrthogonal.scalarMulPoints_bijective`: the kernel of multiplication, and its
  bijectivity on points in odd rank.
* `TauCeti.QuadraticOrthogonal.coe_scalarMulPointsEquiv_symm_fst`,
  `TauCeti.QuadraticOrthogonal.coe_scalarMulPointsEquiv_symm_snd`: the inverse sends `p` to
  `(det p, det p • p)`.
* `TauCeti.QuadraticOrthogonal.mem_pointsSubgroup_fin_one_iff`: in rank one, the points of the
  orthogonal group scheme of a nondegenerate form are the square roots of unity.
* `TauCeti.QuadraticOrthogonal.pointsMulEquiv_toConv_comp_scalarMulMap`: on points, in any
  universe, the coordinate morphism is `(ζ, g) ↦ ζ • g`.
* `TauCeti.QuadraticOrthogonal.isIso_scalarMulMap`: for `n` odd and `q` nondegenerate,
  multiplication `μ₂ × SO(q) → O(q)` is an isomorphism of group schemes.
* `TauCeti.QuadraticOrthogonal.muTwoProductPointsMulEquiv_toConv_comp_scalarMulIso_inv`: on
  points, the inverse isomorphism is `p ↦ (det p, det p • p)`.

## References

* B. Conrad, *Reductive group schemes*, Appendix C: Theorem C.1.5 for the orthogonal group scheme
  of a nondegenerate quadratic space, and Theorem C.2.11 with Remark C.2.12 for the special
  orthogonal group scheme and the decomposition `μ₂ × SO(q) ≅ O(q)` in odd rank.

The coordinate morphism is recovered from its natural action on points through
`TauCeti.CommHopfAlgCat.homOfPointsMap`, and is an isomorphism because the functor of points is
fully faithful (`TauCeti.CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor`).
-/

public section

open CategoryTheory Matrix WithConv TensorProduct
open QuadraticForm (IsDiscrNondegenerate baseChangeForm)

namespace TauCeti.QuadraticOrthogonal

universe u w

variable (R : Type u) [CommRing R] (n : ℕ) (q : QuadraticForm R (Fin n → R))

/-! ### The determinant and scalar matrices on points -/

section MatrixPoints

variable {R n q} {A : Type w} [CommRing A] [Algebra R A]

/-- **The determinant of a point of `O(q)` squares to one** when `q` is nondegenerate, with no
assumption on `2` or on the rank. -/
theorem det_sq_eq_one_of_mem_pointsSubgroup (hq : IsDiscrNondegenerate q) {g : GL (Fin n) A}
    (hg : g ∈ pointsSubgroup R n q A) : (g : Matrix (Fin n) (Fin n) A).det ^ 2 = 1 := by
  have h : (baseChangeForm q A).comp (g : Matrix (Fin n) (Fin n) A).mulVecLin =
      baseChangeForm q A := by
    ext x
    rw [QuadraticMap.comp_apply, Matrix.mulVecLin_apply]
    exact (mem_pointsSubgroup_iff g).mp hg x
  rw [← Matrix.det_mulVecLin]
  exact (hq.baseChangeForm A).det_sq_eq_one h

/-- The determinant of a point of `O(q)` is a square root of unity when `q` is nondegenerate. -/
theorem det_mem_rootsOfUnity_of_mem_pointsSubgroup (hq : IsDiscrNondegenerate q)
    {g : GL (Fin n) A} (hg : g ∈ pointsSubgroup R n q A) :
    Matrix.GeneralLinearGroup.det g ∈ rootsOfUnity 2 A := by
  rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]
  exact det_sq_eq_one_of_mem_pointsSubgroup hq hg

/-- **Signs preserve every quadratic form**: the scalar matrix of a unit `ζ` with `ζ ^ 2 = 1` is
a point of `O(q)`. -/
theorem scalar_mem_pointsSubgroup {ζ : Aˣ} (hζ : ζ ^ 2 = 1) :
    Matrix.GeneralLinearGroup.scalar (Fin n) ζ ∈ pointsSubgroup R n q A := by
  rw [mem_pointsSubgroup_iff]
  intro x
  rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mulVec, Matrix.one_mulVec, QuadraticMap.map_smul, ← sq,
    ← Units.val_pow_eq_pow_val, hζ, Units.val_one, one_smul]

variable (R n q A)

/-- **Multiplication by signs, on points**: the homomorphism `μ₂(A) × ker(det)(A) → O(q)(A)`,
`(ζ, g) ↦ ζ • g`, from the square roots of unity and the determinant-one matrices preserving `q_A`
to the matrices preserving `q_A`. -/
noncomputable def scalarMulPoints :
    rootsOfUnity 2 A × detKernelPointsSubgroup R n q A →* pointsSubgroup R n q A where
  toFun p := ⟨Matrix.GeneralLinearGroup.scalar (Fin n) (p.1 : Aˣ) * (p.2 : GL (Fin n) A),
    mul_mem (scalar_mem_pointsSubgroup ((mem_rootsOfUnity 2 _).mp p.1.property))
      ((mem_detKernelPointsSubgroup_iff _).mp p.2.property).1⟩
  map_one' := Subtype.ext (by simp)
  map_mul' p p' := Subtype.ext (by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
    rw [mul_assoc, mul_assoc, ← mul_assoc _ (p.2 : GL (Fin n) A),
      Matrix.GeneralLinearGroup.scalar_commute (p'.1 : Aˣ), mul_assoc])

variable {R n q A}

/-- The matrix of `scalarMulPoints (ζ, g)` is `ζ • g`. -/
@[simp]
theorem coe_scalarMulPoints (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    (scalarMulPoints R n q A p : GL (Fin n) A) =
      Matrix.GeneralLinearGroup.scalar (Fin n) (p.1 : Aˣ) * (p.2 : GL (Fin n) A) := by
  rw [scalarMulPoints, MonoidHom.coe_mk, OneHom.coe_mk]

/-- **Multiplication by the sign `ζ` multiplies the determinant by `ζ ^ n`**: the determinant of
`scalarMulPoints (ζ, g)` is `ζ ^ n`. -/
theorem det_scalarMulPoints (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    Matrix.GeneralLinearGroup.det (scalarMulPoints R n q A p : GL (Fin n) A) = (p.1 : Aˣ) ^ n := by
  have h : Matrix.GeneralLinearGroup.det (p.2 : GL (Fin n) A) = 1 :=
    ((mem_detKernelPointsSubgroup_iff_det_eq_one _).mp p.2.property).2
  rw [coe_scalarMulPoints, map_mul, Matrix.GeneralLinearGroup.det_scalar, h, mul_one,
    Fintype.card_fin]

/-- **The kernel of multiplication by signs**: the pair `(ζ, g)` is sent to the identity exactly
when `g` is the scalar matrix of `ζ`. As `g` has determinant one, this forces `ζ ^ n = 1`. -/
theorem mem_ker_scalarMulPoints_iff (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    p ∈ (scalarMulPoints R n q A).ker ↔
      (p.2 : GL (Fin n) A) = Matrix.GeneralLinearGroup.scalar (Fin n) (p.1 : Aˣ) := by
  have hζ : (p.1 : Aˣ) * (p.1 : Aˣ) = 1 := by
    rw [← sq]
    exact (mem_rootsOfUnity 2 _).mp p.1.property
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_scalarMulPoints, OneMemClass.coe_one]
  constructor
  · intro h
    rw [← mul_one (Matrix.GeneralLinearGroup.scalar (Fin n) (p.1 : Aˣ)), ← h, ← mul_assoc,
      ← map_mul, hζ, map_one, one_mul]
  · intro h
    rw [h, ← map_mul, hζ, map_one]

/-- **In odd rank, multiplication by the sign `ζ` multiplies the determinant by `ζ`**: the
determinant of `scalarMulPoints (ζ, g)` is `ζ ^ n = ζ`. -/
theorem det_scalarMulPoints_of_odd (hn : Odd n)
    (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    Matrix.GeneralLinearGroup.det (scalarMulPoints R n q A p : GL (Fin n) A) = (p.1 : Aˣ) := by
  rw [det_scalarMulPoints, pow_eq_pow_mod n ((mem_rootsOfUnity 2 _).mp p.1.property),
    Nat.odd_iff.mp hn, pow_one]

/-- **In odd rank, multiplication by signs is injective on points**: the sign is recovered as the
determinant of the product. -/
theorem scalarMulPoints_injective (hn : Odd n) : Function.Injective (scalarMulPoints R n q A) := by
  intro p p' h
  have h₁ : (p.1 : Aˣ) = p'.1 := by
    rw [← det_scalarMulPoints_of_odd hn, ← det_scalarMulPoints_of_odd hn, h]
  have h₂ := congrArg (fun x : pointsSubgroup R n q A ↦ (x : GL (Fin n) A)) h
  simp only [coe_scalarMulPoints, h₁] at h₂
  exact Prod.ext (Subtype.ext h₁) (Subtype.ext (mul_left_cancel h₂))

/-- **In odd rank, every point of the orthogonal group scheme of a nondegenerate form is a sign
times a point of determinant one**: `p = det p • (det p • p)`, and `det (det p • p) = 1`. -/
theorem scalarMulPoints_surjective (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Function.Surjective (scalarMulPoints R n q A) := by
  intro p
  have hd := det_mem_rootsOfUnity_of_mem_pointsSubgroup hq p.property
  have hd2 : Matrix.GeneralLinearGroup.det (p : GL (Fin n) A) ^ 2 = 1 :=
    (mem_rootsOfUnity 2 _).mp hd
  have hmem : Matrix.GeneralLinearGroup.scalar (Fin n)
      (Matrix.GeneralLinearGroup.det (p : GL (Fin n) A)) * (p : GL (Fin n) A) ∈
        detKernelPointsSubgroup R n q A := by
    refine (mem_detKernelPointsSubgroup_iff_det_eq_one _).mpr
      ⟨mul_mem (scalar_mem_pointsSubgroup hd2) p.property, ?_⟩
    rw [map_mul, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_eq_pow_mod n hd2, Nat.odd_iff.mp hn, pow_one, ← sq, hd2]
  refine ⟨(⟨_, hd⟩, ⟨_, hmem⟩), Subtype.ext ?_⟩
  rw [coe_scalarMulPoints, ← mul_assoc, ← map_mul, ← sq, hd2, map_one, one_mul]

/-- **In odd rank, `O(q)(A) = μ₂(A) × SO(q)(A)`** for a nondegenerate form `q`: multiplication by
signs is bijective on points with values in every algebra. -/
theorem scalarMulPoints_bijective (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    Function.Bijective (scalarMulPoints R n q A) :=
  ⟨scalarMulPoints_injective hn, scalarMulPoints_surjective hn hq⟩

/-- **`μ₂(A) × SO(q)(A) ≃* O(q)(A)` in odd rank**, for a nondegenerate form `q`: multiplication by
signs as an isomorphism of groups. Its inverse sends `p` to `(det p, det p • p)`. -/
noncomputable def scalarMulPointsEquiv (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    rootsOfUnity 2 A × detKernelPointsSubgroup R n q A ≃* pointsSubgroup R n q A :=
  MulEquiv.ofBijective (scalarMulPoints R n q A) (scalarMulPoints_bijective hn hq)

/-- The isomorphism `scalarMulPointsEquiv` is multiplication by signs. -/
@[simp]
theorem scalarMulPointsEquiv_apply (hn : Odd n) (hq : IsDiscrNondegenerate q)
    (p : rootsOfUnity 2 A × detKernelPointsSubgroup R n q A) :
    scalarMulPointsEquiv hn hq p = scalarMulPoints R n q A p := by
  rw [scalarMulPointsEquiv, MulEquiv.ofBijective_apply]

/-- **The sign of a point of `O(q)` is its determinant**, in odd rank and for a nondegenerate
form `q`. -/
@[simp]
theorem coe_scalarMulPointsEquiv_symm_fst (hn : Odd n) (hq : IsDiscrNondegenerate q)
    (p : pointsSubgroup R n q A) :
    (((scalarMulPointsEquiv hn hq).symm p).1 : Aˣ) =
      Matrix.GeneralLinearGroup.det (p : GL (Fin n) A) := by
  obtain ⟨x, rfl⟩ := (scalarMulPointsEquiv hn hq).surjective p
  rw [MulEquiv.symm_apply_apply, scalarMulPointsEquiv_apply, det_scalarMulPoints_of_odd hn]

/-- **The determinant-one part of a point `p` of `O(q)` is `det p • p`**, in odd rank and for a
nondegenerate form `q`. -/
@[simp]
theorem coe_scalarMulPointsEquiv_symm_snd (hn : Odd n) (hq : IsDiscrNondegenerate q)
    (p : pointsSubgroup R n q A) :
    (((scalarMulPointsEquiv hn hq).symm p).2 : GL (Fin n) A) =
      Matrix.GeneralLinearGroup.scalar (Fin n)
        (Matrix.GeneralLinearGroup.det (p : GL (Fin n) A)) * (p : GL (Fin n) A) := by
  obtain ⟨x, rfl⟩ := (scalarMulPointsEquiv hn hq).surjective p
  have hx : (x.1 : Aˣ) * (x.1 : Aˣ) = 1 := by
    rw [← sq]
    exact (mem_rootsOfUnity 2 _).mp x.1.property
  rw [MulEquiv.symm_apply_apply, scalarMulPointsEquiv_apply, det_scalarMulPoints_of_odd hn,
    coe_scalarMulPoints, ← mul_assoc, ← map_mul, hx, map_one, one_mul]

/-! ### Rank one -/

/-- **In rank one, the orthogonal group of a nondegenerate form is `μ₂`**: an invertible `1 × 1`
matrix preserves `q_A` exactly when its determinant, which is its entry, squares to one. For
`q = x²` over `𝔽₂` this is the group scheme `μ₂`, which is not smooth. -/
theorem mem_pointsSubgroup_fin_one_iff {q : QuadraticForm R (Fin 1 → R)}
    (hq : IsDiscrNondegenerate q) (g : GL (Fin 1) A) :
    g ∈ pointsSubgroup R 1 q A ↔ Matrix.GeneralLinearGroup.det g ^ 2 = 1 := by
  refine ⟨fun hg ↦ (mem_rootsOfUnity 2 _).mp (det_mem_rootsOfUnity_of_mem_pointsSubgroup hq hg),
    fun hg ↦ ?_⟩
  have h : g = Matrix.GeneralLinearGroup.scalar (Fin 1) (Matrix.GeneralLinearGroup.det g) := by
    apply Units.ext
    ext i j
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_fin_one, Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.scalar_apply,
      Matrix.diagonal_apply_eq]
  rw [h]
  exact scalar_mem_pointsSubgroup hg

end MatrixPoints

/-! ### The product `μ₂ × ker(det)` and its points -/

/-- The coordinate Hopf algebra `R[ℤ/2] ⊗[R] O(ker(det))` of the product `μ₂ × ker(det)` of the
group scheme of square roots of unity and the determinant-one subgroup scheme of `O(q)`. -/
noncomputable abbrev muTwoProductHopfAlgebra : _root_.CommHopfAlgCat.{u} R :=
  _root_.CommHopfAlgCat.of R
    (MonoidAlgebra R (Multiplicative (ZMod 2)) ⊗[R] detKernelCoordinateHopfAlgebra R n q)

section Points

variable {A : Type w} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [Algebra R B]

/-- **The points of `μ₂ × ker(det)`**: pairs `(ζ, g)` of a square root of unity and a
determinant-one matrix preserving `q_A`. This is the product-points equivalence followed by the
points equivalences of the two factors. -/
noncomputable def muTwoProductPointsMulEquiv (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A) ≃*
      rootsOfUnity 2 A × detKernelPointsSubgroup R n q A :=
  (AffineGroup.Product.pointsMulEquiv (H₁ := MonoidAlgebra R (Multiplicative (ZMod 2)))
    (H₂ := detKernelCoordinateHopfAlgebra R n q) (A := A)).trans
    (MulEquiv.prodCongr (RootsOfUnityGroup.pointsMulEquiv 2) (detKernelPointsMulEquiv R n q A))

/-- A point of `μ₂ × ker(det)` is the pair of the points of its restrictions to the two
factors. -/
theorem muTwoProductPointsMulEquiv_apply
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    muTwoProductPointsMulEquiv R n q A p =
      (RootsOfUnityGroup.pointsMulEquiv 2
          (AffineGroup.Product.pointsMulEquiv (H₁ := MonoidAlgebra R (Multiplicative (ZMod 2)))
            (H₂ := detKernelCoordinateHopfAlgebra R n q) (A := A) p).1,
        detKernelPointsMulEquiv R n q A
          (AffineGroup.Product.pointsMulEquiv (H₁ := MonoidAlgebra R (Multiplicative (ZMod 2)))
            (H₂ := detKernelCoordinateHopfAlgebra R n q) (A := A) p).2) := by
  rw [muTwoProductPointsMulEquiv, MulEquiv.trans_apply, MulEquiv.prodCongr_apply]

/-- The points equivalence of `μ₂ × ker(det)` is natural in the value algebra, on signs. -/
theorem muTwoProductPointsMulEquiv_mapValue_fst (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    (muTwoProductPointsMulEquiv R n q B
        (AlgHom.mapValue (H := muTwoProductHopfAlgebra R n q) φ p)).1 =
      restrictRootsOfUnity φ.toMonoidHom 2 (muTwoProductPointsMulEquiv R n q A p).1 := by
  rw [muTwoProductPointsMulEquiv_apply, muTwoProductPointsMulEquiv_apply]
  exact (congrArg (RootsOfUnityGroup.pointsMulEquiv 2)
    (AffineGroup.Product.pointsMulEquiv_mapValue_fst φ p)).trans
      (RootsOfUnityGroup.pointsMulEquiv_mapValue 2 φ _)

/-- The points equivalence of `μ₂ × ker(det)` is natural in the value algebra, on matrices. -/
theorem coe_muTwoProductPointsMulEquiv_mapValue_snd (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    ((muTwoProductPointsMulEquiv R n q B
        (AlgHom.mapValue (H := muTwoProductHopfAlgebra R n q) φ p)).2 : GL (Fin n) B) =
      Matrix.GeneralLinearGroup.map (φ : A →+* B)
        ((muTwoProductPointsMulEquiv R n q A p).2 : GL (Fin n) A) := by
  rw [muTwoProductPointsMulEquiv_apply, muTwoProductPointsMulEquiv_apply,
    ← coe_detKernelPointsMulEquiv_mapValue]
  exact congrArg (fun x ↦ (detKernelPointsMulEquiv R n q B x : GL (Fin n) B))
    (AffineGroup.Product.pointsMulEquiv_mapValue_snd φ p)

end Points

/-! ### The coordinate morphism of multiplication by signs -/

section CoordinateMap

/-- Multiplication by signs on the points of `μ₂ × ker(det)` with values in a fixed algebra. -/
private noncomputable def scalarMulPointsHom (A : Type w) [CommRing A] [Algebra R A] :
    HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A) →*
      HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n q) (CommAlgCat.of R A) :=
  (pointsMulEquiv R n q A).symm.toMonoidHom.comp
    ((scalarMulPoints R n q A).comp (muTwoProductPointsMulEquiv R n q A).toMonoidHom)

/-- Under the points identifications, `scalarMulPointsHom` is `scalarMulPoints`. -/
private theorem pointsMulEquiv_scalarMulPointsHom (A : Type w) [CommRing A] [Algebra R A]
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    pointsMulEquiv R n q A (scalarMulPointsHom R n q A p) =
      scalarMulPoints R n q A (muTwoProductPointsMulEquiv R n q A p) :=
  (pointsMulEquiv R n q A).apply_symm_apply _

/-- Multiplication by signs on Hopf-algebra points commutes with change of the value algebra. -/
private theorem mapValue_scalarMulPointsHom {A : Type w} [CommRing A] [Algebra R A]
    {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    AlgHom.mapValue (H := coordinateHopfAlgebra R n q) φ (scalarMulPointsHom R n q A p) =
      scalarMulPointsHom R n q B (AlgHom.mapValue (H := muTwoProductHopfAlgebra R n q) φ p) := by
  have hζ (ζ : rootsOfUnity 2 A) : (restrictRootsOfUnity φ.toMonoidHom 2 ζ : Bˣ) =
      Units.map ((φ : A →+* B) : A →* B) (ζ : Aˣ) :=
    Units.ext (restrictRootsOfUnity_coe_apply φ.toMonoidHom ζ)
  apply (pointsMulEquiv R n q B).injective
  apply Subtype.ext
  rw [coe_pointsMulEquiv_mapValue, pointsMulEquiv_scalarMulPointsHom,
    pointsMulEquiv_scalarMulPointsHom, coe_scalarMulPoints, coe_scalarMulPoints, map_mul,
    Matrix.GeneralLinearGroup.map_scalar, muTwoProductPointsMulEquiv_mapValue_fst,
    coe_muTwoProductPointsMulEquiv_mapValue_snd, hζ]

/-- Multiplication by signs, naturally on the functor of points of `μ₂ × ker(det)`. -/
private noncomputable def scalarMulPointsMap :
    HopfAlgebra.pointsFunctor.{u, u, u} (R := R) (H := muTwoProductHopfAlgebra R n q) ⟶
      HopfAlgebra.pointsFunctor (R := R) (H := coordinateHopfAlgebra R n q) where
  app A := GrpCat.ofHom (scalarMulPointsHom R n q A)
  naturality {A B} f := by
    ext p
    have hmap {H : _root_.CommHopfAlgCat.{u} R} (x : HopfAlgebra.points (R := R) (H := H) A) :
        (HopfAlgebra.pointsFunctor.map f) x = AlgHom.mapValue f.hom x :=
      (HopfAlgebra.mapPoints_apply f x).trans (AlgHom.mapValue_apply f.hom x).symm
    -- Evaluate categorical composition before rewriting the functor's action on points.
    change scalarMulPointsHom R n q B ((HopfAlgebra.pointsFunctor.map f) p) =
      (HopfAlgebra.pointsFunctor.map f) (scalarMulPointsHom R n q A p)
    exact (congrArg (scalarMulPointsHom R n q B) (hmap p)).trans
      ((mapValue_scalarMulPointsHom R n q f.hom p).symm.trans
        (hmap (scalarMulPointsHom R n q A p)).symm)

/-- **Multiplication by signs, in coordinates.** The morphism of coordinate Hopf algebras
`O(O(q)) ⟶ O(μ₂ × ker(det))` of the homomorphism `μ₂ × ker(det) → O(q)`, `(ζ, g) ↦ ζ • g`, from
the product of the square roots of unity and the determinant-one subgroup scheme of `O(q)` to
`O(q)`. -/
noncomputable def scalarMulMap : coordinateHopfAlgebra R n q ⟶ muTwoProductHopfAlgebra R n q :=
  CommHopfAlgCat.homOfPointsMap (scalarMulPointsMap R n q)

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **Precomposing a point of `μ₂ × ker(det)` with the coordinate morphism multiplies its matrix
by its sign**: the point `(ζ, g)` goes to `ζ • g`, over a value algebra in any universe. -/
theorem pointsMulEquiv_toConv_comp_scalarMulMap
    (p : HopfAlgebra.points (R := R) (H := muTwoProductHopfAlgebra R n q) (CommAlgCat.of R A)) :
    pointsMulEquiv R n q A
        (toConv (p.ofConv.comp ((scalarMulMap R n q).hom :
          coordinateHopfAlgebra R n q →ₐ[R] muTwoProductHopfAlgebra R n q))) =
      scalarMulPoints R n q A (muTwoProductPointsMulEquiv R n q A p) := by
  -- Every point is the image of the universal point `AlgHom.id` under its own value map, so the
  -- formula follows from the natural transformation at the universal point.
  have h := CommHopfAlgCat.mapPointsFunctor_homOfPointsMap_app (scalarMulPointsMap R n q)
    (CommAlgCat.of R A) p
  rw [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply] at h
  -- The component of the natural transformation at an algebra is `scalarMulPointsHom`, by its
  -- definition.
  have happ : (scalarMulPointsMap R n q).app
      (CommAlgCat.of R (muTwoProductHopfAlgebra R n q))
      (toConv (AlgHom.id R (muTwoProductHopfAlgebra R n q))) =
      scalarMulPointsHom R n q (muTwoProductHopfAlgebra R n q)
        (toConv (AlgHom.id R (muTwoProductHopfAlgebra R n q))) := rfl
  rw [scalarMulMap, h, happ, mapValue_scalarMulPointsHom, pointsMulEquiv_scalarMulPointsHom,
    AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_id, toConv_ofConv]

variable {R n q}

/-- **In odd rank, `μ₂ × SO(q) → O(q)` is an isomorphism of group schemes** for a nondegenerate
quadratic form `q`, with no assumption on `2`: the coordinate morphism of multiplication by signs
is an isomorphism of Hopf algebras. -/
theorem isIso_scalarMulMap (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    IsIso (scalarMulMap R n q) := by
  have : IsIso (CommHopfAlgCat.Hom.mapPointsFunctor.{u, u, u} (scalarMulMap R n q)) := by
    rw [scalarMulMap, CommHopfAlgCat.mapPointsFunctor_homOfPointsMap,
      NatTrans.isIso_iff_isIso_app]
    exact fun A ↦ (ConcreteCategory.isIso_iff_bijective _).2
      ((pointsMulEquiv R n q A).symm.bijective.comp
        ((scalarMulPoints_bijective hn hq).comp (muTwoProductPointsMulEquiv R n q A).bijective))
  exact CommHopfAlgCat.isIso_of_isIso_mapPointsFunctor _

/-- **`O(q) ≅ μ₂ × SO(q)` in odd rank**: for `n` odd and `q` nondegenerate, the isomorphism of
coordinate Hopf algebras `O(O(q)) ≅ O(μ₂ × ker(det))` given by multiplication by signs. -/
noncomputable def scalarMulIso (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    coordinateHopfAlgebra R n q ≅ muTwoProductHopfAlgebra R n q :=
  @asIso _ _ _ _ (scalarMulMap R n q) (isIso_scalarMulMap hn hq)

/-- The isomorphism `scalarMulIso` is the coordinate morphism of multiplication by signs. -/
@[simp]
theorem scalarMulIso_hom (hn : Odd n) (hq : IsDiscrNondegenerate q) :
    (scalarMulIso hn hq).hom = scalarMulMap R n q := by
  rw [scalarMulIso, asIso_hom]

variable {A : Type w} [CommRing A] [Algebra R A]

/-- **Precomposing a point of `O(q)` with the inverse isomorphism splits it into its determinant
and its determinant-one part**: in odd rank and for a nondegenerate form `q`, the point `p` goes
to `(det p, det p • p)`, over a value algebra in any universe. -/
theorem muTwoProductPointsMulEquiv_toConv_comp_scalarMulIso_inv (hn : Odd n)
    (hq : IsDiscrNondegenerate q)
    (p : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n q) (CommAlgCat.of R A)) :
    muTwoProductPointsMulEquiv R n q A
        (toConv (p.ofConv.comp ((scalarMulIso hn hq).inv.hom :
          muTwoProductHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra R n q))) =
      (scalarMulPointsEquiv hn hq).symm (pointsMulEquiv R n q A p) := by
  have h : toConv ((p.ofConv.comp ((scalarMulIso hn hq).inv.hom :
      muTwoProductHopfAlgebra R n q →ₐ[R] coordinateHopfAlgebra R n q)).comp
        ((scalarMulMap R n q).hom :
          coordinateHopfAlgebra R n q →ₐ[R] muTwoProductHopfAlgebra R n q)) = p := by
    apply WithConv.ofConv_injective
    ext x
    rw [ofConv_toConv, AlgHom.comp_apply, AlgHom.comp_apply, ← scalarMulIso_hom hn hq]
    exact congrArg p.ofConv (_root_.CommHopfAlgCat.inv_hom_apply (scalarMulIso hn hq) x)
  rw [MulEquiv.eq_symm_apply, scalarMulPointsEquiv_apply,
    ← pointsMulEquiv_toConv_comp_scalarMulMap, ofConv_toConv, h]

end CoordinateMap

end TauCeti.QuadraticOrthogonal
