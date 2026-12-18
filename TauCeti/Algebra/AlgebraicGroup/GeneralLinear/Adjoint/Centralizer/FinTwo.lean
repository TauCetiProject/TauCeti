/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.Coordinate
-- Non-public: the commutant coordinates of a `2 × 2` matrix, in the proofs only.
import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# The centralizer in `GL₂` of a matrix with nonzero lower-left entry

Let `A` be a `2 × 2` matrix over a field `k` whose lower-left entry is nonzero, for example the
matrix of multiplication by a generator of a quadratic extension `K / k`. A matrix commuting with
`A` is then `x • 1 + y • A`, with `x` and `y` read off its first column
(`TauCeti.eq_scalar_add_smul_of_commute_fin_two`). So the centralizer of `A` in `GL₂` is the torus
`{x • 1 + y • A}`, with coordinate ring `k[x, y][1/N]` for the norm form
`N(x, y) = det (x • 1 + y • A)`; when `A` generates a quadratic field `K`, this is
`Res_{K/k} 𝔾ₘ`.

We prove this at the level of points over arbitrary commutative `k`-algebras. The matrix
`x • 1 + y • A` is a point of `GL₂` over `k[x, y][1/N]`, and every point of `GL₂` commuting
with `A` is obtained from it along a unique algebra map out of `k[x, y][1/N]`. As a consequence,
the kernel of this point is the Hopf ideal of the centralizer of `A`.

## Main declarations

* `TauCeti.GeneralLinear.pencil`: the matrix `x • 1 + y • A`.
* `TauCeti.GeneralLinear.PencilRing`: the coordinate ring `k[x, y][1/N]`.
* `TauCeti.GeneralLinear.pencilPoint`: the point `x • 1 + y • A` of `GL₂` over
  `k[x, y][1/N]`.
* `TauCeti.GeneralLinear.pencilLift`, `TauCeti.GeneralLinear.pencilLift_comp_pencilPoint` and
  `TauCeti.GeneralLinear.algHom_ext_pencilPoint`: every point of `GL₂` commuting with `A` factors
  uniquely through `pencilPoint`.
* `TauCeti.GeneralLinear.ker_pencilPoint`: the kernel of `pencilPoint` is the Hopf ideal of the
  centralizer of `A` in `GL₂`.
-/

public section

noncomputable section

namespace TauCeti.GeneralLinear

open WithConv

variable {k : Type*} [Field k] (A : Matrix (Fin 2) (Fin 2) k) {R R' : Type*} [CommRing R]
  [Algebra k R] [CommRing R'] [Algebra k R']

/-- The matrix `x • 1 + y • A` over a `k`-algebra. -/
def pencil (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.scalar (Fin 2) x + y • A.map (algebraMap k R)

/-- Unfolding `pencil`: it is the matrix `x • 1 + y • A`. -/
theorem pencil_def (x y : R) :
    pencil A x y = Matrix.scalar (Fin 2) x + y • A.map (algebraMap k R) := by
  rw [pencil]

/-- The entries of `x • 1 + y • A`. -/
@[simp]
theorem pencil_apply (x y : R) (i j : Fin 2) :
    pencil A x y i j = (if i = j then x else 0) + y * algebraMap k R (A i j) := by
  simp [pencil_def, Matrix.scalar_apply, Matrix.diagonal_apply]

/-- Algebra maps commute with forming `x • 1 + y • A`. -/
@[simp]
theorem map_pencil (f : R →ₐ[k] R') (x y : R) :
    (pencil A x y).map f = pencil A (f x) (f y) := by
  ext i j
  simp [pencil, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite f]

/-- The matrix `x • 1 + y • A` commutes with `A`. -/
theorem commute_pencil (x y : R) : Commute (A.map (algebraMap k R)) (pencil A x y) :=
  ((Matrix.scalar_commute x (Commute.all x) _).symm).add_right ((Commute.refl _).smul_right y)

/-- The coordinates `(x, y)` of a matrix `x • 1 + y • A` commuting with `A`, read off its first
column. -/
def pencilCoord (M : Matrix (Fin 2) (Fin 2) R) : Fin 2 → R :=
  ![M 0 0 - algebraMap k R (A 1 0)⁻¹ * M 1 0 * algebraMap k R (A 0 0),
    algebraMap k R (A 1 0)⁻¹ * M 1 0]

/-- The coordinate `x` of a matrix `M` commuting with `A`. -/
@[simp]
theorem pencilCoord_zero (M : Matrix (Fin 2) (Fin 2) R) :
    pencilCoord A M 0 = M 0 0 - algebraMap k R (A 1 0)⁻¹ * M 1 0 * algebraMap k R (A 0 0) := by
  rw [pencilCoord, Matrix.cons_val_zero]

/-- The coordinate `y` of a matrix `M` commuting with `A`. -/
@[simp]
theorem pencilCoord_one (M : Matrix (Fin 2) (Fin 2) R) :
    pencilCoord A M 1 = algebraMap k R (A 1 0)⁻¹ * M 1 0 := by
  rw [pencilCoord, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Algebra maps commute with reading off the coordinates `(x, y)`. -/
theorem map_pencilCoord (f : R →ₐ[k] R') (M : Matrix (Fin 2) (Fin 2) R) :
    f ∘ pencilCoord A M = pencilCoord A (M.map f) := by
  ext l
  fin_cases l <;> simp [pencilCoord]

/-- A matrix commuting with `A` is `x • 1 + y • A` for its coordinates `(x, y)`. -/
theorem pencil_pencilCoord (hA : A 1 0 ≠ 0) {M : Matrix (Fin 2) (Fin 2) R}
    (hM : Commute (A.map (algebraMap k R)) M) :
    pencil A (pencilCoord A M 0) (pencilCoord A M 1) = M := by
  have hu : algebraMap k R (A 1 0)⁻¹ * (A.map (algebraMap k R)) 1 0 = 1 := by
    rw [Matrix.map_apply, ← map_mul, inv_mul_cancel₀ hA, map_one]
  exact (eq_scalar_add_smul_of_commute_fin_two hu hM).symm

/-- The coordinates of `x • 1 + y • A` are `(x, y)`. -/
theorem pencilCoord_pencil (hA : A 1 0 ≠ 0) (v : Fin 2 → R) :
    pencilCoord A (pencil A (v 0) (v 1)) = v := by
  have h : algebraMap k R (A 1 0)⁻¹ * algebraMap k R (A 1 0) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hA, map_one]
  ext l
  fin_cases l <;>
    simp only [pencilCoord, Fin.isValue, pencil_apply, ↓reduceIte, one_ne_zero, zero_add,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
  · linear_combination (-(v 1 * algebraMap k R (A 0 0))) * h
  · linear_combination v 1 * h

/-- The norm form `N(x, y) = det (x • 1 + y • A)`. -/
def pencilNorm : MvPolynomial (Fin 2) k :=
  (pencil A (MvPolynomial.X 0) (MvPolynomial.X 1)).det

/-- The coordinate ring `k[x, y][1/N]` of the torus `{x • 1 + y • A}`. -/
abbrev PencilRing := Localization.Away (pencilNorm A)

/-- The determinant of `x • 1 + y • A` is a unit in `k[x, y][1/N]`. -/
theorem isUnit_det_pencil :
    IsUnit (pencil A (algebraMap (MvPolynomial (Fin 2) k) (PencilRing A) (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) k) (PencilRing A) (MvPolynomial.X 1))).det := by
  have h := congrArg Matrix.det
    (map_pencil A (IsScalarTower.toAlgHom k (MvPolynomial (Fin 2) k) (PencilRing A))
      (MvPolynomial.X 0) (MvPolynomial.X 1))
  simp only [IsScalarTower.coe_toAlgHom'] at h
  rw [← h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (pencilNorm A)

/-- The point `x • 1 + y • A` of `GL₂` over `k[x, y][1/N]`. -/
def pencilPoint : coordinateHopfAlgebra k 2 →ₐ[k] PencilRing A :=
  (generalLinearToPoint (R := k) 2
    (Matrix.GeneralLinearGroup.mk'' _ (isUnit_det_pencil A))).ofConv

/-- The point `pencilPoint A` sends the generic matrix to `x • 1 + y • A`. -/
@[simp]
theorem map_genericMatrix_pencilPoint :
    (genericMatrix k 2).map (pencilPoint A) =
      pencil A (algebraMap (MvPolynomial (Fin 2) k) (PencilRing A) (MvPolynomial.X 0))
        (algebraMap (MvPolynomial (Fin 2) k) (PencilRing A) (MvPolynomial.X 1)) := by
  ext i j
  rw [Matrix.map_apply, genericMatrix_apply, pencilPoint, generalLinearToPoint_apply,
    Matrix.GeneralLinearGroup.val_mk'']

variable {A}

/-- The algebra map `k[x, y][1/N] → R` attached to a point `ψ` of `GL₂` over `R` commuting
with `A`: it sends `(x, y)` to the coordinates of `ψ`. -/
def pencilLift (hA : A 1 0 ≠ 0) (ψ : coordinateHopfAlgebra k 2 →ₐ[k] R)
    (hψ : Commute (A.map (algebraMap k R)) ((genericMatrix k 2).map ψ)) :
    PencilRing A →ₐ[k] R :=
  IsLocalization.Away.liftAlgHom (pencilNorm A)
    (f := MvPolynomial.aeval (pencilCoord A ((genericMatrix k 2).map ψ))) <| by
      rw [pencilNorm, AlgHom.map_det, AlgHom.mapMatrix_apply, map_pencil, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, pencil_pencilCoord A hA hψ, ← AlgHom.mapMatrix_apply,
        ← AlgHom.map_det]
      exact (isUnit_det_genericMatrix k 2).map ψ

/-- The algebra map `pencilLift hA ψ hψ` evaluates a polynomial at the coordinates of `ψ`. -/
@[simp]
theorem pencilLift_algebraMap (hA : A 1 0 ≠ 0) (ψ : coordinateHopfAlgebra k 2 →ₐ[k] R)
    (hψ : Commute (A.map (algebraMap k R)) ((genericMatrix k 2).map ψ))
    (p : MvPolynomial (Fin 2) k) :
    pencilLift hA ψ hψ (algebraMap _ _ p) =
      MvPolynomial.aeval (pencilCoord A ((genericMatrix k 2).map ψ)) p := by
  simp [pencilLift]

/-- **The point `x • 1 + y • A` is universal among points commuting with `A`**: a point `ψ` of
`GL₂` commuting with `A` is the composite of `pencilPoint A` with `pencilLift hA ψ hψ`. -/
@[simp]
theorem pencilLift_comp_pencilPoint (hA : A 1 0 ≠ 0) (ψ : coordinateHopfAlgebra k 2 →ₐ[k] R)
    (hψ : Commute (A.map (algebraMap k R)) ((genericMatrix k 2).map ψ)) :
    (pencilLift hA ψ hψ).comp (pencilPoint A) = ψ := by
  refine coordinateHopfAlgebra_algHom_ext k 2 fun i j ↦ ?_
  have h : (genericMatrix k 2).map ((pencilLift hA ψ hψ).comp (pencilPoint A)) =
      (genericMatrix k 2).map ψ := by
    rw [AlgHom.coe_comp, ← Matrix.map_map, map_genericMatrix_pencilPoint, map_pencil,
      pencilLift_algebraMap, pencilLift_algebraMap, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      pencil_pencilCoord A hA hψ]
  simpa using congrFun (congrFun h i) j

/-- An algebra map out of `k[x, y][1/N]` is determined by its composite with `pencilPoint A`: the
factorization of `pencilLift_comp_pencilPoint` is unique. -/
theorem algHom_ext_pencilPoint (hA : A 1 0 ≠ 0) {f g : PencilRing A →ₐ[k] R}
    (h : f.comp (pencilPoint A) = g.comp (pencilPoint A)) : f = g := by
  have key (φ : PencilRing A →ₐ[k] R) :
      (fun i ↦ φ (algebraMap (MvPolynomial (Fin 2) k) (PencilRing A) (MvPolynomial.X i))) =
        pencilCoord A ((genericMatrix k 2).map (φ.comp (pencilPoint A))) := by
    rw [AlgHom.coe_comp, ← Matrix.map_map, map_genericMatrix_pencilPoint, map_pencil]
    exact (pencilCoord_pencil A hA _).symm
  refine IsLocalization.algHom_ext (Submonoid.powers (pencilNorm A))
    (MvPolynomial.algHom_ext fun i ↦ ?_)
  exact congrFun ((key f).trans (h ▸ (key g).symm)) i

variable (A) in
/-- **The centralizer of `A` in `GL₂` is the torus `{x • 1 + y • A}`**: the kernel of the point
`x • 1 + y • A` of `GL₂` over `k[x, y][1/N]` is the Hopf ideal of the centralizer of `A`. -/
theorem ker_pencilPoint (hA : A 1 0 ≠ 0) :
    RingHom.ker (pencilPoint A : coordinateHopfAlgebra k 2 →+* PencilRing A) =
      (centralizerHopfIdeal (coordinateHopfAlgebra k 2)
        (cotangentDualMatrixEquiv.symm A)).toIdeal := by
  refine le_antisymm (fun f hf ↦ ?_) ?_
  · have h := congrArg (pencilLift hA _ (commute_map_mkₐ_genericMatrix_centralizerHopfIdeal A))
      (show pencilPoint A f = 0 from RingHom.mem_ker.mp hf)
    rwa [← AlgHom.comp_apply, pencilLift_comp_pencilPoint, map_zero, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem] at h
  · rw [centralizerHopfIdeal_le_ker_iff_commute_map_genericMatrix, map_genericMatrix_pencilPoint]
    exact commute_pencil A _ _

end TauCeti.GeneralLinear
