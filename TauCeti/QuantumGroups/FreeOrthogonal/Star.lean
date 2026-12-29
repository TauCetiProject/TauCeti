/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import TauCeti.Algebra.Coalgebra.Star
public import TauCeti.Algebra.Star.ConjOpposite
public import TauCeti.QuantumGroups.FreeOrthogonal.FundamentalComodule
import TauCeti.Data.Matrix.Mul

/-!
# The star structure of a free orthogonal quantum group

Let `F` be an invertible complex matrix for which `F * F.map star` is a scalar matrix, where
`F.map star` is the entrywise conjugate of `F`; these are the parameters `F * F.map star = c • 1`,
`c ≠ 0`, of Banica's free orthogonal quantum group `O_F^+`, for which `c` is then automatically
real when `n` is nonempty. The coordinate algebra `FreeOrthogonalAlgebra F` carries the
conjugate-linear antimultiplicative involution exchanging the generators `u i j` and `ū i j`, so
that `ū` is the entrywise adjoint of the fundamental matrix `u`. The scalar condition is what
makes this involution respect the relation `u F = F ū`: its image is
`ū (F.map star) = (F.map star) u`, which follows from `F.map star = c F⁻¹`.

With this star structure the relations of `FreeOrthogonalAlgebra F` become those of Banica's
presentation: `u` is unitary and `u = F ū F⁻¹`. Star algebra maps out of `FreeOrthogonalAlgebra F`
into a complex star algebra `B` are exactly the matrices `v` over `B` that are unitary and
satisfy `v F = F (v.map star)` (`TauCeti.FreeOrthogonalAlgebra.starLiftEquiv`,
`TauCeti.FreeOrthogonalAlgebra.isGeneratorPair_map_star_iff`). The coproduct is a star
homomorphism, so `FreeOrthogonalAlgebra F` is a Hopf star algebra
(`TauCeti.FreeOrthogonalAlgebra.instStarCoalgebra`), whose antipode is the matrix adjoint of the
fundamental matrix: `S(u_ij) = u_ji*`.

## Main definitions

* `TauCeti.FreeOrthogonalAlgebra.instStarRing`: the star structure `u_ij* = ū_ij`.
* `TauCeti.FreeOrthogonalAlgebra.starLift`, `TauCeti.FreeOrthogonalAlgebra.starLiftEquiv`: the
  universal property of `FreeOrthogonalAlgebra F` as a complex star algebra.

## Main results

* `TauCeti.FreeOrthogonalAlgebra.fundamentalMatrix_mem_unitary`: `u` is unitary.
* `TauCeti.FreeOrthogonalAlgebra.fundamentalMatrix_eq_mul_map_star_mul`: `u = F ū F⁻¹`.
* `TauCeti.FreeOrthogonalAlgebra.isGeneratorPair_map_star_iff`: in a star algebra the defining
  relations for `(v, v.map star)` say that `v` is unitary and
  `v F = F (v.map star)`.
* `TauCeti.FreeOrthogonalAlgebra.instStarCoalgebra`: the coproduct is a star homomorphism.
* `TauCeti.FreeOrthogonalAlgebra.antipode_fundamentalMatrix_eq_star`: `S(u_ij) = u_ji*`.

## Implementation notes

As for `TauCeti.OqSL2.instStarRing`, the conjugate-linear antimultiplicative map is obtained from
the universal property of the presentation as a complex algebra map into the opposite algebra on
which complex scalars act through complex conjugation, `TauCeti.ConjOpposite`.

## References

* S. Wang and A. Van Daele, *Universal quantum groups*, Internat. J. Math. 7 (1996), 255–263.
* T. Banica, *Théorie des représentations du groupe quantique compact libre O(n)*,
  C. R. Acad. Sci. Paris Sér. I Math. 322 (1996), 241–244.
-/

public section

open Matrix HopfAlgebra
open scoped TensorProduct

namespace TauCeti.FreeOrthogonalAlgebra

variable {n : Type*} [Fintype n] [DecidableEq n] {F : Matrix n n ℂ}

/-! ### Pairs and the conjugate parameter -/

section IsGeneratorPair

variable {A : Type*} [Semiring A] [Algebra ℂ A]

/-- If `F` is invertible and `F * F.map star` is a scalar matrix, then the second matrix of a pair
satisfies the conjugate relation `w (F.map star) = (F.map star) v`. This is the image of the
relation `v F = F w` under the star structure. -/
theorem IsGeneratorPair.mul_map_star [Invertible F]
    (hF : F * F.map star ∈ Set.range (Matrix.scalar n)) {v w : Matrix n n A}
    (h : IsGeneratorPair F v w) :
    w * (F.map star).map (algebraMap ℂ A) = (F.map star).map (algebraMap ℂ A) * v := by
  obtain ⟨c, hc⟩ := hF
  -- `F * F.map star = c • 1` with `F` invertible gives `F.map star = c • F⁻¹`.
  have hstar : F.map star = c • ⅟F := by
    rw [← invOf_mul_cancel_left F (F.map star), ← hc, scalar_apply, ← smul_one_eq_diagonal,
      Matrix.mul_smul, Matrix.mul_one]
  have hmap : (c • ⅟F).map (algebraMap ℂ A) = c • (⅟F).map (algebraMap ℂ A) :=
    Matrix.map_smul (algebraMap ℂ A) c (map_smul (Algebra.linearMap ℂ A) c) (⅟F)
  rw [hstar, hmap, Matrix.mul_smul, Matrix.smul_mul, h.mul_map_invOf]

end IsGeneratorPair

/-! ### The star structure -/

section Star

open ConjOpposite

variable [Invertible F] [hF : Fact (F * F.map star ∈ Set.range (Matrix.scalar n))]

/-- The images of `u` and `ū` under the star structure, `ū` and `u`, as a pair in the conjugate
opposite algebra. -/
private theorem isGeneratorPair_star : IsGeneratorPair F
    ((conjFundamentalMatrix F).map toConj) ((fundamentalMatrix F).map toConj) where
  mul_transpose := by
    rw [← transpose_map, ← transpose_transpose (conjFundamentalMatrix F),
      ← transpose_mul_map_toConj, fundamentalMatrix_mul_transpose, transpose_one,
      Matrix.map_one _ toConj_zero toConj_one]
  transpose_mul := by
    rw [← transpose_map, ← transpose_transpose (conjFundamentalMatrix F),
      ← transpose_mul_map_toConj, transpose_mul_fundamentalMatrix, transpose_one,
      Matrix.map_one _ toConj_zero toConj_one]
  mul_map_algebraMap := by
    ext i j
    apply ofConj_injective
    have := congrFun (congrFun ((isGeneratorPair F).mul_map_star hF.out) i) j
    simp only [Matrix.mul_apply, map_apply] at this
    simp only [Matrix.mul_apply, map_apply, ofConj_sum, ofConj_mul, ofConj_toConj,
      ofConj_algebraMap]
    simpa only [Algebra.commutes] using this

/-- The conjugate-linear antimultiplicative map underlying the star structure. -/
private noncomputable def starFun (x : FreeOrthogonalAlgebra F) : FreeOrthogonalAlgebra F :=
  ofConj (lift isGeneratorPair_star x)

private theorem starFun_fundamentalMatrix (i j : n) :
    starFun (fundamentalMatrix F i j) = conjFundamentalMatrix F i j := by
  simp [starFun]

private theorem starFun_conjFundamentalMatrix (i j : n) :
    starFun (conjFundamentalMatrix F i j) = fundamentalMatrix F i j := by
  simp [starFun]

private theorem starFun_mul (x y : FreeOrthogonalAlgebra F) :
    starFun (x * y) = starFun y * starFun x := by
  simp only [starFun, map_mul, ofConj_mul]

private theorem starFun_add (x y : FreeOrthogonalAlgebra F) :
    starFun (x + y) = starFun x + starFun y := by
  simp only [starFun, map_add, ofConj_add]

private theorem starFun_smul (r : ℂ) (x : FreeOrthogonalAlgebra F) :
    starFun (r • x) = star r • starFun x := by
  simp only [starFun, map_smul, ofConj_smul]

private theorem starFun_algebraMap (r : ℂ) :
    starFun (algebraMap ℂ (FreeOrthogonalAlgebra F) r) =
      algebraMap ℂ (FreeOrthogonalAlgebra F) (star r) := by
  simp only [starFun, AlgHom.commutes, ofConj_algebraMap]

/-- For invertible `F` with `F * F.map star` scalar, the star structure of `O_F^+`: the
conjugate-linear antimultiplicative involution with `u_ij* = ū_ij` and `ū_ij* = u_ij`. -/
@[no_expose]
noncomputable instance instStarRing : StarRing (FreeOrthogonalAlgebra F) where
  star := starFun
  star_involutive x := by
    induction x using FreeOrthogonalAlgebra.induction with
    | algebraMap r => simp [starFun_algebraMap]
    | fundamentalMatrix i j => simp [starFun_fundamentalMatrix, starFun_conjFundamentalMatrix]
    | conjFundamentalMatrix i j =>
      simp [starFun_fundamentalMatrix, starFun_conjFundamentalMatrix]
    | add x y hx hy => simp only [starFun_add, hx, hy]
    | mul x y hx hy => simp only [starFun_mul, hx, hy]
  star_mul := starFun_mul
  star_add := starFun_add

/-- The star structure of `O_F^+` is conjugate-linear. -/
instance instStarModule : StarModule ℂ (FreeOrthogonalAlgebra F) where
  star_smul := starFun_smul

/-- The adjoint of an entry of `u` is the corresponding entry of `ū`. -/
@[simp]
theorem star_fundamentalMatrix_apply (i j : n) :
    star (fundamentalMatrix F i j) = conjFundamentalMatrix F i j :=
  starFun_fundamentalMatrix i j

/-- The adjoint of an entry of `ū` is the corresponding entry of `u`. -/
@[simp]
theorem star_conjFundamentalMatrix_apply (i j : n) :
    star (conjFundamentalMatrix F i j) = fundamentalMatrix F i j :=
  starFun_conjFundamentalMatrix i j

/-- The conjugate fundamental matrix is the entrywise adjoint of the fundamental matrix. -/
@[simp]
theorem map_star_fundamentalMatrix : (fundamentalMatrix F).map star = conjFundamentalMatrix F := by
  ext i j
  simp

/-- The fundamental matrix is the entrywise adjoint of the conjugate fundamental matrix. -/
@[simp]
theorem map_star_conjFundamentalMatrix :
    (conjFundamentalMatrix F).map star = fundamentalMatrix F := by
  ext i j
  simp

/-- The matrix adjoint of the fundamental matrix is `ūᵀ`. -/
theorem star_fundamentalMatrix : star (fundamentalMatrix F) = (conjFundamentalMatrix F)ᵀ := by
  rw [star_eq_conjTranspose, conjTranspose, transpose_map, map_star_fundamentalMatrix]

/-- The fundamental matrix of `O_F^+` is unitary. -/
theorem fundamentalMatrix_mem_unitary :
    fundamentalMatrix F ∈ unitary (Matrix n n (FreeOrthogonalAlgebra F)) := by
  rw [Unitary.mem_iff, star_fundamentalMatrix]
  exact ⟨transpose_mul_fundamentalMatrix F, fundamentalMatrix_mul_transpose F⟩

/-- In the coordinate basis, the fundamental comodule has a unitary coefficient matrix. -/
theorem coefficientMatrix_fundamentalComodule_mem_unitary (F : Matrix n n ℂ)
    [Invertible F] [Fact (F * F.map star ∈ Set.range (Matrix.scalar n))] :
    letI := fundamentalComodule F
    Comodule.coefficientMatrix (C := FreeOrthogonalAlgebra F) (Pi.basisFun ℂ n) ∈ unitary _ := by
  rw [coefficientMatrix_fundamentalComodule F]
  exact fundamentalMatrix_mem_unitary

/-- Banica's relation `u = F ū F⁻¹`. -/
theorem fundamentalMatrix_eq_mul_map_star_mul :
    fundamentalMatrix F = F.map (algebraMap ℂ _) * (fundamentalMatrix F).map star *
      (⅟F).map (algebraMap ℂ _) := by
  rw [map_star_fundamentalMatrix, Matrix.mul_assoc, (isGeneratorPair F).mul_map_invOf,
    ← Matrix.mul_assoc, Matrix.map_mul_map_eq_one _ _ (mul_invOf_self F), Matrix.one_mul]

/-! ### The universal property as a star algebra -/

/-- Two star algebra maps out of `FreeOrthogonalAlgebra F` agreeing on the entries of `u` are
equal. -/
@[ext high]
theorem starAlgHom_ext {B : Type*} [Semiring B] [Algebra ℂ B] [Star B]
    {f g : FreeOrthogonalAlgebra F →⋆ₐ[ℂ] B}
    (h : ∀ i j, f (fundamentalMatrix F i j) = g (fundamentalMatrix F i j)) : f = g := by
  have key : f.toAlgHom = g.toAlgHom :=
    hom_ext h fun i j ↦ by
      have := congrArg star (h i j)
      rwa [← map_star, ← map_star, star_fundamentalMatrix_apply] at this
  exact StarAlgHom.ext fun x ↦ DFunLike.congr_fun key x

section StarLift

variable {B : Type*} [Semiring B] [StarRing B] [Algebra ℂ B]

omit [Invertible F] hF in
/-- In a complex star algebra, a matrix `v` and its entrywise adjoint satisfy the defining
relations exactly when `v` is unitary and `v F = F (v.map star)`. -/
theorem isGeneratorPair_map_star_iff (v : Matrix n n B) :
    IsGeneratorPair F v (v.map star) ↔
      v ∈ unitary (Matrix n n B) ∧ v * F.map (algebraMap ℂ B) = F.map (algebraMap ℂ B) * v.map star
    := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose, transpose_map]
  exact ⟨fun h ↦ ⟨⟨h.transpose_mul, h.mul_transpose⟩, h.mul_map_algebraMap⟩,
    fun h ↦ ⟨h.1.2, h.1.1, h.2⟩⟩

variable [StarModule ℂ B]

private theorem lift_star {v : Matrix n n B} (h : IsGeneratorPair F v (v.map star))
    (x : FreeOrthogonalAlgebra F) : lift h (star x) = star (lift h x) := by
  induction x using FreeOrthogonalAlgebra.induction with
  | algebraMap r => simp [← algebraMap_star_comm]
  | fundamentalMatrix i j => simp
  | conjFundamentalMatrix i j => simp
  | add x y hx hy => simp only [star_add, map_add, hx, hy]
  | mul x y hx hy => simp only [star_mul, map_mul, hx, hy]

/-- The star algebra map out of `FreeOrthogonalAlgebra F` sending `u` to a unitary matrix `v` with
`v F = F (v.map star)`. -/
noncomputable def starLift {v : Matrix n n B} (h : IsGeneratorPair F v (v.map star)) :
    FreeOrthogonalAlgebra F →⋆ₐ[ℂ] B where
  toAlgHom := lift h
  map_star' := lift_star h

/-- The algebra map underlying `starLift h` is `lift h`. -/
@[simp]
theorem starLift_toAlgHom {v : Matrix n n B} (h : IsGeneratorPair F v (v.map star)) :
    (starLift h).toAlgHom = lift h := (rfl)

/-- `starLift h` sends `u` to `v`. -/
@[simp]
theorem starLift_fundamentalMatrix_apply {v : Matrix n n B} (h : IsGeneratorPair F v (v.map star))
    (i j : n) : starLift h (fundamentalMatrix F i j) = v i j :=
  lift_fundamentalMatrix_apply h i j

/-- `starLift h` sends `ū` to the entrywise adjoint of `v`. -/
@[simp]
theorem starLift_conjFundamentalMatrix_apply {v : Matrix n n B}
    (h : IsGeneratorPair F v (v.map star)) (i j : n) :
    starLift h (conjFundamentalMatrix F i j) = star (v i j) :=
  lift_conjFundamentalMatrix_apply h i j

/-- The universal property of `O_F^+`: star algebra maps out of `FreeOrthogonalAlgebra F`
correspond to the matrices `v` for which `v` and `v.map star` satisfy the defining relations, that
is to the unitary matrices with `v F = F (v.map star)`, through the image of `u`. -/
noncomputable def starLiftEquiv :
    (FreeOrthogonalAlgebra F →⋆ₐ[ℂ] B) ≃ {v : Matrix n n B // IsGeneratorPair F v (v.map star)}
    where
  toFun f := ⟨(fundamentalMatrix F).map f, by
    have h := (isGeneratorPair F).map f.toAlgHom
    simp only [StarAlgHom.coe_toAlgHom] at h
    convert h using 1
    ext i j
    rw [map_apply, map_apply, map_apply, ← map_star, star_fundamentalMatrix_apply]⟩
  invFun v := starLift v.property
  left_inv f := starAlgHom_ext fun i j ↦ by simp
  right_inv v := by
    ext i j
    simp

/-- The matrix attached to a star algebra map is the image of `u`. -/
@[simp]
theorem coe_starLiftEquiv_apply (f : FreeOrthogonalAlgebra F →⋆ₐ[ℂ] B) :
    (starLiftEquiv f : Matrix n n B) = (fundamentalMatrix F).map f := (rfl)

/-- The star algebra map attached to a matrix is `starLift`. -/
@[simp]
theorem starLiftEquiv_symm_apply (v : {v : Matrix n n B // IsGeneratorPair F v (v.map star)}) :
    starLiftEquiv.symm v = starLift v.property := (rfl)

end StarLift

/-! ### Compatibility with the Hopf structure -/

/-- The coproduct of `O_F^+` is a star homomorphism, so `FreeOrthogonalAlgebra F` is a Hopf star
algebra. -/
instance instStarCoalgebra : StarCoalgebra ℂ (FreeOrthogonalAlgebra F) where
  comul_star x := by
    induction x using FreeOrthogonalAlgebra.induction with
    | algebraMap r => simp [← algebraMap_star_comm]
    | fundamentalMatrix i j => simp [star_sum, TensorProduct.star_tmul]
    | conjFundamentalMatrix i j => simp [star_sum, TensorProduct.star_tmul]
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
    | mul x y hx hy => simp only [star_mul, Bialgebra.comul_mul, hx, hy]

/-- The antipode of `O_F^+` is the matrix adjoint of the fundamental matrix: `S(u_ij) = u_ji*`. -/
theorem antipode_fundamentalMatrix_eq_star (i j : n) :
    antipode ℂ (fundamentalMatrix F i j) = star (fundamentalMatrix F j i) := by
  rw [antipode_fundamentalMatrix, star_fundamentalMatrix_apply]

end Star

end TauCeti.FreeOrthogonalAlgebra
