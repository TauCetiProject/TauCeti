/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.LinearAlgebra.Matrix.Commute

/-!
# The Mumford–Tate group of an elliptic curve with complex multiplication

Let `E = ℂ/Λ` be a complex elliptic curve, and choose an `ℝ`-basis `b` of `ℂ` spanning the
rational structure `Λ ⊗ ℚ` of `H₁(E, ℚ)`. The Deligne torus acts on `H₁(E, ℝ) = ℂ` through the
tautological representation, a real point `z ∈ ℂˣ` acting by multiplication by `z`, and in the
basis `b` this is the homomorphism `h_b : S → GL_{2,ℝ}`
(`TauCeti.DeligneTorus.comoduleDeligneHom`).

Suppose that `E` has complex multiplication: some non-real `α ∈ ℂ` preserves the rational span
of `b`, so that multiplication by `α` has a rational matrix `A` in the basis `b`. Then the
centralizer of `A` in `GL₂` is the torus `Res_{K/ℚ} 𝔾ₘ` of the imaginary quadratic field
`K = ℚ(α)`, and this file proves that it is exactly the Mumford–Tate group:
`MT(H₁(E, ℚ)) = Res_{K/ℚ} 𝔾ₘ`. The inclusion `MT ⊆ Res_{K/ℚ} 𝔾ₘ` is
`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom`, since
multiplication by `α` commutes with the action of `S`. The point is the reverse inclusion.

## The argument

Write `L = ℚ[x, y][1/N]` for `N(x, y) = det (x • 1 + y • A)`, the norm form of `K` in the basis
`(1, α)`. The matrix `x • 1 + y • A` is a point of `GL₂` over `L` commuting with `A`, and every
point of `GL₂` over a `ℚ`-algebra `R` that commutes with `A` comes from a unique algebra map
`L → R`: since multiplication by `α` is not a real scalar, the lower-left entry of `A` is nonzero,
and a matrix commuting with `A` is determined by its first column
(`TauCeti.eq_scalar_add_smul_of_commute_fin_two`). Applied to the generic point of the centralizer,
this shows that a coordinate function on `GL₂` lies in the centralizer ideal as soon as it
vanishes at `x • 1 + y • A`.

Applied to the coefficient matrix of the representation, it factors the rational coordinate map
`O(GL₂) → O(S)` of `h_b` through `L`, and the map `L → O(S)` is injective: at the real point
`z = x₀ + y₀ α` of `S` it evaluates a polynomial at `(x₀, y₀)`, and these points cover
`ℝ² \ {0}`. So every rational function vanishing on `h_b(S)`, and in particular every function in
the Mumford–Tate ideal, lies in the centralizer ideal.

## Main declarations

* `TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal`: if
  multiplication by a non-real `α` has rational matrix `A` in the basis `b`, the Mumford–Tate
  group of `h_b` is the centralizer of `A` in `GL₂`.
* `TauCeti.DeligneTorus.mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq`:
  for the elliptic curve `ℂ/(ℤ + ℤτ)` with `τ ^ 2 = p + q τ`, `p, q ∈ ℚ`, in the basis `(1, τ)`,
  the Mumford–Tate group is the centralizer of `!![0, p; 1, q]`.
* `TauCeti.DeligneTorus.mumfordTateHopfIdeal_tautologicalComodule_eq_centralizerHopfIdeal`:
  `MT(H₁(ℂ/ℤ[i], ℚ)) = Res_{ℚ(i)/ℚ} 𝔾ₘ`, the centralizer of `J = [[0, -1], [1, 0]]`.

## References

* J. S. Milne, *Shimura varieties and moduli*, §6, Propositions 6.3–6.4 and Corollary 6.5,
  pp. 494–495, and the discussion of elliptic curves with complex multiplication there.
* J. S. Milne, *Introduction to Shimura varieties*, §2, the aside after Definition 2.16, p. 31.
-/

public section

open CategoryTheory _root_.CommHopfAlgCat TauCeti.CommHopfAlgCat TauCeti.GeneralLinear WithConv
open scoped TensorProduct

namespace TauCeti.DeligneTorus

/-- `O(S)` as a `ℚ`-algebra through `ℝ`, the target of the rational coordinate maps. -/
private noncomputable local instance : Algebra ℚ S := Algebra.compHom S (algebraMap ℚ ℝ)

private local instance : IsScalarTower ℚ ℝ S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-! ### Points of `GL₂` commuting with a rational matrix -/

section Pencil

variable (A : Matrix (Fin 2) (Fin 2) ℚ) {R R' : Type*} [CommRing R] [Algebra ℚ R] [CommRing R']
  [Algebra ℚ R']

/-- The matrix `x • 1 + y • A` over a `ℚ`-algebra. -/
private noncomputable def pencil (x y : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.scalar (Fin 2) x + y • A.map (algebraMap ℚ R)

private theorem map_pencil (f : R →ₐ[ℚ] R') (x y : R) :
    (pencil A x y).map f = pencil A (f x) (f y) := by
  ext i j
  simp [pencil, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite f]

/-- The coordinates `(x, y)` of a matrix `x • 1 + y • A` commuting with `A`, read off its first
column. -/
private noncomputable def pencilCoord (M : Matrix (Fin 2) (Fin 2) R) : Fin 2 → R :=
  ![M 0 0 - algebraMap ℚ R (A 1 0)⁻¹ * M 1 0 * algebraMap ℚ R (A 0 0),
    algebraMap ℚ R (A 1 0)⁻¹ * M 1 0]

private theorem map_pencilCoord (f : R →ₐ[ℚ] R') (M : Matrix (Fin 2) (Fin 2) R) :
    f ∘ pencilCoord A M = pencilCoord A (M.map f) := by
  ext k
  fin_cases k <;> simp [pencilCoord]

private theorem pencil_pencilCoord (hA : A 1 0 ≠ 0) {M : Matrix (Fin 2) (Fin 2) R}
    (hM : Commute (A.map (algebraMap ℚ R)) M) :
    pencil A (pencilCoord A M 0) (pencilCoord A M 1) = M := by
  have hu : algebraMap ℚ R (A 1 0)⁻¹ * (A.map (algebraMap ℚ R)) 1 0 = 1 := by
    rw [Matrix.map_apply, ← map_mul, inv_mul_cancel₀ hA, map_one]
  exact (eq_scalar_add_smul_of_commute_fin_two hu hM).symm

private theorem pencilCoord_pencil (hA : A 1 0 ≠ 0) (v : Fin 2 → R) :
    pencilCoord A (pencil A (v 0) (v 1)) = v := by
  have h : algebraMap ℚ R (A 1 0)⁻¹ * algebraMap ℚ R (A 1 0) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hA, map_one]
  ext k
  fin_cases k <;> simp [pencilCoord, pencil, Matrix.scalar_apply]
  · linear_combination (-(v 1 * algebraMap ℚ R (A 0 0))) * h
  · linear_combination v 1 * h

/-- The norm form `N(x, y) = det (x • 1 + y • A)`. -/
private noncomputable def normForm : MvPolynomial (Fin 2) ℚ :=
  (pencil A (MvPolynomial.X 0) (MvPolynomial.X 1)).det

/-- The coordinate ring `ℚ[x, y][1/N]` of the torus `{x • 1 + y • A}`. -/
private abbrev PencilRing := Localization.Away (normForm A)

private theorem isUnit_det_pencil :
    IsUnit (pencil A (algebraMap (MvPolynomial (Fin 2) ℚ) (PencilRing A) (MvPolynomial.X 0))
      (algebraMap (MvPolynomial (Fin 2) ℚ) (PencilRing A) (MvPolynomial.X 1))).det := by
  have h := congrArg Matrix.det
    (map_pencil A (IsScalarTower.toAlgHom ℚ (MvPolynomial (Fin 2) ℚ) (PencilRing A))
      (MvPolynomial.X 0) (MvPolynomial.X 1))
  simp only [IsScalarTower.coe_toAlgHom'] at h
  rw [← h, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (normForm A)

/-- The point `x • 1 + y • A` of `GL₂` over `ℚ[x, y][1/N]`. -/
private noncomputable def pencilPoint : coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] PencilRing A :=
  (generalLinearToPoint (R := ℚ) 2
    (Matrix.GeneralLinearGroup.mk'' _ (isUnit_det_pencil A))).ofConv

variable {A}

/-- The algebra map `ℚ[x, y][1/N] → R` attached to a point `ψ` of `GL₂` over `R` commuting
with `A`: it sends `(x, y)` to the coordinates of `ψ`. -/
private noncomputable def pencilLift (hA : A 1 0 ≠ 0)
    (ψ : coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] R)
    (hψ : Commute (A.map (algebraMap ℚ R)) ((genericMatrix ℚ 2).map ψ)) :
    PencilRing A →ₐ[ℚ] R :=
  IsLocalization.Away.liftAlgHom (normForm A)
    (f := MvPolynomial.aeval (pencilCoord A ((genericMatrix ℚ 2).map ψ))) <| by
      rw [normForm, AlgHom.map_det, AlgHom.mapMatrix_apply, map_pencil, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, pencil_pencilCoord A hA hψ, ← AlgHom.mapMatrix_apply,
        ← AlgHom.map_det]
      exact (isUnit_det_genericMatrix ℚ 2).map ψ

private theorem pencilLift_algebraMap (hA : A 1 0 ≠ 0)
    (ψ : coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] R)
    (hψ : Commute (A.map (algebraMap ℚ R)) ((genericMatrix ℚ 2).map ψ))
    (p : MvPolynomial (Fin 2) ℚ) :
    pencilLift hA ψ hψ (algebraMap _ _ p) =
      MvPolynomial.aeval (pencilCoord A ((genericMatrix ℚ 2).map ψ)) p := by
  rw [pencilLift, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

/-- **The point `x • 1 + y • A` is universal among points commuting with `A`**: a point `ψ` of
`GL₂` commuting with `A` is the composite of `pencilPoint A` with `pencilLift hA ψ hψ`. -/
private theorem pencilLift_comp_pencilPoint (hA : A 1 0 ≠ 0)
    (ψ : coordinateHopfAlgebra ℚ 2 →ₐ[ℚ] R)
    (hψ : Commute (A.map (algebraMap ℚ R)) ((genericMatrix ℚ 2).map ψ)) :
    (pencilLift hA ψ hψ).comp (pencilPoint A) = ψ := by
  refine coordinateHopfAlgebra_algHom_ext ℚ 2 fun i j ↦ ?_
  have h := congrFun (congrFun (map_pencil A (pencilLift hA ψ hψ)
    (algebraMap (MvPolynomial (Fin 2) ℚ) (PencilRing A) (MvPolynomial.X 0))
    (algebraMap (MvPolynomial (Fin 2) ℚ) (PencilRing A) (MvPolynomial.X 1))) i) j
  rw [pencilLift_algebraMap, pencilLift_algebraMap, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
    pencil_pencilCoord A hA hψ, Matrix.map_apply] at h
  rw [AlgHom.comp_apply, pencilPoint, generalLinearToPoint_apply,
    Matrix.GeneralLinearGroup.val_mk'', h, Matrix.map_apply, genericMatrix_apply]

/-- A coordinate function on `GL₂` vanishing at `x • 1 + y • A` lies in the centralizer ideal
of `A`. -/
private theorem mem_centralizerHopfIdeal_of_pencilPoint_eq_zero (hA : A 1 0 ≠ 0)
    {f : coordinateHopfAlgebra ℚ 2} (hf : pencilPoint A f = 0) :
    f ∈ centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
      ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm A) := by
  set I := (centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
    ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm A)).toIdeal
  -- the generic point of the centralizer commutes with `A`
  have hψ : Commute (A.map (algebraMap ℚ (coordinateHopfAlgebra ℚ 2 ⧸ I)))
      ((genericMatrix ℚ 2).map (Ideal.Quotient.mkₐ ℚ I)) := by
    have hA' : A.map (algebraMap ℚ (coordinateHopfAlgebra ℚ 2 ⧸ I)) =
        (A.map (algebraMap ℚ (coordinateHopfAlgebra ℚ 2))).map (Ideal.Quotient.mkₐ ℚ I) := by
      rw [Matrix.map_map]
      ext i j
      simp
    rw [hA', Commute, SemiconjBy, ← sub_eq_zero, ← AlgHom.mapMatrix_apply,
      ← AlgHom.mapMatrix_apply, ← map_mul, ← map_mul, ← map_sub]
    ext i j
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem, ← neg_mem_iff, ← Matrix.neg_apply, neg_sub]
    exact HopfIdeal.mem_toIdeal.mpr (commutator_entry_mem_centralizerHopfIdeal A i j)
  have h := congrArg (pencilLift hA _ hψ) hf
  rw [← AlgHom.comp_apply, pencilLift_comp_pencilPoint, map_zero, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem] at h
  exact HopfIdeal.mem_toIdeal.mp h

end Pencil

/-! ### The Mumford–Tate group of a CM elliptic curve -/

section Tautological

variable (b : Module.Basis (Fin 2) ℝ ℂ) {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℚ}

/-- If multiplication by a non-real `α` has matrix `A` in an `ℝ`-basis of `ℂ`, the lower-left
entry of `A` is nonzero: otherwise `α` would act on the first basis vector by a real scalar. -/
private theorem apply_one_zero_ne_zero (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    A 1 0 ≠ 0 := by
  intro h0
  have h10 : b.repr (α * b 0) 1 = 0 := by
    have := congrFun (congrFun hA 1) 0
    rw [Matrix.map_apply, h0, map_zero, LinearMap.toMatrix_apply, LinearMap.mulLeft_apply] at this
    exact this.symm
  have hsum := b.sum_repr (α * b 0)
  rw [Fin.sum_univ_two, h10, zero_smul, add_zero, Complex.real_smul] at hsum
  have hb0 : b 0 ≠ 0 := b.ne_zero 0
  have hα' : α = (b.repr (α * b 0) 0 : ℂ) := mul_right_cancel₀ hb0 hsum.symm
  apply hα
  rw [hα', Complex.ofReal_im]

/-- The real point `z ∈ ℂˣ` of `S` sends the coefficient matrix of the tautological
representation in the basis `b` to the matrix of multiplication by `z`. -/
private theorem map_coefficientMatrix_realPoint (z : ℂˣ) :
    letI := tautologicalComodule
    (Comodule.coefficientMatrix (C := S) b).map (realPointsMulEquiv.symm z).ofConv =
      LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (z : ℂ)) := by
  let := tautologicalComodule
  rw [← Comodule.toMatrix_endOfPoint]
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    endOfPoint_real_tautologicalComodule, Module.Basis.baseChange_repr_tmul,
    MulEquiv.apply_symm_apply, LinearMap.mulLeft_apply, smul_eq_mul, mul_one]

/-- The matrix of multiplication by `x + y α` is `x • 1 + y • A`. -/
private theorem toMatrix_mulLeft_add_mul
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) (x y : ℝ) :
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ ((x : ℂ) + y * α)) = pencil A x y := by
  have hl : LinearMap.mulLeft ℝ ((x : ℂ) + y * α) =
      x • LinearMap.id + y • LinearMap.mulLeft ℝ α := by
    ext v
    simp [add_mul, mul_assoc, Complex.real_smul]
  rw [hl, map_add, map_smul, map_smul, LinearMap.toMatrix_id, ← hA, pencil,
    Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

/-- The coefficient matrix of the tautological representation in the basis `b`, as the rational
coordinate map applied to the generic matrix, commutes with `A`. -/
private theorem commute_map_genericMatrix_rationalCoordinateMap
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    letI := tautologicalComodule
    Commute (A.map (algebraMap ℚ S))
      ((genericMatrix ℚ 2).map (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom) := by
  let := tautologicalComodule
  have hc : (genericMatrix ℚ 2).map (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom =
      Comodule.coefficientMatrix (C := S) b := by
    ext i j
    simp only [Matrix.map_apply, RingHom.toRatAlgHom_apply]
    exact rationalCoordinateMap_comoduleDeligneHom_genericMatrix b i j
  have hA' : A.map (algebraMap ℚ S) =
      (LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)).map (algebraMap ℝ S) := by
    rw [← hA, Matrix.map_map, IsScalarTower.algebraMap_eq ℚ ℝ S, RingHom.coe_comp]
  rw [hc, hA', Commute, SemiconjBy]
  exact ((Module.Basis.map_coact_iff_coefficientMatrix _ _ _).mp
    (map_mulLeft_comp_tautologicalComodule_coact α)).symm

/-- A polynomial killed by the lift `ℚ[x, y] → O(S)` of the coefficient matrix vanishes at every
nonzero real point `(x₀, y₀)`: there it is the value of the real point `x₀ + y₀ α` of `S`. -/
private theorem aeval_eq_zero_of_aeval_pencilCoord_eq_zero (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α))
    {p : MvPolynomial (Fin 2) ℚ}
    (hp : letI := tautologicalComodule
      MvPolynomial.aeval (pencilCoord A ((genericMatrix ℚ 2).map
        (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom)) p = 0)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) : MvPolynomial.aeval v p = 0 := by
  let := tautologicalComodule
  have hz : ((v 0 : ℂ) + v 1 * α) ≠ 0 := by
    intro hz
    have him : v 1 * α.im = 0 := by simpa using congrArg Complex.im hz
    have hv1 : v 1 = 0 := (mul_eq_zero.mp him).resolve_right hα
    have hv0 : v 0 = 0 := by simpa [hv1] using congrArg Complex.re hz
    exact hv (funext fun k ↦ by fin_cases k <;> simp [hv0, hv1])
  let g := realPointsMulEquiv.symm (Units.mk0 _ hz)
  have hP : g.ofConv.restrictScalars ℚ ∘ pencilCoord A ((genericMatrix ℚ 2).map
      (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom) = v := by
    have hc : ((genericMatrix ℚ 2).map
        (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom).map
          (g.ofConv.restrictScalars ℚ) =
        (Comodule.coefficientMatrix (C := S) b).map g.ofConv := by
      ext i j
      simp only [Matrix.map_apply, AlgHom.restrictScalars_apply, RingHom.toRatAlgHom_apply]
      rw [rationalCoordinateMap_comoduleDeligneHom_genericMatrix]
    rw [map_pencilCoord, hc, map_coefficientMatrix_realPoint, Units.val_mk0,
      toMatrix_mulLeft_add_mul b hA, pencilCoord_pencil A (apply_one_zero_ne_zero b hα hA)]
  have h := congrArg (g.ofConv.restrictScalars ℚ) hp
  rw [MvPolynomial.comp_aeval_apply, map_zero] at h
  rw [← hP]
  exact h

/-- The map `ℚ[x, y][1/N] → O(S)` through which the rational coordinate map of `h_b` factors is
injective. -/
private theorem injective_pencilLift_rationalCoordinateMap (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    letI := tautologicalComodule
    Function.Injective (pencilLift (apply_one_zero_ne_zero b hα hA)
      (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom
      (commute_map_genericMatrix_rationalCoordinateMap b hA)) := by
  let := tautologicalComodule
  refine (injective_iff_map_eq_zero _).mpr fun ℓ hℓ ↦ ?_
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (normForm A)) ℓ
  dsimp only at hℓ ⊢
  suffices p = 0 by rw [this, IsLocalization.mk'_zero]
  -- `p` vanishes on the box `(ℝ \ {0})²`, so it is zero
  apply MvPolynomial.map_injective _ (algebraMap ℚ ℝ).injective
  rw [map_zero]
  refine MvPolynomial.funext_set (fun _ ↦ {0}ᶜ) (fun _ ↦ (Set.finite_singleton 0).infinite_compl)
    fun v hv ↦ ?_
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_zero]
  refine aeval_eq_zero_of_aeval_pencilCoord_eq_zero b hα hA ?_
    fun h ↦ hv 0 (Set.mem_univ _) (by simp [h])
  rw [← pencilLift_algebraMap (apply_one_zero_ne_zero b hα hA) _
    (commute_map_genericMatrix_rationalCoordinateMap b hA),
    ← IsLocalization.mk'_spec (PencilRing A) p s, map_mul, hℓ, zero_mul]

/-- **The Mumford–Tate group of a CM elliptic curve is its CM torus.** Let `b` be an `ℝ`-basis of
`ℂ`, and let `α` be a non-real complex number such that multiplication by `α` has rational
matrix `A` in the basis `b`; that is, `α` is an imaginary quadratic number preserving the rational
span `V` of `b`, and `V = H₁(ℂ/Λ, ℚ)` for a lattice `Λ` with complex multiplication by `ℚ(α)`.
Then the Mumford–Tate group of the tautological representation of `S` in the basis `b` is the
centralizer of `A` in `GL₂`, the torus `Res_{ℚ(α)/ℚ} 𝔾ₘ`.

The hypothesis that `α` is not real is necessary: for `α = 1` and `A = 1` the centralizer is all
of `GL₂`, while the Mumford–Tate group of `H₁(ℂ/ℤ[i], ℚ)` is a proper subgroup
(`TauCeti.DeligneTorus.mumfordTateHopfIdeal_tautologicalComodule_ne_bot`). -/
theorem mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom b) =
      centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm A) := by
  let := tautologicalComodule
  refine le_antisymm (fun f hf ↦ ?_)
    (centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom _ _
      (map_mulLeft_comp_tautologicalComodule_coact α) _ hA)
  have hA0 := apply_one_zero_ne_zero b hα hA
  refine mem_centralizerHopfIdeal_of_pencilPoint_eq_zero hA0 <|
    injective_pencilLift_rationalCoordinateMap b hα hA ?_
  rw [← AlgHom.comp_apply, pencilLift_comp_pencilPoint, map_zero, RingHom.toRatAlgHom_apply,
    rationalCoordinateMap_apply]
  exact mem_rationalCoordinateKernel.mp
    (mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel _ (HopfIdeal.mem_toIdeal.mpr hf))

/-- **The Mumford–Tate group of `ℂ/(ℤ + ℤτ)` with complex multiplication.** Let `τ` satisfy
`τ ^ 2 = p + q τ` with `p, q ∈ ℚ`, and let `b` be the `ℝ`-basis `(1, τ)` of `ℂ`, spanning
`H₁(ℂ/(ℤ + ℤτ), ℚ)`. Multiplication by `τ` has matrix `!![0, p; 1, q]` in this basis, and the
Mumford–Tate group is its centralizer in `GL₂`, the torus `Res_{ℚ(τ)/ℚ} 𝔾ₘ`. -/
theorem mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq {τ : ℂ}
    (hb0 : b 0 = 1) (hb1 : b 1 = τ) {p q : ℚ} (hτ : τ ^ 2 = p + q * τ) :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom b) =
      centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm !![0, p; 1, q]) := by
  -- `τ` is not real, since `1` and `τ` are linearly independent over `ℝ`
  have hτ' : τ.im ≠ 0 := by
    intro h
    have hb : b 1 = τ.re • b 0 := by
      rw [hb0, hb1, Complex.real_smul, mul_one]
      exact Complex.ext (by simp) (by simp [h])
    have h1 := congrArg (fun v ↦ b.repr v 1) hb
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same] at h1
    simp at h1
  refine mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal b hτ' ?_
  have h0 : b.repr (τ * b 0) = Finsupp.single 1 1 := by
    rw [hb0, mul_one, ← hb1, Module.Basis.repr_self]
  have h1 : b.repr (τ * b 1) = Finsupp.single 0 (p : ℝ) + Finsupp.single 1 (q : ℝ) := by
    have hτb : τ * b 1 = (p : ℝ) • b 0 + (q : ℝ) • b 1 := by
      rw [hb0, hb1, ← sq, hτ, Complex.real_smul, Complex.real_smul]
      simp
    rw [hτb, map_add, map_smul, map_smul, Module.Basis.repr_self, Module.Basis.repr_self,
      Finsupp.smul_single_one, Finsupp.smul_single_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, h0, h1]

/-- **`MT(H₁(ℂ/ℤ[i], ℚ)) = Res_{ℚ(i)/ℚ} 𝔾ₘ`.** In the basis `(1, i)` of the tautological
representation of `S` on `ℂ`, the Mumford–Tate group is exactly the centralizer of
`J = [[0, -1], [1, 0]]` in `GL₂`; the inclusion of the Mumford–Tate group in it is
`TauCeti.DeligneTorus.centralizerHopfIdeal_le_mumfordTateHopfIdeal_tautologicalComodule`. -/
theorem mumfordTateHopfIdeal_tautologicalComodule_eq_centralizerHopfIdeal :
    letI := tautologicalComodule
    mumfordTateHopfIdeal (comoduleDeligneHom Complex.basisOneI) =
      centralizerHopfIdeal (coordinateHopfAlgebra ℚ 2)
        ((cotangentDualMatrixEquiv (k := ℚ) (n := 2)).symm !![0, -1; 1, 0]) := by
  have h := mumfordTateHopfIdeal_comoduleDeligneHom_eq_centralizerHopfIdeal_of_sq_eq
    Complex.basisOneI (τ := Complex.I) (p := -1) (q := 0) (by simp) (by simp) (by simp)
  simpa using h

end Tautological

end TauCeti.DeligneTorus
