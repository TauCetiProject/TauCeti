/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DeligneTorus.MumfordTate.Comodule
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Centralizer.FinTwo
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.PointAction
import TauCeti.LinearAlgebra.Complex.MulLeft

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
`L → R`: since multiplication by `α` is not a real scalar, the lower-left entry of `A` is nonzero
(`Complex.toMatrix_mulLeft_apply_ne_zero`), and a matrix commuting with `A` is determined by its
first column. So the kernel of the point `x • 1 + y • A` is the centralizer ideal
(`TauCeti.GeneralLinear.ker_pencilPoint`).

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

/-! ### The Mumford–Tate group of a CM elliptic curve -/

section Tautological

variable (b : Module.Basis (Fin 2) ℝ ℂ) {α : ℂ} {A : Matrix (Fin 2) (Fin 2) ℚ}

/-- If multiplication by a non-real `α` has rational matrix `A` in an `ℝ`-basis of `ℂ`, the
lower-left entry of `A` is nonzero (`Complex.toMatrix_mulLeft_apply_ne_zero`). -/
private theorem apply_one_zero_ne_zero (hα : α.im ≠ 0)
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    A 1 0 ≠ 0 := fun h ↦
  Complex.toMatrix_mulLeft_apply_ne_zero b hα (i := 1) (j := 0) (by decide)
    (by rw [← hA, Matrix.map_apply, h, map_zero])

/-- The real point `z ∈ ℂˣ` of `S` sends the coefficient matrix of the tautological
representation in the basis `b` to the matrix of multiplication by `z`. -/
private theorem map_coefficientMatrix_realPoint (z : ℂˣ) :
    letI := tautologicalComodule
    (Comodule.coefficientMatrix (C := S) b).map (realPointsMulEquiv.symm z).ofConv =
      LinearMap.toMatrix b b (LinearMap.mulLeft ℝ (z : ℂ)) := by
  let := tautologicalComodule
  rw [← Comodule.toMatrix_endOfPoint]
  ext i j
  simp only [LinearMap.toMatrix_apply, Module.Basis.baseChange_apply,
    endOfPoint_real_tautologicalComodule]
  simp

/-- The matrix of multiplication by `x + y α` is `x • 1 + y • A`. -/
private theorem toMatrix_mulLeft_add_mul
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) (x y : ℝ) :
    LinearMap.toMatrix b b (LinearMap.mulLeft ℝ ((x : ℂ) + y * α)) = pencil A x y := by
  have hl : LinearMap.mulLeft ℝ ((x : ℂ) + y * α) =
      x • LinearMap.id + y • LinearMap.mulLeft ℝ α := by
    ext v
    simp [add_mul, mul_assoc, Complex.real_smul]
  rw [hl, map_add, map_smul, map_smul, LinearMap.toMatrix_id, ← hA, pencil_def,
    Matrix.smul_one_eq_diagonal, Matrix.scalar_apply]

/-- The coefficient matrix of the tautological representation in the basis `b`, as the rational
coordinate map applied to the generic matrix, commutes with `A`. -/
private theorem commute_map_genericMatrix_rationalCoordinateMap
    (hA : A.map (algebraMap ℚ ℝ) = LinearMap.toMatrix b b (LinearMap.mulLeft ℝ α)) :
    letI := tautologicalComodule
    Commute (A.map (algebraMap ℚ S))
      ((genericMatrix ℚ 2).map (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom) := by
  let := tautologicalComodule
  -- the rational coordinate map kills the centralizer ideal, which contains the Mumford–Tate ideal
  have h := (centralizerHopfIdeal_le_ker_iff_commute _
    (toConv (rationalCoordinateMap (comoduleDeligneHom b)).toRatAlgHom)).mp fun x hx ↦ by
      rw [RingHom.mem_ker, ofConv_toConv, RingHom.toRatAlgHom_apply, rationalCoordinateMap_apply]
      exact mem_rationalCoordinateKernel.mp
        (mumfordTateHopfIdeal_toIdeal_le_rationalCoordinateKernel _
          (centralizerHopfIdeal_le_mumfordTateHopfIdeal_comoduleDeligneHom b _
            (map_mulLeft_comp_tautologicalComodule_coact α) A hA hx))
  rw [LinearEquiv.apply_symm_apply, pointsMulEquiv_apply,
    ← map_genericMatrix_eq_coe_pointToGeneralLinear] at h
  exact h.symm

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
        (Comodule.coefficientMatrix (C := S) b).map g.ofConv :=
      congrArg (Matrix.map · g.ofConv)
        (map_genericMatrix_rationalCoordinateMap_comoduleDeligneHom b)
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
  obtain ⟨⟨p, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (pencilNorm A)) ℓ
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
  rw [← HopfIdeal.mem_toIdeal, ← ker_pencilPoint A hA0, RingHom.mem_ker]
  refine injective_pencilLift_rationalCoordinateMap b hα hA ?_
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
