/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.InvariantPolynomial
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Polarization
public import TauCeti.LinearAlgebra.Matrix.Pfaffian.Polarization
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Geometry.Lie.Tangent.BlockDiagonal
import TauCeti.Geometry.Lie.Tangent.Differential
import TauCeti.Geometry.Lie.Tangent.Unitary
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.LinearAlgebra.Matrix.Alternating.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Block
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Congruence
import TauCeti.LinearAlgebra.Matrix.Pfaffian.Determinant
import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Instances.Matrix.Block.Basic

/-!
# Determinant coefficients and the Pfaffian as invariant polynomials

Let `ρ` be a representation of a Lie group `G` by square matrices of size `n` over a commutative
normed algebra `K`, with differential `dρ` at the identity, and let `c` be a scalar. This file
defines two families of invariant polynomials on the Lie algebra of `G`.

* `TauCeti.Lie.detInvariantPolynomial ρ c k` is the polynomial of degree `k` whose value at `X` is
  the coefficient of `T ^ k` in `det (1 + T c dρ(X))`. It is invariant because the determinant is
  invariant under conjugation. In degree `0` it is `1`, in degree `1` it is `c tr dρ(X)`, in degree
  `n` it is `det (c dρ(X))`, and above it is zero.
* `TauCeti.Lie.pfaffianInvariantPolynomial ρ hρ c h` is, for a representation by special orthogonal
  matrices of size `n = 2 k`, the polynomial of degree `k` whose value at `X` is the Pfaffian of
  `c dρ(X)`. It is invariant because `Pf(g A gᵀ) = det g Pf A` for skew-symmetric `A`. Its square is
  the determinant coefficient of degree `n`
  (`TauCeti.Lie.pfaffianInvariantPolynomial_apply_const_sq`).

Neither value contains a factorial or another hidden factor; the normalizations of the Chern,
Pontryagin and Euler forms enter through `c`.

For a representation that is block-diagonal along a homomorphism `φ : G₁ × G₂ → G`,
`ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)`, the determinant coefficients satisfy
`d_k(X ⊕ Y) = ∑_{i + j = k} d_i(X) d_j(Y)`
(`TauCeti.Lie.detInvariantPolynomial_apply_groupLieAlgebraMap`) and the Pfaffian is multiplicative
(`TauCeti.Lie.pfaffianInvariantPolynomial_apply_groupLieAlgebraMap`).

## Main definitions

* `TauCeti.Lie.detInvariantPolynomial`: the coefficients of `det (1 + T c dρ(X))`.
* `TauCeti.Lie.pfaffianInvariantPolynomial`: the Pfaffian of `c dρ(X)`.

## References

* Johan L. Dupont, *Fibre Bundles and Chern–Weil Theory*, Lecture Notes Series 69, Aarhus
  University, 2003, Chapter 9.
-/

public section

noncomputable section

open Finset Polynomial
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator

-- Use the operator-norm matrix topology for the differential of a matrix representation.
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace TauCeti.Lie

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I 1 G]
  {K : Type*} [NormedCommRing K] [NormedAlgebra 𝕜 K]
  {n : Type*} [Fintype n] [DecidableEq n] {k : ℕ}

/-! ### Coefficients of the determinant -/

omit [LieGroup I 1 G] [CharZero 𝕜] in
/-- The matrix `dρ(Ad_g X)` is the conjugate of `dρ(X)` by the invertible matrix `ρ g`. -/
private theorem mvfderiv_adjoint_eq_units_conj [LieGroup I 1 G] (ρ : G →* Matrix n n K) (g : G)
    (X : E) :
    mvfderiv I ρ 1 ((adjointContinuousLinearMap (I := I) g : E →L[𝕜] E) X) =
      (ρ.toHomUnits g).val * mvfderiv I ρ 1 X * (ρ.toHomUnits g).val⁻¹ := by
  refine (ρ.mvfderiv_adjointContinuousLinearMap g X).trans ?_
  rw [← Matrix.coe_units_inv, ← map_inv, MonoidHom.coe_toHomUnits, MonoidHom.coe_toHomUnits]

/-- The continuous multilinear map on the Lie algebra whose diagonal is the coefficient of `T ^ k`
in `det (1 + T c dρ(X))`. -/
private def detMultilinear (ρ : G →* Matrix n n K) (c : K) (k : ℕ) : E [×k]→L[𝕜] K where
  toMultilinearMap := ((k.factorial : 𝕜)⁻¹ •
    ((Matrix.detOneAddXSmulPolarization n K k).restrictScalars 𝕜)).compLinearMap
      fun _ ↦ (c • (mvfderiv I ρ 1 : E →L[𝕜] Matrix n n K)).toLinearMap
  cont := by
    have h : Continuous fun v : Fin k → E ↦ (k.factorial : 𝕜)⁻¹ • ∑ f : Fin k → n,
        Matrix.det (Matrix.of fun i j ↦
          (c • (mvfderiv I ρ 1 : E →L[𝕜] Matrix n n K)) (v i) (f i) (f j)) := by
      refine (continuous_finsetSum _ fun f _ ↦ Continuous.matrix_det ?_).const_smul _
      exact continuous_matrix fun i j ↦ Continuous.matrix_elem
        ((c • (mvfderiv I ρ 1 : E →L[𝕜] Matrix n n K)).continuous.comp (continuous_apply i)) _ _
    -- The scalar multiple, the restriction of scalars and the composition in `toMultilinearMap`
    -- unfold by definition to the scalar multiple of the polarization at the matrices `c dρ(v i)`.
    exact h.congr fun v ↦
      congrArg ((k.factorial : 𝕜)⁻¹ • ·) (Matrix.detOneAddXSmulPolarization_apply _).symm

omit [LieGroup I 1 G] [CharZero 𝕜] in
private theorem detMultilinear_apply (ρ : G →* Matrix n n K) (c : K) (k : ℕ) (v : Fin k → E) :
    detMultilinear (I := I) ρ c k v = (k.factorial : 𝕜)⁻¹ •
      Matrix.detOneAddXSmulPolarization n K k fun i ↦ c • mvfderiv I ρ 1 (v i) :=
  -- The scalar multiple, the restriction of scalars and the composition all unfold by definition.
  (rfl)

omit [LieGroup I 1 G] in
private theorem detMultilinear_apply_const (ρ : G →* Matrix n n K) (c : K) (k : ℕ) (X : E) :
    detMultilinear (I := I) ρ c k (fun _ ↦ X) =
      (Matrix.det (1 + (Polynomial.X : K[X]) • (c • mvfderiv I ρ 1 X).map C)).coeff k := by
  rw [detMultilinear_apply, Matrix.detOneAddXSmulPolarization_apply_const, ← nsmul_eq_mul]
  exact algebraMap_inv_natCast_smul_nsmul (K := 𝕜) (R := 𝕜)
    (Nat.cast_ne_zero.2 k.factorial_ne_zero) _

/-- **The coefficients of the determinant as invariant polynomials.** For a representation `ρ` of
`G` by square matrices and a scalar `c`, the invariant polynomial of degree `k` whose value at `X`
is the coefficient of `T ^ k` in `det (1 + T c dρ(X))`
(`TauCeti.Lie.detInvariantPolynomial_apply_const`). -/
def detInvariantPolynomial (ρ : G →* Matrix n n K) (c : K) (k : ℕ) :
    invariantPolynomials I G K k :=
  invariantPolynomialOfDiagonal (detMultilinear (I := I) ρ c k) fun g X ↦ by
    refine (detMultilinear_apply_const (I := I) ρ c k _).trans
      (Eq.trans ?_ (detMultilinear_apply_const (I := I) ρ c k X).symm)
    refine (congrArg (fun A : Matrix n n K ↦ (Matrix.det (1 + (Polynomial.X : K[X]) •
      (c • A).map C)).coeff k) (mvfderiv_adjoint_eq_units_conj (I := I) ρ g X)).trans ?_
    rw [Matrix.coeff_det_one_add_X_smul_smul, Matrix.coeff_det_one_add_X_smul_smul,
      Matrix.det_one_add_X_smul_units_conj]

/-- The value at `X` of the determinant polynomial of degree `k` is the coefficient of `T ^ k` in
`det (1 + T c dρ(X))`. -/
@[simp]
theorem detInvariantPolynomial_apply_const (ρ : G →* Matrix n n K) (c : K) (k : ℕ) (X : E) :
    (detInvariantPolynomial (I := I) ρ c k).val (fun _ ↦ X) =
      (Matrix.det (1 + (Polynomial.X : K[X]) • (c • mvfderiv I ρ 1 X).map C)).coeff k := by
  rw [detInvariantPolynomial, coe_invariantPolynomialOfDiagonal,
    ContinuousMultilinearMap.symmetrize_apply_const]
  exact detMultilinear_apply_const ρ c k X

/-- The polarization of the determinant polynomial of degree `k`: its value at `(X₁, …, X_k)` is
`1 / k!` times the sum, over all tuples `f : Fin k → n` of indices, of the determinants of the
`k × k` matrices with entries `(c dρ(Xᵢ)) (f i) (f j)`. -/
theorem detInvariantPolynomial_apply (ρ : G →* Matrix n n K) (c : K) (k : ℕ) (v : Fin k → E) :
    (detInvariantPolynomial (I := I) ρ c k).val v = (k.factorial : 𝕜)⁻¹ • ∑ f : Fin k → n,
      Matrix.det (Matrix.of fun i j ↦ (c • mvfderiv I ρ 1 (v i)) (f i) (f j)) := by
  have hsymm : ∀ (w : Fin k → E) (σ : Equiv.Perm (Fin k)),
      detMultilinear (I := I) ρ c k (w ∘ σ) = detMultilinear (I := I) ρ c k w := fun w σ ↦ by
    rw [detMultilinear_apply, detMultilinear_apply,
      ← Matrix.detOneAddXSmulPolarization_comp_perm (fun i ↦ c • mvfderiv I ρ 1 (w i)) σ]
    simp only [Function.comp_def]
  rw [detInvariantPolynomial, coe_invariantPolynomialOfDiagonal,
    ContinuousMultilinearMap.symmetrize_eq_self hsymm, detMultilinear_apply,
    Matrix.detOneAddXSmulPolarization_apply]

/-- In degree zero the determinant polynomial is `1`. -/
@[simp]
theorem detInvariantPolynomial_zero_apply (ρ : G →* Matrix n n K) (c : K) (v : Fin 0 → E) :
    (detInvariantPolynomial (I := I) ρ c 0).val v = 1 := by
  rw [Subsingleton.elim v fun _ ↦ 0, detInvariantPolynomial_apply_const,
    Matrix.coeff_det_one_add_X_smul_zero]

/-- In degree one the determinant polynomial is `X ↦ c tr dρ(X)`. -/
theorem detInvariantPolynomial_one_apply (ρ : G →* Matrix n n K) (c : K) (v : Fin 1 → E) :
    (detInvariantPolynomial (I := I) ρ c 1).val v = c * (mvfderiv I ρ 1 (v 0)).trace := by
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ congrArg v (Subsingleton.elim i 0)
  rw [hv, detInvariantPolynomial_apply_const, Matrix.coeff_det_one_add_X_smul_one,
    Matrix.trace_smul, smul_eq_mul]

/-- In degree the size `n` of the matrices the determinant polynomial is
`X ↦ det (c dρ(X))`. -/
theorem detInvariantPolynomial_card_apply_const (ρ : G →* Matrix n n K) (c : K) (X : E) :
    (detInvariantPolynomial (I := I) ρ c (Fintype.card n)).val (fun _ ↦ X) =
      (c • mvfderiv I ρ 1 X).det := by
  rw [detInvariantPolynomial_apply_const, Matrix.coeff_det_one_add_X_smul_card]

/-- The determinant polynomials vanish in degrees above the size of the matrices. -/
theorem detInvariantPolynomial_eq_zero (ρ : G →* Matrix n n K) (c : K) (hk : Fintype.card n < k) :
    detInvariantPolynomial (I := I) ρ c k = 0 :=
  invariantPolynomials_ext fun X ↦ (detInvariantPolynomial_apply_const ρ c k X).trans
    (Matrix.coeff_det_one_add_X_smul_eq_zero _ hk)

omit [CharZero 𝕜] in
/-- For a representation by orthogonal matrices, the values `c dρ(X)` are skew-symmetric. -/
private theorem transpose_smul_mvfderiv {ρ : G →* Matrix n n K}
    (hρ : ∀ g, ρ g ∈ Matrix.orthogonalGroup n K) (c : K) (X : E) :
    (c • mvfderiv I ρ 1 X)ᵀ = -(c • mvfderiv I ρ 1 X) := by
  rw [Matrix.transpose_smul, ρ.transpose_mvfderiv_one hρ X, smul_neg]

/-- For a representation by orthogonal matrices, the determinant polynomials vanish in odd
degrees. -/
theorem detInvariantPolynomial_eq_zero_of_odd (ρ : G →* Matrix n n K)
    (hρ : ∀ g, ρ g ∈ Matrix.orthogonalGroup n K) (c : K) (hk : Odd k) :
    detInvariantPolynomial (I := I) ρ c k = 0 := by
  refine invariantPolynomials_ext fun X ↦ (detInvariantPolynomial_apply_const ρ c k X).trans ?_
  have h := Matrix.two_mul_coeff_det_one_add_X_smul_eq_zero_of_odd
    (transpose_smul_mvfderiv (I := I) hρ c X) hk
  rw [two_mul, ← two_smul 𝕜] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- Changing the scalar `c` to `a c` multiplies the determinant polynomial of degree `k` by
`a ^ k`. -/
theorem detInvariantPolynomial_mul_apply_const (ρ : G →* Matrix n n K) (a c : K) (k : ℕ) (X : E) :
    (detInvariantPolynomial (I := I) ρ (a * c) k).val (fun _ ↦ X) =
      a ^ k * (detInvariantPolynomial (I := I) ρ c k).val fun _ ↦ X := by
  rw [detInvariantPolynomial_apply_const, detInvariantPolynomial_apply_const, mul_smul,
    Matrix.coeff_det_one_add_X_smul_smul]

/-- **Pullback of the determinant polynomials**: along a homomorphism `φ : G' → G` the determinant
polynomials of `ρ` pull back to those of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_detInvariantPolynomial {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
    {φ : G' →* G} (hφ : MDifferentiableAt I' I φ 1) {ρ : G →* Matrix n n K}
    (hρ : MDifferentiableAt I 𝓘(𝕜, Matrix n n K) ρ 1) (c : K) (k : ℕ) :
    invariantPolynomialComap (I' := I') φ (detInvariantPolynomial (I := I) ρ c k) =
      detInvariantPolynomial (I := I') (ρ.comp φ) c k := by
  refine invariantPolynomials_ext fun X ↦ ?_
  have hd : mvfderiv I' (ρ.comp φ) 1 X = mvfderiv I ρ 1 (φ.groupLieAlgebraMap I' I X) :=
    MonoidHom.mvfderiv_comp_one_apply hρ hφ X
  rw [detInvariantPolynomial_apply_const, hd, invariantPolynomialComap_apply]
  exact detInvariantPolynomial_apply_const ρ c k _

/-- **Change of coefficients**: if `ρ'` is `ρ` with a continuous algebra homomorphism `f : K → K'`
applied to the matrix entries, for instance the complexification of a real representation, then the
determinant polynomials of `ρ'` are the values under `f` of those of `ρ`. The representation `ρ`
need only be differentiable at the identity when `ρ'` is: otherwise both differentials are zero. -/
theorem detInvariantPolynomial_eq_invariantPolynomialMapCoeff {K' : Type*} [NormedCommRing K']
    [NormedAlgebra 𝕜 K'] (f : K →A[𝕜] K') {ρ : G →* Matrix n n K}
    {ρ' : G →* Matrix n n K'}
    (hρ : MDifferentiableAt I 𝓘(𝕜, Matrix n n K') ρ' 1 →
      MDifferentiableAt I 𝓘(𝕜, Matrix n n K) ρ 1)
    (hρ' : ∀ g, ρ' g = (ρ g).map f) (c : K) (k : ℕ) :
    detInvariantPolynomial (I := I) ρ' (f c) k =
      invariantPolynomialMapCoeff f.toContinuousLinearMap
        (detInvariantPolynomial (I := I) ρ c k) := by
  let L : Matrix n n K →L[𝕜] Matrix n n K' := f.toContinuousLinearMap.mapMatrix
  have hd (X : E) : mvfderiv I ρ' 1 X = (mvfderiv I ρ 1 X).map f := by
    by_cases hρ₀ : MDifferentiableAt I 𝓘(𝕜, Matrix n n K) ρ 1
    swap
    · simp only [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hρ₀,
        mfderiv_zero_of_not_mdifferentiableAt (mt hρ hρ₀), ContinuousLinearMap.comp_zero,
        zero_apply]
      exact (Matrix.map_zero f (map_zero f)).symm
    have h : (ρ' : G → Matrix n n K') = L ∘ ρ := _root_.funext fun g ↦
      (hρ' g).trans (f.toContinuousLinearMap.mapMatrix_apply (ρ g)).symm
    rw [h]
    exact (L.mvfderiv_comp_apply hρ₀ X).trans (f.toContinuousLinearMap.mapMatrix_apply _)
  refine invariantPolynomials_ext fun X ↦ ?_
  rw [invariantPolynomialMapCoeff_apply, detInvariantPolynomial_apply_const,
    detInvariantPolynomial_apply_const, hd]
  have hs : f c • (mvfderiv I ρ 1 X).map f = (c • mvfderiv I ρ 1 X).map (f : K →+* K') :=
    Matrix.ext fun i j ↦ (map_mul f c _).symm
  rw [hs]
  exact Matrix.coeff_det_one_add_X_smul_map (f : K →+* K') _ k

/-! ### The Pfaffian -/

section Pfaffian

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The continuous multilinear map on the Lie algebra whose diagonal is the Pfaffian of
`c dρ(X)`. -/
private def pfaffianMultilinear (ρ : G →* Matrix α α K) (c : K) (h : Fintype.card α = 2 * k) :
    E [×k]→L[𝕜] K where
  toMultilinearMap := (((2 ^ k * k.factorial : ℕ) : 𝕜)⁻¹ •
    ((Matrix.pfaffianPolarization K h).restrictScalars 𝕜)).compLinearMap
      fun _ ↦ (c • (mvfderiv I ρ 1 : E →L[𝕜] Matrix α α K)).toLinearMap
  cont := by
    have hc : Continuous fun v : Fin k → E ↦ ((2 ^ k * k.factorial : ℕ) : 𝕜)⁻¹ •
        Matrix.pfaffianPolarization K h
          fun i ↦ (c • (mvfderiv I ρ 1 : E →L[𝕜] Matrix α α K)) (v i) := by
      simp only [Matrix.pfaffianPolarization_apply]
      refine (continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
        (continuous_finsetProd _ fun j _ ↦ Continuous.matrix_elem ?_ _ _)).const_smul _
      exact (c • (mvfderiv I ρ 1 : E →L[𝕜] Matrix α α K)).continuous.comp (continuous_apply j)
    -- The scalar multiple, the restriction of scalars and the composition in `toMultilinearMap`
    -- unfold by definition to the function in `hc`.
    exact hc

omit [LieGroup I 1 G] [CharZero 𝕜] in
private theorem pfaffianMultilinear_apply (ρ : G →* Matrix α α K) (c : K)
    (h : Fintype.card α = 2 * k) (v : Fin k → E) :
    pfaffianMultilinear (I := I) ρ c h v = ((2 ^ k * k.factorial : ℕ) : 𝕜)⁻¹ •
      Matrix.pfaffianPolarization K h fun i ↦ c • mvfderiv I ρ 1 (v i) :=
  -- The scalar multiple, the restriction of scalars and the composition all unfold by definition.
  (rfl)

/-- For a representation by orthogonal matrices, the values `c dρ(X)` have zero diagonal. -/
private theorem smul_mvfderiv_diag_eq_zero {ρ : G →* Matrix α α K}
    (hρ : ∀ g, ρ g ∈ Matrix.orthogonalGroup α K) (c : K) (X : E) (i : α) :
    (c • mvfderiv I ρ 1 X) i i = 0 := by
  refine Matrix.diag_eq_zero_of_transpose_eq_neg (transpose_smul_mvfderiv hρ c X) (fun x hx ↦ ?_) i
  rw [← two_smul 𝕜] at hx
  exact (smul_eq_zero.1 hx).resolve_left two_ne_zero

private theorem pfaffianMultilinear_apply_const {ρ : G →* Matrix α α K}
    (hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α K) (c : K) (h : Fintype.card α = 2 * k)
    (X : E) :
    pfaffianMultilinear (I := I) ρ c h (fun _ ↦ X) = (c • mvfderiv I ρ 1 X).pfaffian := by
  have hcast : (2 ^ k * k.factorial : K) = ((2 ^ k * k.factorial : ℕ) : K) := by norm_cast
  rw [pfaffianMultilinear_apply, Matrix.pfaffianPolarization_apply_const h
    (transpose_smul_mvfderiv (fun g ↦ (Matrix.mem_specialOrthogonalGroup_iff.1 (hρ g)).1) c X),
    hcast, ← nsmul_eq_mul]
  exact algebraMap_inv_natCast_smul_nsmul (K := 𝕜) (R := 𝕜)
    (Nat.cast_ne_zero.2 (by positivity)) _

/-- **The Pfaffian as an invariant polynomial.** For a representation `ρ` of `G` by special
orthogonal matrices of size `2 k`, indexed by a finite linear order, and a scalar `c`, the invariant
polynomial of degree `k` whose value at `X` is the Pfaffian of the skew-symmetric matrix `c dρ(X)`
(`TauCeti.Lie.pfaffianInvariantPolynomial_apply_const`). -/
def pfaffianInvariantPolynomial (ρ : G →* Matrix α α K)
    (hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α K) (c : K) (h : Fintype.card α = 2 * k) :
    invariantPolynomials I G K k :=
  invariantPolynomialOfDiagonal (pfaffianMultilinear (I := I) ρ c h) fun g X ↦ by
    have hg := Matrix.mem_specialOrthogonalGroup_iff.1 (hρ g)
    have hinv : (ρ g)ᵀ = ρ g⁻¹ := left_inv_eq_right_inv
      ((Matrix.mem_orthogonalGroup_iff' α K).1 hg.1) (map_mul_eq_one ρ (mul_inv_cancel g))
    have hO (g : G) : ρ g ∈ Matrix.orthogonalGroup α K :=
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hρ g)).1
    refine (pfaffianMultilinear_apply_const hρ c h _).trans
      (Eq.trans ?_ (pfaffianMultilinear_apply_const hρ c h X).symm)
    refine (congrArg (fun A : Matrix α α K ↦ (c • A).pfaffian)
      (ρ.mvfderiv_adjointContinuousLinearMap g X)).trans ?_
    rw [← hinv, ← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.pfaffian_mul_mul_transpose _ _
      (transpose_smul_mvfderiv hO c X) (smul_mvfderiv_diag_eq_zero hO c X), hg.2, one_mul]

variable {ρ : G →* Matrix α α K} {hρ : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup α K}

/-- The value at `X` of the Pfaffian polynomial is the Pfaffian of `c dρ(X)`. -/
@[simp]
theorem pfaffianInvariantPolynomial_apply_const (c : K) (h : Fintype.card α = 2 * k) (X : E) :
    (pfaffianInvariantPolynomial (I := I) ρ hρ c h).val (fun _ ↦ X) =
      (c • mvfderiv I ρ 1 X).pfaffian := by
  rw [pfaffianInvariantPolynomial, coe_invariantPolynomialOfDiagonal,
    ContinuousMultilinearMap.symmetrize_apply_const]
  exact pfaffianMultilinear_apply_const hρ c h X

/-- The polarization of the Pfaffian polynomial: its value at `(X₁, …, X_k)` is `1 / (2 ^ k k!)`
times the value of `Matrix.pfaffianPolarization` at the matrices `c dρ(Xᵢ)`. -/
theorem pfaffianInvariantPolynomial_apply (c : K) (h : Fintype.card α = 2 * k) (v : Fin k → E) :
    (pfaffianInvariantPolynomial (I := I) ρ hρ c h).val v = ((2 ^ k * k.factorial : ℕ) : 𝕜)⁻¹ •
      Matrix.pfaffianPolarization K h fun i ↦ c • mvfderiv I ρ 1 (v i) := by
  have hsymm : ∀ (w : Fin k → E) (σ : Equiv.Perm (Fin k)),
      pfaffianMultilinear (I := I) ρ c h (w ∘ σ) = pfaffianMultilinear (I := I) ρ c h w :=
    fun w σ ↦ by
      rw [pfaffianMultilinear_apply, pfaffianMultilinear_apply,
        ← Matrix.pfaffianPolarization_comp_perm h (fun i ↦ c • mvfderiv I ρ 1 (w i)) σ]
      simp only [Function.comp_def]
  rw [pfaffianInvariantPolynomial, coe_invariantPolynomialOfDiagonal,
    ContinuousMultilinearMap.symmetrize_eq_self hsymm, pfaffianMultilinear_apply]

/-- **The square of the Pfaffian polynomial** is the determinant polynomial of top degree. -/
theorem pfaffianInvariantPolynomial_apply_const_sq (c : K) (h : Fintype.card α = 2 * k) (X : E) :
    ((pfaffianInvariantPolynomial (I := I) ρ hρ c h).val fun _ ↦ X) ^ 2 =
      (detInvariantPolynomial (I := I) ρ c (2 * k)).val fun _ ↦ X := by
  have hO (g : G) : ρ g ∈ Matrix.orthogonalGroup α K :=
    (Matrix.mem_specialOrthogonalGroup_iff.1 (hρ g)).1
  rw [← h, detInvariantPolynomial_card_apply_const, pfaffianInvariantPolynomial_apply_const,
    Matrix.pfaffian_sq _ (transpose_smul_mvfderiv hO c X) (smul_mvfderiv_diag_eq_zero hO c X)]

/-- **Pullback of the Pfaffian polynomial**: along a homomorphism `φ : G' → G` the Pfaffian
polynomial of `ρ` pulls back to that of `ρ ∘ φ`. -/
theorem invariantPolynomialComap_pfaffianInvariantPolynomial {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' 1 G']
    {φ : G' →* G} (hφ : MDifferentiableAt I' I φ 1)
    (hρd : MDifferentiableAt I 𝓘(𝕜, Matrix α α K) ρ 1) (c : K) (h : Fintype.card α = 2 * k) :
    invariantPolynomialComap (I' := I') φ (pfaffianInvariantPolynomial (I := I) ρ hρ c h) =
      pfaffianInvariantPolynomial (I := I') (ρ.comp φ) (fun g ↦ hρ (φ g)) c h := by
  refine invariantPolynomials_ext fun X ↦ ?_
  have hd : mvfderiv I' (ρ.comp φ) 1 X = mvfderiv I ρ 1 (φ.groupLieAlgebraMap I' I X) :=
    MonoidHom.mvfderiv_comp_one_apply hρd hφ X
  rw [pfaffianInvariantPolynomial_apply_const, hd, invariantPolynomialComap_apply]
  exact pfaffianInvariantPolynomial_apply_const c h _

end Pfaffian

/-! ### Block-diagonal representations -/

section BlockDiagonal

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners 𝕜 E₁ H₁} {G₁ : Type*} [TopologicalSpace G₁] [ChartedSpace H₁ G₁]
  [Group G₁] [LieGroup I₁ 1 G₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners 𝕜 E₂ H₂} {G₂ : Type*} [TopologicalSpace G₂] [ChartedSpace H₂ G₂]
  [Group G₂] [LieGroup I₂ 1 G₂] {φ : G₁ × G₂ →* G}

/-- **The product formula for the determinant polynomials.** If `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)` for a
homomorphism `φ : G₁ × G₂ → G`, then `d_k(dφ(X, Y)) = ∑_{i + j = k} d_i(X) d_j(Y)` for the
determinant polynomials `d` of `ρ`, `ρ₁` and `ρ₂`. -/
theorem detInvariantPolynomial_apply_groupLieAlgebraMap {m : Type*} [Fintype m] [DecidableEq m]
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1) {ρ : G →* Matrix (n ⊕ m) (n ⊕ m) K}
    (hρ : MDifferentiableAt I 𝓘(𝕜, Matrix (n ⊕ m) (n ⊕ m) K) ρ 1)
    {ρ₁ : G₁ →* Matrix n n K} {ρ₂ : G₂ →* Matrix m m K}
    (hφρ : ∀ g, ρ (φ g) = Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)) (c : K) (k : ℕ)
    (X : E₁ × E₂) :
    (detInvariantPolynomial (I := I) ρ c k).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      ∑ p ∈ antidiagonal k, (detInvariantPolynomial (I := I₁) ρ₁ c p.1).val (fun _ ↦ X.1) *
        (detInvariantPolynomial (I := I₂) ρ₂ c p.2).val fun _ ↦ X.2 := by
  obtain ⟨hρ₁, hρ₂⟩ := MonoidHom.mdifferentiableAt_of_eq_fromBlocks_submatrix hφ hρ
    (Equiv.refl _) hφρ
  let j : Matrix n n K × Matrix m m K →L[𝕜] Matrix (n ⊕ m) (n ⊕ m) K :=
    (Matrix.fromBlocksContinuousAlgHom 𝕜 n m K).toContinuousLinearMap
  have hj (p : Matrix n n K × Matrix m m K) : j p = Matrix.fromBlocks p.1 0 0 p.2 :=
    Matrix.fromBlocksContinuousAlgHom_apply p
  refine (detInvariantPolynomial_apply_const ρ c k _).trans ?_
  rw [φ.mvfderiv_groupLieAlgebraMap_prod hφ hρ hρ₁ hρ₂ j
    (fun g ↦ (hφρ g).trans (hj (ρ₁ g.1, ρ₂ g.2)).symm) X, hj]
  simp only [detInvariantPolynomial_apply_const,
    ← Matrix.coeff_det_one_add_X_smul_fromBlocks_zero₂₁ _ 0]
  rw [Matrix.fromBlocks_smul, smul_zero, smul_zero]

/-- **The product formula for the Pfaffian polynomials.** If `ρ(φ(g, h)) = ρ₁(g) ⊕ ρ₂(h)` for a
homomorphism `φ : G₁ × G₂ → G`, with the indices of `ρ₁` listed before those of `ρ₂`, then
`Pf(dφ(X, Y)) = Pf(X) Pf(Y)` for the Pfaffian polynomials of `ρ`, `ρ₁` and `ρ₂`. -/
theorem pfaffianInvariantPolynomial_apply_groupLieAlgebraMap {α β : Type*} [Fintype α]
    [LinearOrder α] [Fintype β] [LinearOrder β] {k₁ k₂ : ℕ}
    (hφ : MDifferentiableAt (I₁.prod I₂) I φ 1) {ρ : G →* Matrix (α ⊕ₗ β) (α ⊕ₗ β) K}
    (hρ : MDifferentiableAt I 𝓘(𝕜, Matrix (α ⊕ₗ β) (α ⊕ₗ β) K) ρ 1)
    (hρS : ∀ g, ρ g ∈ Matrix.specialOrthogonalGroup (α ⊕ₗ β) K)
    {ρ₁ : G₁ →* Matrix α α K} (hρ₁S : ∀ g, ρ₁ g ∈ Matrix.specialOrthogonalGroup α K)
    {ρ₂ : G₂ →* Matrix β β K} (hρ₂S : ∀ g, ρ₂ g ∈ Matrix.specialOrthogonalGroup β K)
    (hφρ : ∀ g, ρ (φ g) = (Matrix.fromBlocks (ρ₁ g.1) 0 0 (ρ₂ g.2)).submatrix ofLex ofLex) (c : K)
    (h : Fintype.card (α ⊕ₗ β) = 2 * k) (h₁ : Fintype.card α = 2 * k₁)
    (h₂ : Fintype.card β = 2 * k₂) (X : E₁ × E₂) :
    (pfaffianInvariantPolynomial (I := I) ρ hρS c h).val
        (fun _ ↦ φ.groupLieAlgebraMap (I₁.prod I₂) I X) =
      (pfaffianInvariantPolynomial (I := I₁) ρ₁ hρ₁S c h₁).val (fun _ ↦ X.1) *
        (pfaffianInvariantPolynomial (I := I₂) ρ₂ hρ₂S c h₂).val fun _ ↦ X.2 := by
  obtain ⟨hρ₁, hρ₂⟩ := MonoidHom.mdifferentiableAt_of_eq_fromBlocks_submatrix hφ hρ ofLex hφρ
  let j : Matrix α α K × Matrix β β K →L[𝕜] Matrix (α ⊕ₗ β) (α ⊕ₗ β) K :=
    ContinuousLinearMap.comp
      ⟨(Matrix.reindexLinearEquiv 𝕜 K toLex toLex).toLinearMap, continuous_id.matrix_submatrix _ _⟩
      (Matrix.fromBlocksContinuousAlgHom 𝕜 α β K).toContinuousLinearMap
  have hj (p : Matrix α α K × Matrix β β K) :
      j p = (Matrix.fromBlocks p.1 0 0 p.2).submatrix ofLex ofLex := by
    -- Reindexing along `toLex` is the submatrix along its inverse `ofLex` by definition.
    change (Matrix.fromBlocksContinuousAlgHom 𝕜 α β K p).submatrix ofLex ofLex = _
    rw [Matrix.fromBlocksContinuousAlgHom_apply]
  refine (pfaffianInvariantPolynomial_apply_const c h _).trans ?_
  refine (congrArg (fun A : Matrix (α ⊕ₗ β) (α ⊕ₗ β) K ↦ (c • A).pfaffian)
    ((φ.mvfderiv_groupLieAlgebraMap_prod hφ hρ hρ₁ hρ₂ j
      (fun g ↦ (hφρ g).trans (hj (ρ₁ g.1, ρ₂ g.2)).symm) X).trans (hj _))).trans ?_
  rw [pfaffianInvariantPolynomial_apply_const, pfaffianInvariantPolynomial_apply_const,
    ← Matrix.pfaffian_fromBlocks_zero₁₂ _ 0]
  congr 1
  refine (congrArg (Matrix.submatrix · ofLex ofLex) (Matrix.fromBlocks_smul c
    (mvfderiv I₁ ρ₁ 1 X.1) 0 0 (mvfderiv I₂ ρ₂ 1 X.2))).trans ?_
  rw [smul_zero, smul_zero]

end BlockDiagonal

end TauCeti.Lie
