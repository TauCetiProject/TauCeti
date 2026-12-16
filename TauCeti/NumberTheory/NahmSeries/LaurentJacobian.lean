/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.ZPow
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import TauCeti.NumberTheory.Nahm.Clearing
public import TauCeti.NumberTheory.NahmSeries.Equations

/-!
# The Laurent Jacobian of the signed Nahm equations

For an integral matrix `A` indexed by a finite type `ι` and signs `ε : ι → ℤˣ`, the signed Nahm
equations `1 - zᵢ = εᵢ ∏ⱼ zⱼ ^ Aᵢⱼ` say that the Laurent polynomials

`Fᵢ(z) = 1 - zᵢ - εᵢ ∏ⱼ zⱼ ^ Aᵢⱼ`

vanish at a point `z` of the torus. Their Jacobian matrix at `z` is

`Jᵢⱼ = ∂Fᵢ/∂zⱼ = -[i = j] - εᵢ Aᵢⱼ zⱼ⁻¹ ∏ₖ zₖ ^ Aᵢₖ`,

which makes sense in any commutative ring once the coordinates are units; this is
`TauCeti.nahmLaurentJacobian A ε z`. Over a nontrivially normed field it is the Fréchet derivative
of the map `z ↦ (Fᵢ(z))ᵢ` (`TauCeti.nahmLaurentMap`) at every point with nonzero coordinates
(`TauCeti.hasStrictFDerivAt_nahmLaurentMap`, `TauCeti.toMatrix'_fderiv_nahmLaurentMap`). At a
solution in any commutative ring it is related to the Jacobian of the clearing polynomials of
`TauCeti.NumberTheory.Nahm.Clearing` (with denominator `1`): clearing the negative powers in the
`i`-th equation multiplies the `i`-th row of the Jacobian by the unit `∏ₖ zₖ ^ max(-Aᵢₖ, 0)`
(`TauCeti.SignedNahmEq.aeval_pderiv_nahmClearingPolynomial_eq_diagonal_mul`).

At a solution, `εᵢ ∏ₖ zₖ ^ Aᵢₖ = 1 - zᵢ`, so
`J = -(diag (1 - z) A + diag z) diag (z⁻¹)`. Comparing with the definition of the Nahm
discriminant `δ_A(z) = (∏ⱼ zⱼ ^ (-Aⱼⱼ)) det (diag (1 - z) A + diag z)` gives

`δ_A(z) = (-1) ^ N (∏ⱼ zⱼ ^ (1 - Aⱼⱼ)) det J`,

where `N` is the number of coordinates
(`TauCeti.SignedNahmEq.nahmDiscriminant_eq_mul_det_nahmLaurentJacobian`). So the discriminant
differs from the Laurent Jacobian determinant by an explicit unit, and a solution is
nondegenerate exactly when it is a simple zero of the Laurent system, in the sense that its
Jacobian determinant is a unit (`TauCeti.SignedNahmEq.isUnit_nahmDiscriminant_iff`). Thus the
nondegeneracy condition of `TauCeti.NondegenerateNahmSolution` is a simplicity condition on the
zero of the Laurent system, not an extra assumption on top of it.

## Main definitions

* `TauCeti.nahmLaurentMap A ε`: the map `z ↦ (1 - zᵢ - εᵢ ∏ⱼ zⱼ ^ Aᵢⱼ)ᵢ` on `K ^ ι`, for a field
  `K`.
* `TauCeti.nahmLaurentJacobian A ε z`: its Jacobian matrix at a point with unit coordinates, in
  any commutative ring.

## Main results

* `TauCeti.nahmLaurentMap_eq_zero_iff`: the zeros of the Laurent map on the torus are the
  solutions of the signed Nahm equations.
* `TauCeti.hasStrictFDerivAt_nahmLaurentMap`, `TauCeti.toMatrix'_fderiv_nahmLaurentMap`: over a
  nontrivially normed field the Laurent Jacobian is the derivative of the Laurent map.
* `TauCeti.SignedNahmEq.aeval_pderiv_nahmClearingPolynomial_eq_diagonal_mul`,
  `TauCeti.SignedNahmEq.aeval_jacobian_nahmClearingPolynomial_eq_mul_det`: comparison with the
  Jacobian of the clearing polynomials at a solution.
* `TauCeti.SignedNahmEq.det_nahmLaurentJacobian`: the Laurent Jacobian determinant at a solution.
* `TauCeti.SignedNahmEq.nahmDiscriminant_eq_mul_det_nahmLaurentJacobian`:
  `δ_A(z) = (-1) ^ N (∏ⱼ zⱼ ^ (1 - Aⱼⱼ)) det J`.
* `TauCeti.SignedNahmEq.isUnit_nahmDiscriminant_iff`: `δ_A(z)` is a unit exactly when `det J` is.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, §1.6, equation (36) and the hypotheses before Theorem 5.
-/

public section

open MvPolynomial Matrix

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### The Laurent map -/

section Map

variable {K : Type*} [Field K]

/-- The Laurent map `z ↦ (1 - zᵢ - εᵢ ∏ⱼ zⱼ ^ Aᵢⱼ)ᵢ` of the signed Nahm equations of an integral
matrix `A` with signs `ε`, on `K ^ ι` for a field `K`. Its zeros with nonzero coordinates are the
solutions of the signed Nahm equations (`TauCeti.nahmLaurentMap_eq_zero_iff`). -/
def nahmLaurentMap (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → K) : ι → K :=
  fun i ↦ 1 - z i - ((ε i : ℤ) : K) * ∏ j, z j ^ A i j

omit [DecidableEq ι] in
theorem nahmLaurentMap_def (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) :
    nahmLaurentMap (K := K) A ε = fun z i ↦ 1 - z i - ((ε i : ℤ) : K) * ∏ j, z j ^ A i j :=
  (rfl)

omit [DecidableEq ι] in
@[simp]
theorem nahmLaurentMap_apply (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → K) (i : ι) :
    nahmLaurentMap A ε z i = 1 - z i - ((ε i : ℤ) : K) * ∏ j, z j ^ A i j :=
  (rfl)

omit [DecidableEq ι] in
/-- On the torus the zeros of the Laurent map are the solutions of the signed Nahm equations. -/
theorem nahmLaurentMap_eq_zero_iff {A : Matrix ι ι ℤ} {ε : ι → ℤˣ} {z : ι → Kˣ} :
    nahmLaurentMap A ε (fun i ↦ (z i : K)) = 0 ↔ SignedNahmEq A ε z := by
  simp [funext_iff, signedNahmEq_iff, sub_eq_zero, Units.coe_prod, Units.val_zpow_eq_zpow_val]

end Map

/-! ### The Laurent Jacobian -/

section Jacobian

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Jacobian matrix `Jᵢⱼ = -[i = j] - εᵢ Aᵢⱼ zⱼ⁻¹ ∏ₖ zₖ ^ Aᵢₖ` of the Laurent polynomials
`1 - zᵢ - εᵢ ∏ⱼ zⱼ ^ Aᵢⱼ` of the signed Nahm equations, at a point `z` with unit coordinates in a
commutative ring. Over a nontrivially normed field it is the derivative of
`TauCeti.nahmLaurentMap A ε` (`TauCeti.toMatrix'_fderiv_nahmLaurentMap`). -/
def nahmLaurentJacobian (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → Rˣ) : Matrix ι ι R :=
  -1 - of fun i j ↦ ((ε i : ℤ) : R) * A i j * ((∏ k, z k ^ A i k) * (z j)⁻¹ : Rˣ)

theorem nahmLaurentJacobian_def (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → Rˣ) :
    nahmLaurentJacobian A ε z =
      -1 - of fun i j ↦ ((ε i : ℤ) : R) * A i j * ((∏ k, z k ^ A i k) * (z j)⁻¹ : Rˣ) :=
  (rfl)

theorem nahmLaurentJacobian_apply (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → Rˣ) (i j : ι) :
    nahmLaurentJacobian A ε z i j =
      -(if i = j then 1 else 0) -
        ((ε i : ℤ) : R) * A i j * ((∏ k, z k ^ A i k) * (z j)⁻¹ : Rˣ) := by
  simp [nahmLaurentJacobian_def, Matrix.one_apply]

/-- The Laurent Jacobian commutes with ring homomorphisms. -/
theorem nahmLaurentJacobian_map (f : R →+* S) (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → Rˣ) :
    nahmLaurentJacobian A ε (fun i ↦ Units.map (f : R →* S) (z i)) =
      (nahmLaurentJacobian A ε z).map f := by
  ext i j
  simp [nahmLaurentJacobian_apply, apply_ite f, ← map_zpow, ← map_prod, ← map_inv]

/-- The Laurent Jacobian is covariant under a simultaneous permutation of the rows and columns of
`A` and of the coordinates of `ε` and `z`. -/
theorem nahmLaurentJacobian_reindex (e : ι ≃ κ) (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → Rˣ) :
    nahmLaurentJacobian (A.submatrix e.symm e.symm) (ε ∘ e.symm) (z ∘ e.symm) =
      reindex e e (nahmLaurentJacobian A ε z) := by
  have hprod (i : ι) : ∏ k, z (e.symm k) ^ A i (e.symm k) = ∏ k, z k ^ A i k :=
    e.symm.prod_comp fun k ↦ z k ^ A i k
  ext i j
  simp [nahmLaurentJacobian_apply, hprod, e.symm.injective.eq_iff]

end Jacobian

/-! ### The Laurent Jacobian as a derivative -/

section Derivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **The Laurent Jacobian is the derivative of the Laurent map.** Over a nontrivially normed
field, at a point `z` with nonzero coordinates, the `i`-th component of the strict Fréchet
derivative of `TauCeti.nahmLaurentMap A ε` is `∑ⱼ Jᵢⱼ dzⱼ`, where `J` is the Laurent Jacobian. -/
theorem hasStrictFDerivAt_nahmLaurentMap (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → 𝕜ˣ) :
    HasStrictFDerivAt (nahmLaurentMap A ε)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j, nahmLaurentJacobian A ε z i j • (ContinuousLinearMap.proj j : (ι → 𝕜) →L[𝕜] 𝕜))
      (fun j ↦ (z j : 𝕜)) := by
  set x : ι → 𝕜 := fun j ↦ (z j : 𝕜)
  have hpow (i j : ι) : HasStrictFDerivAt (fun y : ι → 𝕜 ↦ y j ^ A i j)
      (((A i j : 𝕜) * x j ^ (A i j - 1)) • (ContinuousLinearMap.proj j : (ι → 𝕜) →L[𝕜] 𝕜)) x :=
    (hasStrictDerivAt_zpow (A i j) (x j) (Or.inl (z j).ne_zero)).comp_hasStrictFDerivAt x
      (hasStrictFDerivAt_apply j x)
  have hcoeff (i j : ι) :
      (∏ k ∈ Finset.univ.erase j, (z k : 𝕜) ^ A i k) * (z j : 𝕜) ^ (A i j - 1) =
        (∏ k, (z k : 𝕜) ^ A i k) * (z j : 𝕜)⁻¹ := by
    rw [zpow_sub_one₀ (z j).ne_zero, ← mul_assoc,
      Finset.prod_erase_mul _ (fun k ↦ (z k : 𝕜) ^ A i k) (Finset.mem_univ j)]
  rw [nahmLaurentMap_def]
  refine hasStrictFDerivAt_pi.2 fun i ↦ ?_
  refine (((hasStrictFDerivAt_const 1 x).sub (hasStrictFDerivAt_apply i x)).sub
    ((HasStrictFDerivAt.finsetProd fun j _ ↦ hpow i j).const_mul ((ε i : ℤ) : 𝕜))).congr_fderiv ?_
  ext v
  simp only [zero_sub, sub_apply, neg_apply, ContinuousLinearMap.proj_apply, smul_apply,
    sum_apply, smul_eq_mul, nahmLaurentJacobian_apply, Units.val_mul, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, sub_mul, neg_mul, ite_mul, one_mul,
    zero_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, Finset.mul_sum, x]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  linear_combination ((ε i : ℤ) : 𝕜) * (A i j : 𝕜) * v j * hcoeff i j

/-- **The Jacobian matrix of the Laurent map is the Laurent Jacobian.** Over a nontrivially
normed field, at a point `z` with nonzero coordinates, the matrix of the Fréchet derivative of
`TauCeti.nahmLaurentMap A ε` is `TauCeti.nahmLaurentJacobian A ε z`. -/
theorem toMatrix'_fderiv_nahmLaurentMap (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → 𝕜ˣ) :
    LinearMap.toMatrix'
        (fderiv 𝕜 (nahmLaurentMap A ε) (fun j ↦ (z j : 𝕜)) : (ι → 𝕜) →ₗ[𝕜] ι → 𝕜) =
      nahmLaurentJacobian A ε z := by
  rw [(hasStrictFDerivAt_nahmLaurentMap A ε z).hasFDerivAt.fderiv]
  ext i j
  simp [LinearMap.toMatrix'_apply, Pi.single_apply]

end Derivative

/-! ### The Laurent Jacobian at a solution -/

namespace SignedNahmEq

variable {R : Type*} [CommRing R] {A : Matrix ι ι ℤ} {ε : ι → ℤˣ} {z : ι → Rˣ}

/-- At a solution of the signed Nahm equations,
`J = -(diag (1 - z) A + diag z) diag (z⁻¹)`. -/
theorem nahmLaurentJacobian_eq (h : SignedNahmEq A ε z) :
    nahmLaurentJacobian A ε z =
      -((diagonal (fun i ↦ 1 - (z i : R)) * A.map ((↑) : ℤ → R) + diagonal fun i ↦ (z i : R)) *
        diagonal fun j ↦ ((z j)⁻¹ : Rˣ).val) := by
  ext i j
  have hi : ((ε i : ℤ) : R) * A i j * ((∏ k, z k ^ A i k) * (z j)⁻¹ : Rˣ) =
      (1 - (z i : R)) * A i j * ((z j)⁻¹ : Rˣ) := by
    rw [signedNahmEq_iff.1 h i, Units.val_mul]
    ring
  rw [nahmLaurentJacobian_apply, hi]
  simp only [Matrix.neg_apply, Matrix.mul_diagonal, Matrix.add_apply, Matrix.diagonal_mul,
    Matrix.map_apply, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    simp only [add_mul, Units.mul_inv]
    ring
  · ring

/-- **The Laurent Jacobian determinant at a solution.** At a solution of the signed Nahm
equations, `det J = (-1) ^ N (∏ᵢ zᵢ⁻¹) det (diag (1 - z) A + diag z)`, where `N` is the number of
coordinates. -/
theorem det_nahmLaurentJacobian (h : SignedNahmEq A ε z) :
    (nahmLaurentJacobian A ε z).det =
      (-1) ^ Fintype.card ι * ((∏ i, (z i)⁻¹ : Rˣ) : R) *
        (diagonal (fun i ↦ 1 - (z i : R)) * A.map ((↑) : ℤ → R) +
          diagonal fun i ↦ (z i : R)).det := by
  rw [h.nahmLaurentJacobian_eq, det_neg, det_mul, det_diagonal, Units.coe_prod]
  ring

/-- **The Nahm discriminant and the Laurent Jacobian.** At a solution of the signed Nahm
equations, the Nahm discriminant differs from the Laurent Jacobian determinant by an explicit
unit: `δ_A(z) = (-1) ^ N (∏ⱼ zⱼ ^ (1 - Aⱼⱼ)) det J`, where `N` is the number of coordinates. -/
theorem nahmDiscriminant_eq_mul_det_nahmLaurentJacobian (h : SignedNahmEq A ε z) :
    nahmDiscriminant A z =
      (-1) ^ Fintype.card ι * ((∏ j, z j ^ (1 - A j j) : Rˣ) : R) *
        (nahmLaurentJacobian A ε z).det := by
  have hu : (∏ j, z j ^ (1 - A j j)) * ∏ j, (z j)⁻¹ = ∏ j, z j ^ (-A j j) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← _root_.zpow_neg_one, ← _root_.zpow_add]
    congr 1
    ring
  rw [h.det_nahmLaurentJacobian, nahmDiscriminant_def, ← hu, Units.val_mul]
  have h1 : ((-1 : R) ^ Fintype.card ι) * (-1) ^ Fintype.card ι = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination (-(((∏ j, z j ^ (1 - A j j) : Rˣ) : R) * ((∏ i, (z i)⁻¹ : Rˣ) : R) *
    (diagonal (fun i ↦ 1 - (z i : R)) * A.map ((↑) : ℤ → R) +
      diagonal fun i ↦ (z i : R)).det)) * h1

/-- **Nondegeneracy is simplicity.** A solution of the signed Nahm equations has a unit Nahm
discriminant exactly when its Laurent Jacobian determinant is a unit. -/
theorem isUnit_nahmDiscriminant_iff (h : SignedNahmEq A ε z) :
    IsUnit (nahmDiscriminant A z) ↔ IsUnit (nahmLaurentJacobian A ε z).det := by
  rw [h.nahmDiscriminant_eq_mul_det_nahmLaurentJacobian, mul_assoc, IsUnit.mul_iff,
    IsUnit.mul_iff, and_iff_right ((isUnit_neg_one (α := R)).pow _),
    and_iff_right (Units.isUnit _)]

variable {k : Type*} [CommRing k] [Algebra k R]

/-- **Clearing and the Laurent Jacobian.** At a solution of the signed Nahm equations, the
Jacobian matrix of the clearing polynomials `(1 - Xᵢ) ∏ⱼ Xⱼ ^ max(-Aᵢⱼ, 0) - εᵢ ∏ⱼ Xⱼ ^ max(Aᵢⱼ, 0)`
is `diag (∏ⱼ zⱼ ^ max(-Aᵢⱼ, 0)) J`: clearing the negative powers in the `i`-th equation multiplies
the `i`-th row of the Laurent Jacobian `J` by a unit. -/
theorem aeval_pderiv_nahmClearingPolynomial_eq_diagonal_mul (h : SignedNahmEq A ε z) :
    (of fun i j ↦ aeval (fun k ↦ (z k : R))
        (pderiv j (nahmClearingPolynomial A 1 (fun i ↦ ((ε i : ℤ) : k)) i))) =
      diagonal (fun i ↦ ∏ j, (z j : R) ^ (-A i j).toNat) * nahmLaurentJacobian A ε z := by
  have hzero (i : ι) :
      aeval (fun k ↦ (z k : R)) (nahmClearingPolynomial A 1 (fun i ↦ ((ε i : ℤ) : k)) i) = 0 := by
    rw [aeval_nahmClearingPolynomial_eq_zero_iff, pow_one, map_intCast]
    exact signedNahmEq_iff.1 h i
  rw [aeval_pderiv_nahmClearingPolynomial A 1 _ hzero, h.nahmLaurentJacobian_eq,
    nahmClearedMatrix_eq]
  simp [Matrix.mul_assoc]

/-- At a solution of the signed Nahm equations, the Jacobian determinant of the clearing
polynomials is `(∏ᵢ ∏ⱼ zⱼ ^ max(-Aᵢⱼ, 0)) det J`, where `J` is the Laurent Jacobian. -/
theorem aeval_jacobian_nahmClearingPolynomial_eq_mul_det (h : SignedNahmEq A ε z) :
    aeval (fun k ↦ (z k : R)) (jacobian (nahmClearingPolynomial A 1 (fun i ↦ ((ε i : ℤ) : k)))) =
      (∏ i, ∏ j, (z j : R) ^ (-A i j).toNat) * (nahmLaurentJacobian A ε z).det := by
  rw [aeval_jacobian, h.aeval_pderiv_nahmClearingPolynomial_eq_diagonal_mul, det_mul,
    det_diagonal]

end SignedNahmEq

end TauCeti
