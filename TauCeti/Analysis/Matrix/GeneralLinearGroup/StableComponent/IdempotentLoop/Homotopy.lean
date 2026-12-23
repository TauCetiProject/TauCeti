/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.IdempotentLoop.Basic
import TauCeti.Analysis.Fourier.AddCircle.FourierUnit
import TauCeti.Analysis.Fourier.AddCircle.VectorValued
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.Circle
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.CompanionPencil
import TauCeti.Topology.Algebra.Ring.Idempotent

/-!
# Homotopies of loops of idempotents

For an idempotent `e` of a complex Banach algebra `R`, the loop `1 + (z - 1) e = (1 - e) + z e` has
invertible values on the unit circle. This file shows that the loop determines `e` up to stable
equivalence: if the loops of `e` and `f` are homotopic through loops of invertible elements, then
`N • [1] + [e] = N • [1] + [f]` for some `N`
(`IsIdempotentElem.exists_nsmul_add_mk_eq_of_homotopy`). This is the injectivity half of the
Bott periodicity theorem.

The proof is that of Atiyah and Bott. After an approximation, the homotopy consists of Laurent
polynomials in `z`, and multiplication by `zᴺ` makes them polynomials of bounded degree. The
companion pencil of a polynomial with invertible values on the circle is an invertible linear loop
`c (1 + (z - 1) y)`, and the spectral projection of `y` is an idempotent matrix over `R` depending
continuously on the polynomial. So the idempotents at the two ends of the homotopy are conjugate. It
remains to compute the class of the idempotent of `zᴺ ((1 - e) + z e)`, which is `N • [1] + [e]`. By
naturality it is enough to do this for the idempotent `(0, 1)` of `ℂ × ℂ`, that is, for the loops
`zᴺ` and `zᴺ⁺¹` over `ℂ`, where the rank of the idempotent is the winding number of the determinant
of the pencil.

## Main statements

* `IsIdempotentElem.exists_nsmul_add_mk_eq_of_homotopy`: idempotents with homotopic loops are stably
  equivalent.

## References

* M. F. Atiyah and R. Bott, *On the periodicity theorem for complex vector bundles*, Acta
  Mathematica 112 (1964), 229–247.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Section 2.2.
-/

public section

noncomputable section

open Matrix unitInterval Polynomial Finset
open Algebra (GrothendieckAddGroup)

namespace TauCeti

/-! ## The idempotent of a polynomial loop -/

section Pencil

open scoped Matrix.Norms.Operator

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {d : ℕ} {p : R[X]}

/-- The matrix `y` for which the companion pencil of `p` at `z` is `P(1) (1 + (z - 1) y)`, where
`P(1)` is its value at `1`. -/
private def pencilSlope (d : ℕ) (p : R[X]) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  Ring.inverse (companionPencil d p 1) * -superdiagonalShift (d + 1)

/-- `p` has degree at most `d` and invertible values on the unit circle. -/
private structure IsLoop (d : ℕ) (p : R[X]) : Prop where
  natDegree_le : p.natDegree ≤ d
  isUnit_eval (z : ℂ) (hz : ‖z‖ = 1) : IsUnit (p.eval (algebraMap ℂ R z))

private theorem IsLoop.isUnit_companionPencil (hp : IsLoop d p) {z : ℂ} (hz : ‖z‖ = 1) :
    IsUnit (companionPencil d p (algebraMap ℂ R z)) :=
  (isUnit_companionPencil_iff hp.natDegree_le _).2 (hp.isUnit_eval z hz)

private theorem IsLoop.isUnit_companionPencil_one (hp : IsLoop d p) :
    IsUnit (companionPencil d p 1) := by
  simpa using hp.isUnit_companionPencil (z := 1) (by simp)

private theorem IsLoop.companionPencil_eq (hp : IsLoop d p) (z : ℂ) :
    companionPencil d p (algebraMap ℂ R z) =
      companionPencil d p 1 * (1 + (z - 1) • pencilSlope d p) := by
  rw [pencilSlope, mul_add, mul_one, mul_smul_comm, ← mul_assoc,
    Ring.mul_inverse_cancel _ hp.isUnit_companionPencil_one, one_mul,
    companionPencil_eq_sub_smul p 1, companionPencil_eq_sub_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
    one_mul, ← Algebra.smul_def]
  module

private theorem IsLoop.re_ne_half (hp : IsLoop d p) :
    ∀ μ ∈ spectrum ℂ (pencilSlope d p), μ.re ≠ 1 / 2 :=
  forall_isUnit_one_add_sub_one_smul_iff.1 fun z hz ↦ by
    have h := hp.isUnit_companionPencil hz
    rwa [hp.companionPencil_eq, hp.isUnit_companionPencil_one.mul_left_iff] at h

/-! ### The polynomial loop of an idempotent -/

/-- The polynomial `z ^ N * ((1 - e) + z * e)`. -/
private def idempotentPolynomial (N : ℕ) (e : R) : R[X] :=
  monomial N (1 - e) + monomial (N + 1) e

private theorem eval_idempotentPolynomial (N : ℕ) (e : R) (z : ℂ) :
    (idempotentPolynomial N e).eval (algebraMap ℂ R z) = z ^ N • (1 + (z - 1) • e) := by
  rw [idempotentPolynomial, eval_add, eval_monomial, eval_monomial, ← map_pow, ← map_pow,
    ← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def, pow_succ]
  module

private theorem isLoop_idempotentPolynomial {N : ℕ} (hN : N + 1 ≤ d) {e : R}
    (he : IsIdempotentElem e) : IsLoop d (idempotentPolynomial N e) where
  natDegree_le := (natDegree_add_le _ _).trans <| max_le
    ((natDegree_monomial_le _).trans (by lia)) ((natDegree_monomial_le _).trans hN)
  isUnit_eval z hz := by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [eval_idempotentPolynomial]
    exact (forall_isUnit_one_add_sub_one_smul_iff.2 he.re_ne_half_of_mem_spectrum z hz).smul
      (Units.mk0 (z ^ N) (pow_ne_zero N hz0))

private theorem idempotentPolynomial_map {S : Type*} [NormedRing S] [NormedAlgebra ℂ S]
    (φ : R →ₐ[ℂ] S) (N : ℕ) (e : R) :
    (idempotentPolynomial N e).map (φ : R →+* S) = idempotentPolynomial N (φ e) := by
  simp [idempotentPolynomial]

omit [NormedAlgebra ℂ R] in
private theorem idempotentPolynomial_zero (N : ℕ) :
    idempotentPolynomial N (0 : R) = X ^ N := by
  simp [idempotentPolynomial, monomial_one_right_eq_X_pow]

omit [NormedAlgebra ℂ R] in
private theorem idempotentPolynomial_one (N : ℕ) :
    idempotentPolynomial N (1 : R) = X ^ (N + 1) := by
  simp [idempotentPolynomial, monomial_one_right_eq_X_pow]

private theorem isLoop_X_pow {k : ℕ} (hk : k ≤ d) : IsLoop d (X ^ k : ℂ[X]) where
  natDegree_le := (natDegree_X_pow_le k).trans hk
  isUnit_eval z hz := by
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    simp [hz0]

/-! ### The idempotent -/

variable [CompleteSpace R]

/-- The idempotent matrix over `R` of a polynomial `p` over `R` with invertible values on the unit
circle: the idempotent of the linear loop `1 + (z - 1) y` to which the companion pencil of `p` is
proportional. -/
private def pencilIdempotent (d : ℕ) (p : R[X]) : Matrix (Fin (d + 1)) (Fin (d + 1)) R :=
  linearLoopIdempotent (pencilSlope d p)

private theorem isIdempotentElem_pencilIdempotent (d : ℕ) (p : R[X]) :
    IsIdempotentElem (pencilIdempotent d p) :=
  isIdempotentElem_linearLoopIdempotent _

/-- The idempotent of a polynomial loop is natural in the Banach algebra. -/
private theorem IsLoop.pencilIdempotent_map {S : Type*} [NormedRing S] [NormedAlgebra ℂ S]
    [CompleteSpace S] (φ : R →ₐ[ℂ] S) (hφ : Continuous φ) (hp : IsLoop d p) :
    (pencilIdempotent d p).map φ = pencilIdempotent d (p.map (φ : R →+* S)) := by
  have h1 : (companionPencil d p 1).map φ = companionPencil d (p.map (φ : R →+* S)) 1 := by
    simpa using companionPencil_map (d := d) (φ : R →+* S) p 1
  have hS : (-superdiagonalShift (d + 1) : Matrix _ _ R).map φ = -superdiagonalShift (d + 1) := by
    ext i j
    simp [superdiagonalShift_apply, apply_ite φ]
  have hy : (pencilSlope d p).map φ = pencilSlope d (p.map (φ : R →+* S)) := by
    rw [pencilSlope, pencilSlope, ← h1, ← hS, Matrix.map_mul]
    exact congrArg (· * _) (hp.isUnit_companionPencil_one.map_ringInverse φ.mapMatrix)
  rw [pencilIdempotent, pencilIdempotent, ← hy]
  exact AlgHom.map_linearLoopIdempotent (φ.mapMatrix (m := Fin (d + 1)))
    (continuous_id.matrix_map hφ) hp.re_ne_half

/-- The class of the idempotent is constant along a homotopy of polynomial loops. -/
private theorem mk_pencilIdempotent_eq {p : I → R[X]} (hp : ∀ s, IsLoop d (p s))
    (hc : ∀ k, Continuous fun s ↦ (p s).coeff k) :
    IdempotentMonoid.mk _ (isIdempotentElem_pencilIdempotent d (p 0)) =
      IdempotentMonoid.mk _ (isIdempotentElem_pencilIdempotent d (p 1)) := by
  have hP : Continuous fun s ↦ companionPencil d (p s) (1 : R) := by
    refine continuous_matrix fun i j ↦ ?_
    induction i using Fin.lastCases with
    | last => simpa using hc _
    | cast i => simpa using continuous_const
  have hy : Continuous fun s ↦ pencilSlope d (p s) := by
    refine (continuous_iff_continuousAt.2 fun s ↦ ?_).mul continuous_const
    obtain ⟨u, hu⟩ := (hp s).isUnit_companionPencil_one
    exact ContinuousAt.comp (f := fun s ↦ companionPencil d (p s) (1 : R))
      (hu ▸ NormedRing.inverse_continuousAt u) hP.continuousAt
  obtain ⟨u, hu⟩ := IsIdempotentElem.isConj_of_continuous
    (hy.linearLoopIdempotent fun s ↦ (hp s).re_ne_half)
    (fun s ↦ isIdempotentElem_pencilIdempotent d (p s)) 0 1
  rw [← IdempotentMonoid.mk_conj_units _ _ u]
  refine IdempotentMonoid.mk_congr_matrix _ _ ?_
  exact (Units.mul_inv_eq_iff_eq_mul u).2 hu.eq

/-- Over `ℂ`, the idempotent of the polynomial loop `z ^ k` has rank `k`: both the rank and `k` are
winding numbers of determinants. -/
private theorem mk_pencilIdempotent_X_pow {k : ℕ} (hk : k ≤ d) :
    IdempotentMonoid.mk _ (isIdempotentElem_pencilIdempotent d (X ^ k : ℂ[X])) =
      k • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) .one := by
  -- Over a field every idempotent matrix is equivalent to an identity matrix.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, IdempotentMonoid.mk _
      (isIdempotentElem_pencilIdempotent d (X ^ k : ℂ[X])) =
        m • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) .one :=
    ⟨IdempotentMonoid.finrankAddEquiv ℂ _, by
      rw [IdempotentMonoid.nsmul_mk_one, ← IdempotentMonoid.finrankAddEquiv_symm_apply,
        AddEquiv.symm_apply_apply]⟩
  rw [hm]
  congr 1
  -- The companion pencil of `X ^ k` at the loop `z` has determinant `z ^ k`.
  have hdeg : (X ^ k : C(UnitAddCircle, ℂ)[X]).natDegree ≤ d := (natDegree_X_pow_le k).trans hk
  have hz : (X ^ k : C(UnitAddCircle, ℂ)[X]).eval (AddCircle.fourierUnit ℂ 1).val =
      (AddCircle.fourierUnit ℂ (T := 1) k).val := by
    rw [eval_pow, eval_X, ← Units.val_pow_eq_pow_val, AddCircle.fourierUnit_one_pow]
  obtain ⟨u, hu⟩ := (isUnit_companionPencil_iff hdeg _).2 (hz ▸ Units.isUnit _)
  obtain ⟨c, hc⟩ := (isLoop_X_pow hk).isUnit_companionPencil_one
  have hP (x : UnitAddCircle) : u.val.map (FunLike.evalRingHom _ x) =
      c.val * (1 + (AddCircle.fourier 1 x - 1) • pencilSlope d (X ^ k : ℂ[X])) := by
    rw [hc, ← (isLoop_X_pow hk).companionPencil_eq, hu, companionPencil_map]
    simp
  have hu' : StableComponentGroup.mk _ _ u = .map (ContinuousMap.constRingHom _ ℂ)
      ContinuousMap.continuous_constRingHom (.mk ℂ _ c) *
        (StableComponentGroup.idempotentLoopHom ℂ (1 : ℝ) (GrothendieckAddGroup.of (.mk _
          (isIdempotentElem_pencilIdempotent d (X ^ k : ℂ[X]))))).toMul :=
    StableComponentGroup.mk_eq_map_constRingHom_mul_idempotentLoopHom hP
  have hdet : (GeneralLinearGroup.det u).val = AddCircle.fourier k := by
    rw [GeneralLinearGroup.val_det_apply, hu, det_companionPencil hdeg, hz,
      AddCircle.coe_fourierUnit]
    ext; simp
  have hone : StableComponentGroup.idempotentLoopHom ℂ (1 : ℝ) (GrothendieckAddGroup.of
      (IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) ℂ) .one)) = Additive.ofMul
        (.mk _ 1 (GeneralLinearGroup.scalar (Fin 1) (AddCircle.fourierUnit ℂ 1))) :=
    StableComponentGroup.idempotentLoopHom_of_mk .one (by
      ext i j x
      rw [linearLoop_apply_apply]
      by_cases h : i = j <;> simp [h])
  rw [Subsingleton.elim (StableComponentGroup.mk ℂ _ c) 1, map_one, one_mul, hm, map_nsmul,
    map_nsmul, hone, ← ofMul_pow, toMul_ofMul] at hu'
  have key := congrArg (StableComponentGroup.windingNumber 1) hu'
  rw [map_pow, StableComponentGroup.windingNumber_mk, StableComponentGroup.windingNumber_mk,
    ContinuousMap.windingNumberHom_of_coe_eq_fourier hdet,
    ContinuousMap.windingNumberHom_of_coe_eq_fourier (k := 1) (by ext; simp), ← ofAdd_nsmul] at key
  simpa using (Multiplicative.ofAdd.injective key).symm

private theorem isIdempotentElem_zero_one : IsIdempotentElem ((0, 1) : ℂ × ℂ) := by
  simp [IsIdempotentElem]

/-- The class of the idempotent of `z ^ N * ((1 - e) + z * e)`, for `e` the idempotent `(0, 1)` of
`ℂ × ℂ`. This is the universal case: the components of the loop are `z ^ N` and `z ^ (N + 1)`. -/
private theorem mk_pencilIdempotent_idempotentPolynomial_zero_one {N : ℕ} (hN : N + 1 ≤ d) :
    IdempotentMonoid.mk _
      (isIdempotentElem_pencilIdempotent d (idempotentPolynomial N ((0, 1) : ℂ × ℂ))) =
        N • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) (ℂ × ℂ)) .one +
          IdempotentMonoid.mk (scalar (Fin 1) (0, 1))
            (isIdempotentElem_zero_one.map (scalar (Fin 1))) := by
  refine (IdempotentMonoid.prodEquiv ℂ ℂ).injective ?_
  have hq := isLoop_idempotentPolynomial hN isIdempotentElem_zero_one
  have h1 := hq.pencilIdempotent_map (AlgHom.fst ℂ ℂ ℂ) continuous_fst
  have h2 := hq.pencilIdempotent_map (AlgHom.snd ℂ ℂ ℂ) continuous_snd
  rw [idempotentPolynomial_map, AlgHom.fst_apply, idempotentPolynomial_zero] at h1
  rw [idempotentPolynomial_map, AlgHom.snd_apply, idempotentPolynomial_one] at h2
  have hone (φ : ℂ × ℂ →+* ℂ) : (1 : Matrix (Fin 1) (Fin 1) (ℂ × ℂ)).map φ = 1 :=
    Matrix.map_one _ (map_zero φ) (map_one φ)
  rw [map_add, map_nsmul, IdempotentMonoid.prodEquiv_mk, IdempotentMonoid.prodEquiv_mk,
    IdempotentMonoid.prodEquiv_mk]
  refine Prod.ext ?_ ?_
  · refine ((IdempotentMonoid.mk_congr_matrix _ _ h1).trans
      (mk_pencilIdempotent_X_pow (by lia))).trans ?_
    refine (add_zero _).symm.trans (congrArg₂ (· + ·) (congrArg (N • ·)
      (IdempotentMonoid.mk_congr_matrix _ _ (hone (RingHom.fst ℂ ℂ)).symm)) ?_)
    exact ((IdempotentMonoid.mk_eq_zero_iff _).2 (by
      ext i j
      obtain rfl := Subsingleton.elim i j
      simp)).symm
  · refine ((IdempotentMonoid.mk_congr_matrix _ _ h2).trans
      (mk_pencilIdempotent_X_pow hN)).trans ?_
    refine (succ_nsmul _ _).trans (congrArg₂ (· + ·) (congrArg (N • ·)
      (IdempotentMonoid.mk_congr_matrix _ _ (hone (RingHom.snd ℂ ℂ)).symm))
      (IdempotentMonoid.mk_congr_matrix _ _ ?_))
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp

/-- The class of the idempotent of the polynomial loop `z ^ N * ((1 - e) + z * e)`. -/
private theorem mk_pencilIdempotent_idempotentPolynomial {N : ℕ} (hN : N + 1 ≤ d) {e : R}
    (he : IsIdempotentElem e) :
    IdempotentMonoid.mk _ (isIdempotentElem_pencilIdempotent d (idempotentPolynomial N e)) =
      N • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) R) .one +
        IdempotentMonoid.mk (scalar (Fin 1) e) (he.map (scalar (Fin 1))) := by
  -- The universal case maps to the given one under `(a, b) ↦ a (1 - e) + b e`.
  let φ : ℂ × ℂ →ₐ[ℂ] R := AlgHom.ofLinearMap
    ((LinearMap.toSpanSingleton ℂ R (1 - e)).coprod (LinearMap.toSpanSingleton ℂ R e))
    (by simp) fun a b ↦ by
      simp only [LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, Prod.fst_mul,
        Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm, he.eq, he.one_sub.eq,
        he.one_sub_mul_self, he.mul_one_sub_self, smul_zero, add_zero, zero_add]
  have hφ : Continuous φ := by
    have : Continuous fun a : ℂ × ℂ ↦ a.1 • (1 - e) + a.2 • e := by fun_prop
    exact this
  have hφe : φ (0, 1) = e := by simp [φ]
  have h := congrArg (IdempotentMonoid.map (φ : ℂ × ℂ →+* R).toNonUnitalRingHom)
    (mk_pencilIdempotent_idempotentPolynomial_zero_one hN)
  rw [map_add, map_nsmul, IdempotentMonoid.map_mk, IdempotentMonoid.map_mk,
    IdempotentMonoid.map_mk] at h
  have h1 := (isLoop_idempotentPolynomial hN isIdempotentElem_zero_one).pencilIdempotent_map φ hφ
  rw [idempotentPolynomial_map, hφe] at h1
  refine ((IdempotentMonoid.mk_congr_matrix _ _ h1).symm.trans h).trans
    (congrArg₂ (· + ·) (congrArg (N • ·) (IdempotentMonoid.mk_congr_matrix _ _ ?_))
      (IdempotentMonoid.mk_congr_matrix _ _ ?_))
  · exact Matrix.map_one _ (map_zero φ) (map_one φ)
  · ext i j
    obtain rfl := Subsingleton.elim i j
    rw [Matrix.map_apply, scalar_apply, scalar_apply, diagonal_apply_eq, diagonal_apply_eq]
    exact hφe

/-! ### Homotopies -/

variable {T : ℝ} [Fact (0 < T)]

/-- **Laurent approximation of a homotopy with fixed ends.** A homotopy `w` of loops of invertible
elements is approximated by a homotopy `G` whose values are Laurent polynomials in `z`, with
coefficients depending continuously on the parameter `s`, such that `G` remains invertible after the
correction by the affine homotopy which gives it the ends of `w`. -/
private theorem exists_fourier_smul_eq_sum_and_isUnit (w : C(AddCircle T, C(I, R)))
    (hw : ∀ x s, IsUnit (w x s)) :
    ∃ (G : C(AddCircle T, C(I, R))) (N : ℕ) (a : ℕ → C(I, R)),
      (∀ x, AddCircle.fourier N x • G x =
        ∑ k ∈ range (2 * N + 1), AddCircle.fourier (k : ℤ) x • a k) ∧
      ∀ (x) (s : I), IsUnit (G x s - (1 - (s : ℝ)) • (G x 0 - w x 0) -
        (s : ℝ) • (G x 1 - w x 1)) := by
  let τ : C(I, ℝ) := ⟨fun s ↦ s, by fun_prop⟩
  let ρ (g : C(I, R)) : C(I, R) :=
    g - (1 - τ) • ContinuousMap.const I (g 0) - τ • ContinuousMap.const I (g 1)
  have hρ : Continuous ρ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [ρ, τ, Function.uncurry_def, sub_apply, ContinuousMap.smul_apply',
      ContinuousMap.const_apply, ContinuousMap.coe_mk, one_apply]
    fun_prop
  -- The correction `Φ` is continuous and fixes `w`.
  let Φ (G : C(AddCircle T, C(I, R))) : C(AddCircle T, C(I, R)) :=
    (⟨ρ, hρ⟩ : C(C(I, R), C(I, R))).comp G + (w - (⟨ρ, hρ⟩ : C(C(I, R), C(I, R))).comp w)
  have hΦc : Continuous Φ := (ContinuousMap.continuous_postcomp _).add continuous_const
  have hΦ (G x) (s : I) : Φ G x s = G x s - (1 - (s : ℝ)) • (G x 0 - w x 0) -
      (s : ℝ) • (G x 1 - w x 1) := by
    simp [Φ, ρ, τ]
    module
  have hunit (g : C(AddCircle T, C(I, R))) : IsUnit g ↔ ∀ x s, IsUnit (g x s) := by
    simp only [ContinuousMap.isUnit_iff_forall_isUnit]
  have hwu : IsUnit (Φ w) := (hunit _).2 fun x s ↦ by simpa [hΦ] using hw x s
  -- Laurent polynomials are dense and invertible loops are open.
  obtain ⟨G, hG, N, a, ha⟩ := AddCircle.dense_setOf_fourier_smul_eq_sum.inter_open_nonempty _
    ((Units.isOpen (R := C(AddCircle T, C(I, R)))).preimage hΦc) ⟨w, hwu⟩
  exact ⟨G, N, a, ha, fun x s ↦ hΦ G x s ▸ (hunit _).1 hG x s⟩

/-- A homotopy of loops of invertible elements between the loops `1 + (z - 1) e` and
`1 + (z - 1) f` of idempotents gives, for some `N`, a homotopy of polynomial loops of bounded
degree between `z ^ N * ((1 - e) + z * e)` and `z ^ N * ((1 - f) + z * f)`. -/
private theorem exists_isLoop_of_homotopy {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) {w : C(AddCircle T, C(I, R))} (hu : ∀ x s, IsUnit (w x s))
    (h0 : ∀ x, w x 0 = 1 + (AddCircle.fourier 1 x - 1) • e)
    (h1 : ∀ x, w x 1 = 1 + (AddCircle.fourier 1 x - 1) • f) :
    ∃ (N : ℕ) (p : I → R[X]), (∀ s, IsLoop (2 * N + 1) (p s)) ∧
      (∀ k, Continuous fun s ↦ (p s).coeff k) ∧ p 0 = idempotentPolynomial N e ∧
      p 1 = idempotentPolynomial N f := by
  obtain ⟨G, N, a, ha, hG⟩ := exists_fourier_smul_eq_sum_and_isUnit w hu
  -- The polynomial homotopy `z ^ N * G`, before and after the correction of its ends.
  let P (s : I) : R[X] := ∑ k ∈ range (2 * N + 1), monomial k (a k s)
  let p (s : I) : R[X] := P s - (1 - (s : ℝ)) • (P 0 - idempotentPolynomial N e) -
    (s : ℝ) • (P 1 - idempotentPolynomial N f)
  have hPe (s : I) (x : AddCircle T) : (P s).eval (algebraMap ℂ R (AddCircle.fourier 1 x)) =
      AddCircle.fourier 1 x ^ N • G x s := by
    have h := DFunLike.congr_fun (ha x) s
    simp only [smul_apply, sum_apply, ← fourier_one_pow_apply] at h
    rw [h, eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [eval_monomial, ← map_pow, ← Algebra.commutes, ← Algebra.smul_def]
  have hPd (s : I) : (P s).natDegree ≤ 2 * N + 1 :=
    natDegree_sum_le_of_forall_le _ _ fun k hk ↦
      (natDegree_monomial_le _).trans (mem_range.1 hk).le
  have hPc (k : ℕ) : Continuous fun s ↦ (P s).coeff k := by
    simp only [P, finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    split_ifs <;> fun_prop
  refine ⟨N, p, fun s ↦ ⟨?_, fun z hz ↦ ?_⟩, fun k ↦ ?_, by simp [p], by simp [p]⟩
  · have hq {g : R} (hg : IsIdempotentElem g) :=
      (isLoop_idempotentPolynomial (d := 2 * N + 1) (N := N) (by lia) hg).natDegree_le
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
      (max_le (hPd s) ?_)) ?_)
    · exact (natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (hPd 0) (hq he)))
    · exact (natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (hPd 1) (hq hf)))
  · obtain ⟨x, rfl⟩ := exists_fourier_one_apply_eq (Fact.out : 0 < T).ne' hz
    have hpe : (p s).eval (algebraMap ℂ R (AddCircle.fourier 1 x)) =
        AddCircle.fourier 1 x ^ N • (G x s - (1 - (s : ℝ)) • (G x 0 - w x 0) -
          (s : ℝ) • (G x 1 - w x 1)) := by
      simp only [p, eval_sub, eval_smul, hPe, eval_idempotentPolynomial, h0, h1]
      module
    rw [hpe]
    exact (hG x s).smul (Units.mk0 (AddCircle.fourier 1 x ^ N)
      (pow_ne_zero N (by rintro h; simp [h] at hz)))
  · simp only [p, coeff_sub, AddMonoidAlgebra.coeff_smul_apply]
    have := hPc k
    fun_prop

/-- **Homotopic loops of idempotents come from stably equivalent idempotents.** If the loops
`1 + (z - 1) e` and `1 + (z - 1) f` of two idempotents `e` and `f` of a complex Banach algebra are
homotopic through loops of invertible elements, then `e` and `f` have the same class in the monoid
of idempotent matrices after adding the same identity matrix. -/
theorem _root_.IsIdempotentElem.exists_nsmul_add_mk_eq_of_homotopy {e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) {F : AddCircle T → I → R}
    (hF : Continuous (Function.uncurry F)) (hu : ∀ x s, IsUnit (F x s))
    (h0 : ∀ x, F x 0 = 1 + (AddCircle.fourier 1 x - 1) • e)
    (h1 : ∀ x, F x 1 = 1 + (AddCircle.fourier 1 x - 1) • f) :
    ∃ N : ℕ, N • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) R) .one +
        IdempotentMonoid.mk (scalar (Fin 1) e) (he.map (scalar (Fin 1))) =
      N • IdempotentMonoid.mk (1 : Matrix (Fin 1) (Fin 1) R) .one +
        IdempotentMonoid.mk (scalar (Fin 1) f) (hf.map (scalar (Fin 1))) := by
  obtain ⟨N, p, hp, hpc, hp0, hp1⟩ :=
    exists_isLoop_of_homotopy (w := ContinuousMap.curry ⟨_, hF⟩) he hf hu h0 h1
  refine ⟨N, ?_⟩
  rw [← mk_pencilIdempotent_idempotentPolynomial (d := 2 * N + 1) (by lia) he,
    ← mk_pencilIdempotent_idempotentPolynomial (d := 2 * N + 1) (by lia) hf]
  simpa only [hp0, hp1] using mk_pencilIdempotent_eq hp hpc

end Pencil

end TauCeti
