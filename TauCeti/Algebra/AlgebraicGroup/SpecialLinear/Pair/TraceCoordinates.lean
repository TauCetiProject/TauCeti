/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Pair.Basic
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Injective
import TauCeti.Algebra.Polynomial.Laurent.Symmetric
import TauCeti.RingTheory.Flat.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Integral trace coordinates on pairs of matrices in `SL₂`

Let `R` be a commutative ring. We prove that the ring of functions on `SL₂ × SL₂` over `R` that are
invariant under simultaneous conjugation by `GL₂` is the polynomial ring in the three functions
`tr A`, `tr B` and `tr (A B)`. No hypothesis on `R` is needed: it may have any characteristic, zero
divisors and nilpotent elements.

The proof is elementary, and does not use generators for the invariants of pairs of arbitrary
matrices. For a unit `ζ`, the pair in *normal form*

  `A₀ = !![ζ, 0; z - ζ y, ζ⁻¹]`, `B₀ = !![y, 1; -1, 0]`

has trace coordinates `(ζ + ζ⁻¹, y, z)`.

1. The values of polynomials in the trace coordinates at the universal pair in normal form, over
   `R[y, z][ζ, ζ⁻¹]`, are the polynomials in `ζ + ζ⁻¹`, `y` and `z`. Since `ζ + ζ⁻¹` is
   transcendental over `R[y, z]`, the trace coordinates are algebraically independent.
2. The normal forms at `ζ` and `ζ⁻¹` are intertwined by a matrix whose determinant is a
   non-zero-divisor. So the value of an invariant function in normal form is a Laurent polynomial
   symmetric in `ζ`, and hence a polynomial in `ζ + ζ⁻¹`, `y` and `z`. Subtracting the corresponding
   polynomial in the trace coordinates, we may assume that the invariant function vanishes in normal
   form.
3. Such a function vanishes at every pair `(A, B)`. If `ζ⁻¹` is an eigenvalue of `A` with
   eigenvector `v`, the matrix with columns `B v` and `v` intertwines the normal form and `(A, B)`.
   After deforming the pair over a polynomial ring, its determinant is a non-zero-divisor. The
   eigenvalue exists after adjoining a root of the characteristic polynomial of `A`. Both extensions
   of the ring of values are harmless: a polynomial ring specializes at the origin, and adjoining a
   root of a monic polynomial is injective.

## Main definitions

* `TauCeti.traceCoordinateEquiv`: the isomorphism from the polynomial ring in three variables to the
  ring of invariant functions.

## Main results

* `TauCeti.integralTraceMap_injective`: the trace coordinates are algebraically independent.
* `TauCeti.range_integralTraceMap`: they generate the ring of invariant functions.
* `TauCeti.integral_trace_coordinates`: both statements together.
* `TauCeti.IsGL2ConjugationInvariant.evalSL2Pair_conjAct`: invariance over algebras in every
  universe.

## References

* W. Y. Chen, *Nonabelian level structures, Nielsen equivalence, and Markoff triples*, Ann. of Math.
  (2) 199 (2024), 301–443, Theorem 5.2.1 and Appendix 6.2, Theorem 6.2.2.
-/

public section

open Matrix LaurentPolynomial
open Matrix.SpecialLinearGroup (toGLExtension)
open scoped MatrixGroups nonZeroDivisors

namespace TauCeti

universe u v

variable {R : Type u} [CommRing R]

/-! ### Conjugation by matrices that are only generically invertible -/

/-- An invariant function takes the same value at two pairs intertwined by a matrix whose
determinant is a non-zero-divisor: the two pairs are conjugate after inverting the determinant. -/
theorem IsGL2ConjugationInvariant.evalSL2Pair_eq_of_mul_eq_mul {f : SL2PairCoord R}
    (hf : IsGL2ConjugationInvariant f) {S : Type u} [CommRing S] [Algebra R S]
    {P : Matrix (Fin 2) (Fin 2) S} (hP : P.det ∈ S⁰) {A B A' B' : SL(2, S)}
    (hA : P * A = A' * P) (hB : P * B = B' * P) :
    evalSL2Pair R A B f = evalSL2Pair R A' B' f := by
  let φ : S →ₐ[R] Localization.Away P.det := IsScalarTower.toAlgHom R S _
  have hφ : Function.Injective φ :=
    IsLocalization.injective (Localization.Away P.det) (Submonoid.powers_le.mpr hP)
  have hdet : IsUnit (P.map φ).det := by
    have h : (P.map φ).det = algebraMap S (Localization.Away P.det) P.det :=
      (RingHom.map_det (φ : S →+* Localization.Away P.det) P).symm
    exact h ▸ IsLocalization.Away.algebraMap_isUnit P.det
  have conj {X X' : SL(2, S)} (h : P * X = X' * P) :
      (toGLExtension (Fin 2) _).conjAct (GeneralLinearGroup.mk'' (P.map φ) hdet)
          (SpecialLinearGroup.map (φ : S →+* Localization.Away P.det) X) =
        SpecialLinearGroup.map (φ : S →+* Localization.Away P.det) X' :=
    SpecialLinearGroup.toGLExtension_conjAct_eq_iff.mpr <| by
      have h' := congrArg (fun M : Matrix (Fin 2) (Fin 2) S ↦ M.map φ) h
      rw [Matrix.map_mul, Matrix.map_mul] at h'
      exact h'
  apply hφ
  rw [← evalSL2Pair_map, ← evalSL2Pair_map, ← conj hA, ← conj hB]
  exact (isGL2ConjugationInvariant_iff.mp hf _ _ _ _).symm

/-! ### The normal form -/

section NormalForm

variable {S : Type v} [CommRing S]

/-- The first matrix of the pair in normal form with trace coordinates `(ζ + ζ⁻¹, y, z)`. -/
private def normalFst (ζ : Sˣ) (y z : S) : SL(2, S) :=
  ⟨!![(ζ : S), 0; z - ζ * y, (ζ⁻¹ : Sˣ)], by simp [det_fin_two_of]⟩

/-- The second matrix of the pair in normal form with trace coordinates `(ζ + ζ⁻¹, y, z)`. -/
private def normalSnd (y : S) : SL(2, S) :=
  ⟨!![y, 1; -1, 0], by simp [det_fin_two_of]⟩

private theorem map_normalFst {T : Type*} [CommRing T] (φ : S →+* T) {ζ : Sˣ} {y z : S} {ζ' : Tˣ}
    {y' z' : T} (hζ : φ ζ = ζ') (hy : φ y = y') (hz : φ z = z') :
    SpecialLinearGroup.map φ (normalFst ζ y z) = normalFst ζ' y' z' := by
  obtain rfl : Units.map (φ : S →* T) ζ = ζ' := Units.ext hζ
  subst hy hz
  ext i j
  rw [SpecialLinearGroup.map_apply_coe]
  fin_cases i <;> fin_cases j <;> simp [normalFst, -SpecialLinearGroup.map_apply_coe]

private theorem map_normalSnd {T : Type*} [CommRing T] (φ : S →+* T) (y : S) :
    SpecialLinearGroup.map φ (normalSnd y) = normalSnd (φ y) := by
  ext i j
  rw [SpecialLinearGroup.map_apply_coe]
  fin_cases i <;> fin_cases j <;> simp [normalSnd, -SpecialLinearGroup.map_apply_coe]

private theorem trace_normalFst (ζ : Sˣ) (y z : S) :
    (normalFst ζ y z : Matrix (Fin 2) (Fin 2) S).trace = ζ + (ζ⁻¹ : Sˣ) := by
  simp [normalFst, trace_fin_two]

private theorem trace_normalSnd (y : S) : (normalSnd y : Matrix (Fin 2) (Fin 2) S).trace = y := by
  simp [normalSnd, trace_fin_two]

private theorem trace_normalFst_mul_normalSnd (ζ : Sˣ) (y z : S) :
    ((normalFst ζ y z : Matrix (Fin 2) (Fin 2) S) *
      (normalSnd y : Matrix (Fin 2) (Fin 2) S)).trace = z := by
  simp [normalFst, normalSnd, trace_fin_two]

/-- The matrix with columns `B v` and `v`, where `v = (a₁₂, ζ⁻¹ - a₁₁)` is an eigenvector of `A`. -/
private def intertwiner (ζ : Sˣ) (A B : SL(2, S)) : Matrix (Fin 2) (Fin 2) S :=
  !![B 0 0 * A 0 1 + B 0 1 * ((ζ⁻¹ : Sˣ) - A 0 0), A 0 1;
    B 1 0 * A 0 1 + B 1 1 * ((ζ⁻¹ : Sˣ) - A 0 0), (ζ⁻¹ : Sˣ) - A 0 0]

private theorem intertwiner_mul_normalFst {ζ : Sˣ} {A : SL(2, S)} (B : SL(2, S))
    (hζ : (ζ : S) + (ζ⁻¹ : Sˣ) = (A : Matrix (Fin 2) (Fin 2) S).trace) :
    intertwiner ζ A B * normalFst ζ (B : Matrix (Fin 2) (Fin 2) S).trace
      ((A * B : SL(2, S)) : Matrix (Fin 2) (Fin 2) S).trace = A * intertwiner ζ A B := by
  have hu := ζ.mul_inv
  induction A using SpecialLinearGroup.fin_two_induction with | h a b c d hA
  induction B using SpecialLinearGroup.fin_two_induction with | h a' b' c' d' hB
  rw [trace_fin_two] at hζ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [intertwiner, normalFst, trace_fin_two] at hζ ⊢ <;> grind

private theorem intertwiner_mul_normalSnd (ζ : Sˣ) (A B : SL(2, S)) :
    intertwiner ζ A B * normalSnd (B : Matrix (Fin 2) (Fin 2) S).trace = B * intertwiner ζ A B := by
  induction B using SpecialLinearGroup.fin_two_induction with | h a' b' c' d' hB
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intertwiner, normalSnd, trace_fin_two] <;> grind

/-- The normal forms at `ζ` and `ζ⁻¹` are intertwined by a matrix commuting with the second matrix
of the pair. -/
private def flip (ζ : Sˣ) (y z : S) : Matrix (Fin 2) (Fin 2) S :=
  !![z - ζ * y, (ζ⁻¹ : Sˣ) - ζ; ζ - (ζ⁻¹ : Sˣ), z - (ζ⁻¹ : Sˣ) * y]

private theorem flip_mul_normalFst (ζ : Sˣ) (y z : S) :
    flip ζ y z * normalFst ζ y z = normalFst ζ⁻¹ y z * flip ζ y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip, normalFst] <;> grind

private theorem flip_mul_normalSnd (ζ : Sˣ) (y z : S) :
    flip ζ y z * normalSnd y = normalSnd y * flip ζ y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip, normalSnd] <;> ring

end NormalForm

/-! ### The universal normal form -/

variable (R) in
/-- The first matrix of the universal pair in normal form. Its entries are Laurent polynomials in
`ζ` over the polynomial ring in the traces `y` and `z`. -/
private noncomputable def universalFst : SL(2, (MvPolynomial (Fin 2) R)[T;T⁻¹]) :=
  normalFst (genericUnit _) (C (.X 0)) (C (.X 1))

variable (R) in
/-- The second matrix of the universal pair in normal form. -/
private noncomputable def universalSnd : SL(2, (MvPolynomial (Fin 2) R)[T;T⁻¹]) :=
  normalSnd (C (.X 0))

/-- On polynomials in the trace coordinates, evaluation at the universal pair in normal form is the
substitution of `ζ + ζ⁻¹` for the first variable. -/
private theorem evalSL2Pair_universal_integralTraceMap (p : MvPolynomial (Fin 3) R) :
    evalSL2Pair R (universalFst R) (universalSnd R) (integralTraceMap R p) =
      Polynomial.eval₂ C (T 1 + T (-1)) (MvPolynomial.finSuccEquiv R 2 p) := by
  let ψ : MvPolynomial (Fin 3) R →ₐ[R] (MvPolynomial (Fin 2) R)[T;T⁻¹] :=
    ((Polynomial.aeval (T 1 + T (-1))).restrictScalars R).comp
      (MvPolynomial.finSuccEquiv R 2).toAlgHom
  have h : (evalSL2Pair R (universalFst R) (universalSnd R)).comp (integralTraceMap R) = ψ := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    have h₀ := MvPolynomial.finSuccEquiv_X_zero (R := R) (n := 2)
    have hs (j : Fin 2) := MvPolynomial.finSuccEquiv_X_succ (R := R) (j := j)
    fin_cases i
    · simp [ψ, h₀, universalFst, trace_normalFst]
    · have h₁ : ψ (.X 1) = C (.X 0) := by
        change Polynomial.aeval _ (MvPolynomial.finSuccEquiv R 2 (.X (Fin.succ 0))) = _
        rw [hs, Polynomial.aeval_C, C_eq_algebraMap]
      simp [h₁, universalSnd, trace_normalSnd]
    · have h₂ : ψ (.X 2) = C (.X 1) := by
        change Polynomial.aeval _ (MvPolynomial.finSuccEquiv R 2 (.X (Fin.succ 1))) = _
        rw [hs, Polynomial.aeval_C, C_eq_algebraMap]
      simp [h₂, universalFst, universalSnd, trace_normalFst_mul_normalSnd]
  exact DFunLike.congr_fun h p

/-- The trace coordinates are algebraically independent over every commutative ring. -/
theorem integralTraceMap_injective : Function.Injective (integralTraceMap R) := by
  intro p q h
  apply (MvPolynomial.finSuccEquiv R 2).injective
  apply eval₂_C_T_add_C_mul_T_neg_add_C_injective 1 0
  simp only [map_one, one_mul, map_zero, add_zero]
  rw [← evalSL2Pair_universal_integralTraceMap, h, evalSL2Pair_universal_integralTraceMap]

/-- Every pair in normal form is a specialization of the universal one. -/
private theorem evalSL2Pair_normal_eq_zero {g : SL2PairCoord R}
    (hg : evalSL2Pair R (universalFst R) (universalSnd R) g = 0) {S : Type v} [CommRing S]
    [Algebra R S] (ζ : Sˣ) (y z : S) : evalSL2Pair R (normalFst ζ y z) (normalSnd y) g = 0 := by
  let φ : (MvPolynomial (Fin 2) R)[T;T⁻¹] →ₐ[R] S :=
    { eval₂ (MvPolynomial.aeval ![y, z] : MvPolynomial (Fin 2) R →ₐ[R] S).toRingHom ζ with
      commutes' := fun r ↦ by
        change eval₂ _ ζ (C (MvPolynomial.C r)) = _
        rw [eval₂_C]
        exact (MvPolynomial.aeval ![y, z]).commutes r }
  have hC (p : MvPolynomial (Fin 2) R) : φ (C p) = MvPolynomial.aeval ![y, z] p := eval₂_C _ _ p
  have hT (n : ℤ) : φ (T n) = (ζ ^ n : Sˣ) := eval₂_T _ _ n
  have h := evalSL2Pair_map φ (universalFst R) (universalSnd R) g
  have hy : φ (C (.X 0)) = y := (hC _).trans (by simp)
  have hz : φ (C (.X 1)) = z := (hC _).trans (by simp)
  have hζ : φ (genericUnit (MvPolynomial (Fin 2) R)) = ζ := by simpa [genericUnit_val] using hT 1
  have h₁ : SpecialLinearGroup.map (φ : _ →+* S) (universalFst R) = normalFst ζ y z :=
    map_normalFst _ hζ hy hz
  have h₂ : SpecialLinearGroup.map (φ : _ →+* S) (universalSnd R) = normalSnd y := by
    rw [universalSnd, map_normalSnd, RingHom.coe_coe, hy]
  rwa [h₁, h₂, hg, map_zero] at h

/-- Up to a power of `ζ`, the determinant of the intertwiner of the universal normal forms at `ζ`
and `ζ⁻¹` is a monic polynomial of degree four in `ζ`. -/
private theorem det_flip_genericUnit_mem_nonZeroDivisors {S : Type*} [CommRing S] (y z : S) :
    (flip (genericUnit S) (C y) (C z)).det ∈ S[T;T⁻¹]⁰ := by
  let q : Polynomial S := .X ^ 4 - .C (y * z) * .X ^ 3 + .C (y ^ 2 + z ^ 2 - 2) * .X ^ 2 -
    .C (y * z) * .X + 1
  have hq : q.Monic := by unfold q; monicity!
  have h : (flip (genericUnit S) (C y) (C z)).det * T 2 = algebraMap _ _ q := by
    have h₁ : (T 1 : S[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add, add_neg_cancel, T_zero]
    have h₂ : (T 2 : S[T;T⁻¹]) = T 1 ^ 2 := by rw [T_pow, mul_one, Nat.cast_ofNat]
    rw [algebraMap_eq_toLaurent, h₂, flip, det_fin_two_of, genericUnit_val, genericUnit_inv]
    simp only [q, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.toLaurent_X,
      Polynomial.toLaurent_C, map_ofNat]
    grind
  have h' : algebraMap (Polynomial S) S[T;T⁻¹] q ∈ S[T;T⁻¹]⁰ :=
    IsLocalization.map_nonZeroDivisors_le (Submonoid.powers (Polynomial.X : Polynomial S)) _
      (Submonoid.mem_map_of_mem _ hq.mem_nonZeroDivisors)
  exact (mul_mem_nonZeroDivisors.mp (h ▸ h')).1

/-- An invariant function takes a value at the universal pair in normal form that is unchanged by
`ζ ↦ ζ⁻¹`. -/
private theorem IsGL2ConjugationInvariant.invert_evalSL2Pair_universal {f : SL2PairCoord R}
    (hf : IsGL2ConjugationInvariant f) :
    invert (evalSL2Pair R (universalFst R) (universalSnd R) f) =
      evalSL2Pair R (universalFst R) (universalSnd R) f := by
  let ι : (MvPolynomial (Fin 2) R)[T;T⁻¹] →ₐ[R] (MvPolynomial (Fin 2) R)[T;T⁻¹] :=
    (invert (R := MvPolynomial (Fin 2) R)).toAlgHom.restrictScalars R
  have hι (p) : ι p = invert p := rfl
  have hζ : ι (genericUnit (MvPolynomial (Fin 2) R)) =
      ((genericUnit (MvPolynomial (Fin 2) R))⁻¹ : (MvPolynomial (Fin 2) R)[T;T⁻¹]ˣ) := by
    rw [hι, genericUnit_val, invert_T, genericUnit_inv]
  have h₁ : SpecialLinearGroup.map (ι : _ →+* _) (universalFst R) =
      normalFst (genericUnit (MvPolynomial (Fin 2) R))⁻¹ (C (MvPolynomial.X 0))
        (C (MvPolynomial.X 1)) :=
    map_normalFst _ hζ (invert_C _) (invert_C _)
  have h₂ : SpecialLinearGroup.map (ι : _ →+* _) (universalSnd R) = universalSnd R := by
    rw [universalSnd, map_normalSnd]
    exact congrArg normalSnd (invert_C _)
  rw [← hι, ← evalSL2Pair_map, h₁, h₂]
  exact (hf.evalSL2Pair_eq_of_mul_eq_mul (det_flip_genericUnit_mem_nonZeroDivisors _ _)
    (flip_mul_normalFst _ _ _) (flip_mul_normalSnd _ _ _)).symm

/-! ### Reduction to the normal form -/

section Reduction

/-- The evaluation of a function at a pair of polynomial matrices, specialized at the origin. -/
private theorem evalSL2Pair_eq_zero_of_polynomial {S : Type v} [CommRing S] [Algebra R S]
    {A B : SL(2, S)} {A' B' : SL(2, Polynomial S)} {g : SL2PairCoord R}
    (hA : (A' : Matrix (Fin 2) (Fin 2) (Polynomial S)).map (Polynomial.eval 0) = A)
    (hB : (B' : Matrix (Fin 2) (Fin 2) (Polynomial S)).map (Polynomial.eval 0) = B)
    (h : evalSL2Pair R A' B' g = 0) : evalSL2Pair R A B g = 0 := by
  let φ : Polynomial S →ₐ[R] S := (Polynomial.aeval (0 : S)).restrictScalars R
  have hφ (p : Polynomial S) : φ p = p.eval 0 := Polynomial.coe_aeval_eq_eval (0 : S) ▸ rfl
  have h' := evalSL2Pair_map φ A' B' g
  have hA' : SpecialLinearGroup.map (φ : Polynomial S →+* S) A' = A :=
    Subtype.ext ((Matrix.ext fun i j ↦ hφ _).trans hA)
  have hB' : SpecialLinearGroup.map (φ : Polynomial S →+* S) B' = B :=
    Subtype.ext ((Matrix.ext fun i j ↦ hφ _).trans hB)
  rwa [hA', hB', h, map_zero] at h'

/-- An invariant function that vanishes in normal form vanishes at `(A, B)` if `A` has an
eigenvalue in the ring and the upper right entries of `A` and `B` are non-zero-divisors. -/
private theorem evalSL2Pair_eq_zero_of_eigenvalue {g : SL2PairCoord R}
    (hg : IsGL2ConjugationInvariant g)
    (hg₀ : evalSL2Pair R (universalFst R) (universalSnd R) g = 0) {S : Type u} [CommRing S]
    [Algebra R S] {A B : SL(2, S)} (hA : A 0 1 ∈ S⁰) (hB : B 0 1 ∈ S⁰) (ζ : Sˣ)
    (hζ : (ζ : S) + (ζ⁻¹ : Sˣ) = (A : Matrix (Fin 2) (Fin 2) S).trace) :
    evalSL2Pair R A B g = 0 := by
  -- conjugate `B` by a lower unitriangular matrix with an indeterminate entry
  let B' : SL(2, Polynomial S) :=
    ⟨!![.C (B 0 0) + .C (B 0 1) * .X, .C (B 0 1);
      .C (B 1 0) + .C (B 1 1 - B 0 0) * .X - .C (B 0 1) * .X ^ 2, .C (B 1 1) - .C (B 0 1) * .X], by
      have h := congrArg (Polynomial.C (R := S)) (det_fin_two (B : Matrix (Fin 2) (Fin 2) S))
      rw [B.det_coe, map_one, map_sub, map_mul, map_mul] at h
      rw [det_fin_two_of, map_sub]
      linear_combination -h⟩
  let A' : SL(2, Polynomial S) := SpecialLinearGroup.map Polynomial.C A
  let ζ' : (Polynomial S)ˣ := Units.map (Polynomial.C : S →+* Polynomial S) ζ
  refine evalSL2Pair_eq_zero_of_polynomial (A' := A') (B' := B')
    (by ext i j; simp [A']) (by ext i j; fin_cases i <;> fin_cases j <;> simp [B']) ?_
  have hζ' : (ζ' : Polynomial S) + (ζ'⁻¹ : (Polynomial S)ˣ) =
      (A' : Matrix (Fin 2) (Fin 2) (Polynomial S)).trace := by
    have h := congrArg (Polynomial.C (R := S)) hζ
    rw [trace_fin_two, map_add, map_add] at h
    simpa [ζ', A', trace_fin_two] using h
  have hdet : (intertwiner ζ' A' B').det ∈ (Polynomial S)⁰ := by
    -- the determinant is quadratic in the indeterminate, with leading coefficient `b₁₂ a₁₂²`
    refine Polynomial.mem_nonZeroDivisors_of_coeff_mem 2 ?_
    obtain ⟨b, c, h⟩ : ∃ b c : S, (intertwiner ζ' A' B').det =
        .C (B 0 1 * A 0 1 ^ 2) * .X ^ 2 + .C b * .X + .C c := by
      refine ⟨B 0 1 * A 0 1 * (((ζ⁻¹ : Sˣ) - A 0 0) + ((ζ⁻¹ : Sˣ) - A 0 0)) -
          (B 1 1 - B 0 0) * A 0 1 ^ 2,
        B 0 1 * ((ζ⁻¹ : Sˣ) - A 0 0) ^ 2 + (B 0 0 - B 1 1) * A 0 1 * ((ζ⁻¹ : Sˣ) - A 0 0) -
          B 1 0 * A 0 1 ^ 2, ?_⟩
      simp [intertwiner, ζ', A', B', det_fin_two]
      ring
    have hcoeff : (intertwiner ζ' A' B').det.coeff 2 = B 0 1 * A 0 1 ^ 2 := by
      rw [h]
      simp [-map_mul, -map_pow]
    exact hcoeff ▸ mul_mem hB (pow_mem hA 2)
  rw [← hg.evalSL2Pair_eq_of_mul_eq_mul hdet (intertwiner_mul_normalFst B' hζ')
    (intertwiner_mul_normalSnd ζ' A' B')]
  exact evalSL2Pair_normal_eq_zero hg₀ _ _ _

/-- An invariant function that vanishes in normal form vanishes at `(A, B)` if the upper right
entries of `A` and `B` are non-zero-divisors. -/
private theorem evalSL2Pair_eq_zero_of_mem_nonZeroDivisors {g : SL2PairCoord R}
    (hg : IsGL2ConjugationInvariant g)
    (hg₀ : evalSL2Pair R (universalFst R) (universalSnd R) g = 0) {S : Type u} [CommRing S]
    [Algebra R S] {A B : SL(2, S)} (hA : A 0 1 ∈ S⁰) (hB : B 0 1 ∈ S⁰) :
    evalSL2Pair R A B g = 0 := by
  nontriviality S
  -- adjoin an eigenvalue of `A`, a root of its characteristic polynomial
  let t := (A : Matrix (Fin 2) (Fin 2) S).trace
  let p : Polynomial S := .X ^ 2 - .C t * .X + 1
  have hp : p.Monic := by unfold p; monicity!
  have hdeg : 0 < p.degree := by
    have h : p.degree = 2 := by unfold p; compute_degree!
    rw [h]; decide
  have : Module.Free S (AdjoinRoot p) := hp.free_adjoinRoot
  let φ : S →ₐ[R] AdjoinRoot p := IsScalarTower.toAlgHom R S _
  have hφ : Function.Injective φ := AdjoinRoot.of.injective_of_monic_of_degree_pos hp hdeg
  have hroot : AdjoinRoot.root p * (φ t - AdjoinRoot.root p) = 1 := by
    have h : AdjoinRoot.root p ^ 2 - φ t * AdjoinRoot.root p + 1 = 0 := by
      have h := AdjoinRoot.eval₂_root p
      simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
      exact h
    linear_combination -h
  let ζ : (AdjoinRoot p)ˣ := .mkOfMulEqOne _ _ hroot
  apply hφ
  rw [map_zero, ← evalSL2Pair_map]
  refine evalSL2Pair_eq_zero_of_eigenvalue hg hg₀
    (Module.Flat.algebraMap_mem_nonZeroDivisors hA) (Module.Flat.algebraMap_mem_nonZeroDivisors hB)
    ζ ?_
  change AdjoinRoot.root p + (φ t - AdjoinRoot.root p) = _
  rw [add_sub_cancel, show t = A 0 0 + A 1 1 from trace_fin_two _, map_add, trace_fin_two]
  rfl

/-- An invariant function that vanishes in normal form vanishes at every pair. -/
private theorem evalSL2Pair_eq_zero {g : SL2PairCoord R}
    (hg : IsGL2ConjugationInvariant g)
    (hg₀ : evalSL2Pair R (universalFst R) (universalSnd R) g = 0) {S : Type u} [CommRing S]
    [Algebra R S] (A B : SL(2, S)) : evalSL2Pair R A B g = 0 := by
  -- multiply both matrices by an upper unitriangular matrix with an indeterminate entry
  let shear (M : SL(2, S)) : SL(2, Polynomial S) :=
    ⟨!![.C (M 0 0), .C (M 0 1) + .C (M 0 0) * .X; .C (M 1 0), .C (M 1 1) + .C (M 1 0) * .X], by
      have h := congrArg (Polynomial.C (R := S)) (det_fin_two (M : Matrix (Fin 2) (Fin 2) S))
      rw [M.det_coe, map_one, map_sub, map_mul, map_mul] at h
      rw [det_fin_two_of]
      linear_combination -h⟩
  have heval (M : SL(2, S)) :
      (shear M : Matrix (Fin 2) (Fin 2) (Polynomial S)).map (Polynomial.eval 0) = M := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shear]
  have hreg (M : SL(2, S)) : shear M 0 1 ∈ (Polynomial S)⁰ := by
    refine Polynomial.mem_nonZeroDivisors_iff.mpr fun s h ↦ ?_
    have h₀ : s * M 0 1 = 0 := by
      simpa [shear] using congrArg (fun p : Polynomial S ↦ p.coeff 0) h
    have h₁ : s * M 0 0 = 0 := by
      simpa [shear] using congrArg (fun p : Polynomial S ↦ p.coeff 1) h
    have hdet := M.det_coe
    rw [det_fin_two] at hdet
    linear_combination -s * hdet + M 1 1 * h₁ - M 1 0 * h₀
  exact evalSL2Pair_eq_zero_of_polynomial (heval A) (heval B)
    (evalSL2Pair_eq_zero_of_mem_nonZeroDivisors hg hg₀ (hreg A) (hreg B))

end Reduction

/-! ### The trace-coordinate isomorphism -/

/-- Every invariant function is a polynomial in the trace coordinates. -/
theorem IsGL2ConjugationInvariant.exists_integralTraceMap_eq {f : SL2PairCoord R}
    (hf : IsGL2ConjugationInvariant f) : ∃ p, integralTraceMap R p = f := by
  obtain ⟨q, hq⟩ := (invert_eq_self_iff_exists_eval₂ _).mp hf.invert_evalSL2Pair_universal
  refine ⟨(MvPolynomial.finSuccEquiv R 2).symm q, (sub_eq_zero.mp ?_).symm⟩
  have hinv : IsGL2ConjugationInvariant
      (f - integralTraceMap R ((MvPolynomial.finSuccEquiv R 2).symm q)) :=
    mem_gl2ConjugationInvariants.mp (sub_mem (mem_gl2ConjugationInvariants.mpr hf)
      (mem_gl2ConjugationInvariants.mpr (isGL2ConjugationInvariant_integralTraceMap _)))
  have h := evalSL2Pair_eq_zero hinv (by
    rw [map_sub, evalSL2Pair_universal_integralTraceMap, AlgEquiv.apply_symm_apply, hq, sub_self])
    (SL2PairCoord.fst R) (SL2PairCoord.snd R)
  rwa [evalSL2Pair_fst_snd, AlgHom.id_apply] at h

variable (R) in
/-- The invariant functions are exactly the polynomials in the trace coordinates. -/
theorem range_integralTraceMap :
    (integralTraceMap R).range = gl2ConjugationInvariants R :=
  le_antisymm range_integralTraceMap_le fun _ hf ↦
    (mem_gl2ConjugationInvariants.mp hf).exists_integralTraceMap_eq

variable (R) in
/-- **Integral trace coordinates.** Over every commutative ring `R`, the functions `tr A`, `tr B`
and `tr (A B)` on `SL₂ × SL₂` are algebraically independent, and a function is a polynomial in them
with coefficients in `R` if and only if it is invariant under simultaneous conjugation by `GL₂`. -/
theorem integral_trace_coordinates :
    Function.Injective (integralTraceMap R) ∧
      ∀ f : SL2PairCoord R, f ∈ (integralTraceMap R).range ↔ IsGL2ConjugationInvariant f :=
  ⟨integralTraceMap_injective, fun f ↦ by
    rw [range_integralTraceMap, mem_gl2ConjugationInvariants]⟩

/-- The values of an invariant function at conjugate pairs agree over `R`-algebras in every
universe, not only in the universe over which invariance is defined. -/
theorem IsGL2ConjugationInvariant.evalSL2Pair_conjAct {f : SL2PairCoord R}
    (hf : IsGL2ConjugationInvariant f) {S : Type v} [CommRing S] [Algebra R S] (P : GL (Fin 2) S)
    (A B : SL(2, S)) :
    evalSL2Pair R ((toGLExtension (Fin 2) S).conjAct P A)
      ((toGLExtension (Fin 2) S).conjAct P B) f = evalSL2Pair R A B f := by
  obtain ⟨p, rfl⟩ := hf.exists_integralTraceMap_eq
  exact evalSL2Pair_conjAct_integralTraceMap P A B p

variable (R) in
/-- The trace-coordinate isomorphism from the polynomial ring in three variables to the ring of
invariant functions on pairs of determinant-one two-by-two matrices. -/
noncomputable def traceCoordinateEquiv :
    MvPolynomial (Fin 3) R ≃ₐ[R] gl2ConjugationInvariants R :=
  (AlgEquiv.ofInjective (integralTraceMap R) integralTraceMap_injective).trans
    (Subalgebra.equivOfEq _ _ (range_integralTraceMap R))

@[simp]
theorem coe_traceCoordinateEquiv_apply (p : MvPolynomial (Fin 3) R) :
    (traceCoordinateEquiv R p : SL2PairCoord R) = integralTraceMap R p :=
  (rfl)

@[simp]
theorem integralTraceMap_traceCoordinateEquiv_symm_apply (f : gl2ConjugationInvariants R) :
    integralTraceMap R ((traceCoordinateEquiv R).symm f) = f := by
  rw [← coe_traceCoordinateEquiv_apply, AlgEquiv.apply_symm_apply]

end TauCeti
