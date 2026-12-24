/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import TauCeti.Algebra.Lie.GeneralLinear.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module
public import TauCeti.RingTheory.JetAlgebra.Slice
import Mathlib.Algebra.MvPolynomial.PDeriv
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.LinearAlgebra.Matrix.Charpoly.Companion
import TauCeti.RingTheory.Derivation.Determinant

/-!
# Invariants of `sl_n⟦u⟧` on arcs

The symmetric algebra `S(sl_n)` is the algebra of polynomial functions on the dual of `sl_n`, and
its arc algebra is the algebra of functions on `sl_n*⟦u⟧`, on which the formal currents `sl_n⟦u⟧`
act. For `sl_n` over `ℂ` this algebra with its action is also the associated graded of the vacuum
module of the affine Kac–Moody algebra. We prove the type `A` case of the affine invariant theorem:
if `R` is a domain in which `n = m + 1` is invertible and division by positive integers is unique,
then the invariants are the polynomial ring on the coefficients `P_(i,k)`, for `i < m` and `k ≥ 0`,
of the power series `Pᵢ(A(u))`, where `P₀, …, P_(m-1)` are the coefficients of the characteristic
polynomial.

To state it, identify `sl_n` with its dual by the trace form. The coordinate functions then form a
trace-zero matrix `TauCeti.genericSlMatrix` with entries in `S(sl_n)`, and the `Pᵢ` are the
coefficients of its characteristic polynomial. The proof applies the transversal slice criterion of
`TauCeti.RingTheory.JetAlgebra.Slice` to the companion matrices with trace zero.

## Main definitions

* `TauCeti.genericSlMatrix`: the generic trace-zero matrix, with entries in `S(sl_n)`.
* `TauCeti.slCompanionSlice`: restriction of functions to the companion matrices of trace zero.
* `TauCeti.slCurrentInvariantsEquiv`: the invariants of `sl_n⟦u⟧` in the arc algebra of `S(sl_n)`
  are a polynomial ring.

## Main results

* `TauCeti.isGenericallyTransversal_slCompanionSlice`: the companion matrices with trace zero are
  transversal to the adjoint orbits.
* `TauCeti.currentInvariants_sl_eq_adjoin`, `TauCeti.algebraicIndependent_jetCoord_charpoly_coeff`:
  the jet coordinates of the coefficients of the characteristic polynomial generate the invariants
  on arcs, and are algebraically independent.

## References

* M. Raïs and P. Tauvel, *Indice et polynômes invariants pour certaines algèbres de Lie*,
  J. reine angew. Math. 425 (1992), 123–140.
* E. Frenkel, *Langlands correspondence for loop groups*, Cambridge University Press, 2007,
  Chapter 3.
* B. Kostant, *Lie group representations on polynomial rings*, Amer. J. Math. 85 (1963), 327–404,
  for transversal slices to the regular orbits.
-/

public section

noncomputable section

open Finset LieAlgebra.SpecialLinear Matrix
open scoped Polynomial

namespace TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The generic trace-zero matrix -/

section Generic

variable (R n : Type*) [CommRing R] [Fintype n] [DecidableEq n] [Invertible (Fintype.card n : R)]

/-- The **generic trace-zero matrix**, with entries in the symmetric algebra of `sl n R`: the matrix
of coordinate functions on the dual of `sl n R`, identified with `sl n R` by the trace form. The
entry `(i, j)` is the element of `sl n R` representing `z ↦ zᵢⱼ`, which is the trace-zero part of
the matrix unit `Eⱼᵢ`. -/
def genericSlMatrix : Matrix n n (SymmetricAlgebra R (sl n R)) :=
  of fun i j ↦ SymmetricAlgebra.ι R (sl n R) (slProjection R n (single j i 1))

variable {R n}

theorem genericSlMatrix_apply (i j : n) :
    genericSlMatrix R n i j = SymmetricAlgebra.ι R (sl n R) (slProjection R n (single j i 1)) :=
  (rfl)

/-- The generic trace-zero matrix has trace zero. -/
@[simp]
theorem trace_genericSlMatrix : (genericSlMatrix R n).trace = 0 := by
  simp only [trace, diag_apply, genericSlMatrix_apply, ← map_sum, sum_single_one,
    slProjection_one, map_zero]

/-- An element `x` of `sl n R` acts on the generic trace-zero matrix `A` by `A ↦ A * x - x * A`. -/
theorem map_lieModuleDerivation_genericSlMatrix (x : sl n R) :
    (genericSlMatrix R n).map (SymmetricAlgebra.lieModuleDerivation R (sl n R) (sl n R) x) =
      genericSlMatrix R n * (x : Matrix n n R).map (algebraMap R _) -
        (x : Matrix n n R).map (algebraMap R _) * genericSlMatrix R n := by
  have h₁ (i j : n) : (x : Matrix n n R) * single j i 1 = ∑ k, x.val k j • single k i 1 := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  have h₂ (i j : n) : single j i 1 * (x : Matrix n n R) = ∑ k, x.val i k • single j k 1 := by
    ext a b
    simp [Matrix.sum_apply, Matrix.mul_apply, single_apply, ite_and]
  ext i j
  -- `⁅x, pr E⁆ = pr ⁅x, E⁆` for the projection `pr` onto `sl n R`
  rw [map_apply, genericSlMatrix_apply, SymmetricAlgebra.lieModuleDerivation_ι,
    ← slProjection_coe x, ← LieHom.map_lie, slProjection_coe, Ring.lie_def, h₁, h₂]
  simp only [map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.mul_apply, map_apply,
    genericSlMatrix_apply]
  simp only [Algebra.smul_def, mul_comm]

/-- **The coefficients of the characteristic polynomial are invariant** under the adjoint action. -/
theorem lieModuleDerivation_charpoly_coeff_genericSlMatrix (x : sl n R) (i : ℕ) :
    SymmetricAlgebra.lieModuleDerivation R (sl n R) (sl n R) x
      ((genericSlMatrix R n).charpoly.coeff i) = 0 := by
  refine Derivation.map_charpoly_coeff_eq_zero_of_map_eq_mul_sub_mul _ (M := genericSlMatrix R n)
    (B := -(x : Matrix n n R).map (algebraMap R _)) ?_ i
  rw [map_lieModuleDerivation_genericSlMatrix]
  simp [sub_eq_add_neg, add_comm]

end Generic

/-! ### The trace pairing -/

section Pairing

variable (R : Type*) {n B : Type*} [CommRing R] [Fintype n] [DecidableEq n] [CommRing B]
  [Algebra R B]

omit [Fintype n] [DecidableEq n] in
private theorem map_algebraMap_smul (r : R) (A : Matrix n n R) :
    (r • A).map (algebraMap R B) = r • A.map (algebraMap R B) :=
  Matrix.map_smul _ r (fun a ↦ map_smul (Algebra.linearMap R B) r a) A

/-- The linear function `z ↦ tr (Y z)` on `sl n R`, with values in an `R`-algebra `B`, attached to a
matrix `Y` over `B`. -/
private def tracePairing : Matrix n n B →ₗ[B] sl n R →ₗ[R] B where
  toFun Y :=
    { toFun z := (Y * (z : Matrix n n R).map (algebraMap R B)).trace
      map_add' z w := by simp [Matrix.map_add, mul_add]
      map_smul' r z := by
        simp [map_algebraMap_smul] }
  map_add' Y Z := by ext z; simp [add_mul]
  map_smul' b Y := by ext z; simp

private theorem tracePairing_apply (Y : Matrix n n B) (z : sl n R) :
    tracePairing R Y z = (Y * (z : Matrix n n R).map (algebraMap R B)).trace := (rfl)

variable {R}

/-- Pairing with a trace-zero matrix does not see scalar matrices. -/
private theorem tracePairing_slProjection [Invertible (Fintype.card n : R)] {Y : Matrix n n B}
    (hY : Y.trace = 0) (A : Matrix n n R) :
    tracePairing R Y (slProjection R n A) = (Y * A.map (algebraMap R B)).trace := by
  rw [tracePairing_apply, coe_slProjection, Matrix.map_sub _ (map_sub _), map_algebraMap_smul,
    Matrix.map_one _ (map_zero _) (map_one _), mul_sub, trace_sub, Matrix.mul_smul, mul_one,
    trace_smul, hY, smul_zero, sub_zero]

/-- Every linear function on `sl n R` is the pairing with a trace-zero matrix. -/
private theorem exists_trace_eq_zero_and_linearMap_comp_eq [Invertible (Fintype.card n : R)]
    (φ : Module.Dual R (sl n R)) :
    ∃ Y : Matrix n n B, Y.trace = 0 ∧ Algebra.linearMap R B ∘ₗ φ = tracePairing R Y := by
  refine ⟨of fun i j ↦ algebraMap R B (φ (slProjection R n (single j i 1))), ?_, ?_⟩
  · simp only [trace, diag_apply, of_apply, ← map_sum, sum_single_one, slProjection_one,
      map_zero]
  · ext z : 1
    have hz : z = ∑ a, ∑ b, z.val a b • slProjection R n (single a b 1) := by
      conv_lhs => rw [← slProjection_coe z, matrix_eq_sum_single z.val]
      simp [map_sum, ← map_smul, smul_single]
    conv_lhs => rw [hz]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, map_sum, map_smul, Algebra.smul_def,
      tracePairing_apply, trace, diag_apply, Matrix.mul_apply, of_apply, map_apply]
    rw [sum_comm]
    simp only [mul_comm]

/-- The pairing with a commutator `C * x - x * C` is the derivative of the pairing with `C` in the
direction `x`. -/
private theorem tracePairing_commutator_single (C : Matrix n n B) (i j : n) (z : sl n R) :
    tracePairing R (C * single i j 1 - single i j 1 * C) z =
      (C * (⁅single i j (1 : R), (z : Matrix n n R)⁆).map (algebraMap R B)).trace := by
  have h : (single i j (1 : R)).map (algebraMap R B) = single i j 1 := by simp
  rw [tracePairing_apply, Ring.lie_def, Matrix.map_sub _ (map_sub _), Matrix.map_mul,
    Matrix.map_mul, h, sub_mul, mul_sub, trace_sub, trace_sub, mul_assoc, mul_assoc (single i j 1),
    trace_mul_comm (single i j 1), mul_assoc]

end Pairing

/-! ### Type `A` -/

section TypeA

/-- The companion matrix with last column `(X₀, …, X_(m-1), 0)`, the general companion matrix with
trace zero. -/
def slCompanion (R : Type*) [CommRing R] (m : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin m) R) :=
  companion (Fin.snoc MvPolynomial.X 0)

variable (R : Type*) [CommRing R] (m : ℕ)

/-- The companion matrix with last column `(X₀, …, X_(m-1), 0)` has trace zero. -/
@[simp]
theorem trace_slCompanion : (slCompanion R m).trace = 0 := by
  simp [slCompanion, trace, Fin.sum_univ_castSucc, Fin.ext_iff]

/-- The characteristic polynomial of the general trace-zero companion matrix. -/
theorem charpoly_slCompanion : (slCompanion R m).charpoly =
    Polynomial.X ^ (m + 1) - ∑ i : Fin m, .C (.X i) * Polynomial.X ^ (i : ℕ) := by
  simp [slCompanion, Matrix.charpoly_companion_eq_sub_sum, Fin.sum_univ_castSucc]

/-- **The slice of companion matrices**: the restriction of the functions on the dual of `sl_(m+1)`,
identified with `sl_(m+1)` by the trace form, to the companion matrices with trace zero. It sends a
generator `z` to `tr (C z)`, for `C` the matrix `TauCeti.slCompanion R m`. -/
def slCompanionSlice :
    SymmetricAlgebra R (sl (Fin (m + 1)) R) →ₐ[R] MvPolynomial (Fin m) R :=
  SymmetricAlgebra.lift (tracePairing R (slCompanion R m))

/-- The value of the slice at a generator `z` is `tr (C z)`. -/
@[simp]
theorem slCompanionSlice_ι (z : sl (Fin (m + 1)) R) :
    slCompanionSlice R m (SymmetricAlgebra.ι R _ z) =
      (slCompanion R m * (z : Matrix _ _ R).map (algebraMap R _)).trace := by
  simp [slCompanionSlice, tracePairing_apply]

variable [Invertible (Fintype.card (Fin (m + 1)) : R)]

/-- On the slice, the generic trace-zero matrix restricts to the companion matrix. -/
@[simp]
theorem map_genericSlMatrix_slCompanionSlice :
    (genericSlMatrix R (Fin (m + 1))).map (slCompanionSlice R m) = slCompanion R m := by
  ext i j : 1
  rw [map_apply, genericSlMatrix_apply, slCompanionSlice, SymmetricAlgebra.lift_ι_apply,
    tracePairing_slProjection (trace_slCompanion R m)]
  simp [trace_mul_single]

/-- The algebra map from the polynomial ring in `m` variables to `S(sl_(m+1))` sending `Xᵢ` to the
`i`-th coefficient of the characteristic polynomial of the generic trace-zero matrix. The
coefficient for `i = m`, which is the negative of the trace, is zero and omitted. -/
def slCharpolyCoeffHom :
    MvPolynomial (Fin m) R →ₐ[R] SymmetricAlgebra R (sl (Fin (m + 1)) R) :=
  MvPolynomial.aeval fun i ↦ (genericSlMatrix R (Fin (m + 1))).charpoly.coeff i

@[simp]
theorem slCharpolyCoeffHom_X (i : Fin m) :
    slCharpolyCoeffHom R m (.X i) = (genericSlMatrix R (Fin (m + 1))).charpoly.coeff i := by
  simp [slCharpolyCoeffHom]

/-- Polynomials in the coefficients of the characteristic polynomial are invariant. -/
theorem slCharpolyCoeffHom_mem_lieInvariants (P : MvPolynomial (Fin m) R) :
    slCharpolyCoeffHom R m P ∈
      SymmetricAlgebra.lieInvariants R (sl (Fin (m + 1)) R) (sl (Fin (m + 1)) R) := by
  have h : (slCharpolyCoeffHom R m).range ≤
      SymmetricAlgebra.lieInvariants R (sl (Fin (m + 1)) R) (sl (Fin (m + 1)) R) := by
    rw [slCharpolyCoeffHom, ← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact SymmetricAlgebra.mem_lieInvariants.2
      (lieModuleDerivation_charpoly_coeff_genericSlMatrix · i)
  exact h ⟨P, rfl⟩

/-- On the slice, the `i`-th coefficient of the characteristic polynomial restricts to `-Xᵢ`. -/
theorem slCompanionSlice_slCharpolyCoeffHom_X (i : Fin m) :
    slCompanionSlice R m (slCharpolyCoeffHom R m (.X i)) = -.X i := by
  have h := congrArg (·.coeff (i : ℕ))
    (Matrix.charpoly_map (genericSlMatrix R (Fin (m + 1))) (slCompanionSlice R m).toRingHom)
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_genericSlMatrix_slCompanionSlice,
    charpoly_slCompanion, Polynomial.coeff_map] at h
  rw [slCharpolyCoeffHom_X, ← h]
  simp [Polynomial.coeff_X_pow, (i.isLt.trans (Nat.lt_succ_self m)).ne, Fin.val_inj]

/-- The slice is parametrized by the coefficients of the characteristic polynomial. -/
theorem bijective_slCompanionSlice_comp :
    Function.Bijective ((slCompanionSlice R m).comp (slCharpolyCoeffHom R m)) := by
  -- The composite is the involution `Xᵢ ↦ -Xᵢ`.
  refine Function.Involutive.bijective fun P ↦ ?_
  have h : ((slCompanionSlice R m).comp (slCharpolyCoeffHom R m)).comp
      ((slCompanionSlice R m).comp (slCharpolyCoeffHom R m)) = AlgHom.id R _ := by
    ext i : 1
    simp [-slCharpolyCoeffHom_X, slCompanionSlice_slCharpolyCoeffHom_X]
  exact DFunLike.congr_fun h P

local notation "adDer" =>
  SymmetricAlgebra.lieModuleDerivation R (sl (Fin (m + 1)) R) (sl (Fin (m + 1)) R)

open ArcAlgebra

omit [Invertible (Fintype.card (Fin (m + 1)) : R)] in
/-- The pairings with the matrices supported in the last column, above its last entry, are tangent
to the slice: they are the partial derivatives of the companion matrix. -/
private theorem tracePairing_single_last_mem_tangentSpan (i : Fin m) :
    tracePairing R (single i.castSucc (Fin.last m) (1 : MvPolynomial (Fin m) R)) ∈
      SymmetricAlgebra.sliceTangentSpan adDer (slCompanionSlice R m) := by
  convert SymmetricAlgebra.comp_derivation_mem_sliceTangentSpan adDer (slCompanionSlice R m)
    (MvPolynomial.pderiv i)
  ext z : 1
  have h : (slCompanion R m).map (MvPolynomial.pderiv i) = single i.castSucc (Fin.last m) 1 := by
    ext p q : 1
    induction q using Fin.lastCases with
    | last =>
      induction p using Fin.lastCases <;>
        simp [slCompanion, single_apply, Pi.single_apply, eq_comm (a := i)]
    | cast q => simp [slCompanion, apply_ite, (Fin.castSucc_lt_last q).ne']
  rw [tracePairing_apply, ← h]
  simp [slCompanionSlice_ι, trace, Matrix.mul_apply, Derivation.leibniz, mul_comm]

/-- The pairings with the commutators with the companion matrix are tangent to the orbits. -/
private theorem tracePairing_commutator_mem_tangentSpan
    (x : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin m) R)) :
    tracePairing R (slCompanion R m * x - x * slCompanion R m) ∈
      SymmetricAlgebra.sliceTangentSpan adDer (slCompanionSlice R m) := by
  induction x using Matrix.induction_on with
  | h_add p q hp hq =>
    rw [mul_add, add_mul, add_sub_add_comm, map_add]
    exact add_mem hp hq
  | h_std_basis i j c =>
    have h : single i j c = c • single i j 1 := by simp
    rw [h, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, map_smul]
    refine Submodule.smul_mem _ _ ?_
    convert SymmetricAlgebra.comp_action_mem_sliceTangentSpan adDer (slCompanionSlice R m)
      (slProjection R _ (single i j 1))
    ext z : 1
    rw [tracePairing_commutator_single, ← tracePairing_slProjection (trace_slCompanion R m),
      LieHom.map_lie, slProjection_coe]
    simp [slCompanionSlice]

/-- **The companion matrices are transversal to the adjoint orbits**: at every companion matrix of
trace zero, every trace-zero matrix is the sum of a commutator with the companion matrix and of a
tangent vector to the space of companion matrices. -/
theorem isGenericallyTransversal_slCompanionSlice [Nontrivial R] :
    SymmetricAlgebra.IsGenericallyTransversal adDer (slCompanionSlice R m) := by
  refine .of_forall_mem fun φ ↦ ?_
  obtain ⟨Y, hYtr, hY⟩ :=
    exists_trace_eq_zero_and_linearMap_comp_eq (B := MvPolynomial (Fin m) R) φ
  obtain ⟨x, hx⟩ := exists_forall_castSucc_eq_commutator_companion (Fin.snoc MvPolynomial.X 0) Y
  -- The difference `N` of `Y` and a commutator with the companion matrix lives in the last column.
  set N := Y - (slCompanion R m * x - x * slCompanion R m) with hN
  have hN₀ (i : Fin (m + 1)) (j : Fin m) : N i j.castSucc = 0 := by
    rw [hN, Matrix.sub_apply, hx i j, slCompanion, sub_self]
  have hNtr : N (Fin.last m) (Fin.last m) = 0 := by
    have : N.trace = 0 := by rw [hN, trace_sub, hYtr, trace_sub, trace_mul_comm, sub_self, sub_zero]
    simpa [trace, Fin.sum_univ_castSucc, hN₀] using this
  have hNsum : N = ∑ i : Fin m, N i.castSucc (Fin.last m) • single i.castSucc (Fin.last m) 1 := by
    ext p q : 1
    induction q using Fin.lastCases <;> induction p using Fin.lastCases <;>
      simp [hN₀, hNtr, Matrix.sum_apply, single_apply,
        fun i : Fin m ↦ (Fin.castSucc_lt_last i).ne']
  rw [hY, ← sub_add_cancel Y (slCompanion R m * x - x * slCompanion R m), map_add, ← hN,
    hNsum, map_sum]
  refine add_mem (sum_mem fun i _ ↦ ?_) (tracePairing_commutator_mem_tangentSpan R m x)
  rw [map_smul]
  exact Submodule.smul_mem _ _ (tracePairing_single_last_mem_tangentSpan R m i)

variable [IsDomain R] [HasUniqueDiv R]

/-- **The invariants of `sl_(m+1)⟦u⟧` on arcs**: the polynomial ring on `Fin m × ℕ` is isomorphic to
the invariants of the formal currents of `sl_(m+1)` in the arc algebra of `S(sl_(m+1))`, the
variable `X (i, k)` corresponding to the `k`-th jet coordinate of the `i`-th coefficient of the
characteristic polynomial. -/
def slCurrentInvariantsEquiv : MvPolynomial (Fin m × ℕ) R ≃ₐ[R] currentInvariants adDer :=
  (mvPolynomialEquiv R (Fin m)).symm.trans <|
    currentInvariantsEquiv (isGenericallyTransversal_slCompanionSlice R m) (slCharpolyCoeffHom R m)
      (fun x P ↦
        SymmetricAlgebra.mem_lieInvariants.1 (slCharpolyCoeffHom_mem_lieInvariants R m P) x)
      (bijective_slCompanionSlice_comp R m)

@[simp]
theorem coe_slCurrentInvariantsEquiv_X (p : Fin m × ℕ) :
    (slCurrentInvariantsEquiv R m (.X p) : ArcAlgebra R (SymmetricAlgebra R (sl (Fin (m + 1)) R))) =
      jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2 := by
  simp [slCurrentInvariantsEquiv]

/-- As a map to the arc algebra, `TauCeti.slCurrentInvariantsEquiv` evaluates polynomials at the jet
coordinates of the coefficients of the characteristic polynomial. -/
theorem coe_slCurrentInvariantsEquiv_apply (P : MvPolynomial (Fin m × ℕ) R) :
    (slCurrentInvariantsEquiv R m P : ArcAlgebra R (SymmetricAlgebra R (sl (Fin (m + 1)) R))) =
      MvPolynomial.aeval (fun p : Fin m × ℕ ↦
        jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2) P := by
  have h : (currentInvariants adDer).val.comp (slCurrentInvariantsEquiv R m).toAlgHom =
      MvPolynomial.aeval fun p : Fin m × ℕ ↦
        jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2 := by
    ext p : 1
    simp
  exact DFunLike.congr_fun h P

/-- **Generators of the invariants of `sl_(m+1)⟦u⟧` on arcs**: they are generated by the jet
coordinates of the coefficients of the characteristic polynomial. -/
theorem currentInvariants_sl_eq_adjoin : currentInvariants adDer =
    Algebra.adjoin R (Set.range fun p : Fin m × ℕ ↦
      jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  ext G
  refine ⟨fun hG ↦ ?_, ?_⟩
  · obtain ⟨P, hP⟩ := (slCurrentInvariantsEquiv R m).surjective ⟨G, hG⟩
    exact ⟨P, by
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← coe_slCurrentInvariantsEquiv_apply, hP]⟩
  · rintro ⟨P, rfl⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← coe_slCurrentInvariantsEquiv_apply]
    exact SetLike.coe_mem _

/-- **The generators of the invariants of `sl_(m+1)⟦u⟧` on arcs are free**: the jet coordinates of
the coefficients of the characteristic polynomial are algebraically independent. -/
theorem algebraicIndependent_jetCoord_charpoly_coeff :
    AlgebraicIndependent R fun p : Fin m × ℕ ↦
      jetCoord R ⊤ ((genericSlMatrix R (Fin (m + 1))).charpoly.coeff p.1) p.2 := by
  rw [algebraicIndependent_iff_injective_aeval]
  intro P Q h
  rw [← coe_slCurrentInvariantsEquiv_apply, ← coe_slCurrentInvariantsEquiv_apply] at h
  exact (slCurrentInvariantsEquiv R m).injective (Subtype.ext h)

end TypeA

end TauCeti
