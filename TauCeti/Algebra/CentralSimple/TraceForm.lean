/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.TensorProduct
public import TauCeti.Algebra.CentralSimple.ReducedTrace
public import TauCeti.Algebra.Quaternion.CentralSimple
public import TauCeti.LinearAlgebra.QuadraticForm.Ordering
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The reduced trace form of a central simple algebra

Let `A` be a finite-dimensional central simple algebra over a field `K`. Its **reduced trace form**
`TauCeti.Algebra.reducedTraceForm K A` is the symmetric bilinear form `(x, y) ↦ Trd (x * y)`, and
its quadratic form is `T_A : x ↦ Trd (x²)`. The reduced trace form commutes with extension of
scalars, so the signature of `T_A` at an ordering of `K` can be read off over a real closure.

Over a field with an ordering `P`, the signature of `T_A` at `P` is multiplicative in matrix
algebras: on `Mₙ(A)` it is `n` times the signature of `T_A`. The form of `K` itself has signature
`1`, and for the quaternion symbol algebra `(a, b)` the form is `⟨2, 2a, 2b, -2ab⟩`, of signature
`1 + sign a + sign b - sign (a b)`. Together these determine the signature of `T_A` over a real
closed field: it is `deg A` when `A` is split and `-deg A` otherwise
(`TauCeti.BrauerGroup.signature_reducedTraceForm_of_mk_ne_one`, in
`TauCeti/Algebra/BrauerGroup/Ordering.lean`). That is how the reduced trace form detects whether a
Brauer class vanishes at an ordering.

## Main definitions

* `TauCeti.Algebra.reducedTraceForm K A`: the reduced trace pairing `(x, y) ↦ Trd (x * y)`.

## Main results

* `TauCeti.Algebra.isSymm_reducedTraceForm`, `TauCeti.Algebra.nondegenerate_reducedTraceForm`:
  the pairing is symmetric and nondegenerate.
* `TauCeti.Algebra.equivalent_reducedTraceForm_of_algEquiv`: isomorphic algebras have equivalent
  reduced trace forms.
* `TauCeti.Algebra.baseChange_toQuadraticMap_reducedTraceForm`: the base change of `T_A` to a
  field `L` is `T_{L ⊗ A}`.
* `TauCeti.Algebra.signature_reducedTraceForm_self`: the form of `K` has signature `1` at every
  ordering.
* `TauCeti.Algebra.signature_reducedTraceForm_baseChange`: the signature of the form of `L ⊗[K] A`
  at an ordering of `L` is that of the form of `A` at its restriction to `K`.
* `TauCeti.Algebra.signature_reducedTraceForm_matrix`: the signature of the form of `Mₙ(A)` is `n`
  times that of `A`.
* `TauCeti.Algebra.equivalent_reducedTraceForm_quaternionAlgebra` and
  `TauCeti.Algebra.signature_reducedTraceForm_quaternionAlgebra`: the form of the quaternion
  algebra `(a, b)` is `⟨2, 2a, 2b, -2ab⟩`, of signature `1 + sign a + sign b - sign (a b)`.

## References

* J. K. Arason, *Primideale im graduierten Wittring und im mod 2 Cohomologiering*, Math. Z. 145
  (1975), 139–143, Hilfssatz 2.
* O. Benoist, *The period-index problem for real surfaces*, Publ. Math. IHÉS 130 (2019), §6.4.
* T. Y. Lam, *Introduction to Quadratic Forms over Fields*, AMS Graduate Studies in Mathematics 67
  (2005), Chapter III, §2.
-/

public section

open QuadraticMap
open scoped TensorProduct

namespace TauCeti.Algebra

section Def

variable (K : Type*) [Field K] (A : Type*) [Ring A] [Algebra K A] [Algebra.IsCentral K A]
  [IsSimpleRing A] [FiniteDimensional K A]

/-- The **reduced trace form** of a central simple algebra: the bilinear form
`(x, y) ↦ Trd (x * y)`. Its quadratic form `x ↦ Trd (x²)` is
`(reducedTraceForm K A).toQuadraticMap`. -/
noncomputable def reducedTraceForm : LinearMap.BilinForm K A :=
  (LinearMap.mul K A).compr₂ (reducedTrace K A)

variable {K A}

@[simp]
theorem reducedTraceForm_apply (x y : A) : reducedTraceForm K A x y = reducedTrace K A (x * y) :=
  (rfl)

/-- The reduced trace form is symmetric, the reduced trace being a trace. -/
theorem isSymm_reducedTraceForm : (reducedTraceForm K A).IsSymm :=
  ⟨fun x y ↦ by rw [reducedTraceForm_apply, reducedTraceForm_apply, reducedTrace_mul_comm]⟩

/-- The reduced trace form is nondegenerate. -/
theorem nondegenerate_reducedTraceForm : (reducedTraceForm K A).Nondegenerate :=
  ⟨fun _ h ↦ eq_zero_of_forall_reducedTrace_mul_eq_zero h,
    fun _ h ↦ eq_zero_of_forall_reducedTrace_mul_eq_zero fun b ↦
      (reducedTrace_mul_comm _ _).trans (h b)⟩

/-- Isomorphic central simple algebras have equivalent reduced trace forms. -/
theorem equivalent_reducedTraceForm_of_algEquiv {B : Type*} [Ring B] [Algebra K B]
    [Algebra.IsCentral K B] [IsSimpleRing B] [FiniteDimensional K B] (f : A ≃ₐ[K] B) :
    (reducedTraceForm K A).toQuadraticMap.Equivalent (reducedTraceForm K B).toQuadraticMap :=
  ⟨{ toLinearEquiv := f.toLinearEquiv
     map_app' := fun x ↦ by simp [← map_mul] }⟩

/-- **The reduced trace form commutes with extension of scalars**: the base change of the
quadratic form `x ↦ Trd (x²)` of `A` to a field `L` is the corresponding form of `L ⊗[K] A`. -/
theorem baseChange_toQuadraticMap_reducedTraceForm [Invertible (2 : K)] (L : Type*) [Field L]
    [Algebra K L] :
    QuadraticForm.baseChange L (reducedTraceForm K A).toQuadraticMap =
      (reducedTraceForm L (L ⊗[K] A)).toQuadraticMap := by
  ext a
  simp [Algebra.algebraMap_eq_smul_one]

end Def

section Signature

open OrderingSpace

variable {F : Type*} [Field F] (P : OrderingSpace F)

/-- The reduced trace form of the base field, `x ↦ x²`, has signature `1` at every ordering. -/
@[simp]
theorem signature_reducedTraceForm_self :
    P.signature (reducedTraceForm F F).toQuadraticMap = 1 := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  have hpos : (reducedTraceForm F F).toQuadraticMap.PosDef := fun x hx ↦ by
    simpa using mul_self_pos.mpr hx
  rw [signature_def, (QuadraticForm.posDef_iff_sigPos_sub_sigNeg_eq_finrank _).mp hpos,
    Module.finrank_self, Nat.cast_one]

variable (A : Type*) [Ring A] [Algebra F A] [Algebra.IsCentral F A] [IsSimpleRing A]
  [FiniteDimensional F A]

/-- **The signature of the reduced trace form under field extension.** For a field extension
`L / F`, algebraic or not, the reduced trace form of `L ⊗[F] A` has, at an ordering `Q` of `L`, the
signature of the reduced trace form of `A` at the restriction of `Q` to `F`. -/
theorem signature_reducedTraceForm_baseChange {L : Type*} [Field L] [Algebra F L]
    (Q : OrderingSpace L) :
    Q.signature (reducedTraceForm L (L ⊗[F] A)).toQuadraticMap =
      (comap (algebraMap F L) Q).signature (reducedTraceForm F A).toQuadraticMap := by
  have : IsSemireal F := nonempty_iff_isSemireal.mp ⟨comap (algebraMap F L) Q⟩
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  rw [← baseChange_toQuadraticMap_reducedTraceForm, signature_baseChange]

/-- On upper triangular matrices over `A`, the reduced trace form of `Mₙ(A)` only sees the
diagonal: `Trd (X²) = ∑ i, Trd (X i i ^ 2)`. -/
private theorem reducedTrace_mul_self_of_isUpperTriangular {n : ℕ} [NeZero n]
    {X : Matrix (Fin n) (Fin n) A} (hX : X.IsUpperTriangular) :
    reducedTrace F (Matrix (Fin n) (Fin n) A) (X * X) =
      ∑ i, reducedTrace F A (X i i * X i i) := by
  rw [reducedTrace_matrix_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := congrFun (hX.diag_mul hX) i
  simp only [Matrix.diag_apply, Pi.mul_apply] at h
  rw [h]

/-- The orthogonal of the upper triangular matrices for the reduced trace form of `Mₙ(A)` consists
of upper triangular matrices. -/
private theorem isUpperTriangular_of_mem_orthogonal [NeZero (2 : F)] {n : ℕ} [NeZero n]
    {Y : Matrix (Fin n) (Fin n) A}
    (hY : Y ∈ LinearMap.BilinForm.orthogonal
      (polarBilin (reducedTraceForm F (Matrix (Fin n) (Fin n) A)).toQuadraticMap)
      (Matrix.blockTriangularSubalgebra F A (id : Fin n → Fin n)).toSubmodule) :
    Y.IsUpperTriangular := by
  intro i j hji
  refine eq_zero_of_forall_reducedTrace_mul_eq_zero (K := F) fun d ↦ ?_
  -- Pair `Y` with the matrix unit `d • E_{j i}`, which is upper triangular as `j < i`.
  have h := hY (Matrix.single j i d) (Matrix.blockTriangular_single hji.le d)
  simp only [polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
    reducedTraceForm_apply, reducedTrace_mul_comm Y, reducedTrace_single_mul] at h
  simpa [← two_mul, two_ne_zero, reducedTrace_mul_comm d] using h

/-- **The signature of the reduced trace form of a matrix algebra.** At every ordering, the
reduced trace form of `Mₙ(A)` has `n` times the signature of that of `A`. -/
theorem signature_reducedTraceForm_matrix (n : ℕ) [NeZero n] :
    P.signature (reducedTraceForm F (Matrix (Fin n) (Fin n) A)).toQuadraticMap =
      n * P.signature (reducedTraceForm F A).toQuadraticMap := by
  let := P.linearOrder
  have := P.isStrictOrderedRing_linearOrder
  let : Invertible (2 : F) := invertibleOfNonzero two_ne_zero
  set Q := (reducedTraceForm F (Matrix (Fin n) (Fin n) A)).toQuadraticMap
  let U := (Matrix.blockTriangularSubalgebra F A (id : Fin n → Fin n)).toSubmodule
  -- The upper triangular matrices contain their orthogonal, so they carry the whole signature.
  have hU : LinearMap.BilinForm.orthogonal (polarBilin Q) U ≤ U := fun Y hY ↦
    isUpperTriangular_of_mem_orthogonal A hY
  -- Diagonalise the form of `A`; on `U` the form of `Mₙ(A)` is `n` copies of it.
  obtain ⟨w, ⟨e⟩⟩ :=
    QuadraticForm.equivalent_weightedSumSquares (reducedTraceForm F A).toQuadraticMap
  let g : U →ₗ[F] Fin n × Fin (Module.finrank F A) → F :=
    (LinearEquiv.curry F F (Fin n) (Fin (Module.finrank F A))).symm.toLinearMap ∘ₗ
      (LinearMap.pi fun i ↦ e.toLinearEquiv.toLinearMap ∘ₗ
        (Matrix.entryLinearMap F A i i) ∘ₗ U.subtype)
  -- `g` is a local definition; this is its value.
  have hg_apply (X : U) (p : Fin n × Fin (Module.finrank F A)) :
      g X p = e ((X : Matrix (Fin n) (Fin n) A) p.1 p.1) p.2 :=
    (rfl)
  have hg : Function.Surjective g := fun v ↦
    ⟨⟨Matrix.diagonal fun i ↦ e.symm fun a ↦ v (i, a), Matrix.blockTriangular_diagonal _⟩,
      funext fun p ↦ by simp [hg_apply]⟩
  have hQU : Q.restrict U = (weightedSumSquares F fun p : Fin n × _ ↦ w p.2).comp g := by
    ext X
    rw [restrict_apply, LinearMap.BilinMap.toQuadraticMap_apply, reducedTraceForm_apply,
      reducedTrace_mul_self_of_isUpperTriangular A X.property, comp_apply,
      weightedSumSquares_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    -- The isometry `e` turns the form of `A` on the entry `X i i` into a weighted sum of squares.
    have h := e.map_app ((X : Matrix (Fin n) (Fin n) A) i i)
    rw [LinearMap.BilinMap.toQuadraticMap_apply, reducedTraceForm_apply,
      weightedSumSquares_apply] at h
    simp only [← h, hg_apply]
  have hcopies := signature_weightedSumSquares_comp_snd (ι := Fin n) P w
  rw [Fintype.card_fin] at hcopies
  rw [P.signature_congr ⟨e⟩, ← hcopies, signature_def, signature_def,
    ← QuadraticForm.sigPos_sub_sigNeg_restrict_of_orthogonal_le Q hU, hQU,
    QuadraticForm.sigPos_comp_of_surjective _ hg, QuadraticForm.sigNeg_comp_of_surjective _ hg]

end Signature

section Quaternion

open OrderingSpace
open scoped _root_.Quaternion

variable {F : Type*} [Field F] [Invertible (2 : F)]

/-- **The reduced trace form of a quaternion algebra** `(a, b)` is the diagonal form
`⟨2, 2a, 2b, -2ab⟩`, in the basis `1, i, j, k`. -/
theorem equivalent_reducedTraceForm_quaternionAlgebra (a b : Fˣ) :
    (reducedTraceForm F ℍ[F,(a : F),(b : F)]).toQuadraticMap.Equivalent
      (weightedSumSquares F ![2, 2 * (a : F), 2 * (b : F), -(2 * (a : F) * b)]) := by
  have h : reducedTraceForm F ℍ[F,(a : F),(b : F)] =
      QuaternionAlgebra.reducedTraceForm (a : F) 0 b := by
    ext x y
    rw [reducedTraceForm_apply, reducedTrace_quaternionAlgebra,
      QuaternionAlgebra.reducedTraceForm_apply]
  rw [h, ← Matrix.toQuadraticForm'_diagonal,
    ← QuaternionAlgebra.toMatrix_reducedTraceForm_eq_diagonal]
  exact (LinearMap.BilinForm.equivalent_toQuadraticForm'_toMatrix _ _).symm

/-- **The signature of the reduced trace form of a quaternion algebra** `(a, b)` at an ordering
`P` is `1 + sign a + sign b - sign (a b)`: it is `-2` when `a` and `b` are both negative at `P`,
and `2` otherwise. -/
theorem signature_reducedTraceForm_quaternionAlgebra (P : OrderingSpace F) (a b : Fˣ) :
    P.signature (reducedTraceForm F ℍ[F,(a : F),(b : F)]).toQuadraticMap =
      1 + P.sign a + P.sign b - P.sign (a * b) := by
  let two : Fˣ := unitOfInvertible 2
  have htwo : P.sign two = 1 := P.sign_of_mem <| by
    simp [two]
  have hw : ![2, 2 * (a : F), 2 * (b : F), -(2 * (a : F) * b)] =
      fun i ↦ ((![two, two * a, two * b, -(two * a * b)] : Fin 4 → Fˣ) i : F) := by
    ext i
    fin_cases i <;> simp [two]
  rw [P.signature_congr (equivalent_reducedTraceForm_quaternionAlgebra a b), hw,
    signature_weightedSumSquares_units, Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, htwo, map_mul, one_mul,
    OrderingSpace.sign_neg, Units.val_one, Units.val_neg, Units.val_mul]
  ring

end Quaternion

end TauCeti.Algebra
