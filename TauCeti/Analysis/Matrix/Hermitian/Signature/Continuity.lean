/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Hermitian.Signature.Basic
public import TauCeti.Analysis.Normed.Algebra.SquareRoot
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Analysis.Matrix.Normed
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Local constancy of the Hermitian signature

The signature of a nonsingular Hermitian matrix is unchanged by sufficiently small
Hermitian perturbations. More precisely, nearby Hermitian matrices are congruent to the
original matrix by an invertible matrix. This gives local constancy for continuous
Hermitian families, without choosing or ordering their eigenvalues continuously.

The congruence uses the square root near the identity from
`TauCeti.Analysis.Normed.Algebra.SquareRoot`. For a fixed nonsingular Hermitian matrix `A`,
the comparison `A⁻¹ * B` is self-adjoint for the pairing defined by `A`. Uniqueness of the
square root near the identity makes its square root self-adjoint for that pairing too,
and hence gives `Rᴴ * A * R = B`. This is the matrix version of the square-root argument
in `TauCeti.exists_congruence_of_symmetric_family`.

This stability result applies in particular to signature functions of Seifert matrices
away from their singular parameters. Through Gram matrices, it also gives local constancy of the
negative index of a continuous family of bilinear forms on a real topological vector space at a
symmetric nondegenerate member, and hence constancy along a preconnected set of symmetric
nondegenerate members. Symmetry is only needed at the member itself, because the negative index
only sees the symmetric part of a form; on an infinite-dimensional space every negative index is
`0` by convention. At a degenerate member the negative index can jump, but only
upwards: a negative-definite subspace stays negative-definite under small perturbations, so the
negative index of any continuous family of bilinear forms is lower semicontinuous.

The positive index is locally constant in the same way
(`ContinuousLinearMap.eventually_sigPos_toBilinForm_eq_of_continuousAt`). In finite dimension
nondegeneracy also persists nearby, so the nondegenerate forms of any prescribed signature form an
open subset of the symmetric continuous bilinear forms
(`ContinuousLinearMap.isOpen_setOf_nondegenerate_sigPos_sigNeg_toBilinForm`).

## References

* R. S. Palais, *Morse theory on Hilbert manifolds*, Topology **2** (1963), 299–340,
  Section 2 (congruences from operator square roots).
-/

public section

open Filter Topology
open scoped Matrix.Norms.Operator

namespace Matrix.IsHermitian

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι 𝕜}

/-- Every Hermitian matrix sufficiently close to a nonsingular matrix `A` is congruent to it by an
invertible matrix. When `A` is not Hermitian the statement is vacuous: the Hermitian matrices form
a closed set, so no matrix near `A` is Hermitian. -/
theorem _root_.Matrix.eventually_exists_conjTranspose_mul_mul_eq (hdet : IsUnit A.det) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian →
      ∃ R : Matrix ι ι 𝕜, IsUnit R.det ∧ Rᴴ * A * R = B := by
  by_cases hA : A.IsHermitian
  swap
  · filter_upwards [isClosed_setOfPred_isHermitian.compl_mem_nhds hA] with B hB h using
      absurd h hB
  let adj : Matrix ι ι 𝕜 → Matrix ι ι 𝕜 := fun R => A⁻¹ * Rᴴ * A
  have hadj_mul (R S : Matrix ι ι 𝕜) : adj (R * S) = adj S * adj R := by
    simp only [adj, conjTranspose_mul]
    simp only [Matrix.mul_assoc, A.mul_nonsing_inv_cancel_left (Rᴴ * A) hdet]
  have hadj_C {B : Matrix ι ι 𝕜} (hB : B.IsHermitian) : adj (A⁻¹ * B) = A⁻¹ * B := by
    simp only [adj, conjTranspose_mul, conjTranspose_nonsing_inv, hA.eq, hB.eq]
    simp [Matrix.mul_assoc, A.nonsing_inv_mul hdet]
  have hC : Tendsto (fun B : Matrix ι ι 𝕜 => A⁻¹ * B) (𝓝 A) (𝓝 1) := by
    simpa only [A.nonsing_inv_mul hdet] using
      (by fun_prop : Continuous (fun B : Matrix ι ι 𝕜 => A⁻¹ * B)).tendsto A
  let root : Matrix ι ι 𝕜 → Matrix ι ι 𝕜 := TauCeti.sqrtNearOne (Matrix ι ι 𝕜)
  have hroot : ContinuousAt root 1 := TauCeti.continuousAt_sqrtNearOne
  have hroot_one : root 1 = 1 := TauCeti.sqrtNearOne_one
  let R : Matrix ι ι 𝕜 → Matrix ι ι 𝕜 := root ∘ (fun B => A⁻¹ * B)
  have hR : Tendsto R (𝓝 A) (𝓝 1) := by
    simpa only [hroot_one] using hroot.tendsto.comp hC
  have hadj : Continuous adj := by
    exact (continuous_const.mul continuous_id.matrix_conjTranspose).mul continuous_const
  have hunit : ∀ᶠ B in 𝓝 A, IsUnit (R B) :=
    hR.eventually (Units.isOpen.mem_nhds isUnit_one)
  filter_upwards [hC.eventually TauCeti.eventually_mul_self_sqrtNearOne,
    hC.eventually (TauCeti.eventually_sqrtNearOne_fixed hadj.continuousAt hadj_mul),
    hunit] with B hs hu hunit
  intro hB
  have hs' : R B * R B = A⁻¹ * B := hs
  have hself : adj (R B) = R B := hu (hadj_C hB)
  have hAR : (R B)ᴴ * A = A * R B := by
    have h := congrArg (fun S => A * S) hself
    simpa only [adj, ← Matrix.mul_assoc, A.mul_nonsing_inv hdet, Matrix.one_mul] using h
  refine ⟨R B, (Matrix.isUnit_iff_isUnit_det _).mp hunit, ?_⟩
  rw [hAR, Matrix.mul_assoc, hs', A.mul_nonsing_inv_cancel_left B hdet]

/-- The Hermitian signature is constant near every nonsingular Hermitian matrix,
when restricted to Hermitian perturbations. -/
theorem eventually_signature_eq (hA : A.IsHermitian) (hdet : IsUnit A.det) :
    ∀ᶠ B in 𝓝 A, ∀ hB : B.IsHermitian, hB.signature = hA.signature := by
  filter_upwards [eventually_exists_conjTranspose_mul_mul_eq hdet] with B hB
  intro hherm
  obtain ⟨R, hR, heq⟩ := hB hherm
  convert hA.signature_congr (P := Rᴴ) (by simpa using hR.star) using 2
  simpa only [conjTranspose_conjTranspose] using heq.symm

/-- A continuous Hermitian family has locally constant signature at every parameter
where its matrix is nonsingular. The parameter space is arbitrary. -/
theorem eventually_signature_eq_of_continuousAt {X : Type*} [TopologicalSpace X]
    {B : X → Matrix ι ι 𝕜} (hB : ∀ x, (B x).IsHermitian) {x : X}
    (hc : ContinuousAt B x) (hdet : IsUnit (B x).det) :
    ∀ᶠ y in 𝓝 x, (hB y).signature = (hB x).signature := by
  filter_upwards [hc.eventually ((hB x).eventually_signature_eq hdet)] with y hy
  exact hy (hB y)

/-- The negative index of the quadratic form of a continuous family of real matrices is locally
constant at a nonsingular symmetric member. Only symmetry at `x` is required: the quadratic form of
a matrix only depends on its symmetric part. -/
theorem eventually_sigNeg_toQuadraticForm'_eq_of_continuousAt {X : Type*} [TopologicalSpace X]
    {B : X → Matrix ι ι ℝ} {x : X} (hB : (B x).IsHermitian) (hc : ContinuousAt B x)
    (hdet : IsUnit (B x).det) :
    ∀ᶠ y in nhds x,
      sigNeg ((B y).toQuadraticForm') = sigNeg ((B x).toQuadraticForm') := by
  -- The symmetric part `S y` of `B y` has the same quadratic form, and `S x = B x`.
  let S : X → Matrix ι ι ℝ := fun y ↦ (2⁻¹ : ℝ) • (B y + (B y)ᵀ)
  have hS (y : X) : (S y).toQuadraticForm' = (B y).toQuadraticForm' := by
    rw [toQuadraticForm'_smul, toQuadraticForm'_add_transpose, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul]
  have hSx : S x = B x := by
    dsimp only [S]
    rw [hB.isSymm.eq, ← two_smul ℝ (B x), smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hSc : ContinuousAt S x :=
    ((continuous_id.add continuous_id.matrix_transpose).const_smul (2⁻¹ : ℝ)).continuousAt.comp hc
  have hSherm (y : X) : (S y).IsHermitian :=
    isHermitian_iff_isSymm.2 ((isSymm_add_transpose_self (B y)).smul (2⁻¹ : ℝ))
  filter_upwards [hSc.eventually (eventually_exists_conjTranspose_mul_mul_eq (hSx ▸ hdet))]
    with y hy
  obtain ⟨R, hR, hRS⟩ := hy (hSherm y)
  have hRS' : R.transpose * S x * R.transpose.transpose = S y := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hRS
  rw [← hS, ← hS]
  apply QuadraticMap.Equivalent.sigNeg_eq
  rw [← hRS']
  exact ⟨Matrix.isometryEquivCongr (by simpa using hR) (S x)⟩

end Matrix.IsHermitian

namespace ContinuousLinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- The negative index of a continuous family of bilinear forms on a real topological vector space
is locally constant at a symmetric nondegenerate member. Only symmetry at `x` is required: the
negative index only depends on the symmetric part of a form. If `E` is not finite-dimensional,
both indices are `0` by convention. -/
theorem eventually_sigNeg_toBilinForm_eq_of_continuousAt {X : Type*} [TopologicalSpace X]
    {V : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X} (hsymm : (V x).toBilinForm.IsSymm)
    (hc : ContinuousAt V x) (hnd : (V x).toBilinForm.Nondegenerate) :
    ∀ᶠ y in 𝓝 x,
      sigNeg (V y).toBilinForm.toQuadraticMap = sigNeg (V x).toBilinForm.toQuadraticMap := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · simp [QuadraticForm.sigNeg_eq_zero_of_not_finite _ hE]
  let b := Module.finBasis ℝ E
  let A : X → Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    fun y ↦ (V y).toBilinForm.toMatrix b
  have hA : ContinuousAt A x := by
    refine continuousAt_pi.2 fun i ↦ continuousAt_pi.2 fun j ↦ ?_
    simpa only [A, LinearMap.BilinForm.toMatrix_apply, toBilinForm_apply] using
      (hc.eval_const (b i)).eval_const (b j)
  have hHermitian : (A x).IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.IsSymm] using ((V x).toBilinForm.isSymm_toMatrix_iff_isSymm b).mpr hsymm
  have hdet : IsUnit (A x).det :=
    isUnit_iff_ne_zero.mpr ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hnd)
  filter_upwards [hHermitian.eventually_sigNeg_toQuadraticForm'_eq_of_continuousAt hA hdet]
    with y hy
  simpa only [A, LinearMap.BilinForm.sigNeg_toMatrix] using hy

/-- The positive index of a continuous family of bilinear forms on a real topological vector space
is locally constant at a symmetric nondegenerate member. As for the negative index, only symmetry
at `x` is required, and if `E` is not finite-dimensional, both indices are `0` by convention. -/
theorem eventually_sigPos_toBilinForm_eq_of_continuousAt {X : Type*} [TopologicalSpace X]
    {V : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X} (hsymm : (V x).toBilinForm.IsSymm)
    (hc : ContinuousAt V x) (hnd : (V x).toBilinForm.Nondegenerate) :
    ∀ᶠ y in 𝓝 x,
      sigPos (V y).toBilinForm.toQuadraticMap = sigPos (V x).toBilinForm.toQuadraticMap := by
  -- The positive index of a form is the negative index of its opposite.
  have hneg (y : X) : (((-1 : ℝ) • V) y).toBilinForm = -(V y).toBilinForm :=
    (map_smul toLinearMap₁₂ (-1 : ℝ) (V y)).trans (neg_one_smul ℝ (V y).toBilinForm)
  simpa only [hneg, LinearMap.BilinMap.toQuadraticMap_neg, sigNeg_neg] using
    eventually_sigNeg_toBilinForm_eq_of_continuousAt (V := (-1 : ℝ) • V)
      (hneg x ▸ hsymm.neg) (hc.const_smul (-1))
      (hneg x ▸ TauCeti.BilinForm.nondegenerate_neg_iff.mpr hnd)

/-- On a finite-dimensional real space with continuous scalar multiplication, the nondegenerate
forms with positive index `p` and negative index `q` form an open subset of the symmetric
continuous bilinear forms. -/
theorem isOpen_setOf_nondegenerate_sigPos_sigNeg_toBilinForm
    [FiniteDimensional ℝ E] {p q : ℕ} :
    IsOpen {B : {B : E →L[ℝ] E →L[ℝ] ℝ // B.toBilinForm.IsSymm} |
      B.val.toBilinForm.Nondegenerate ∧ sigPos B.val.toBilinForm.toQuadraticMap = p ∧
        sigNeg B.val.toBilinForm.toQuadraticMap = q} := by
  refine isOpen_iff_mem_nhds.mpr fun B ⟨hB, hp, hq⟩ ↦ ?_
  filter_upwards [continuous_subtypeVal.continuousAt.eventually_toBilinForm_nondegenerate hB,
    eventually_sigPos_toBilinForm_eq_of_continuousAt (V := Subtype.val) B.property
      continuous_subtypeVal.continuousAt hB,
    eventually_sigNeg_toBilinForm_eq_of_continuousAt (V := Subtype.val) B.property
      continuous_subtypeVal.continuousAt hB] with C hC hpos hneg
  exact ⟨hC, hpos.trans hp, hneg.trans hq⟩

/-- **The negative index is lower semicontinuous.** Along a family of continuous bilinear forms
on a real topological vector space, continuous at `x`, the negative index at nearby parameters is
at least the negative index at `x`. Neither symmetry nor nondegeneracy is required. If `E` is not
finite-dimensional, the negative index is `0` by convention. -/
theorem eventually_sigNeg_toBilinForm_le_of_continuousAt {X : Type*} [TopologicalSpace X]
    {V : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X} (hc : ContinuousAt V x) :
    ∀ᶠ y in 𝓝 x,
      sigNeg (V x).toBilinForm.toQuadraticMap ≤ sigNeg (V y).toBilinForm.toQuadraticMap := by
  by_cases hE : FiniteDimensional ℝ E
  swap
  · rw [QuadraticForm.sigNeg_eq_zero_of_not_finite _ hE]
    exact Eventually.of_forall fun _ ↦ Nat.zero_le _
  -- A maximal negative-definite subspace `W` for `V x` stays negative-definite for the forms
  -- near `V x`, by openness of strict diagonal positivity of the negated restrictions to `W`.
  obtain ⟨W, hW, hneg⟩ :=
    exists_finrank_eq_sigNeg_and_negDef (V x).toBilinForm.toQuadraticMap
  let C : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] W →L[ℝ] W →L[ℝ] ℝ :=
    (-1 : ℝ) • ((W.subtypeL.precomp ℝ).postcomp W).comp (W.subtypeL.precomp (E →L[ℝ] ℝ))
  have hCx : C (V x) ∈ {b : W →L[ℝ] W →L[ℝ] ℝ | ∀ w, w ≠ 0 → 0 < b w w} := fun w hw ↦ by
    simpa [C] using hneg w (by simpa using hw)
  filter_upwards [(C.continuous.continuousAt.comp hc).eventually
    (TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos.mem_nhds hCx)] with y hy
  rw [← hW]
  exact le_sigNeg_of_negDef _ fun w hw ↦ by simpa [C] using hy w hw

/-- **The negative index is constant between crossings.** Along a family of continuous bilinear
forms, continuous, symmetric and nondegenerate on a preconnected set `s`, the negative index takes
the same value at any two points of `s`. If `E` is not finite-dimensional, both indices are `0` by
convention. -/
theorem sigNeg_toBilinForm_eq_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {V : X → E →L[ℝ] E →L[ℝ] ℝ} {s : Set X} (hs : IsPreconnected s) (hc : ContinuousOn V s)
    (hsymm : ∀ t ∈ s, (V t).toBilinForm.IsSymm)
    (hnd : ∀ t ∈ s, (V t).toBilinForm.Nondegenerate) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    sigNeg (V x).toBilinForm.toQuadraticMap = sigNeg (V y).toBilinForm.toQuadraticMap := by
  refine hs.constant (f := fun t ↦ sigNeg (V t).toBilinForm.toQuadraticMap) (fun t ht ↦ ?_) hx hy
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
  exact tendsto_nhds_of_eventually_eq <|
    eventually_sigNeg_toBilinForm_eq_of_continuousAt (V := s.domRestrict V) (x := ⟨t, ht⟩)
      (hsymm t ht) hc.domRestrict.continuousAt (hnd t ht)

end ContinuousLinearMap
