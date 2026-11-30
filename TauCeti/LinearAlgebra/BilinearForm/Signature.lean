/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.QuadraticForm.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
public import TauCeti.LinearAlgebra.QuadraticForm.Real
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Analysis.Matrix.Hermitian.Signature.Continuity
import TauCeti.LinearAlgebra.BilinearForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Prod
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Signature, normal forms, and openness for symmetric bilinear forms

This file develops the bilinear-form counterpart of the signature theory from
`TauCeti.LinearAlgebra.QuadraticForm.Signature` and `TauCeti.LinearAlgebra.QuadraticForm.Real`.

## Main definitions

* `LinearMap.BilinForm.realSignature`: the model real scalar product of signature `(p, q)` on
  `Fin p ⊕ Fin q → ℝ`, with `p` diagonal entries `1` and `q` diagonal entries `-1`.

## Main results

* `LinearMap.BilinForm.IsSymm.sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_add_finrank_ker` and
  `LinearMap.BilinForm.IsSymm.sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_of_nondegenerate`:
  the inertia indices and kernel dimension sum to the dimension of the space.
* `LinearMap.BilinForm.sigPos_toQuadraticMap_prod`,
  `LinearMap.BilinForm.sigNeg_toQuadraticMap_prod`,
  `LinearMap.BilinForm.sigPos_toQuadraticMap_smul_of_pos`,
  `LinearMap.BilinForm.sigNeg_toQuadraticMap_smul_of_pos`,
  `LinearMap.BilinForm.sigPos_toQuadraticMap_smul_of_neg`, and
  `LinearMap.BilinForm.sigNeg_toQuadraticMap_smul_of_neg`: additivity of signature under
  orthogonal sums and transformation under positive and negative scalar multiplication.
* `LinearMap.BilinForm.IsSymm.equivalent_iff_finrank_eq_and_sigPos_eq_and_sigNeg_eq`,
  `LinearMap.BilinForm.IsSymm.equivalent_iff_sigPos_eq_and_sigNeg_eq`, and
  `LinearMap.BilinForm.IsSymm.equivalent_realSignature`: Sylvester's classification of real
  symmetric bilinear forms and equivalence with `realSignature p q`.
* `LinearMap.BilinForm.IsSymm.exists_basis_toMatrix_eq_diagonal_sumElim` and
  `LinearMap.BilinForm.IsSymm.exists_basis_toMatrix_eq_diagonal_ite_sigNeg`: unit diagonal normal
  form for nondegenerate real symmetric bilinear forms.
* `ContinuousLinearMap.eventually_sigPos_toBilinForm_eq_of_continuousAt`,
  `ContinuousLinearMap.sigPos_toBilinForm_eq_of_isPreconnected`, and
  `ContinuousLinearMap.isOpen_subtype_isSymm_nondegenerate_sigPos_eq_and_sigNeg_eq`: local
  constancy of `sigPos` and openness of each signature class `(p, q)` among symmetric forms.

## References

* B. O'Neill, *Semi-Riemannian Geometry* (1983), Chapter 2.
-/

public section
noncomputable section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module

section OrderedFieldBridge

section Semiring

variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Restricting a bilinear form to a submodule commutes with taking its associated quadratic map. -/
@[simp]
theorem toQuadraticMap_restrict (B : BilinForm R V) (W : Submodule R V) :
    (B.restrict W).toQuadraticMap = B.toQuadraticMap.restrict W := by
  ext x
  rfl

end Semiring

section LinearOrder

variable {K V : Type*} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]

/-- Isometric bilinear forms have equal positive indices of inertia. -/
theorem Equivalent.sigPos_toQuadraticMap_eq {W : Type*} [AddCommGroup W] [Module K W]
    {B : BilinForm K V} {C : BilinForm K W} (h : B.Equivalent C) :
    _root_.sigPos B.toQuadraticMap = _root_.sigPos C.toQuadraticMap :=
  h.toQuadraticMap.sigPos_eq

/-- Isometric bilinear forms have equal negative indices of inertia. -/
theorem Equivalent.sigNeg_toQuadraticMap_eq {W : Type*} [AddCommGroup W] [Module K W]
    {B : BilinForm K V} {C : BilinForm K W} (h : B.Equivalent C) :
    _root_.sigNeg B.toQuadraticMap = _root_.sigNeg C.toQuadraticMap :=
  h.toQuadraticMap.sigNeg_eq

end LinearOrder

section StrictOrderedField

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup V] [Module K V]

/-- Positive scalar multiplication preserves the positive index of inertia of a bilinear form. -/
theorem sigPos_toQuadraticMap_smul_of_pos (B : BilinForm K V) {a : K} (ha : 0 < a) :
    _root_.sigPos (a • B).toQuadraticMap = _root_.sigPos B.toQuadraticMap := by
  rw [LinearMap.BilinMap.toQuadraticMap_smul, QuadraticForm.sigPos_smul_of_pos _ ha]

/-- Positive scalar multiplication preserves the negative index of inertia of a bilinear form. -/
theorem sigNeg_toQuadraticMap_smul_of_pos (B : BilinForm K V) {a : K} (ha : 0 < a) :
    _root_.sigNeg (a • B).toQuadraticMap = _root_.sigNeg B.toQuadraticMap := by
  rw [LinearMap.BilinMap.toQuadraticMap_smul, QuadraticForm.sigNeg_smul_of_pos _ ha]

/-- Negative scalar multiplication exchanges the positive and negative indices of inertia. -/
theorem sigPos_toQuadraticMap_smul_of_neg (B : BilinForm K V) {a : K} (ha : a < 0) :
    _root_.sigPos (a • B).toQuadraticMap = _root_.sigNeg B.toQuadraticMap := by
  rw [LinearMap.BilinMap.toQuadraticMap_smul, QuadraticForm.sigPos_smul_of_neg _ ha]

/-- Negative scalar multiplication exchanges the negative and positive indices of inertia. -/
theorem sigNeg_toQuadraticMap_smul_of_neg (B : BilinForm K V) {a : K} (ha : a < 0) :
    _root_.sigNeg (a • B).toQuadraticMap = _root_.sigPos B.toQuadraticMap := by
  rw [LinearMap.BilinMap.toQuadraticMap_smul, QuadraticForm.sigNeg_smul_of_neg _ ha]

/-- For a nondegenerate symmetric bilinear form on an ordered-field vector space, the positive
and negative indices of inertia add up to the dimension of the space. -/
theorem IsSymm.sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_of_nondegenerate
    {B : BilinForm K V} (hsymm : B.IsSymm) (hnd : B.Nondegenerate) :
    _root_.sigPos B.toQuadraticMap + _root_.sigNeg B.toQuadraticMap = finrank K V := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  exact QuadraticForm.sigPos_add_sigNeg_of_nondegenerate B.toQuadraticMap
    ((B.nondegenerate_toQuadraticMap_iff hsymm).mpr hnd)

variable [FiniteDimensional K V]

/-- For a symmetric bilinear form on a finite-dimensional ordered-field vector space, the positive
index, negative index, and kernel dimension add up to the dimension of the space. -/
theorem IsSymm.sigPos_toQuadraticMap_add_sigNeg_toQuadraticMap_add_finrank_ker
    {B : BilinForm K V} (hsymm : B.IsSymm) :
    _root_.sigPos B.toQuadraticMap + _root_.sigNeg B.toQuadraticMap +
      finrank K (LinearMap.ker B) = finrank K V := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have h := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := B.toQuadraticMap)
  rwa [B.radical_toQuadraticMap hsymm] at h

/-- The positive index of inertia is additive under orthogonal products of bilinear forms. -/
theorem sigPos_toQuadraticMap_prod {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (B : BilinForm K V) (C : BilinForm K W) :
    _root_.sigPos (B.prod C).toQuadraticMap =
      _root_.sigPos B.toQuadraticMap + _root_.sigPos C.toQuadraticMap := by
  rw [toQuadraticMap_prod, QuadraticForm.sigPos_prod]

/-- The negative index of inertia is additive under orthogonal products of bilinear forms. -/
theorem sigNeg_toQuadraticMap_prod {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (B : BilinForm K V) (C : BilinForm K W) :
    _root_.sigNeg (B.prod C).toQuadraticMap =
      _root_.sigNeg B.toQuadraticMap + _root_.sigNeg C.toQuadraticMap := by
  rw [toQuadraticMap_prod, QuadraticForm.sigNeg_prod]

end StrictOrderedField

end OrderedFieldBridge

section RealNormalForm

/-- The standard real scalar product of signature `(p, q)` on `Fin p ⊕ Fin q → ℝ`, with `p`
positive unit diagonal entries and `q` negative unit diagonal entries. -/
def realSignature (p q : ℕ) : BilinForm ℝ (Fin p ⊕ Fin q → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) fun _ ↦ -1))

/-- Explicit coordinate formula for `realSignature p q`. -/
theorem realSignature_apply (p q : ℕ) (x y : Fin p ⊕ Fin q → ℝ) :
    realSignature p q x y =
      (∑ i : Fin p, x (Sum.inl i) * y (Sum.inl i)) -
        ∑ j : Fin q, x (Sum.inr j) * y (Sum.inr j) := by
  simp only [realSignature, Matrix.toBilin'_apply', Matrix.mulVec_diagonal, dotProduct,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, one_mul, neg_one_mul,
    mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]

/-- The quadratic form associated to `realSignature p q` is `QuadraticForm.realSignatureForm p q`.
-/
@[simp]
theorem toQuadraticMap_realSignature (p q : ℕ) :
    (realSignature p q).toQuadraticMap = QuadraticForm.realSignatureForm p q := by
  ext x
  rw [LinearMap.BilinMap.toQuadraticMap_apply, realSignature_apply,
    QuadraticForm.realSignatureForm_apply]
  simp [sq]

/-- The model scalar product `realSignature p q` is symmetric. -/
theorem isSymm_realSignature (p q : ℕ) : (realSignature p q).IsSymm := by
  rw [realSignature, Matrix.isSymm_toBilin'_iff_isSymm]
  exact Matrix.isSymm_diagonal _

/-- The positive index of `realSignature p q` is `p`. -/
theorem sigPos_toQuadraticMap_realSignature (p q : ℕ) :
    _root_.sigPos (realSignature p q).toQuadraticMap = p := by
  rw [toQuadraticMap_realSignature, QuadraticForm.sigPos_realSignatureForm]

/-- The negative index of `realSignature p q` is `q`. -/
theorem sigNeg_toQuadraticMap_realSignature (p q : ℕ) :
    _root_.sigNeg (realSignature p q).toQuadraticMap = q := by
  rw [toQuadraticMap_realSignature, QuadraticForm.sigNeg_realSignatureForm]

/-- The model scalar product `realSignature p q` is nondegenerate. -/
@[simp]
theorem nondegenerate_realSignature (p q : ℕ) : (realSignature p q).Nondegenerate := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [← nondegenerate_toQuadraticMap_iff (isSymm_realSignature p q), toQuadraticMap_realSignature]
  exact QuadraticForm.nondegenerate_realSignatureForm p q

section Classification

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

/-- **Sylvester's law of inertia** for real symmetric bilinear forms: two symmetric bilinear forms
on finite-dimensional real vector spaces are isometric if and only if their dimensions and both
indices of inertia agree. -/
theorem IsSymm.equivalent_iff_finrank_eq_and_sigPos_eq_and_sigNeg_eq
    {B : BilinForm ℝ V} {C : BilinForm ℝ W} (hB : B.IsSymm) (hC : C.IsSymm) :
    B.Equivalent C ↔ finrank ℝ V = finrank ℝ W ∧
      _root_.sigPos B.toQuadraticMap = _root_.sigPos C.toQuadraticMap ∧
      _root_.sigNeg B.toQuadraticMap = _root_.sigNeg C.toQuadraticMap := by
  rw [hB.equivalent_iff_toQuadraticMap_equivalent hC (mem_nonZeroDivisors_of_ne_zero two_ne_zero),
    QuadraticForm.equivalent_iff_finrank_eq_and_sigPos_eq_and_sigNeg_eq]

/-- **Sylvester's law of inertia** for nondegenerate real symmetric bilinear forms: two such forms
are isometric if and only if their signatures `(sigPos, sigNeg)` agree. -/
theorem IsSymm.equivalent_iff_sigPos_eq_and_sigNeg_eq
    {B : BilinForm ℝ V} {C : BilinForm ℝ W} (hB : B.IsSymm) (hC : C.IsSymm)
    (hBnd : B.Nondegenerate) (hCnd : C.Nondegenerate) :
    B.Equivalent C ↔
      _root_.sigPos B.toQuadraticMap = _root_.sigPos C.toQuadraticMap ∧
      _root_.sigNeg B.toQuadraticMap = _root_.sigNeg C.toQuadraticMap := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  rw [hB.equivalent_iff_toQuadraticMap_equivalent hC (mem_nonZeroDivisors_of_ne_zero two_ne_zero)]
  exact QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq
    ((B.nondegenerate_toQuadraticMap_iff hB).mpr hBnd)
    ((C.nondegenerate_toQuadraticMap_iff hC).mpr hCnd)

/-- A nondegenerate real symmetric bilinear form is isometric to `realSignature p q` if and only
if its signature is `(p, q)`. -/
theorem IsSymm.equivalent_realSignature_iff {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (p q : ℕ) :
    B.Equivalent (realSignature p q) ↔
      _root_.sigPos B.toQuadraticMap = p ∧ _root_.sigNeg B.toQuadraticMap = q := by
  rw [hB.equivalent_iff_sigPos_eq_and_sigNeg_eq (isSymm_realSignature p q) hnd
    (nondegenerate_realSignature p q), sigPos_toQuadraticMap_realSignature,
    sigNeg_toQuadraticMap_realSignature]

/-- Every nondegenerate real symmetric bilinear form is isometric to `realSignature p q` for its
signature `(p, q)`. -/
theorem IsSymm.equivalent_realSignature {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    B.Equivalent (realSignature (_root_.sigPos B.toQuadraticMap)
      (_root_.sigNeg B.toQuadraticMap)) :=
  (hB.equivalent_realSignature_iff hnd _ _).mpr ⟨rfl, rfl⟩

omit [FiniteDimensional ℝ V] in
private theorem exists_basis_toMatrix_eq_diagonal_of_equivalent {ι : Type*} [Fintype ι]
    [DecidableEq ι] {B : BilinForm ℝ V} {w : ι → ℝ}
    (hequiv : B.Equivalent (Matrix.toBilin' (Matrix.diagonal w))) :
    ∃ b : Basis ι ℝ V, B.toMatrix b = Matrix.diagonal w ∧ B.iIsOrtho b := by
  obtain ⟨e⟩ := hequiv
  let b : Basis ι ℝ V := (Pi.basisFun ℝ ι).map e.symm.toLinearEquiv
  have hval (i j : ι) : B (b i) (b j) = Matrix.diagonal w i j := by
    simp only [b, Basis.map_apply, Pi.basisFun_apply, IsometryEquiv.coe_toLinearEquiv,
      e.symm.map_app, Matrix.toBilin'_single]
  refine ⟨b, ?_, fun i j hij ↦ ?_⟩
  · ext i j
    rw [toMatrix_apply, hval]
  · dsimp [Function.onFun]
    rw [hval, Matrix.diagonal_apply_ne _ hij]

/-- Every nondegenerate real symmetric bilinear form admits an orthogonal basis indexed by
`Fin p ⊕ Fin q` with diagonal values `1` and `-1`. -/
theorem IsSymm.exists_basis_toMatrix_eq_diagonal_sumElim {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    ∃ b : Basis (Fin (_root_.sigPos B.toQuadraticMap) ⊕
        Fin (_root_.sigNeg B.toQuadraticMap)) ℝ V,
      B.toMatrix b = Matrix.diagonal (Sum.elim (fun _ ↦ (1 : ℝ)) fun _ ↦ -1) ∧
        B.iIsOrtho b :=
  exists_basis_toMatrix_eq_diagonal_of_equivalent (hB.equivalent_realSignature hnd)

/-- **Sylvester's diagonal normal form** with the negative unit entries first: every nondegenerate
real symmetric bilinear form on an `n`-dimensional space admits an orthogonal basis whose Gram
matrix is diagonal with `sigNeg B.toQuadraticMap` entries `-1` followed by `sigPos B.toQuadraticMap`
entries `1`. -/
theorem IsSymm.exists_basis_toMatrix_eq_diagonal_ite_sigNeg {B : BilinForm ℝ V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) :
    ∃ b : Basis (Fin (finrank ℝ V)) ℝ V,
      B.toMatrix b = Matrix.diagonal (fun i : Fin (finrank ℝ V) ↦
        if i.val < _root_.sigNeg B.toQuadraticMap then (-1 : ℝ) else 1) ∧ B.iIsOrtho b := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let w : Fin (finrank ℝ V) → ℝ :=
    fun i ↦ if i.val < _root_.sigNeg B.toQuadraticMap then (-1 : ℝ) else 1
  have hQ : B.toQuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℝ w) :=
    QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg B.toQuadraticMap
      ((B.nondegenerate_toQuadraticMap_iff hB).mpr hnd)
  have hmat : (Matrix.toBilin' (Matrix.diagonal w)).toQuadraticMap =
      QuadraticMap.weightedSumSquares ℝ w := by
    ext x
    simp only [LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.weightedSumSquares_apply,
      Matrix.toBilin'_apply', Matrix.mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hB' : B.Equivalent (Matrix.toBilin' (Matrix.diagonal w)) := by
    rw [hB.equivalent_iff_toQuadraticMap_equivalent
      (Matrix.isSymm_toBilin'_iff_isSymm.mpr (Matrix.isSymm_diagonal w))
      (mem_nonZeroDivisors_of_ne_zero two_ne_zero), hmat]
    exact hQ
  exact exists_basis_toMatrix_eq_diagonal_of_equivalent hB'

end Classification

end RealNormalForm

end LinearMap.BilinForm

namespace ContinuousLinearMap

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- The positive index of a continuous family of bilinear forms on a real topological vector space
is locally constant at a symmetric nondegenerate member. -/
theorem eventually_sigPos_toBilinForm_eq_of_continuousAt {X : Type*} [TopologicalSpace X]
    {V : X → E →L[ℝ] E →L[ℝ] ℝ} {x : X} (hsymm : (V x).toBilinForm.IsSymm)
    (hc : ContinuousAt V x) (hnd : (V x).toBilinForm.Nondegenerate) :
    ∀ᶠ y in nhds x,
      _root_.sigPos (V y).toBilinForm.toQuadraticMap =
        _root_.sigPos (V x).toBilinForm.toQuadraticMap := by
  have hcont : ContinuousAt (fun y ↦ (-1 : ℝ) • V y) x :=
    (continuousAt_const (y := (-1 : ℝ))).smul hc
  have hsymm' : ((-1 : ℝ) • V x).toBilinForm.IsSymm := by
    simpa [LinearMap.BilinForm.isSymm_def] using hsymm
  have hnd' : ((-1 : ℝ) • V x).toBilinForm.Nondegenerate :=
    (TauCeti.BilinForm.nondegenerate_smul_iff
      (IsRegular.of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0))).mpr hnd
  filter_upwards [eventually_sigNeg_toBilinForm_eq_of_continuousAt hsymm' hcont hnd'] with y hy
  have hq (z : X) :
      _root_.sigNeg (((-1 : ℝ) • V z).toBilinForm.toQuadraticMap) =
        _root_.sigPos (V z).toBilinForm.toQuadraticMap := by
    change _root_.sigNeg ((-1 : ℝ) • (V z).toBilinForm).toQuadraticMap = _
    rw [LinearMap.BilinMap.toQuadraticMap_smul, QuadraticForm.sigNeg_smul_of_neg _ (by norm_num)]
  simpa only [hq] using hy

/-- Along a family of continuous bilinear forms that is continuous, symmetric, and nondegenerate
on a preconnected set `s`, the positive index is constant on `s`. -/
theorem sigPos_toBilinForm_eq_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {V : X → E →L[ℝ] E →L[ℝ] ℝ} {s : Set X} (hs : IsPreconnected s) (hc : ContinuousOn V s)
    (hsymm : ∀ t ∈ s, (V t).toBilinForm.IsSymm)
    (hnd : ∀ t ∈ s, (V t).toBilinForm.Nondegenerate) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    _root_.sigPos (V x).toBilinForm.toQuadraticMap =
      _root_.sigPos (V y).toBilinForm.toQuadraticMap := by
  refine hs.constant (f := fun t ↦ _root_.sigPos (V t).toBilinForm.toQuadraticMap)
    (fun t ht ↦ ?_) hx hy
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ ht]
  exact tendsto_nhds_of_eventually_eq <|
    eventually_sigPos_toBilinForm_eq_of_continuousAt (V := s.domRestrict V) (x := ⟨t, ht⟩)
      (hsymm t ht) hc.domRestrict.continuousAt (hnd t ht)

/-- Each signature class `(p, q)` of nondegenerate symmetric continuous bilinear forms is open in
the space of symmetric continuous bilinear forms on a finite-dimensional real topological vector
space. -/
theorem isOpen_subtype_isSymm_nondegenerate_sigPos_eq_and_sigNeg_eq [FiniteDimensional ℝ E]
    (p q : ℕ) :
    IsOpen {L : {L : E →L[ℝ] E →L[ℝ] ℝ // L.toBilinForm.IsSymm} |
      L.val.toBilinForm.Nondegenerate ∧
        _root_.sigPos L.val.toBilinForm.toQuadraticMap = p ∧
        _root_.sigNeg L.val.toBilinForm.toQuadraticMap = q} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨L, hsymm⟩ ⟨hnd, hp, hq⟩
  have hndOpen : IsOpen {B : E →L[ℝ] E →L[ℝ] ℝ | B.toBilinForm.Nondegenerate} :=
    TauCeti.isOpen_setOf_nondegenerate fun v w ↦ by
      simpa only [toBilinForm_apply, id_eq] using
        continuous_iff_continuousAt.mpr fun _ ↦ (continuousAt_id.eval_const v).eval_const w
  have hevNd : ∀ᶠ B : {L : E →L[ℝ] E →L[ℝ] ℝ // L.toBilinForm.IsSymm} in nhds ⟨L, hsymm⟩,
      B.val.toBilinForm.Nondegenerate :=
    continuous_subtypeVal.continuousAt.eventually (hndOpen.mem_nhds hnd)
  have hevPos := eventually_sigPos_toBilinForm_eq_of_continuousAt
    (V := Subtype.val) (x := ⟨L, hsymm⟩) hsymm continuous_subtypeVal.continuousAt hnd
  have hevNeg := eventually_sigNeg_toBilinForm_eq_of_continuousAt
    (V := Subtype.val) (x := ⟨L, hsymm⟩) hsymm continuous_subtypeVal.continuousAt hnd
  filter_upwards [hevNd, hevPos, hevNeg] with B hBnd hBpos hBneg
  exact ⟨hBnd, hBpos.trans hp, hBneg.trans hq⟩

end ContinuousLinearMap
