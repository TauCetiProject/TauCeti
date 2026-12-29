/-
Copyright (c) 2026 Leonardo Rastelli and Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Comparison.PzJacobi.Residual

/-! # Jacobi coefficients for all states of the native grading -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable (A) in
/-- The actual finite homogeneous decomposition of a state. -/
def stateComponents (u : V) : ⨁ d : ℤ, A.grading d :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.decompose A.grading u

variable (A) in
/-- The finitely many nonzero components of the native state. -/
def stateSupport (u : V) : Finset ℤ := by
  classical
  exact (stateComponents A u).support

theorem sum_stateComponents (u : V) :
    ∑ d ∈ stateSupport A u, (stateComponents A u d : V) = u := by
  classical
  let _ := A.isInternal_grading.chooseDecomposition
  exact DirectSum.sum_support_decompose A.grading u

private def stateSum {E : Type*} [AddCommMonoid E] (u : V)
    (f : ∀ d, A.grading d → E) : E :=
  ∑ d ∈ stateSupport A u, f d (stateComponents A u d)

private theorem stateSum_of_mem {E : Type*} [AddCommMonoid E] {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (f : ∀ d, A.grading d → E) (hf : ∀ e, f e 0 = 0) :
    stateSum u f = f d ⟨u, hu⟩ := by
  classical
  let _ := A.isInternal_grading.chooseDecomposition
  unfold stateSum stateSupport stateComponents
  rw [DirectSum.decompose_of_mem A.grading hu]
  change (DFinsupp.single d (⟨u, hu⟩ : A.grading d)).sum f = _
  exact DFinsupp.sum_single_index (hf d)

variable [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D) (n m : ℤ) (l z : ℂ) (c : ℂ)

private theorem nativeJacobiTerm_zero_state (d : ℤ) (i : ℕ) :
    nativeJacobiTerm (A.grading d).zero_mem n F c m hB hC l z i = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rw [coe_nativeJacobiTerm_apply]
  simp

/-- The actual delta-product summand for an arbitrary state, computed by finite
decomposition of the output action into its homogeneous modes. -/
def stateJacobiTerm (u : V) (i : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  stateSum u fun _ v ↦ nativeJacobiTerm v.property n F c m hB hC l z i

/-- The actual delta-product summand of a supplied completed point evaluation, extended from
homogeneous states by the native finite state decomposition. -/
def pointEvaluationStateJacobiTerm (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D)
    (u : V) (i : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  stateSum u fun _ v ↦ pointEvaluationJacobiTerm (B := B) (C := C) v.property n c m z I i

/-- The projection relation identifies each supplied and canonical all-state summand. -/
theorem pointEvaluationStateJacobiTerm_eq (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D)
    (hI : IsPointEvaluation I F l) (u : V) (i : ℕ) :
    pointEvaluationStateJacobiTerm (B := B) (C := C) (n := n) (m := m) (z := z) (c := c) I u i =
      stateJacobiTerm hB hC F n m l z c u i := by
  classical
  unfold pointEvaluationStateJacobiTerm stateJacobiTerm stateSum
  exact Finset.sum_congr rfl fun d _ ↦
    pointEvaluationJacobiTerm_eq (stateComponents A u d).property n F c m hB hC l z I hI i

theorem stateJacobiTerm_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) (i : ℕ) :
    stateJacobiTerm hB hC F n m l z c u i = nativeJacobiTerm hu n F c m hB hC l z i :=
  stateSum_of_mem hu _ fun d ↦ nativeJacobiTerm_zero_state hB hC F n m l z c d i

omit [DecidableEq ℂ] in
private theorem sum_stateMode {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Q : A.WeakModule W) (u : V) (p : ℤ) (w : W) :
    ∑ d ∈ stateSupport A u, ((Q.field (stateComponents A u d : V))[[p]]) w =
      ((Q.field u)[[p]]) w := by
  conv_rhs => rw [← sum_stateComponents (A := A) u]
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]

/-- For an arbitrary state the first and second input terms are the original
native fields. The completion term uses the sum of their output weight shifts. -/
theorem coe_stateJacobiTerm_apply (u : V) (i : ℕ) (x : M) (y : N) :
    let p : ℤ := m + n - i
    let I := evaluateCompleted hB hC F l
    (↑(stateJacobiTerm hB hC F n m l z c u i x y) : P) =
      (((-1 : ℂ) ^ i * Ring.choose n i) * z ^ (i : ℤ)) •
        (∑ d ∈ stateSupport A u, ((D.field (stateComponents A u d : V))[[p]])
          (I x y (c - ((d - p - 1 : ℤ) : ℂ)) : P)) -
      (((-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i) * z ^ (m - (i : ℤ))) •
        (I (((B.field u)[[n + (i : ℤ)]]) x) y c : P) -
      (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) * z ^ (n - (i : ℤ))) •
        (I x (((C.field u)[[m + (i : ℤ)]]) y) c : P) := by
  let I := evaluateCompleted hB hC F l
  let J := I.compr₂ ((Weight D c).subtype ∘ₗ projection D c)
  have h₁ : (∑ d ∈ stateSupport A u,
      (I (((B.field (stateComponents A u d : V))[[n + (i : ℤ)]]) x) y c : P)) =
      (I (((B.field u)[[n + (i : ℤ)]]) x) y c : P) := by
    change (∑ d ∈ stateSupport A u,
      J (((B.field (stateComponents A u d : V))[[n + (i : ℤ)]]) x) y) =
      J (((B.field u)[[n + (i : ℤ)]]) x) y
    rw [← sum_stateMode B u _ x, map_sum, LinearMap.sum_apply]
  have h₂ : (∑ d ∈ stateSupport A u,
      (I x (((C.field (stateComponents A u d : V))[[m + (i : ℤ)]]) y) c : P)) =
      (I x (((C.field u)[[m + (i : ℤ)]]) y) c : P) := by
    change (∑ d ∈ stateSupport A u,
      J x (((C.field (stateComponents A u d : V))[[m + (i : ℤ)]]) y)) =
      J x (((C.field u)[[m + (i : ℤ)]]) y)
    rw [← sum_stateMode C u _ y, map_sum]
  simp only [stateJacobiTerm, stateSum, LinearMap.sum_apply, Submodule.coe_sum,
    coe_nativeJacobiTerm_apply, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [h₁, h₂]

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ e, FiniteDimensional ℂ (Weight D e)]
  (hF : HasWeightRecurrence F) (hz : Complex.exp l = z)
  (htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0)

/-- The completed coefficient on all states and both full input modules. -/
def stateJacobiCoeff (u : V) : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  stateSum u fun _ v ↦ nativeJacobiCoeff v.property n F c m hB hC l z hF hz htr

/-- The full projected coefficient of a supplied completed bilinear point evaluation. -/
def pointEvaluationStateJacobiCoeff (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D)
    (_hI : IsPointEvaluation I F l) (u : V) : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  stateJacobiCoeff hB hC F n m l z c hF hz htr u

/-- A projected identity holding on each homogeneous state holds on the whole state space. -/
theorem stateJacobiCoeff_eq_zero_of_homogeneous
    (h : ∀ (d : ℤ) (u : V) (hu : u ∈ A.grading d),
      nativeJacobiCoeff hu n F c m hB hC l z hF hz htr = 0) (u : V) :
    stateJacobiCoeff hB hC F n m l z c hF hz htr u = 0 := by
  exact Finset.sum_eq_zero fun d _ ↦ h d (stateComponents A u d) (stateComponents A u d).property

omit [∀ e, FiniteDimensional ℂ (Weight D e)] in
/-- All-state logarithmic residual at one specified complex mode and log degree. -/
def stateLogJacobiCoeff (u : V) (r : ℂ) (k : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] P :=
  stateSum (A := A) u fun d (v : A.grading d) ↦
    nativeLogJacobiCoeff (D := D) d (v : V) v.property F n m hB hC r k

/-- The arbitrary-state coefficient is the finite sum of actual delta-product terms. -/
theorem stateJacobiCoeff_eq_finsum (u : V) (x : M) (y : N) :
    ∃ K : ℕ, (∀ i : ℕ, K ≤ i → stateJacobiTerm hB hC F n m l z c u i x y = 0) ∧
      (∑ᶠ i, stateJacobiTerm hB hC F n m l z c u i x y) =
        stateJacobiCoeff hB hC F n m l z c hF hz htr u x y := by
  classical
  let v := stateComponents A u
  choose K hK he using fun d : ℤ ↦
    nativeJacobiCoeff_eq_finsum (v d).property n F c m hB hC l z hF hz htr x y
  refine ⟨(stateSupport A u).sup K, ?_, ?_⟩
  · intro i hi
    simp only [stateJacobiTerm, stateSum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro d hd
    exact hK d i ((Finset.le_sup hd).trans hi)
  · simp only [stateJacobiTerm, stateJacobiCoeff, stateSum, LinearMap.sum_apply]
    rw [← sum_finsum_comm]
    · exact Finset.sum_congr rfl fun d _ ↦ he d
    · intro d _
      exact TauCeti.hasFiniteSupport_of_forall_eq_zero (K d) (hK d)

/-- Any supplied point evaluation satisfying the projection relation has exactly the canonical
finite Jacobi coefficient. -/
theorem pointEvaluationStateJacobiCoeff_eq
    (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) (hI : IsPointEvaluation I F l) (u : V) :
    pointEvaluationStateJacobiCoeff
      (hB := hB) (hC := hC) (F := F) (n := n) (m := m) (l := l) (z := z) (c := c)
      (hF := hF) (hz := hz) (htr := htr) I hI u =
      stateJacobiCoeff hB hC F n m l z c hF hz htr u := by
  rfl

/-- On every pair of inputs, the coefficient determined by a supplied point evaluation is the
finite sum of its actual projected delta-product terms. -/
theorem pointEvaluationStateJacobiCoeff_eq_finsum
    (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) (hI : IsPointEvaluation I F l)
    (u : V) (x : M) (y : N) :
    ∃ K : ℕ,
      (∀ i : ℕ, K ≤ i → pointEvaluationStateJacobiTerm
        (B := B) (C := C) (n := n) (m := m) (z := z) (c := c) I u i x y = 0) ∧
      (∑ᶠ i, pointEvaluationStateJacobiTerm
        (B := B) (C := C) (n := n) (m := m) (z := z) (c := c) I u i x y) =
        pointEvaluationStateJacobiCoeff
          (hB := hB) (hC := hC) (F := F) (n := n) (m := m) (l := l) (z := z) (c := c)
          (hF := hF) (hz := hz) (htr := htr) I hI u x y := by
  obtain ⟨K, hK, he⟩ := stateJacobiCoeff_eq_finsum
    hB hC F n m l z c hF hz htr u x y
  refine ⟨K, ?_, ?_⟩
  · intro i hi
    rw [pointEvaluationStateJacobiTerm_eq
      (hB := hB) (hC := hC) (F := F) (n := n) (m := m) (l := l) (z := z) (c := c)
      I hI u i]
    exact hK i hi
  · calc
      (∑ᶠ i, pointEvaluationStateJacobiTerm
          (B := B) (C := C) (n := n) (m := m) (z := z) (c := c) I u i x y) =
          ∑ᶠ i, stateJacobiTerm hB hC F n m l z c u i x y :=
        finsum_congr fun i ↦ LinearMap.congr_fun
          (LinearMap.congr_fun (pointEvaluationStateJacobiTerm_eq
            (hB := hB) (hC := hC) (F := F) (n := n) (m := m) (l := l) (z := z) (c := c)
            I hI u i) x) y
      _ = stateJacobiCoeff hB hC F n m l z c hF hz htr u x y := he
      _ = pointEvaluationStateJacobiCoeff
          (hB := hB) (hC := hC) (F := F) (n := n) (m := m) (l := l) (z := z) (c := c)
          (hF := hF) (hz := hz) (htr := htr) I hI u x y := rfl

private theorem nativeJacobiCoeff_zero_state (d : ℤ) :
    nativeJacobiCoeff (A.grading d).zero_mem n F c m hB hC l z hF hz htr = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨_, _, he⟩ := nativeJacobiCoeff_eq_finsum (A.grading d).zero_mem n F c m hB hC l z
    hF hz htr x y
  simpa only [nativeJacobiTerm_zero_state, LinearMap.zero_apply, finsum_zero] using he.symm

theorem stateJacobiCoeff_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) :
    stateJacobiCoeff hB hC F n m l z c hF hz htr u =
      nativeJacobiCoeff hu n F c m hB hC l z hF hz htr :=
  stateSum_of_mem hu _ fun d ↦ nativeJacobiCoeff_zero_state hB hC F n m l z c hF hz htr d

include hF hz htr in
theorem stateLogJacobiCoeff_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (r : ℂ) (k : ℕ) :
    stateLogJacobiCoeff hB hC F n m u r k = nativeLogJacobiCoeff d u hu F n m hB hC r k := by
  refine stateSum_of_mem hu _ fun e ↦ ?_
  exact (nativeJacobi_allWeights_eq_zero_iff (A.grading e).zero_mem n F m hB hC l z hF hz htr).mp
    (fun c ↦ nativeJacobiCoeff_zero_state hB hC F n m l z c hF hz htr e) r k

/-- The all-state completed Jacobi condition is equivalent to the all-state
logarithmic Jacobi condition, retaining every complex mode and log degree. -/
theorem stateJacobi_eq_zero_iff :
    (∀ u : V, ∀ c : ℂ, stateJacobiCoeff hB hC F n m l z c hF hz htr u = 0) ↔
      ∀ (u : V) (r : ℂ) (k : ℕ), stateLogJacobiCoeff hB hC F n m u r k = 0 := by
  constructor
  · intro h u r k
    apply Finset.sum_eq_zero
    intro d _
    let v := stateComponents A u d
    apply (nativeJacobi_allWeights_eq_zero_iff v.property n F m hB hC l z hF hz htr).mp ?_ r k
    intro c
    rw [← stateJacobiCoeff_of_mem hB hC F n m l z c hF hz htr v.property]
    exact h v c
  · intro h u c
    apply Finset.sum_eq_zero
    intro d _
    let v := stateComponents A u d
    apply (nativeJacobi_allWeights_eq_zero_iff v.property n F m hB hC l z hF hz htr).mpr ?_ c
    intro r k
    rw [← stateLogJacobiCoeff_of_mem hB hC F n m l z hF hz htr v.property]
    exact h v r k

include hF hz htr in
/-- Full two-variable P(z) Jacobi for a supplied completed point evaluation is equivalent to
vanishing of every logarithmic Jacobi coefficient. Neither direction assumes the other identity. -/
theorem pointEvaluation_jacobi_eq_zero_iff
    (I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D) (hI : IsPointEvaluation I F l) :
    (∀ u : V, ∀ c : ℂ,
      pointEvaluationStateJacobiCoeff
        (hB := hB) (hC := hC) (F := F) (n := n) (m := m) (l := l) (z := z) (c := c)
        (hF := hF) (hz := hz) (htr := htr) I hI u = 0) ↔
      ∀ (u : V) (r : ℂ) (k : ℕ), stateLogJacobiCoeff hB hC F n m u r k = 0 := by
  simp_rw [pointEvaluationStateJacobiCoeff_eq
    (hB := hB) (hC := hC) (F := F) (n := n) (m := m) (l := l) (z := z)
    (c := _) (hF := hF) (hz := hz) (htr := htr) I hI]
  exact stateJacobi_eq_zero_iff hB hC F n m l z hF hz htr

end TauCeti.VertexOperator.WeightCompletion
