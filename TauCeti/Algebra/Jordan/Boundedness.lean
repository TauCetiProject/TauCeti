/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Algebra.Jordan.Frame.Peirce
public import TauCeti.Algebra.Jordan.FunctionalCalculus
import TauCeti.Algebra.Jordan.AssociativeForm
import TauCeti.Algebra.Jordan.Euclidean
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-!
# Boundedness of idempotents and eigenvalues in a Euclidean Jordan algebra

Let `B` be a positive definite associative form on a finite-dimensional Jordan algebra over a real
closed field. The operator norm for `B` of left multiplication by `x` is the largest absolute value
of an eigenvalue of `x`: for `0 ≤ c`, the bound `B (x * y) (x * y) ≤ c ^ 2 * B y y` holds for all
`y` exactly when `|μ| ≤ c` for all eigenvalues `μ` of `x`
(`TauCeti.Jordan.forall_associativeForm_mul_mul_le_iff`). The proof uses that the Peirce blocks of a
complete system are orthogonal for `B`.

That the operator norm bounds the eigenvalues holds for every positive definite form on a Jordan
algebra over an ordered field (`TauCeti.Jordan.abs_le_of_mem_spectralEigenvalues`), because the
eigenvalues of `x` are eigenvalues of left multiplication by `x`
(`TauCeti.Jordan.hasEigenvalue_mulLeft_of_mem_spectralEigenvalues`).

In a finite-dimensional formally real Jordan algebra over `ℝ` the idempotents form a compact set
(`TauCeti.Jordan.isCompact_setOf_isIdempotentElem`), and so do the nonzero idempotents
(`TauCeti.Jordan.isCompact_setOf_isIdempotentElem_and_ne_zero`). An idempotent is at most as long as
the unit for the trace form, and the trace of left multiplication by a nonzero idempotent is at
least one.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Section III.1.
-/

public section

namespace TauCeti.Jordan

attribute [local instance] IsScalarTower.of_commMagma

/-! ### Compactness of the idempotents -/

section Compact

variable (J : Type*) [NonUnitalNonAssocCommRing J] [Module ℝ J] [SMulCommClass ℝ J J]
  [IsCommJordan J] [Module.Finite ℝ J] [IsFormallyReal J] [TopologicalSpace J]
  [IsTopologicalAddGroup J] [ContinuousSMul ℝ J] [T2Space J]

/-- The idempotents of a finite-dimensional formally real Jordan algebra over `ℝ` form a compact
set. -/
theorem isCompact_setOf_isIdempotentElem : IsCompact {p : J | IsIdempotentElem p} := by
  obtain ⟨e, he, -⟩ := existsUnique_forall_mul_eq_self ℝ (J := J)
  have hpos := posDef_traceForm ℝ (J := J)
  have : IsModuleTopology ℝ J := isModuleTopologyOfFiniteDimensional
  have hmul : Continuous fun x : J ↦ x * x :=
    (IsModuleTopology.continuous_bilinear_of_finite_left (LinearMap.mul ℝ J)).comp
      (continuous_id.prodMk continuous_id)
  refine (hpos.anisotropic.isCompact_setOf_norm_apply_le (traceForm ℝ e e)).of_isClosed_subset
    (isClosed_eq hmul continuous_id) fun p hp ↦ ?_
  refine (Real.norm_of_nonneg (hpos.nonneg p)).trans_le ?_
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  -- `p` and `e - p` are orthogonal.
  have h : traceForm ℝ (e - p) (e - p) = traceForm ℝ e e - traceForm ℝ p p := by
    have h1 : traceForm ℝ e p = traceForm ℝ p p := by
      rw [traceForm_apply, traceForm_apply, he, hp.eq]
    rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, traceForm_comm ℝ p e, h1]
    ring
  exact sub_nonneg.1 (h ▸ hpos.nonneg (e - p))

/-- The nonzero idempotents of a finite-dimensional formally real Jordan algebra over `ℝ` form a
compact set. -/
theorem isCompact_setOf_isIdempotentElem_and_ne_zero :
    IsCompact {p : J | IsIdempotentElem p ∧ p ≠ 0} := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have h : {p : J | IsIdempotentElem p ∧ p ≠ 0} = {p | IsIdempotentElem p} ∩
      {p | 1 ≤ mulTrace ℝ p} := by
    ext p
    refine and_congr_right fun hp ↦ ⟨one_le_mulTrace_of_isIdempotentElem ℝ hp, ?_⟩
    rintro h rfl
    exact absurd h (by simp)
  rw [h]
  exact (isCompact_setOf_isIdempotentElem J).inter_right
    (isClosed_le continuous_const (mulTrace ℝ).continuous_of_finiteDimensional)

end Compact

/-! ### Eigenvalues and the operator norm of left multiplication -/

section OperatorNorm

variable {K J : Type*} [Field K] [NonAssocCommRing J] [Module K J] [SMulCommClass K J J]
  [IsCommJordan J]

open Polynomial TauCeti.NatPowAssoc in
/-- Every eigenvalue of `x` is an eigenvalue of left multiplication by `x`. The converse fails
in general, because `x` acts on an off-diagonal Peirce block by the mean of two eigenvalues. -/
theorem hasEigenvalue_mulLeft_of_mem_spectralEigenvalues [NeZero (2 : K)] {x : J} {μ : K}
    (hμ : μ ∈ spectralEigenvalues K x) : Module.End.HasEigenvalue (LinearMap.mulLeft K x) μ := by
  classical
  let : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne _)
  let : Pow J ℕ := ⟨fun y n ↦ npowRec n y⟩
  have : NatPowAssoc J := natPowAssoc (TauCeti.isSMulRegular_two K J)
  rw [spectralEigenvalues_eq_eigenvalues, mem_eigenvalues] at hμ
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (isRoot_of_mem_roots hμ)
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact ne_zero_of_mem_roots hμ (by simpa using hq)
  -- The value at `x` of the cofactor `q` of `X - μ` in the minimal polynomial is an eigenvector.
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := smevalRingHom K x q)
    (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 ?_, fun h ↦ ?_⟩)
  · have h : smevalRingHom K x (minpoly K x) = 0 := (minpoly_dvd_iff x).1 dvd_rfl
    rwa [hq, map_mul, map_sub, smevalRingHom_X, smevalRingHom_C, sub_mul, smul_mul_assoc, one_mul,
      sub_eq_zero] at h
  · have h1 : (X - C μ) * q ∣ 1 * q := by simpa [← hq] using (minpoly_dvd_iff x).2 h
    exact not_isUnit_X_sub_C μ (isUnit_of_dvd_one ((mul_dvd_mul_iff_right hq0).1 h1))

variable [LinearOrder K] [IsStrictOrderedRing K] {B : LinearMap.BilinForm K J}

/-- The operator norm of left multiplication by `x` for a positive definite form bounds the
eigenvalues of `x`. -/
theorem abs_le_of_mem_spectralEigenvalues
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) {x : J} {c : K} (hc : 0 ≤ c)
    (h : ∀ y, B (x * y) (x * y) ≤ c ^ 2 * B y y) {μ : K} (hμ : μ ∈ spectralEigenvalues K x) :
    |μ| ≤ c := by
  obtain ⟨y, hy⟩ := (hasEigenvalue_mulLeft_of_mem_spectralEigenvalues hμ).exists_hasEigenvector
  have h' := h y
  rw [← LinearMap.mulLeft_apply (R := K), hy.apply_eq_smul, map_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at h'
  exact abs_le_of_sq_le_sq (le_of_mul_le_mul_right h' (hpos _ hy.2)) hc

/-- The operator norm of left multiplication by `x` for a positive definite associative form is the
largest absolute value of an eigenvalue of `x`: it is at most `c` exactly when all eigenvalues of
`x` lie between `-c` and `c`. -/
theorem forall_associativeForm_mul_mul_le_iff [IsRealClosed K] [Module.Finite K J]
    (hB : ∀ x y z, B (x * y) z = B y (x * z))
    (hpos : (LinearMap.BilinMap.toQuadraticMap B).PosDef) {x : J} {c : K} (hc : 0 ≤ c) :
    (∀ y, B (x * y) (x * y) ≤ c ^ 2 * B y y) ↔ ∀ μ ∈ spectralEigenvalues K x, |μ| ≤ c := by
  classical
  refine ⟨fun h μ ↦ abs_le_of_mem_spectralEigenvalues hpos hc h, fun h y ↦ ?_⟩
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  have : IsFormallyReal J :=
    (formallyReal_iff_exists_associativeForm K).2 ⟨B, associativeForm_comm hB, hpos, hB⟩
  obtain ⟨n, p, a, hp, -, hx⟩ := spectralResolution K x
  have ha (i) : |a i| ≤ c :=
    h _ ((mem_spectralEigenvalues_iff_of_isCompleteSystem hp hx).2 ⟨i, rfl⟩)
  -- On each Peirce block `x` acts by the mean of two eigenvalues.
  have hl (s : Sym2 (Fin n)) :
      ∃ l : K, |l| ≤ c ∧ ∀ z ∈ peirceBlock K p s, x * z = l • z := by
    induction s using Sym2.ind with
    | _ i j =>
      refine ⟨(a i + a j) * ⅟2, ?_, fun z hz ↦ hx ▸ sum_smul_mul_of_mem_peirceBlock hp a hz⟩
      have := abs_le.1 (ha i)
      have := abs_le.1 (ha j)
      rw [invOf_eq_inv, ← div_eq_mul_inv, abs_le]
      constructor <;> linarith
  choose l hlc hl using hl
  obtain ⟨z, rfl⟩ : ∃ z : ∀ s, peirceBlock K p s, ∑ s, (z s : J) = y := by
    have hy : y ∈ ⨆ s ∈ Finset.univ, peirceBlock K p s := by
      simp [iSup_peirceBlock_eq_top hp]
    exact (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hy
  -- The blocks are orthogonal for `B`.
  have hsum (m : Sym2 (Fin n) → K) :
      B (∑ s, m s • (z s : J)) (∑ s, m s • (z s : J)) = ∑ s, m s ^ 2 * B (z s) (z s) := by
    rw [LinearMap.map_sum₂]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun t _ ht ↦ ?_]
    · simp [sq, mul_assoc]
    · simp [associativeForm_eq_zero_of_mem_peirceBlock_ne hp B hB ht.symm (z s).property
        (z t).property]
  have h1 := hsum 1
  simp only [Pi.one_apply, one_smul, one_pow, one_mul] at h1
  rw [Finset.mul_sum, Finset.sum_congr rfl fun s _ ↦ hl s _ (z s).property, hsum, h1,
    Finset.mul_sum]
  exact Finset.sum_le_sum fun s _ ↦
    mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hlc s).trans (le_abs_self c))) (hpos.nonneg (z s))

end OperatorNorm

end TauCeti.Jordan
