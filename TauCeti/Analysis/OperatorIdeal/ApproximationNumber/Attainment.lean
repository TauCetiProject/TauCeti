/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Topology.Algebra.SeparationQuotient.Section
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Attainment of approximation numbers

For a bounded map `T` between finite-dimensional inner product spaces, the span of its first
`n` right singular vectors minimizes the orthogonal-tail min–max formula. Restricting `T` to
the orthogonal complement has norm exactly `T.singularValue n`. Composing `T` with the
projection onto that span therefore gives a best rank-at-most-`n` approximation, including
when `n` is at or beyond the source dimension.
For a supplied diagonal basis ordered by decreasing diagonal magnitudes, its first `n`
vectors give a minimizing span in the original diagonal coordinates.

The right singular basis is supplied by `LinearMap.rightSingularBasis`, with its Gram
relation `LinearMap.adjoint_comp_self_rightSingularBasis`. The tail estimate is
`ContinuousLinearMap.norm_comp_orthogonal_spanIndices_le_of_adjoint_comp_self_eigenbasis`;
`ContinuousLinearMap.singularValue_eq_linearMap_singularValues` supplies Eckart–Young.
Both the right-singular and diagonal minimizer formulas follow from
`ContinuousLinearMap.nnnorm_comp_orthogonal_spanIndices_of_adjoint_comp_self_eigenbasis`.
The explicit projection error is
`ContinuousLinearMap.nnnorm_sub_comp_rightSingularBasis_starProjection`; its rank bound follows
from `ContinuousLinearMap.rank_comp_starProjection_le` and
`OrthonormalBasis.rank_spanIndices_val_lt_le`.

More generally, `IsCompactOperator.exists_rank_le_nnnorm_sub_eq_singularValue` gives a best
bounded linear approximation of rank at most `n` for compact maps from an inner product space
to a seminormed space. In the separation quotient we approximate on finite-dimensional spans
and take a pointwise limit, then lift the approximant back to the target.

## References

* C. Eckart and G. Young, *The approximation of one matrix by another of lower rank*,
  Psychometrika 1 (1936), 211–218.
* A. Pietsch, *Eigenvalues and s-Numbers*, Cambridge University Press (1987), Chapter 2.
-/

public section

open Module
open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- Any sorted orthonormal eigenbasis of `T† T` gives a minimizing span of its first `n`
vectors in the orthogonal-tail min–max formula, including indices beyond the dimension. -/
theorem nnnorm_comp_orthogonal_spanIndices_of_adjoint_comp_self_eigenbasis
    (T : E →L[𝕜] F) {m : ℕ} (e : OrthonormalBasis (Fin m) 𝕜 E) {μ : Fin m → ℝ}
    (hμ : Antitone μ)
    (he : ∀ i, (LinearMap.adjoint (T : E →ₗ[𝕜] F) ∘ₗ (T : E →ₗ[𝕜] F)) (e i) =
      (μ i : 𝕜) • e i) (n : ℕ) :
    ‖T ∘L (e.spanIndices ↑({i | (i : ℕ) < n} : Finset (Fin m)))ᗮ.subtypeL‖₊ =
      T.singularValue n := by
  refine le_antisymm ?_
    (T.singularValue_le_nnnorm_comp_orthogonal (e.rank_spanIndices_val_lt_le n))
  apply NNReal.coe_le_coe.mp
  rw [coe_nnNorm, T.singularValue_eq_linearMap_singularValues]
  exact T.norm_comp_orthogonal_spanIndices_le_of_adjoint_comp_self_eigenbasis e hμ he n

/-- The span of the first `n` right singular vectors attains the orthogonal-tail min–max
formula: the norm on its orthogonal complement is the `n`-th approximation number. -/
@[simp]
theorem nnnorm_comp_orthogonal_rightSingularBasis_spanIndices (T : E →L[𝕜] F) (n : ℕ) :
    let V := (T : E →ₗ[𝕜] F).rightSingularBasis.spanIndices
      ↑({i | (i : ℕ) < n} : Finset (Fin (finrank 𝕜 E)))
    ‖T ∘L Vᗮ.subtypeL‖₊ = T.singularValue n := by
  exact T.nnnorm_comp_orthogonal_spanIndices_of_adjoint_comp_self_eigenbasis
    (T : E →ₗ[𝕜] F).rightSingularBasis
    ((T : E →ₗ[𝕜] F).sq_singularValues_antitone.comp_monotone
      (Fin.valOrderEmb _).monotone)
    (T : E →ₗ[𝕜] F).adjoint_comp_self_rightSingularBasis n

/-- Composing with the projection onto the first `n` right singular vectors gives an
approximation whose error is exactly the `n`-th approximation number, including the zero tail
at and beyond the source dimension. Its rank is at most `n` by `rank_comp_starProjection_le`
and `OrthonormalBasis.rank_spanIndices_val_lt_le`. -/
@[simp]
theorem nnnorm_sub_comp_rightSingularBasis_starProjection (T : E →L[𝕜] F) (n : ℕ) :
    let V := (T : E →ₗ[𝕜] F).rightSingularBasis.spanIndices
      {i | (i : ℕ) < n}
    ‖T - T ∘L V.starProjection‖₊ = T.singularValue n := by
  let v := (T : E →ₗ[𝕜] F).rightSingularBasis
  let V := v.spanIndices ↑({i | (i : ℕ) < n} : Finset (Fin (finrank 𝕜 E)))
  suffices ‖T - T ∘L V.starProjection‖₊ = T.singularValue n by
    simpa only [V, v, Finset.coe_filter, Finset.mem_univ, true_and] using this
  have hR := T.rank_comp_starProjection_le (v.rank_spanIndices_val_lt_le n)
  refine le_antisymm ?_ (T.singularValue_le_nnnorm_sub hR)
  exact (T.nnnorm_sub_comp_starProjection_le V).trans_eq
    (T.nnnorm_comp_orthogonal_rightSingularBasis_spanIndices n)

end ContinuousLinearMap

namespace OrthonormalBasis

open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- For a diagonal map, an ordering `π` by nonincreasing diagonal magnitudes gives a minimizing
span of the first `n` reordered basis vectors in the orthogonal-tail min–max formula.
This includes the zero tail at and beyond the dimension. -/
@[simp]
theorem nnnorm_toLin_diagonal_comp_orthogonal_spanIndices
    (e : OrthonormalBasis ι 𝕜 E) (d : ι → 𝕜) (π : Fin m ≃ ι)
    (hπ : Antitone fun i ↦ ‖d (π i)‖) (n : ℕ) :
    let := Module.Finite.of_basis e.toBasis
    let D := LinearMap.toContinuousLinearMap
      (Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d))
    let V := (e.reindex π.symm).spanIndices ↑({i | (i : ℕ) < n} : Finset (Fin m))
    ‖D ∘L Vᗮ.subtypeL‖₊ = D.singularValue n := by
  let := Module.Finite.of_basis e.toBasis
  exact ContinuousLinearMap.nnnorm_comp_orthogonal_spanIndices_of_adjoint_comp_self_eigenbasis
    _ (e.reindex π.symm)
    (fun i j hij ↦ pow_le_pow_left₀ (norm_nonneg _) (hπ hij) 2)
    (e.adjoint_comp_self_toLin_diagonal_reindex_apply d π) n

end OrthonormalBasis

open Filter Metric
open scoped Topology

/-- An eventual finite rank bound passes to the pointwise limit of linear maps, since
any independent family of `n + 1` images would stay independent along the filter. -/
theorem LinearMap.rank_le_of_tendsto {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter ι} [l.NeBot] {A : ι → E →ₗ[𝕜] F} (R : E →ₗ[𝕜] F) {n : ℕ}
    (h : ∀ x, Tendsto (fun i ↦ A i x) l (𝓝 (R x))) (hr : ∀ᶠ i in l, (A i).rank ≤ n) :
    R.rank ≤ n := by
  by_contra! hlt
  have hh : ((n + 1 : ℕ) : Cardinal) ≤ R.rank := by
    rw [Nat.cast_succ, ← Cardinal.succ_natCast]
    exact Order.succ_le_of_lt hlt
  obtain ⟨s, hs, hi⟩ := LinearMap.le_rank_iff_exists_linearIndependent_finset.mp hh
  have ht : Tendsto (fun i (x : (s : Set E)) ↦ A i x) l (𝓝 fun x ↦ R x) :=
    tendsto_pi_nhds.mpr fun x ↦ h x
  obtain ⟨i, hli, hi⟩ := ((ht.eventually hi.eventually).and hr).exists
  have hle : ((n + 1 : ℕ) : Cardinal) ≤ n :=
    (LinearMap.le_rank_iff_exists_linearIndependent_finset.mpr ⟨s, hs, hli⟩).trans hi
  exact absurd (Nat.cast_le.mp hle) (by omega)

namespace IsCompactOperator

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

-- On the span of a finite test set we can use the complete-domain min–max formula.
private theorem exists_projection_approximation (T : E →L[𝕜] F) (s : Finset E)
    {n : ℕ} {c : ℝ≥0} (hc : T.singularValue n < c) :
    ∃ P : E →L[𝕜] E, (T ∘L P).rank ≤ n ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      ∀ x ∈ s, ‖T x - T (P x)‖₊ ≤ c * ‖x‖₊ := by
  let W := Submodule.span 𝕜 (s : Set E)
  have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 s.finite_toSet
  let S := T ∘L W.subtypeL
  have hS : S.singularValue n < c :=
    ((T.singularValue_comp_le_right W.subtypeL n).trans
      (mul_le_of_le_one_right' (by exact_mod_cast W.norm_subtypeL_le))).trans_lt hc
  rw [S.singularValue_eq_iInf_nnnorm_comp_orthogonal] at hS
  have : Nonempty {V : Submodule 𝕜 W // Module.rank 𝕜 V ≤ n} := ⟨⟨⊥, by simp⟩⟩
  obtain ⟨⟨V, hV⟩, h⟩ := exists_lt_of_ciInf_lt hS
  have : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  refine ⟨W.subtypeL ∘L V.starProjection ∘L W.orthogonalProjectionOnto, ?_, ?_, ?_⟩
  · rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.toLinearMap_comp]
    exact (LinearMap.rank_comp_le_left W.orthogonalProjectionOnto.toLinearMap
      (S ∘L V.starProjection).toLinearMap).trans (S.rank_comp_starProjection_le hV)
  · exact fun x ↦ (V.norm_starProjection_apply_le _).trans
      (W.norm_orthogonalProjectionOnto_apply_le x)
  intro x hx
  let y : W := ⟨x, Submodule.subset_span hx⟩
  -- Name the test vector in W so the projection identity matches its subtype coercion.
  change ‖S y - S (V.starProjection (W.orthogonalProjectionOnto y))‖₊ ≤ c * ‖y‖₊
  rw [W.orthogonalProjectionOnto_mem_subspace_eq_self]
  exact ((S - S ∘L V.starProjection).le_opNNNorm y).trans
    (mul_le_mul_left ((S.nnnorm_sub_comp_starProjection_le V).trans h.le) _)

private theorem exists_approximation_of_normed {T : E →L[𝕜] F}
    (hT : IsCompactOperator T) (n : ℕ) :
    ∃ R : E →L[𝕜] F, R.rank ≤ n ∧ ‖T - R‖₊ = T.singularValue n := by
  classical
  let c (k : ℕ) := T.singularValue n + 1 / ((k : ℝ≥0) + 1)
  have hc : Tendsto c atTop (𝓝 (T.singularValue n)) := by
    simpa [c] using tendsto_const_nhds (x := T.singularValue n) |>.add
      tendsto_one_div_add_atTop_nhds_zero_nat
  choose P hP hnorm herr using fun i : Finset E × ℕ ↦
    exists_projection_approximation T i.1 (n := n) (c := c i.2)
      (lt_add_of_pos_right _ (by positivity))
  let A (i : Finset E × ℕ) := T ∘L P i
  -- One ultrafilter lets all test vectors converge along the same indices.
  let u := Ultrafilter.of (atTop ×ˢ atTop : Filter (Finset E × ℕ))
  have hk := isCompact_pi_infinite (fun x : E ↦ hT.isCompact_closure_image_closedBall ‖x‖)
  have hm : ∀ᶠ i in u, ∀ x, A i x ∈ closure (T '' closedBall 0 ‖x‖) :=
    Eventually.of_forall fun i x ↦ subset_closure
      ⟨P i x, mem_closedBall_zero_iff.mpr (hnorm i x), rfl⟩
  obtain ⟨f, -, hf⟩ := hk.ultrafilter_le_nhds' (u.map fun i x ↦ A i x) hm
  have ht : Tendsto (fun i x ↦ A i x) u (𝓝 f) := hf
  have hb : Bornology.IsBounded (Set.range A) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨‖T‖, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact (A i).opNorm_le_bound (norm_nonneg _) fun x ↦
      (T.le_opNorm _).trans (by gcongr; exact hnorm i x)
  let R := ContinuousLinearMap.ofTendstoOfBoundedRange f A ht hb
  have hR (x : E) : Tendsto (fun i ↦ A i x) u (𝓝 (R x)) := by
    simp only [R, ContinuousLinearMap.ofTendstoOfBoundedRange_apply]
    exact tendsto_pi_nhds.mp ht x
  have hr : R.rank ≤ n := R.toLinearMap.rank_le_of_tendsto
    (A := fun i ↦ (A i).toLinearMap) hR (Eventually.of_forall hP)
  refine ⟨R, hr, le_antisymm (ContinuousLinearMap.opNNNorm_le_bound _ _ fun x ↦ ?_)
    (T.singularValue_le_nnnorm_sub hr)⟩
  exact le_of_tendsto_of_tendsto
    ((tendsto_const_nhds (x := T x)).sub (hR x)).nnNorm
    ((hc.comp (tendsto_snd.mono_left (Ultrafilter.of_le _))).mul_const ‖x‖₊)
    (((tendsto_fst.mono_left (Ultrafilter.of_le _)).eventually
      (eventually_ge_atTop ({x} : Finset E))).mono fun i hi ↦ herr i x (hi (by simp)))

variable {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Best approximation of a compact operator.** For a compact map from an inner product
space to a seminormed space, a bounded linear map of rank at most `n` attains the infimum
defining the approximation number `aₙ(T)`. -/
theorem exists_rank_le_nnnorm_sub_eq_singularValue {T : E →L[𝕜] G}
    (hT : IsCompactOperator T) (n : ℕ) :
    ∃ R : E →L[𝕜] G, R.rank ≤ n ∧ ‖T - R‖₊ = T.singularValue n := by
  let q := SeparationQuotient.mkCLM 𝕜 G
  let out := SeparationQuotient.outCLM 𝕜 G
  obtain ⟨R, hr, he⟩ := exists_approximation_of_normed (T := q ∘L T) (hT.clm_comp q) n
  have hr' := out.rank_comp_le_of_rank_le hr
  refine ⟨out ∘L R, hr', le_antisymm ?_ (T.singularValue_le_nnnorm_sub hr')⟩
  have hq : ‖q‖₊ ≤ 1 := q.opNNNorm_le_bound 1 fun x ↦ by
    simp only [q, SeparationQuotient.mkCLM_apply, SeparationQuotient.nnNorm_mk, one_mul, le_rfl]
  calc
    ‖T - out ∘L R‖₊ ≤ ‖q ∘L T - R‖₊ := by
      refine ContinuousLinearMap.opNNNorm_le_bound _ _ fun x ↦ ?_
      rw [← SeparationQuotient.nnNorm_mk, sub_apply,
        ContinuousLinearMap.comp_apply, SeparationQuotient.mk_sub, SeparationQuotient.mk_outCLM]
      exact (q ∘L T - R).le_opNNNorm x
    _ = (q ∘L T).singularValue n := he
    _ ≤ T.singularValue n :=
      (q.singularValue_comp_le_left T n).trans (mul_le_of_le_one_left' hq)

end IsCompactOperator
