/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Function.Lp.DenseSpan
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Fourier partial sums on Banach-valued Lp spaces

Finite Fourier sums act as bounded projections on `Lp E p haarAddCircle`. For
`1 ≤ p < ∞`, the vector-valued Fourier modes span a dense subspace. Consequently,
uniform boundedness of the symmetric Fourier partial sums is equivalent to their
norm convergence to every input. Bounds can be tested on trigonometric polynomials
without increasing the constant.

The circle has arbitrary positive period and Haar probability measure. No geometric
assumption on the complex Banach space is made: the equivalence does not assert that
either condition holds for every Banach space.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2–5.4.
-/

public section

noncomputable section

open MeasureTheory AddCircle Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {T : ℝ} [Fact (0 < T)] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [CompleteSpace E]

/-- Projection onto a finite set of Fourier frequencies on Bochner `Lᵖ`. -/
def fourierSumCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset ℤ) :
    Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)) :=
  ∑ n ∈ s, (fourierModeLp p n).comp (fourierCoeffCLM p n)

omit [CompleteSpace E] in
/-- A finite Fourier projection is the sum of the modes with their Fourier coefficients. -/
theorem fourierSumCLM_apply (s : Finset ℤ) (f : Lp E p (haarAddCircle (T := T))) :
    fourierSumCLM p s f = ∑ n ∈ s, fourierModeLp p n (AddCircle.fourierCoeff f n) := by
  simp [fourierSumCLM]

omit [CompleteSpace E] in
/-- The representative of a finite Fourier projection is its usual trigonometric polynomial. -/
theorem coeFn_fourierSumCLM (s : Finset ℤ) (f : Lp E p (haarAddCircle (T := T))) :
    (fourierSumCLM p s f : AddCircle T → E) =ᵐ[haarAddCircle]
      fun t ↦ ∑ n ∈ s, AddCircle.fourier n t • AddCircle.fourierCoeff f n := by
  rw [fourierSumCLM_apply]
  filter_upwards [Lp.coeFn_finsetSum s
    (fun n ↦ fourierModeLp p n (AddCircle.fourierCoeff f n)),
    ae_all_iff.mpr (fun n ↦ coeFn_fourierModeLp (p := p) n (AddCircle.fourierCoeff f n))]
    with t ht hm
  simpa only [Finset.sum_apply, hm] using ht

omit [CompleteSpace E] in
@[simp]
theorem fourierSumCLM_empty :
    fourierSumCLM (T := T) (E := E) p ∅ = 0 := by
  simp [fourierSumCLM]

/-- A finite Fourier projection keeps exactly the coefficients in its frequency set. -/
@[simp]
theorem fourierCoeff_fourierSumCLM (s : Finset ℤ) (k : ℤ)
    (f : Lp E p (haarAddCircle (T := T))) :
    AddCircle.fourierCoeff (fourierSumCLM p s f) k =
      if k ∈ s then AddCircle.fourierCoeff f k else 0 := by
  classical
  rw [← fourierCoeffCLM_apply, fourierSumCLM]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    fourierCoeffCLM_apply, fourierCoeff_fourierModeLp]
  simp

/-- A finite Fourier projection keeps a mode exactly when its frequency belongs to the set. -/
@[simp]
theorem fourierSumCLM_fourierModeLp (s : Finset ℤ) (n : ℤ) (x : E) :
    fourierSumCLM (T := T) p s (fourierModeLp p n x) =
      if n ∈ s then fourierModeLp p n x else 0 := by
  classical
  simp only [fourierSumCLM, sum_apply, ContinuousLinearMap.comp_apply,
    fourierCoeffCLM_apply, fourierCoeff_fourierModeLp]
  simp_rw [apply_ite (fourierModeLp (T := T) p _), map_zero]
  exact Finset.sum_ite_eq' s n (fun i ↦ fourierModeLp (T := T) p i x)

/-- Composing finite Fourier projections intersects their frequency sets. -/
@[simp]
theorem fourierSumCLM_comp (s t : Finset ℤ) :
    (fourierSumCLM (T := T) (E := E) p s).comp (fourierSumCLM p t) =
      fourierSumCLM p (s ∩ t) := by
  classical
  apply ContinuousLinearMap.ext
  intro f
  rw [ContinuousLinearMap.comp_apply, fourierSumCLM_apply]
  simp only [fourierCoeff_fourierSumCLM, apply_ite, map_zero]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, fourierSumCLM_apply]

omit [CompleteSpace E] in
/-- Vector-valued Fourier modes span a dense subspace of Bochner `Lᵖ` for finite `p`. -/
theorem dense_span_fourierModeLp (hp : p ≠ ∞) :
    Dense (↑(Submodule.span ℂ {f : Lp E p (haarAddCircle (T := T)) |
      ∃ (n : ℤ) (x : E), fourierModeLp p n x = f}) :
        Set (Lp E p (haarAddCircle (T := T)))) := by
  let S := Submodule.span ℂ {f : Lp E p (haarAddCircle (T := T)) |
    ∃ (n : ℤ) (x : E), fourierModeLp p n x = f}
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  rw [← Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top
    (𝕜 := ℂ) (E := E) (μ := haarAddCircle (T := T)) hp]
  apply Submodule.topologicalClosure_minimal
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨φ, x, rfl⟩
    let J := (ContinuousLinearMap.toSpanSingleton ℂ x).compLpL p (haarAddCircle (T := T))
    have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (AddCircle.span_fourierLp_closure_eq_top (T := T) hp)
    have hmem : ∀ ψ, J ψ ∈ S.topologicalClosure := by
      refine hd.induction ?_ (S.isClosed_topologicalClosure.preimage J.continuous)
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem ψ hψ =>
          obtain ⟨n, rfl⟩ := hψ
          refine S.le_topologicalClosure (Submodule.subset_span ⟨n, x, ?_⟩)
          simpa only [J, ContinuousLinearMap.compLpL_apply] using
            (fourierModeLp_apply (T := T) (p := p) n x)
      | zero => simpa only [map_zero] using S.topologicalClosure.zero_mem
      | add ψ χ _ _ hψ hχ =>
          simpa only [map_add] using S.topologicalClosure.add_mem hψ hχ
      | smul c ψ _ hψ =>
          simpa only [map_smul] using S.topologicalClosure.smul_mem c hψ
    exact hmem φ
  · exact S.isClosed_topologicalClosure

/-- The symmetric Fourier partial sum, with frequencies `-N, …, N`. -/
def fourierPartialSumCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)) :=
  fourierSumCLM p (Finset.Icc (-(N : ℤ)) N)

omit [CompleteSpace E] in
/-- The symmetric partial sum is the Fourier projection onto the symmetric integer interval. -/
theorem fourierPartialSumCLM_def (N : ℕ) :
    fourierPartialSumCLM (T := T) (E := E) p N =
      fourierSumCLM p (Finset.Icc (-(N : ℤ)) N) := (rfl)

/-- A fixed Fourier mode is preserved by all sufficiently large symmetric partial sums. -/
theorem eventually_fourierPartialSumCLM_fourierModeLp (n : ℤ) (x : E) :
    ∀ᶠ N in atTop, fourierPartialSumCLM (T := T) p N (fourierModeLp p n x) =
      fourierModeLp p n x := by
  filter_upwards [eventually_ge_atTop n.natAbs] with N hN
  rw [fourierPartialSumCLM_def, fourierSumCLM_fourierModeLp, ite_eq_left]
  simp only [Finset.mem_Icc]
  have hn := Int.natCast_natAbs n
  constructor <;> omega

/-- Every trigonometric polynomial is fixed by all sufficiently large symmetric partial sums. -/
theorem eventually_fourierPartialSumCLM_eq_self_of_mem_span
    {f : Lp E p (haarAddCircle (T := T))}
    (hf : f ∈ Submodule.span ℂ {g : Lp E p (haarAddCircle (T := T)) |
      ∃ (n : ℤ) (x : E), fourierModeLp p n x = g}) :
    ∀ᶠ N in atTop, fourierPartialSumCLM p N f = f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨n, x, rfl⟩ := hf
      exact eventually_fourierPartialSumCLM_fourierModeLp n x
  | zero => simp
  | add f g _ _ hf hg =>
      filter_upwards [hf, hg] with N hf hg
      simp [hf, hg]
  | smul c f _ hf =>
      filter_upwards [hf] with N hf
      simp [hf]

/-- Bounds on trigonometric polynomials characterize the norm of each symmetric Fourier
partial sum, with exactly the same constant on all of Bochner `Lᵖ`. -/
theorem norm_fourierPartialSumCLM_le_iff (hp : p ≠ ∞) (N : ℕ) (C : ℝ≥0) :
    ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ C ↔
      ∀ (s : Finset ℤ) (c : ℤ → E),
        ‖fourierPartialSumCLM (T := T) p N (∑ n ∈ s, fourierModeLp p n (c n))‖ ≤
          C * ‖∑ n ∈ s, fourierModeLp (T := T) p n (c n)‖ := by
  constructor
  · intro h s c
    exact (fourierPartialSumCLM (T := T) (E := E) p N).le_of_opNorm_le h _
  · intro h
    refine (fourierPartialSumCLM (T := T) (E := E) p N).opNorm_le_bound C.coe_nonneg ?_
    refine (dense_span_fourierModeLp hp).induction ?_
      (isClosed_le (by fun_prop) (by fun_prop))
    intro f hf
    obtain ⟨M, hM⟩ := (eventually_fourierPartialSumCLM_eq_self_of_mem_span hf).exists
    have htest := h (Finset.Icc (-(M : ℤ)) M) (AddCircle.fourierCoeff f)
    simpa only [← fourierSumCLM_apply, ← fourierPartialSumCLM_def, hM] using htest

/-- Under a common operator bound, symmetric Fourier partial sums converge to every input. -/
theorem tendsto_fourierPartialSumCLM_of_bound (hp : p ≠ ∞) {C : ℝ}
    (hC : ∀ N, ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ C)
    (f : Lp E p (haarAddCircle (T := T))) :
    Tendsto (fun N ↦ fourierPartialSumCLM p N f) atTop (𝓝 f) := by
  refine ContinuousLinearMap.tendsto_apply_of_dense (dense_span_fourierModeLp hp)
    (g := ContinuousLinearMap.id ℂ _) (Eventually.of_forall hC) ?_ f
  intro g hg
  exact tendsto_const_nhds.congr'
    (Filter.EventuallyEq.symm (eventually_fourierPartialSumCLM_eq_self_of_mem_span hg))

/-- Symmetric Fourier partial sums are uniformly bounded exactly when they converge in norm
to every input in the Banach-valued `Lᵖ` space, for `1 ≤ p < ∞`. -/
theorem exists_bound_fourierPartialSumCLM_iff_tendsto (hp : p ≠ ∞) :
    (∃ C : ℝ, ∀ N, ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ C) ↔
      ∀ f : Lp E p (haarAddCircle (T := T)),
        Tendsto (fun N ↦ fourierPartialSumCLM p N f) atTop (𝓝 f) := by
  constructor
  · rintro ⟨C, hC⟩ f
    exact tendsto_fourierPartialSumCLM_of_bound hp hC f
  · intro h
    apply banach_steinhaus
    intro f
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ (h f)).exists_norm_le
    exact ⟨C, fun N ↦ hC _ (Set.mem_range_self N)⟩

end TauCeti
