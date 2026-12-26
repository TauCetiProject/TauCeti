/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Multiplier.Periodic
public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
import TauCeti.Analysis.LocallyConvex.StrongOperatorTopology.Basic
import Mathlib.Order.Filter.AtTopBot.Interval

/-!
# Fourier partial sums on Banach-valued Lp spaces

Finite Fourier sums, built from `TauCeti.ProjectionFamily`, act as bounded projections on
`Lp E p haarAddCircle`. For `1 ≤ p < ∞`, the vector-valued Fourier modes span a dense
subspace. Consequently,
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

/-- The mutually annihilating Fourier mode projections on Bochner `Lᵖ`. -/
def fourierProjectionFamily (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ProjectionFamily ℤ ℂ (Lp E p (haarAddCircle (T := T))) where
  component n := (fourierModeLp p n).comp (fourierCoeffCLM p n)
  orthogonal := OrthogonalIdempotents.iff_mul_eq.mpr fun i j ↦ by
    apply ContinuousLinearMap.ext
    intro f
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
      fourierCoeffCLM_apply, fourierCoeff_fourierModeLp]
    split_ifs with h
    · subst j
      simp
    · simp

/-- A Fourier component is the mode weighted by its Fourier coefficient. -/
@[simp]
theorem fourierProjectionFamily_component (n : ℤ) (f : Lp E p (haarAddCircle (T := T))) :
    (fourierProjectionFamily p).component n f =
      fourierModeLp (T := T) p n (AddCircle.fourierCoeff f n) := by
  simp only [fourierProjectionFamily, ContinuousLinearMap.comp_apply, fourierCoeffCLM_apply]

/-- Projection onto a finite set of Fourier frequencies on Bochner `Lᵖ` with Banach fibre. -/
def fourierSumCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Finset ℤ) :
    Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)) :=
  (fourierProjectionFamily p).partialSum s

/-- A finite Fourier projection is the partial sum of its Fourier projection family. -/
theorem fourierSumCLM_def (s : Finset ℤ) :
    fourierSumCLM (T := T) (E := E) p s =
      (fourierProjectionFamily p).partialSum s := (rfl)

/-- A finite Fourier projection is the sum of the modes with their Fourier coefficients. -/
theorem fourierSumCLM_apply (s : Finset ℤ) (f : Lp E p (haarAddCircle (T := T))) :
    fourierSumCLM p s f = ∑ n ∈ s, fourierModeLp p n (AddCircle.fourierCoeff f n) := by
  simp only [fourierSumCLM, ProjectionFamily.partialSum_apply, fourierProjectionFamily_component]

/-- The representative of a finite Fourier projection is its usual trigonometric polynomial. -/
theorem coeFn_fourierSumCLM (s : Finset ℤ) (f : Lp E p (haarAddCircle (T := T))) :
    (fourierSumCLM p s f : AddCircle T → E) =ᵐ[haarAddCircle]
      fun t ↦ ∑ n ∈ s, AddCircle.fourier n t • AddCircle.fourierCoeff f n := by
  rw [fourierSumCLM_apply]
  exact coeFn_sum_fourierModeLp s (fun n ↦ n) _

@[simp]
theorem fourierSumCLM_empty :
    fourierSumCLM (T := T) (E := E) p ∅ = 0 := by
  exact (fourierProjectionFamily p).partialSum_empty

/-- A finite Fourier projection keeps exactly the coefficients in its frequency set. -/
@[simp]
theorem fourierCoeff_fourierSumCLM (s : Finset ℤ) (k : ℤ)
    (f : Lp E p (haarAddCircle (T := T))) :
    AddCircle.fourierCoeff (fourierSumCLM p s f) k =
      if k ∈ s then AddCircle.fourierCoeff f k else 0 := by
  have hinj : Function.Injective (fourierModeLp (T := T) (E := E) p k) :=
    (AddMonoidHomClass.isometry_of_norm _ (norm_fourierModeLp k)).injective
  apply hinj
  simpa only [fourierSumCLM, fourierProjectionFamily_component, apply_ite, map_zero] using
    (fourierProjectionFamily (T := T) (E := E) p).component_partialSum s k f

/-- A finite Fourier projection keeps a mode exactly when its frequency belongs to the set. -/
@[simp]
theorem fourierSumCLM_fourierModeLp (s : Finset ℤ) (n : ℤ) (x : E) :
    fourierSumCLM (T := T) p s (fourierModeLp p n x) =
      if n ∈ s then fourierModeLp p n x else 0 := by
  have hmode : (fourierProjectionFamily p).component n (fourierModeLp (T := T) p n x) =
      fourierModeLp p n x := by simp
  simpa only [fourierSumCLM, hmode] using
    (fourierProjectionFamily p).partialSum_component s n (fourierModeLp (T := T) p n x)

/-- Composing finite Fourier projections intersects their frequency sets. -/
@[simp]
theorem fourierSumCLM_comp (s t : Finset ℤ) :
    (fourierSumCLM (T := T) (E := E) p s).comp (fourierSumCLM p t) =
      fourierSumCLM p (s ∩ t) := by
  exact (fourierProjectionFamily p).partialSum_comp s t

/-- Nested finite Fourier projections retain the intersection of their frequency sets. -/
@[simp]
theorem fourierSumCLM_fourierSumCLM (s t : Finset ℤ)
    (f : Lp E p (haarAddCircle (T := T))) :
    fourierSumCLM p s (fourierSumCLM p t f) = fourierSumCLM p (s ∩ t) f := by
  rw [← ContinuousLinearMap.comp_apply, fourierSumCLM_comp]

/-- The range of a finite Fourier projection consists exactly of the polynomials on its set. -/
theorem mem_range_fourierSumCLM_iff (s : Finset ℤ)
    (f : Lp E p (haarAddCircle (T := T))) :
    f ∈ LinearMap.range (fourierSumCLM p s).toLinearMap ↔
      ∃ c : ℤ → E, ∑ n ∈ s, fourierModeLp p n (c n) = f := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨AddCircle.fourierCoeff g, (fourierSumCLM_apply s g).symm⟩
  · rintro ⟨c, rfl⟩
    refine ⟨∑ n ∈ s, fourierModeLp p n (c n), ?_⟩
    simp only [ContinuousLinearMap.coe_coe, map_sum, fourierSumCLM_fourierModeLp,
      Finset.sum_ite_mem, Finset.inter_self]

/-- Finite sums of Fourier components are precisely the span of the vector-valued modes. -/
theorem finiteSumsOfRanges_fourierProjectionFamily :
    (fourierProjectionFamily (T := T) (E := E) p).finiteSumsOfRanges =
      (Submodule.span ℂ {f : Lp E p (haarAddCircle (T := T)) |
        ∃ (n : ℤ) (x : E), fourierModeLp p n x = f} : Set (Lp E p haarAddCircle)) := by
  rw [ProjectionFamily.finiteSumsOfRanges_eq_iSup_range]
  congr 1
  apply le_antisymm
  · refine iSup_le fun n ↦ ?_
    rintro f ⟨g, rfl⟩
    exact Submodule.subset_span ⟨n, AddCircle.fourierCoeff g n,
      (fourierProjectionFamily_component n g).symm⟩
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨n, x, rfl⟩
    exact Submodule.mem_iSup_of_mem n ⟨fourierModeLp p n x, by simp⟩

/-- The symmetric Fourier partial sum, with frequencies `-N, …, N`. -/
def fourierPartialSumCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (N : ℕ) :
    Lp E p (haarAddCircle (T := T)) →L[ℂ] Lp E p (haarAddCircle (T := T)) :=
  fourierSumCLM p (Finset.Icc (-(N : ℤ)) N)

/-- The symmetric partial sum is the Fourier projection onto the symmetric integer interval. -/
theorem fourierPartialSumCLM_def (N : ℕ) :
    fourierPartialSumCLM (T := T) (E := E) p N =
      fourierSumCLM p (Finset.Icc (-(N : ℤ)) N) := (rfl)

/-- A symmetric partial sum retains exactly the coefficients between its cutoffs. -/
@[simp]
theorem fourierCoeff_fourierPartialSumCLM (N : ℕ) (k : ℤ)
    (f : Lp E p (haarAddCircle (T := T))) :
    AddCircle.fourierCoeff (fourierPartialSumCLM p N f) k =
      if -(N : ℤ) ≤ k ∧ k ≤ N then AddCircle.fourierCoeff f k else 0 := by
  simp only [fourierPartialSumCLM_def, fourierCoeff_fourierSumCLM, Finset.mem_Icc]

/-- A symmetric partial sum retains a mode exactly when it lies between the cutoffs. -/
@[simp]
theorem fourierPartialSumCLM_fourierModeLp (N : ℕ) (n : ℤ) (x : E) :
    fourierPartialSumCLM (T := T) p N (fourierModeLp p n x) =
      if -(N : ℤ) ≤ n ∧ n ≤ N then fourierModeLp p n x else 0 := by
  simp only [fourierPartialSumCLM_def, fourierSumCLM_fourierModeLp, Finset.mem_Icc]

/-- Symmetric partial sums compose by taking the smaller cutoff. -/
@[simp]
theorem fourierPartialSumCLM_comp (M N : ℕ) :
    (fourierPartialSumCLM (T := T) (E := E) p M).comp (fourierPartialSumCLM p N) =
      fourierPartialSumCLM p (min M N) := by
  rw [fourierPartialSumCLM_def, fourierPartialSumCLM_def, fourierSumCLM_comp,
    fourierPartialSumCLM_def]
  congr 1
  ext k
  simp only [Finset.mem_inter, Finset.mem_Icc]
  omega

/-- Nested symmetric partial sums retain the frequencies up to the smaller cutoff. -/
@[simp]
theorem fourierPartialSumCLM_fourierPartialSumCLM (M N : ℕ)
    (f : Lp E p (haarAddCircle (T := T))) :
    fourierPartialSumCLM p M (fourierPartialSumCLM p N f) =
      fourierPartialSumCLM p (min M N) f := by
  rw [← ContinuousLinearMap.comp_apply, fourierPartialSumCLM_comp]

/-- The zero cutoff is the constant mode with amplitude equal to the mean. -/
@[simp]
theorem _root_.MeasureTheory.Lp.fourierPartialSumCLM_zero (f : Lp E p (haarAddCircle (T := T))) :
    fourierPartialSumCLM p 0 f = fourierModeLp p 0 (∫ t, f t ∂haarAddCircle) := by
  simp only [fourierPartialSumCLM_def, CharP.cast_eq_zero, neg_zero, Finset.Icc_self,
    fourierSumCLM_apply, Finset.sum_singleton, fourierCoeff_zero_eq_integral]

/-- A fixed Fourier mode is preserved by all sufficiently large symmetric partial sums. -/
theorem eventually_fourierPartialSumCLM_fourierModeLp (n : ℤ) (x : E) :
    ∀ᶠ N in atTop, fourierPartialSumCLM (T := T) p N (fourierModeLp p n x) =
      fourierModeLp p n x := by
  have hmode : (fourierProjectionFamily p).component n (fourierModeLp (T := T) p n x) =
      fourierModeLp p n x := by simp
  exact Finset.tendsto_Icc_neg.eventually
    ((fourierProjectionFamily p).eventually_partialSum_eq
      (hmode ▸ (fourierProjectionFamily p).component_mem_finiteSumsOfRanges n
        (fourierModeLp (T := T) p n x)))

/-- Every trigonometric polynomial is fixed by all sufficiently large symmetric partial sums. -/
theorem eventually_fourierPartialSumCLM_eq_self_of_mem_span
    {f : Lp E p (haarAddCircle (T := T))}
    (hf : f ∈ Submodule.span ℂ {g : Lp E p (haarAddCircle (T := T)) |
      ∃ (n : ℤ) (x : E), fourierModeLp p n x = g}) :
    ∀ᶠ N in atTop, fourierPartialSumCLM p N f = f :=
  Finset.tendsto_Icc_neg.eventually ((fourierProjectionFamily p).eventually_partialSum_eq
    (by rwa [finiteSumsOfRanges_fourierProjectionFamily]))

/-- Bounds on trigonometric polynomials characterize the norm of each symmetric Fourier
partial sum for `1 ≤ p < ∞`, with exactly the same constant on all of Bochner `Lᵖ`. -/
theorem norm_fourierPartialSumCLM_le_iff (hp : p ≠ ∞) (N : ℕ) (C : ℝ≥0) :
    ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ C ↔
      ∀ (s : Finset ℤ) (c : ℤ → E),
        ‖fourierPartialSumCLM (T := T) p N (∑ n ∈ s, fourierModeLp p n (c n))‖ ≤
          C * ‖∑ n ∈ s, fourierModeLp (T := T) p n (c n)‖ :=
  (fourierPartialSumCLM (T := T) (E := E) p N).norm_le_iff_fourierModeLp hp C

/-- Function-seminorm tests on finite trigonometric polynomials characterize the norm
of a symmetric Fourier partial sum, with the same constant. -/
theorem norm_fourierPartialSumCLM_le_iff_eLpNorm (hp : p ≠ ∞) (N : ℕ) (C : ℝ≥0) :
    ‖fourierPartialSumCLM (T := T) (E := E) p N‖ ≤ C ↔
      ∀ (s : Finset ℤ) (c : ℤ → E),
        eLpNorm (fun t : AddCircle T ↦
          ∑ n ∈ s.filter (fun n ↦ -(N : ℤ) ≤ n ∧ n ≤ N), AddCircle.fourier n t • c n)
            p haarAddCircle ≤
          C * eLpNorm (fun t : AddCircle T ↦ ∑ n ∈ s, AddCircle.fourier n t • c n)
            p haarAddCircle := by
  let m : ℤ → E →L[ℂ] E := fun n ↦
    (if -(N : ℤ) ≤ n ∧ n ≤ N then (1 : ℂ) else 0) • ContinuousLinearMap.id ℂ E
  have hm (n : ℤ) (x : E) : m n x = if -(N : ℤ) ≤ n ∧ n ≤ N then x else 0 := by
    by_cases hn : -(N : ℤ) ≤ n ∧ n ≤ N <;> simp [m, hn]
  have hS (f : Lp E p (haarAddCircle (T := T))) (n : ℤ) :
      AddCircle.fourierCoeff (fourierPartialSumCLM p N f) n = m n (AddCircle.fourierCoeff f n) := by
    simp only [fourierCoeff_fourierPartialSumCLM, hm]
  simpa only [hm, Finset.sum_filter, smul_ite, smul_zero] using
    (fourierPartialSumCLM (T := T) (E := E) p N).norm_le_iff_periodicMultiplier hp hS C

/-- For `1 ≤ p < ∞`, a common operator bound makes symmetric Fourier partial sums converge
to every input. -/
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
    exact ContinuousLinearMap.exists_norm_le_of_tendsto_pointwise
      (T₀ := ContinuousLinearMap.id ℂ _) h

end TauCeti
