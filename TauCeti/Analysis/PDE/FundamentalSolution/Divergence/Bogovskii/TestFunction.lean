/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Divergence
public import TauCeti.Analysis.PDE.FundamentalSolution.Divergence.Bogovskii.L2
public import TauCeti.Analysis.Sobolev.LipschitzDomain.StarConvex
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Convex.Star
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Trace

/-!
# Solving the divergence equation on star-shaped patches

On a bounded open set star-shaped about every point of an interior ball, one linear
operator takes scalar tests of integral zero to compactly supported smooth solutions of
the divergence equation. Its derivative is bounded in L² by the L² norm of the datum.
The support condition is essential for extending the solutions by zero.

A bounded Lipschitz domain admits a finite cover by such patches with a common bound.
These are the local estimates used to lift mean-zero pressures for the Stokes problem.

## References

* G. P. Galdi, *An Introduction to the Mathematical Theory of the Navier–Stokes Equations*,
  2nd ed., Springer, 2011, Lemmas III.3.1 and III.3.2.
* A. Ern and J.-L. Guermond, *Finite Elements II: Galerkin Approximation, Elliptic and
  Mixed PDEs*, Springer, 2021, Lemma 53.9, p. 409.
-/

public section

open MeasureTheory Metric TopologicalSpace TauCeti
open scoped Distributions ENNReal NNReal

namespace TestFunction

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} (w : 𝓓(Ω, ℝ))
  (μ : Measure E) [μ.IsAddHaarMeasure] (hΩ : ∀ z ∈ tsupport w, StarConvex ℝ z (Ω : Set E))

/-- Bogovskii's operator on test functions with weight `w`. The star centres keep
the entire closed support of the output inside the domain. -/
noncomputable def bogovskiiLM : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, E) where
  toFun f := ⟨fun x ↦ bogovskiiField w f x μ,
    contDiff_bogovskiiField μ w.contDiff w.hasCompactSupport f.contDiff f.hasCompactSupport,
    hasCompactSupport_bogovskiiField w.hasCompactSupport f.hasCompactSupport μ,
    tsupport_bogovskiiField_subset w.hasCompactSupport f.hasCompactSupport hΩ f.tsupport_subset μ⟩
  map_add' f g := by
    ext x
    simp only [add_apply, coe_mk, FunLike.coe_add]
    exact bogovskiiField_add_right μ w.continuous w.hasCompactSupport f.continuous
      f.hasCompactSupport g.continuous g.hasCompactSupport x
  map_smul' c f := by
    ext x
    simp only [smul_apply, coe_mk, FunLike.coe_smul, RingHom.id_apply]
    exact bogovskiiField_smul_right w f x μ c

/-- The underlying vector field is the integral formula with weight `w`. -/
@[simp]
theorem coe_bogovskiiLM (f : 𝓓(Ω, ℝ)) :
    ⇑(w.bogovskiiLM μ hΩ f) = fun x ↦ bogovskiiField w f x μ := (rfl)

/-- The divergence is the datum scaled by the integral of the weight, minus the
weight scaled by the integral of the datum. For a normalized weight this projects
onto the tests of integral zero. -/
@[simp]
theorem divergenceCLM_bogovskiiLM [FiniteDimensional ℝ E] (f : 𝓓(Ω, ℝ)) :
    divergenceCLM (w.bogovskiiLM μ hΩ f) =
      (∫ x, w x ∂μ) • f - (∫ x, f x ∂μ) • w := by
  ext x
  simp only [divergenceCLM_apply, coe_bogovskiiLM, sub_apply, smul_apply, smul_eq_mul]
  exact trace_fderiv_bogovskiiField μ (w.contDiff.of_le (by simp)) w.hasCompactSupport
    (f.contDiff.of_le (by simp)) f.hasCompactSupport x

end Haar

variable {d : ℕ}

local notation "X" => EuclideanSpace ℝ (Fin d)

/-- **Local divergence lifting.** On a bounded patch star-shaped about every point
of a nonempty open set, a single linear operator solves the divergence equation exactly for
tests of integral zero. The derivative estimate holds for all scalar tests. -/
theorem exists_divergenceCLM_eq_of_starConvex {Ω : Opens X}
    (hb : Bornology.IsBounded (Ω : Set X)) {U : Set X} (ho : IsOpen U) (hne : U.Nonempty)
    (hstar : ∀ z ∈ U, StarConvex ℝ z (Ω : Set X)) :
    ∃ A : ℝ≥0, ∃ B : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, X), ∀ f,
      (divergenceCLM (B f) = f ↔ (∫ x, f x) = 0) ∧
      eLpNorm (fderiv ℝ ⇑(B f)) 2 volume ≤ A * eLpNorm f 2 volume := by
  rcases (Ω : Set X).eq_empty_or_nonempty with h | h
  · refine ⟨0, 0, fun f ↦ ?_⟩
    have hf : f = 0 := TestFunction.ext fun x ↦ f.zero_on_compl (by simp [h])
    refine ⟨by simp [hf], ?_⟩
    simp only [LinearMap.zero_apply, FunLike.coe_zero, fderiv_zero, ENNReal.coe_zero, zero_mul,
      nonpos_iff_eq_zero]
    exact eLpNorm_zero (ε := X →L[ℝ] X) (α := X)
  have hs := h.subset_of_forall_starConvex hstar
  obtain ⟨w, hw, hw₁⟩ := exists_integral_eq (n := ⊤) (μ := volume) ho hne hs (1 : ℝ)
  have hΩ := fun z hz ↦ hstar z (hw hz)
  obtain ⟨C, hC, hbound⟩ := w.contDiff.exists_eLpNorm_fderiv_bogovskiiField_le
    w.hasCompactSupport hb
  refine ⟨NNReal.mk C hC, w.bogovskiiLM volume hΩ, fun f ↦ ⟨⟨fun h ↦ ?_, fun hf ↦ ?_⟩, ?_⟩⟩
  · exact h ▸ integral_divergenceCLM_eq_zero (μ := volume) (w.bogovskiiLM volume hΩ f)
  · rw [divergenceCLM_bogovskiiLM, hw₁, hf, one_smul, zero_smul, sub_zero]
  · rw [coe_bogovskiiLM]
    simpa only [ENNReal.ofReal_eq_coe_nnreal hC] using hbound f f.contDiff f.tsupport_subset

end TestFunction

/-- **Local divergence solvers on a Lipschitz domain.** The patches cover the whole
domain and have a common L² derivative bound. Connectedness is only relevant when
splitting a global mean-zero datum into mean-zero data on the patches. -/
theorem Set.IsLipschitzDomain.exists_finite_cover_divergenceCLM {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : Ω.IsLipschitzDomain E)
    (hb : Bornology.IsBounded Ω) :
    ∃ n : ℕ, ∃ V : Fin n → Opens (EuclideanSpace ℝ (Fin d)),
      (⋃ i, (V i : Set _)) = Ω ∧ ∃ A : ℝ≥0,
      ∀ i, ∃ B : 𝓓(V i, ℝ) →ₗ[ℝ] 𝓓(V i, EuclideanSpace ℝ (Fin d)), ∀ f,
        (TestFunction.divergenceCLM (B f) = f ↔ (∫ x, f x) = 0) ∧
        eLpNorm (fderiv ℝ ⇑(B f)) 2 volume ≤ A * eLpNorm f 2 volume := by
  obtain ⟨n, U, hU, hstar⟩ := hΩ.exists_finite_cover_starConvex hb
  let V (i : Fin n) : Opens (EuclideanSpace ℝ (Fin d)) := ⟨U i, (hstar i).1⟩
  choose c r hr _ hs using fun i ↦ (hstar i).2
  choose A B hB using fun i ↦ TestFunction.exists_divergenceCLM_eq_of_starConvex (Ω := V i)
    (hb.subset ((Set.subset_iUnion U i).trans hU.subset)) isOpen_ball (nonempty_ball.mpr (hr i))
    (hs i)
  refine ⟨n, V, hU, Finset.univ.sup A, fun i ↦ ⟨B i, fun f ↦ ⟨(hB i f).1, ?_⟩⟩⟩
  exact (hB i f).2.trans (mul_le_mul_left
    (ENNReal.coe_le_coe.mpr (Finset.le_sup (f := A) (Finset.mem_univ i))) _)
