/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.MeasureTheory.Function.Lp.DenseSpan

/-!
# Bochner Fourier polynomials on a finite torus

Vector-valued Fourier modes span a dense subspace of Bochner `Lᵖ` for every finite
exponent at least one. Finite sums with one vector coefficient per frequency give an
explicit description of this span, suitable for approximation with spectral constraints.

The tensor-density argument follows `TauCeti.dense_span_fourierModeLp` for the circle.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal TauCeti.UnitAddTorus.Haar

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d E : Type*} [Fintype d] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The vector-valued Fourier mode of frequency `n` on a finite torus. -/
def mFourierModeLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : d → ℤ) :
    E →L[ℂ] Lp E p (volume : Measure (UnitAddTorus d)) :=
  ((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] E →L[ℂ] E).flip.compLpL₂
    p volume).flip (mFourierLp p n)

/-- A Bochner Fourier mode is the scalar mode tensored with its amplitude. -/
theorem mFourierModeLp_apply (n : d → ℤ) (x : E) :
    mFourierModeLp p n x =
      (ContinuousLinearMap.toSpanSingleton ℂ x).compLp (mFourierLp p n) := by
  rw [mFourierModeLp, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.lsmul_flip_apply]

/-- The almost-everywhere representative of a Bochner Fourier mode. -/
theorem coeFn_mFourierModeLp (n : d → ℤ) (x : E) :
    (mFourierModeLp p n x : UnitAddTorus d → E) =ᵐ[volume]
      fun t ↦ mFourier n t • x := by
  rw [mFourierModeLp_apply]
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ x).coeFn_compLp
    (mFourierLp p n), coeFn_mFourierLp p n] with t ht hn
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, hn] using ht

/-- Finite Fourier synthesis has the expected pointwise representative. -/
theorem coeFn_sum_mFourierModeLp (s : Finset (d → ℤ)) (c : (d → ℤ) → E) :
    (∑ n ∈ s, mFourierModeLp p n (c n) : Lp E p (volume : Measure (UnitAddTorus d)))
      =ᵐ[volume] fun t ↦ ∑ n ∈ s, mFourier n t • c n := by
  filter_upwards [Lp.coeFn_finsetSum s (fun n ↦ mFourierModeLp p n (c n)),
    ae_all_iff.mpr (fun n ↦ coeFn_mFourierModeLp (p := p) n (c n))] with t ht hm
  simpa only [Finset.sum_apply, hm] using ht

/-- A Bochner Fourier mode has the norm of its amplitude. -/
@[simp]
theorem norm_mFourierModeLp (n : d → ℤ) (x : E) :
    ‖mFourierModeLp p n x‖ = ‖x‖ := by
  rw [mFourierModeLp_apply, Lp.norm_toSpanSingleton_compLp, norm_mFourierLp, one_mul]

/-- Vector-valued Fourier modes span a dense subspace of Bochner `Lᵖ` on a finite torus. -/
theorem dense_span_mFourierModeLp (hp : p ≠ ∞) :
    Dense (↑(Submodule.span ℂ {f : Lp E p (volume : Measure (UnitAddTorus d)) |
      ∃ (n : d → ℤ) (x : E), mFourierModeLp p n x = f}) :
        Set (Lp E p (volume : Measure (UnitAddTorus d)))) := by
  let S := Submodule.span ℂ {f : Lp E p (volume : Measure (UnitAddTorus d)) |
    ∃ (n : d → ℤ) (x : E), mFourierModeLp p n x = f}
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  apply top_unique
  rw [← Lp.topologicalClosure_span_compLp_toSpanSingleton_eq_top
    (𝕜 := ℂ) (E := E) (μ := (volume : Measure (UnitAddTorus d))) hp]
  apply Submodule.topologicalClosure_minimal
  · refine Submodule.span_le.mpr ?_
    rintro f ⟨φ, x, rfl⟩
    let J := (ContinuousLinearMap.toSpanSingleton ℂ x).compLpL p
      (volume : Measure (UnitAddTorus d))
    have hd := Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (span_mFourierLp_closure_eq_top (d := d) hp)
    have hmem : ∀ ψ, J ψ ∈ S.topologicalClosure := by
      refine hd.induction ?_ (S.isClosed_topologicalClosure.preimage J.continuous)
      intro ψ hψ
      exact (Submodule.image_span_subset J.toLinearMap _ S.topologicalClosure).2
        (by
          rintro ψ ⟨n, rfl⟩
          refine S.le_topologicalClosure (Submodule.subset_span ⟨n, x, ?_⟩)
          simpa only [J, ContinuousLinearMap.coe_coe, ContinuousLinearMap.compLpL_apply] using
            (mFourierModeLp_apply (p := p) n x)) ⟨ψ, hψ, rfl⟩
    exact hmem φ
  · exact S.isClosed_topologicalClosure

/-- A Bochner Fourier polynomial is a finite sum with one amplitude per frequency. -/
theorem _root_.MeasureTheory.Lp.mem_span_mFourierModeLp_iff
    (f : Lp E p (volume : Measure (UnitAddTorus d))) :
    f ∈ Submodule.span ℂ {g : Lp E p (volume : Measure (UnitAddTorus d)) |
      ∃ (n : d → ℤ) (x : E), mFourierModeLp p n x = g} ↔
      ∃ (s : Finset (d → ℤ)) (c : (d → ℤ) → E),
        ∑ n ∈ s, mFourierModeLp p n (c n) = f := by
  classical
  have hspan : Submodule.span ℂ {g : Lp E p (volume : Measure (UnitAddTorus d)) |
      ∃ (n : d → ℤ) (x : E), mFourierModeLp p n x = g} =
      ⨆ n, LinearMap.range (mFourierModeLp (E := E) p n).toLinearMap := by
    rw [Submodule.iSup_eq_span]
    congr 1
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, SetLike.mem_coe, LinearMap.mem_range,
      ContinuousLinearMap.coe_coe]
  rw [hspan]
  constructor
  · intro hf
    obtain ⟨c, hc, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ f).mp hf
    choose a ha using hc
    refine ⟨c.support, a, ?_⟩
    simpa only [Finsupp.sum, ← ha, ContinuousLinearMap.coe_coe] using hsum
  · rintro ⟨s, c, rfl⟩
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.mem_iSup_of_mem n ⟨c n, rfl⟩

end TauCeti.UnitAddTorus
