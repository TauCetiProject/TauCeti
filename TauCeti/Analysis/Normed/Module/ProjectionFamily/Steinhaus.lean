/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.LpSeries
public import TauCeti.Analysis.Normed.Module.SteinhausSum.Fubini
public import TauCeti.MeasureTheory.Function.Lp.Unconditional.Product

/-!
# Projection series randomized by independent phases

Two-sided finite Steinhaus moment bounds and density of the finite sums of ranges
give unconditional reconstruction. On Bochner spaces the randomized series then
converges in the joint Lᵖ norm, with the same constants. This applies to sharp
frequency decompositions with one phase per band.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 4.1 and 5.3.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {ι Ω E : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {p : ℝ}

namespace ProjectionFamily

variable [Fact (1 ≤ ENNReal.ofReal p)]

/-- A dense projection family with two-sided finite phase estimates reconstructs
unconditionally, and its randomized expansion satisfies the same bounds in Lᵖ. -/
theorem unconditional_and_exists_hasSum_of_steinhausMoment_bounds [CompleteSpace E]
    (D : ProjectionFamily ι ℂ E) (hd : Dense D.finiteSumsOfRanges)
    {A B : ℝ≥0}
    (h : ∀ {n : ℕ} (b : Fin n → ι), Function.Injective b → ∀ f,
      steinhausMoment p (fun i ↦ D.component (b i) f) ≤ A * ‖f‖ ∧
      ‖∑ i, D.component (b i) f‖ ≤ B * steinhausMoment p (fun i ↦ D.component (b i) f))
    {r : ι → Ω → Circle} (hr : IndependentPhases ν r)
    {a : ι → Lp ℂ (.ofReal p) ν} (hae : ∀ i, ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ)) :
    D.Unconditional ∧ ∀ f, ∃ g : Lp E (.ofReal p) ν,
      HasSum (fun i ↦ (ContinuousLinearMap.toSpanSingleton ℂ (D.component i f)).compLp (a i)) g ∧
        ‖g‖ ≤ A * ‖f‖ ∧ ‖f‖ ≤ B * ‖g‖ := by
  have : IsProbabilityMeasure ν := hr.independent.isProbabilityMeasure
  let M (s : Finset ι) (f : E) :=
    ‖∑ i ∈ s, (ContinuousLinearMap.toSpanSingleton ℂ (D.component i f)).compLp (a i)‖
  have hb (s : Finset ι) (f) : M s f ≤ A * ‖f‖ ∧ ‖D.partialSum s f‖ ≤ B * M s f := by
    let e := s.equivFin
    have hinj := Subtype.val_injective.comp e.symm.injective
    unfold M
    rw [hr.norm_sum_compLp_toSpanSingleton hae (fun i ↦ D.component i f) s e,
      D.partialSum_apply, ← Finset.sum_coe_sort s (fun i ↦ D.component i f),
      ← e.symm.sum_comp (fun i ↦ D.component i.val f)]
    exact h _ hinj f
  have hu := D.unconditional_of_dense_of_two_sided_bound hd
    (fun s f ↦ (hb s f).1) (fun s f ↦ (hb s f).2)
  refine ⟨hu, fun f ↦ ?_⟩
  have h1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) (.ofReal p) ν := memLp_const _
  have ha (i) : ∀ᵐ ω ∂ν, ‖a i ω‖ ≤ ‖h1.toLp _ ω‖ := by
    filter_upwards [hae i, h1.coeFn_toLp] with ω hi hω
    rw [hi, hω]
    simp
  exact hu.exists_hasSum_compLp_toSpanSingleton
    (l := atTop) (G := h1.toLp _) (A := B) (B := A) (fun s ↦ s) tendsto_id a ha f
    (fun s ↦ (hb s f).1) (fun s ↦ (hb s f).2)

variable {α X : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Finite Steinhaus analysis and synthesis bounds imply unconditional reconstruction
and the two-sided product-space estimate for every realization of independent phases. -/
theorem unconditional_and_hasPhaseSeriesBounds_of_steinhausMoment_bounds
    [SigmaFinite μ] [CompleteSpace X]
    (D : ProjectionFamily ι ℂ (Lp X (.ofReal p) μ)) (hd : Dense D.finiteSumsOfRanges)
    {A B : ℝ≥0}
    (h : ∀ {n : ℕ} (b : Fin n → ι), Function.Injective b → ∀ f,
      steinhausMoment p (fun i ↦ D.component (b i) f) ≤ A * ‖f‖ ∧
      ‖∑ i, D.component (b i) f‖ ≤ B * steinhausMoment p (fun i ↦ D.component (b i) f))
    {r : ι → Ω → Circle} (hr : IndependentPhases ν r) :
    D.Unconditional ∧ HasPhaseSeriesBounds D.component ν (fun i ω ↦ (r i ω : ℂ)) A B := by
  have hm (i) := hr.memLp_comp i (f := fun z ↦ (z : ℂ)) (by fun_prop) (.ofReal p)
  let a (i : ι) : Lp ℂ (.ofReal p) ν := (hm i).toLp _
  have hae (i) : ⇑(a i) =ᵐ[ν] fun ω ↦ (r i ω : ℂ) := (hm i).coeFn_toLp
  have H := D.unconditional_and_exists_hasSum_of_steinhausMoment_bounds
    (p := p) (A := A) (B := B) (a := a) hd h hr hae
  refine ⟨H.1, (hasPhaseSeriesBounds_iff D.component).mpr fun f ↦ ?_⟩
  obtain ⟨G, hG, hU, hL⟩ := H.2 f
  have ht := HasSum.tendsto_eLpNorm_sum_smul_sub_curryEquiv_symm
    (𝕜 := ℂ) (a := a) (f := fun i ↦ D.component i f) (g := G)
    (r := fun i ω ↦ (r i ω : ℂ)) hG ENNReal.ofReal_ne_top hae
  let L := (Lp.curryEquiv ℂ X ν μ (p := .ofReal p) ENNReal.ofReal_ne_top).symm
  exact ⟨L G, ht, (L.norm_map G).trans_le hU,
    hL.trans_eq (congrArg (B.val * ·) (L.norm_map G).symm)⟩

end ProjectionFamily
end TauCeti
