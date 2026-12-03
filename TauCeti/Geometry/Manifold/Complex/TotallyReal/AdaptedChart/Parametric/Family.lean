/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart.Parametric.Family
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart.Parametric
import TauCeti.Geometry.Manifold.ExtChartAt.Inducing

/-!
# Converging parameter-dependent adapted charts along a totally real embedding

The fixed preferred charts of the embedding give a deterministic family of normal extensions.
The joint charts have one common inverse domain, and their slices are adapted charts on `M`.
The forward and inverse jets converge jointly in the source parameter and target point.

As in `TauCeti.IsTotallyRealEmbedding.exists_parametricAdaptedChart`, the neighbourhoods on `M`
are chosen in the preferred extended charts. Both the limit and each eventual family member use
the slice theorem
`TauCeti.exists_isAdaptedChart_slice_of_subset`.

This is the converging-family clause of McDuff–Salamon, Exercise B.4.10, with parameters.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Exercise B.4.10.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

namespace TauCeti

section Native

variable {E H M F H' N P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N]
  {ℓ : ℕ∞} {k : ℕ∞ω} [IsManifold I' k N] {ι : N → M} {x₀ : N}

/-- **Converging parametric adapted charts along a totally real embedding.** Let `ι` be a `C^k`
totally real embedding for `J₀ s₀`, read in the preferred extended charts `χ` at `ι x₀` and `φ` at
`x₀`. Suppose the chart readings of `J i` and `J₀` are `C^ℓ` on `S ×ˢ χ.target` and `J i → J₀` in
`C^ℓ` jointly at every point there. Then the parametric adapted normal extension of `J₀` is a chart
`c₀` with `C^ℓ` inverse and, eventually, that of `J i` is a chart `c i` with the same source
`c₀.source` and `C^ℓ` inverse. There are an open `S' ⊆ S` containing `s₀`, an open neighbourhood
`O ⊆ χ.source` of `ι x₀` and an open `T`, contained in `c₀.target` and in every eventual
`(c i).target`, with `(s, χ x) ∈ T` for `s ∈ S'` and `x ∈ O`. For `s ∈ S'` the slices of `c₀` and
`c i` give charts on `M` adapted to `J₀ s` and `J i s` along `range ι`, with `O` in their sources.
Finally `c i → c₀` in `C^ℓ` at every point of `c₀.source`, and `(c i).symm → c₀.symm` in `C^ℓ` at
every point of `T`. -/
theorem IsTotallyRealEmbedding.exists_parametricAdaptedChart_family [CompleteSpace P]
    {A : Type*} {l : Filter A} {J : A → P → ContMDiffAlmostComplexStructure I ℓ M}
    {J₀ : P → ContMDiffAlmostComplexStructure I ℓ M} {S : Set P} {s₀ : P}
    (h : TauCeti.IsTotallyRealEmbedding I' I k (J₀ s₀).almostComplexStructureAt ι)
    (hℓ : 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k) (hS : IsOpen S) (hs₀ : s₀ ∈ S)
    (hJ : ∀ᶠ i in l, ContDiffOn ℝ ℓ (fun q : P × E ↦ (J i q.1).inChart (ι x₀) q.2)
      (S ×ˢ (extChartAt I (ι x₀)).target))
    (hJ₀ : ContDiffOn ℝ ℓ (fun q : P × E ↦ (J₀ q.1).inChart (ι x₀) q.2)
      (S ×ˢ (extChartAt I (ι x₀)).target))
    (hconv : ∀ q ∈ S ×ˢ (extChartAt I (ι x₀)).target,
      TendstoContDiffAt ℝ ℓ (fun i q ↦ (J i q.1).inChart (ι x₀) q.2)
        (fun q ↦ (J₀ q.1).inChart (ι x₀) q.2) l q) :
    ∃ (S' : Set P) (O : Set M) (T : Set (P × E)) (c₀ : OpenPartialHomeomorph ((P × F) × F) (P × E))
      (c : A → OpenPartialHomeomorph ((P × F) × F) (P × E)),
      IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧ IsOpen O ∧ ι x₀ ∈ O ∧
      O ⊆ (extChartAt I (ι x₀)).source ∧ IsOpen T ∧
      MapsTo (Prod.map id (extChartAt I (ι x₀))) (S' ×ˢ O) T ∧
      ((s₀, extChartAt I' x₀ x₀), 0) ∈ c₀.source ∧ T ⊆ c₀.target ∧
      ⇑c₀ = parametricAdaptedNormalExtension (writtenInExtChartAt I' I x₀ ι)
        (fun q ↦ (J₀ q.1).inChart (ι x₀) q.2) ∧
      ContDiffOn ℝ ℓ c₀ c₀.source ∧ ContDiffOn ℝ ℓ c₀.symm c₀.target ∧
      (∀ s ∈ S', ∃ ψ : OpenPartialHomeomorph M (F × F), IsAdaptedChart (J₀ s) (range ι) ψ ∧
        O ⊆ ψ.source ∧ (∀ x, ψ x = ((c₀.symm (s, extChartAt I (ι x₀) x)).1.2,
          (c₀.symm (s, extChartAt I (ι x₀) x)).2)) ∧
        ∀ p ∈ ψ.target, ψ.symm p = (extChartAt I (ι x₀)).symm (c₀ ((s, p.1), p.2)).2) ∧
      (∀ᶠ i in l, (c i).source = c₀.source ∧ T ⊆ (c i).target ∧
        ⇑(c i) = parametricAdaptedNormalExtension (writtenInExtChartAt I' I x₀ ι)
          (fun q ↦ (J i q.1).inChart (ι x₀) q.2) ∧
        ContDiffOn ℝ ℓ (c i) (c i).source ∧ ContDiffOn ℝ ℓ (c i).symm (c i).target ∧
        ∀ s ∈ S', ∃ ψ : OpenPartialHomeomorph M (F × F), IsAdaptedChart (J i s) (range ι) ψ ∧
          O ⊆ ψ.source ∧ (∀ x, ψ x = (((c i).symm (s, extChartAt I (ι x₀) x)).1.2,
            ((c i).symm (s, extChartAt I (ι x₀) x)).2)) ∧
          ∀ p ∈ ψ.target, ψ.symm p = (extChartAt I (ι x₀)).symm (c i ((s, p.1), p.2)).2) ∧
      (∀ p ∈ c₀.source, TendstoContDiffAt ℝ ℓ (fun i ↦ ⇑(c i)) c₀ l p) ∧
      ∀ q ∈ T, TendstoContDiffAt ℝ ℓ (fun i ↦ ⇑(c i).symm) c₀.symm l q := by
  have : IsManifold I' ((ℓ : ℕ∞ω) + 1) N := IsManifold.of_le hk
  have : IsManifold I ((ℓ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hι : ContMDiff I' I ((ℓ : ℕ∞ω) + 1) ι := h.isSmoothEmbedding.contMDiff.of_le hk
  have hιd : MDifferentiableAt I' I ι x₀ := (hι x₀).mdifferentiableAt (by simp)
  set χ := extChartAt I (ι x₀)
  set φ := extChartAt I' x₀
  set γ := writtenInExtChartAt I' I x₀ ι
  set U := φ.target ∩ φ.symm ⁻¹' (ι ⁻¹' χ.source)
  obtain ⟨hU, hx₀U, hγ, hγΩ⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hι x₀
  have hTarget : MapsTo (Prod.map id γ) (S ×ˢ U) (S ×ˢ χ.target) :=
    fun p hp ↦ ⟨hp.1, hγΩ (x := p.2) hp.2⟩
  have hJconv (q : P × F) (hq : q ∈ S ×ˢ U) :=
    hconv (q.1, γ q.2) (hTarget (x := q) hq)
  obtain ⟨c₀, c, T, hT, hcT, -, hc₀, hc₀s, hc₀U, hc₀T, hc₀d, hc₀i, hc, hC, hCi⟩ :=
    TauCeti.exists_parametricAdaptedChart_family hS hU (hS.prod (isOpen_extChartAt_target _))
      hs₀ hx₀U hℓ hγ hTarget hJ hJ₀ hJconv
      ((J₀ s₀).inChart_inChart (ι x₀) (hγΩ hx₀U))
      (h.isMaximalTotallyRealMap.fderiv_writtenInExtChartAt_injective h.two_mul_finrank hιd)
      (h.isMaximalTotallyRealMap.isMaximalTotallyReal_range_fderiv_writtenInExtChartAt hιd)
  have hx₀T : (s₀, χ (ι x₀)) ∈ T := by
    simpa only [γ, χ, φ, writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x₀)] using hcT
  -- Select the parameter and physical neighbourhoods once, using the common target window.
  obtain ⟨S', O, O₁, hS', hs₀S', hS'S, hO, hx₀O, hOχ, hO₁, hx₀O₁, hOO₁, hOT, hO₁s⟩ :=
    h.isSmoothEmbedding.isEmbedding.isInducing.exists_isOpen_nhds_mapsTo_extChartAt_mem_source
      hS hs₀ hc₀s hT hx₀T
  refine ⟨S', O, T, c₀, c, hS', hs₀S', hS'S, hO, hx₀O, hOχ, hT, hOT, hc₀s, hc₀T, hc₀,
    hc₀d, hc₀i, ?_, ?_, hC, hCi⟩
  · intro s hs
    obtain ⟨ψ, hA, hO, hRead, hInv⟩ := exists_isAdaptedChart_slice_of_subset
      h.isSmoothEmbedding.contMDiff hℓ hk hc₀ hc₀i (fun _ hp ↦ (hc₀U hp).1.2)
      hO₁ hx₀O₁ (hO₁s s hs) hOχ hOO₁ fun x hx ↦ hc₀T (hOT (mk_mem_prod hs hx))
    exact ⟨ψ, hA, hO, hRead, fun p hp ↦ (hInv p hp).2⟩
  · -- Every eventual member has the same source and contains the chosen target window.
    filter_upwards [hc] with i ⟨hci, his, hiT, hid, hii⟩
    refine ⟨his, hiT, hci, hid, hii, fun s hs ↦ ?_⟩
    obtain ⟨ψ, hA, hO, hRead, hInv⟩ := exists_isAdaptedChart_slice_of_subset
      h.isSmoothEmbedding.contMDiff hℓ hk hci hii (fun _ hp ↦ (hc₀U (his ▸ hp)).1.2)
      hO₁ hx₀O₁ (fun x hx ↦ ⟨(hO₁s s hs x hx).1, his.symm ▸ (hO₁s s hs x hx).2⟩) hOχ hOO₁
      fun x hx ↦ hiT (hOT (mk_mem_prod hs hx))
    exact ⟨ψ, hA, hO, hRead, fun p hp ↦ (hInv p hp).2⟩

end Native

end TauCeti
