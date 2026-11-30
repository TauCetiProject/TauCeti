/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart.Parametric.Family
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart.Parametric

/-!
# Converging parameter-dependent adapted charts along a totally real embedding

The fixed preferred charts of the embedding give a deterministic family of normal extensions.
The joint charts have one common inverse domain, and their slices are native adapted charts.
The forward and inverse jets converge jointly in the source parameter and target point.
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

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- Read a native adapted slice on a specified subset of the preferred target chart. -/
private theorem nativeSlice_of_parametric_extension
    {J : P → ContMDiffAlmostComplexStructure I ℓ M} {s : P}
    {c : OpenPartialHomeomorph ((P × F) × F) (P × E)}
    (hι : ContMDiff I' I k ι) (hℓ : 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    (hc : ⇑c = parametricAdaptedNormalExtension (writtenInExtChartAt I' I x₀ ι)
      (fun q ↦ (J q.1).inChart (ι x₀) q.2))
    (hcd : ContDiffOn ℝ ℓ c.symm c.target)
    (hU : ∀ p ∈ c.source, p.1.2 ∈ (extChartAt I' x₀).target ∩
      (extChartAt I' x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I (ι x₀)).source))
    {O B : Set M} (hO : IsOpen O) (hO₀ : ι x₀ ∈ O) (hBO : B ⊆ O)
    (hBχ : B ⊆ (extChartAt I (ι x₀)).source)
    (hB : ∀ x ∈ B, (s, extChartAt I (ι x₀) x) ∈ c.target)
    (hOe : ∀ x, ι x ∈ O → x ∈ (extChartAt I' x₀).source ∧
      ((s, extChartAt I' x₀ x), 0) ∈ c.source) :
    ∃ ψ : OpenPartialHomeomorph M (F × F), IsAdaptedChart (J s) (range ι) ψ ∧ B ⊆ ψ.source ∧
      (∀ x, ψ x = ((c.symm (s, extChartAt I (ι x₀) x)).1.2,
        (c.symm (s, extChartAt I (ι x₀) x)).2)) ∧
      ∀ p ∈ ψ.target, ((s, p.1), p.2) ∈ c.source ∧
        ψ.symm p = (extChartAt I (ι x₀)).symm (c ((s, p.1), p.2)).2 := by
  obtain ⟨ψ, hψ, hRead, hSource, hInverse⟩ :=
    exists_isAdaptedChart_slice hι hℓ hk hc hcd hU hO hO₀ hOe
  exact ⟨ψ, hψ, fun x hx ↦ (hSource x).2 ⟨hBχ hx, hB x hx, hBO hx⟩, hRead, hInverse⟩

/-- The explicit normal extensions of jointly converging native structures furnish adapted
slices on a single open parameter neighbourhood and a single open native neighbourhood. -/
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
    change (s₀, γ (φ x₀)) ∈ T at hcT
    rwa [show γ (φ x₀) = χ (ι x₀) from
      writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x₀)] at hcT
  obtain ⟨S₁, V₁, hS₁, hV₁, hs₀S₁, h₀V₁, hSV₁⟩ := isOpen_prod_iff.1
    (c₀.open_source.preimage (by fun_prop : Continuous
      fun q : P × (F × F) ↦ ((q.1, q.2.1), q.2.2))) s₀ (φ x₀, 0) hc₀s
  obtain ⟨S₂, V₂, hS₂, hV₂, hs₀S₂, h₀V₂, hSV₂⟩ := isOpen_prod_iff.1 hT s₀ (χ (ι x₀)) hx₀T
  obtain ⟨O₁, hO₁, hx₀O₁, hO₁V₁⟩ :=
    h.isSmoothEmbedding.isEmbedding.isInducing.exists_isOpen_extChartAt_zero_mem hV₁ h₀V₁
  let S' := S ∩ S₁ ∩ S₂
  let O := χ.source ∩ χ ⁻¹' V₂ ∩ O₁
  have hO : IsOpen O :=
    ((continuousOn_extChartAt (ι x₀)).isOpen_inter_preimage (isOpen_extChartAt_source _) hV₂).inter
      hO₁
  have hOO₁ : O ⊆ O₁ := fun _ hx ↦ hx.2
  have hOχ : O ⊆ χ.source := fun _ hx ↦ hx.1.1
  have hOT (q : P × M) (hq : q ∈ S' ×ˢ O) :
      Prod.map id χ q ∈ T := hSV₂ ⟨hq.1.2, hq.2.1.2⟩
  have hO₁s (s : P) (hs : s ∈ S') (x : N) (hx : ι x ∈ O₁) :
      x ∈ φ.source ∧ ((s, φ x), 0) ∈ c₀.source :=
    ⟨(hO₁V₁ x hx).1, hSV₁ (mk_mem_prod hs.1.2 (hO₁V₁ x hx).2)⟩
  refine ⟨S', O, T, c₀, c, (hS.inter hS₁).inter hS₂, ⟨⟨hs₀, hs₀S₁⟩, hs₀S₂⟩,
    fun _ hs ↦ hs.1.1, hO, ⟨⟨mem_extChartAt_source _, h₀V₂⟩, hx₀O₁⟩, fun _ hx ↦ hx.1.1,
    hT, fun q hq ↦ hOT q hq, hc₀s, hc₀T, hc₀, hc₀d, hc₀i, ?_, ?_, hC, hCi⟩
  · intro s hs
    obtain ⟨ψ, hA, hB, hψ, hψi⟩ := nativeSlice_of_parametric_extension
      h.isSmoothEmbedding.contMDiff hℓ hk hc₀ hc₀i (fun _ hp ↦ (hc₀U hp).1.2) hO₁ hx₀O₁
        hOO₁ hOχ
        (fun x hx ↦ hc₀T (hOT (s, x) ⟨hs, hx⟩)) (hO₁s s hs)
    exact ⟨ψ, hA, hB, hψ, fun p hp ↦ (hψi p hp).2⟩
  · filter_upwards [hc] with i ⟨hci, his, hiT, hid, hii⟩
    refine ⟨his, hiT, hci, hid, hii, fun s hs ↦ ?_⟩
    obtain ⟨ψ, hA, hB, hψ, hψi⟩ := nativeSlice_of_parametric_extension
      h.isSmoothEmbedding.contMDiff hℓ hk hci hii (fun _ hp ↦ (hc₀U (his ▸ hp)).1.2)
      hO₁ hx₀O₁ hOO₁ hOχ
      (fun x hx ↦ hiT (hOT (s, x) ⟨hs, hx⟩)) fun x hx ↦
        ⟨(hO₁s s hs x hx).1, his.symm ▸ (hO₁s s hs x hx).2⟩
    exact ⟨ψ, hA, hB, hψ, fun p hp ↦ (hψi p hp).2⟩

end Native

end TauCeti
