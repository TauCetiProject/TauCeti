/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.AdaptedChart.Parametric
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# Adapted charts along a totally real embedding, depending on a parameter

Let `J s` be `C^ℓ` almost complex structures on a boundaryless manifold `M`, depending on a
parameter `s` in an open set `S` of a normed space `P`, jointly `C^ℓ` in `s` and the point when
read in the extended chart `χ` at `ι x₀`. Let `ι : N → M` be a `C^k` totally real embedding for
`J s₀`, with `1 ≤ ℓ` and `ℓ + 1 ≤ k`. This file chooses, for every `s` near `s₀`, an adapted
chart `ψ s` of `M` for `ι (N)` and `J s` (`TauCeti.IsAdaptedChart`), such that

* the sources of the `ψ s` contain one open neighbourhood `O` of `ι x₀`;
* the charts depend `C^ℓ` on the parameter: `ψ s x` and `(ψ s)⁻¹ p` are read off from one
  partial homeomorphism `e` of `(P × F) × F` onto an open subset of `P × E` that is `C^ℓ` with
  `C^ℓ` inverse, the parametric adapted extension
  `TauCeti.parametricAdaptedNormalExtension` of `ι` and `J` read in the extended charts.

This is McDuff–Salamon Exercise B.4.10 with parameters
(`TauCeti.IsTotallyRealEmbedding.exists_parametricAdaptedChart`). Only `J s₀` needs `ι` to be
totally real: total reality is an open condition, and the inverse function theorem for the
parametric extension (`TauCeti.exists_parametricAdaptedChart`) gives it for `s` near `s₀`. The
chart `ψ s` is the slice of `e` at `s` (`OpenPartialHomeomorph.slice`), restricted by the
shrinking step of `TauCeti.exists_isAdaptedChart_of_coe_eq_adaptedNormalExtension`; the open set
cutting the sources is chosen once for all parameters near `s₀`, using that `ι` is an embedding.

The consumer in view is the boundary regularity of pseudoholomorphic maps for a structure
depending on the domain point, with the parameter the boundary coordinate.

## Main declarations

* `TauCeti.IsTotallyRealEmbedding.exists_parametricAdaptedChart`: the family of adapted charts.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Exercise B.4.10.
-/

public section

open Set Filter Manifold
open scoped Topology Manifold ContDiff

namespace TauCeti

section Neighbourhoods

variable {E H M F H' N P : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- Let `ι : N → M` be inducing, write `χ` and `φ` for the preferred extended charts at `ι x₀`
and `x₀`, and let `c` be a partial homeomorphism with `((s₀, φ x₀), 0) ∈ c.source` and `T` an
open set containing `(s₀, χ (ι x₀))`. Then there are an open `S' ⊆ S` containing `s₀` and open
sets `O ⊆ O₁` of `M` containing `ι x₀`, with `O` in the source of `χ`, such that
`(s, χ x) ∈ T` for `s ∈ S'` and `x ∈ O`, and such that `ι z ∈ O₁` implies `z ∈ φ.source` and
`((s, φ z), 0) ∈ c.source` for every `s ∈ S'`. -/
theorem _root_.Topology.IsInducing.exists_isOpen_nhds_mapsTo_extChartAt_mem_source {ι : N → M}
    (hι : Topology.IsInducing ι)
    {x₀ : N} {s₀ : P} {S : Set P} (hS : IsOpen S) (hs₀ : s₀ ∈ S)
    {c : OpenPartialHomeomorph ((P × F) × F) (P × E)}
    (hc : ((s₀, extChartAt I' x₀ x₀), 0) ∈ c.source)
    {T : Set (P × E)} (hT : IsOpen T) (hxT : (s₀, extChartAt I (ι x₀) (ι x₀)) ∈ T) :
    ∃ (S' : Set P) (O O₁ : Set M), IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧
      IsOpen O ∧ ι x₀ ∈ O ∧ O ⊆ (extChartAt I (ι x₀)).source ∧
      IsOpen O₁ ∧ ι x₀ ∈ O₁ ∧ O ⊆ O₁ ∧
      MapsTo (Prod.map id (extChartAt I (ι x₀))) (S' ×ˢ O) T ∧
      ∀ s ∈ S', ∀ x, ι x ∈ O₁ →
        x ∈ (extChartAt I' x₀).source ∧ ((s, extChartAt I' x₀ x), 0) ∈ c.source := by
  let χ := extChartAt I (ι x₀)
  let φ := extChartAt I' x₀
  obtain ⟨S₁, V₁, hS₁, hV₁, hs₁, hV₁x, hSV₁⟩ := isOpen_prod_iff.1
    (c.open_source.preimage (by fun_prop : Continuous
      fun p : P × (F × F) ↦ ((p.1, p.2.1), p.2.2))) s₀ (φ x₀, 0) hc
  obtain ⟨S₂, V₂, hS₂, hV₂, hs₂, hV₂x, hSV₂⟩ := isOpen_prod_iff.1 hT s₀ (χ (ι x₀)) hxT
  obtain ⟨O₁, hO₁, hx₀O₁, hO₁V₁⟩ := hι.exists_isOpen_extChartAt_zero_mem hV₁ hV₁x
  let O := χ.source ∩ χ ⁻¹' V₂ ∩ O₁
  have hO : IsOpen O :=
    ((continuousOn_extChartAt (ι x₀)).isOpen_inter_preimage (isOpen_extChartAt_source _) hV₂).inter
      hO₁
  refine ⟨S ∩ S₁ ∩ S₂, O, O₁, (hS.inter hS₁).inter hS₂, ⟨⟨hs₀, hs₁⟩, hs₂⟩,
    fun _ hs ↦ hs.1.1, hO, ⟨⟨mem_extChartAt_source _, hV₂x⟩, hx₀O₁⟩, fun _ hx ↦ hx.1.1,
    hO₁, hx₀O₁, fun _ hx ↦ hx.2, ?_, ?_⟩
  · intro p hp
    exact hSV₂ (mk_mem_prod hp.1.2 hp.2.1.2)
  · intro s hs x hx
    exact ⟨(hO₁V₁ x hx).1, hSV₁ (mk_mem_prod hs.1.2 (hO₁V₁ x hx).2)⟩

end Neighbourhoods

variable {E H M F H' N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless] [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {ℓ : ℕ∞} {k : ℕ∞ω} {ι : N → M}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **One slice.** For a partial homeomorphism `e` whose underlying map is the parametric adapted
extension of `ι` and `J` read in the extended charts `φ` at `x₀` and `χ` at `ι x₀`, with `C^ℓ`
inverse and source over the domain of `ι` read in `φ`, and an open `O ∋ ι x₀` such that the
points `z` with `ι z ∈ O` have `((s, φ z), 0)` in the source of `e`, the slice of `e` at `s`
gives an adapted chart for `ι (N)` and `J s`. -/
theorem exists_isAdaptedChart_slice [IsManifold I' k N]
    {J : P → ContMDiffAlmostComplexStructure I ℓ M} {x₀ : N} {s : P}
    (hι : ContMDiff I' I k ι) (hℓ : 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    {e : OpenPartialHomeomorph ((P × F) × F) (P × E)}
    (he : ⇑e = parametricAdaptedNormalExtension (writtenInExtChartAt I' I x₀ ι)
      (fun q ↦ (J q.1).inChart (ι x₀) q.2))
    (hesc : ContDiffOn ℝ ℓ e.symm e.target)
    (heU : ∀ p ∈ e.source, p.1.2 ∈ (extChartAt I' x₀).target ∩
      (extChartAt I' x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I (ι x₀)).source))
    {O : Set M} (hO : IsOpen O) (hx₀O : ι x₀ ∈ O)
    (hOe : ∀ z, ι z ∈ O → z ∈ (extChartAt I' x₀).source ∧
      ((s, extChartAt I' x₀ z), 0) ∈ e.source) :
    ∃ ψ : OpenPartialHomeomorph M (F × F), IsAdaptedChart (J s) (range ι) ψ ∧
      (∀ x, ψ x = ((e.symm (s, extChartAt I (ι x₀) x)).1.2,
        (e.symm (s, extChartAt I (ι x₀) x)).2)) ∧
      (∀ x, x ∈ ψ.source ↔ x ∈ (extChartAt I (ι x₀)).source ∧
        (s, extChartAt I (ι x₀) x) ∈ e.target ∧ x ∈ O) ∧
      ∀ p ∈ ψ.target, ((s, p.1), p.2) ∈ e.source ∧
        ψ.symm p = (extChartAt I (ι x₀)).symm (e ((s, p.1), p.2)).2 := by
  have hfst (p : (P × F) × F) : (e p).1 = p.1.1 := by
    rw [he, parametricAdaptedNormalExtension_apply]
  -- Regroup the source as `P × (F × F)`, and slice at `s`.
  set e' := (Homeomorph.prodAssoc P F F).symm.transOpenPartialHomeomorph e
  have he' : ∀ q ∈ e'.source, (e' q).1 = q.1 := fun q _ ↦ by
    simpa [e', Homeomorph.prodAssoc] using hfst ((q.1, q.2.1), q.2.2)
  set es := e'.slice he' s
  have hes (p : F × F) : es p = (e ((s, p.1), p.2)).2 := by
    simp [es, e', Homeomorph.prodAssoc]
  have hess (w : E) : es.symm w = ((e.symm (s, w)).1.2, (e.symm (s, w)).2) := by
    simp [es, e', Homeomorph.prodAssoc]
  have hessrc (p : F × F) : p ∈ es.source ↔ ((s, p.1), p.2) ∈ e.source := by
    simp [es, e', Homeomorph.prodAssoc]
  have hestgt (w : E) : w ∈ es.target ↔ (s, w) ∈ e.target := by
    simp [es, e', Homeomorph.prodAssoc]
  have hesΦ : ⇑es = adaptedNormalExtension (writtenInExtChartAt I' I x₀ ι)
      ((J s).inChart (ι x₀)) := by
    funext p
    rw [hes, he, parametricAdaptedNormalExtension_apply]
  have hessc : ContDiffOn ℝ ℓ es.symm es.target := by
    have hc := hesc.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw ↦ (hestgt w).1 hw
    exact (((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).comp_contDiffOn hc).congr
      fun w _ ↦ hess w
  obtain ⟨ψ, hψcoe, hψsymm, hψsrc, hψtgt, -, -, hψ⟩ :=
    exists_isAdaptedChart_of_coe_eq_adaptedNormalExtension hι hℓ hk hesΦ hessc
      (fun p hp ↦ ⟨heU _ ((hessrc p).1 hp), mem_univ _⟩) hO hx₀O fun z hz ↦
        ⟨(hOe z hz).1, (hessrc _).2 (hOe z hz).2⟩
  exact ⟨ψ, hψ, fun x ↦ by rw [hψcoe, hess], fun x ↦ by rw [hψsrc, hestgt],
    fun p hp ↦ ⟨(hessrc p).1 ((hψtgt p).1 hp).1, by rw [hψsymm, hes]⟩⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- **One slice with a prescribed source.** In the setting of `exists_isAdaptedChart_slice`, if
`O ⊆ O₁` lies in the source of the extended chart `χ` at `ι x₀` and its points `x` have
`(s, χ x)` in the target of `e`, then the adapted chart given by the slice at `s` has `O` in its
source. -/
theorem exists_isAdaptedChart_slice_of_subset [IsManifold I' k N]
    {J : P → ContMDiffAlmostComplexStructure I ℓ M} {x₀ : N} {s : P}
    (hι : ContMDiff I' I k ι) (hℓ : 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k)
    {e : OpenPartialHomeomorph ((P × F) × F) (P × E)}
    (he : ⇑e = parametricAdaptedNormalExtension (writtenInExtChartAt I' I x₀ ι)
      (fun q ↦ (J q.1).inChart (ι x₀) q.2))
    (hesc : ContDiffOn ℝ ℓ e.symm e.target)
    (heU : ∀ p ∈ e.source, p.1.2 ∈ (extChartAt I' x₀).target ∩
      (extChartAt I' x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I (ι x₀)).source))
    {O₁ : Set M} (hO₁ : IsOpen O₁) (hx₀O₁ : ι x₀ ∈ O₁)
    (hO₁e : ∀ z, ι z ∈ O₁ → z ∈ (extChartAt I' x₀).source ∧
      ((s, extChartAt I' x₀ z), 0) ∈ e.source)
    {O : Set M} (hOχ : O ⊆ (extChartAt I (ι x₀)).source) (hOO₁ : O ⊆ O₁)
    (hOT : ∀ x ∈ O, (s, extChartAt I (ι x₀) x) ∈ e.target) :
    ∃ ψ : OpenPartialHomeomorph M (F × F), IsAdaptedChart (J s) (range ι) ψ ∧ O ⊆ ψ.source ∧
      (∀ x, ψ x = ((e.symm (s, extChartAt I (ι x₀) x)).1.2,
        (e.symm (s, extChartAt I (ι x₀) x)).2)) ∧
      ∀ p ∈ ψ.target, ((s, p.1), p.2) ∈ e.source ∧
        ψ.symm p = (extChartAt I (ι x₀)).symm (e ((s, p.1), p.2)).2 := by
  obtain ⟨ψ, hA, hRead, hSrc, hInv⟩ :=
    exists_isAdaptedChart_slice hι hℓ hk he hesc heU hO₁ hx₀O₁ hO₁e
  exact ⟨ψ, hA, fun x hx ↦ (hSrc x).2 ⟨hOχ hx, hOT x hx, hOO₁ hx⟩, hRead, hInv⟩

/-- **Adapted charts depending on a parameter.** Let `J s`, for `s` in an open set `S` of a
complete normed space `P`, be `C^ℓ` almost complex structures on `M` which, read in the extended
chart `χ` at `ι x₀`, are jointly `C^ℓ` in `(s, v)`, and let `ι` be a `C^k` totally real embedding
for `J s₀`, `s₀ ∈ S`, with `1 ≤ ℓ` and `ℓ + 1 ≤ k`. Then there are an open `S' ∋ s₀` inside `S`,
an open `O ∋ ι x₀` of `M`, a partial homeomorphism `e` of `(P × F) × F` into `P × E` which is the
parametric adapted extension of `ι` and `J` read in the extended charts at `x₀` and `ι x₀`, `C^ℓ`
with `C^ℓ` inverse, and for every `s ∈ S'` an adapted chart `ψ s` for `ι (N)` and `J s`
(`TauCeti.IsAdaptedChart`) whose source contains `O`, given by the slice of `e⁻¹` at `s` read
after `χ`, with inverse `χ⁻¹` after the slice of `e`. -/
theorem IsTotallyRealEmbedding.exists_parametricAdaptedChart [CompleteSpace P]
    [IsManifold I' k N] {J : P → ContMDiffAlmostComplexStructure I ℓ M} {S : Set P} {s₀ : P}
    {x₀ : N} (h : IsTotallyRealEmbedding I' I k (J s₀).almostComplexStructureAt ι)
    (hℓ : 1 ≤ ℓ) (hk : (ℓ : ℕ∞ω) + 1 ≤ k) (hS : IsOpen S) (hs₀ : s₀ ∈ S)
    (hJ : ContDiffOn ℝ ℓ (fun q : P × E ↦ (J q.1).inChart (ι x₀) q.2)
      (S ×ˢ (extChartAt I (ι x₀)).target)) :
    ∃ (S' : Set P) (O : Set M) (e : OpenPartialHomeomorph ((P × F) × F) (P × E))
      (ψ : P → OpenPartialHomeomorph M (F × F)),
      IsOpen S' ∧ s₀ ∈ S' ∧ S' ⊆ S ∧ IsOpen O ∧ ι x₀ ∈ O ∧
      ⇑e = parametricAdaptedNormalExtension (writtenInExtChartAt I' I x₀ ι)
        (fun q ↦ (J q.1).inChart (ι x₀) q.2) ∧
      e.target ⊆ S ×ˢ (extChartAt I (ι x₀)).target ∧
      ContDiffOn ℝ ℓ e e.source ∧ ContDiffOn ℝ ℓ e.symm e.target ∧
      ∀ s ∈ S', IsAdaptedChart (J s) (range ι) (ψ s) ∧ O ⊆ (ψ s).source ∧
        (∀ x ∈ O, (s, extChartAt I (ι x₀) x) ∈ e.target) ∧
        (∀ x, ψ s x = ((e.symm (s, extChartAt I (ι x₀) x)).1.2,
          (e.symm (s, extChartAt I (ι x₀) x)).2)) ∧
        ∀ p ∈ (ψ s).target, ((s, p.1), p.2) ∈ e.source ∧
          (ψ s).symm p = (extChartAt I (ι x₀)).symm (e ((s, p.1), p.2)).2 := by
  have : IsManifold I' ((ℓ : ℕ∞ω) + 1) N := IsManifold.of_le hk
  have : IsManifold I ((ℓ : ℕ∞ω) + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hℓ' : (1 : ℕ∞ω) ≤ ℓ := by exact_mod_cast hℓ
  have hι : ContMDiff I' I ((ℓ : ℕ∞ω) + 1) ι := h.isSmoothEmbedding.contMDiff.of_le hk
  have hιd : MDifferentiableAt I' I ι x₀ := (hι x₀).mdifferentiableAt (by simp)
  set χ := extChartAt I (ι x₀)
  set φ := extChartAt I' x₀
  set γ := writtenInExtChartAt I' I x₀ ι
  obtain ⟨hU, hx₀U, hγ, hγΩ⟩ := isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt hι x₀
  -- The parametric adapted extension inverts near `((s₀, φ x₀), 0)`.
  obtain ⟨e, he, he₀, heU, heΩ, hec, hesc⟩ :=
    TauCeti.exists_parametricAdaptedChart hS hU (hS.prod (isOpen_extChartAt_target (ι x₀))) hs₀
      hx₀U hℓ' hγ hJ (fun s hs x hx ↦ ⟨hs, hγΩ hx⟩)
      ((J s₀).inChart_inChart (ι x₀) (hγΩ hx₀U))
      (h.isMaximalTotallyRealMap.fderiv_writtenInExtChartAt_injective h.two_mul_finrank hιd)
      (h.isMaximalTotallyRealMap.isMaximalTotallyReal_range_fderiv_writtenInExtChartAt hιd)
  have he₀t : e ((s₀, φ x₀), 0) = (s₀, χ (ι x₀)) := by
    rw [he, parametricAdaptedNormalExtension_apply, adaptedNormalExtension_zero]
    exact Prod.ext rfl (writtenInExtChartAt_apply_extChartAt (mem_extChartAt_source x₀))
  obtain ⟨S', O, O₁, hS', hs₀S', hS'S, hO, hx₀O, hOχ, hO₁, hx₀O₁, hOO₁, hOT, hO₁e⟩ :=
    h.isSmoothEmbedding.isEmbedding.isInducing.exists_isOpen_nhds_mapsTo_extChartAt_mem_source
      hS hs₀ he₀ e.open_target (he₀t ▸ e.map_source he₀)
  -- For each parameter in `S'`, the slice of `e` gives an adapted chart.
  have key := fun s (hs : s ∈ S') ↦ exists_isAdaptedChart_slice_of_subset (J := J)
    h.isSmoothEmbedding.contMDiff hℓ hk he hesc (fun p hp ↦ (heU hp).1.2) hO₁ hx₀O₁ (hO₁e s hs)
    hOχ hOO₁ fun x hx ↦ hOT (mk_mem_prod hs hx)
  have : Nonempty (OpenPartialHomeomorph M (F × F)) := ⟨(key s₀ hs₀S').choose⟩
  choose! ψ hψ hψO hψcoe hψtgt using key
  exact ⟨S', O, e, ψ, hS', hs₀S', hS'S, hO, hx₀O, he, heΩ, hec, hesc, fun s hs ↦
    ⟨hψ s hs, hψO s hs, fun x hx ↦ hOT (mk_mem_prod hs hx), hψcoe s hs, hψtgt s hs⟩⟩

end TauCeti
