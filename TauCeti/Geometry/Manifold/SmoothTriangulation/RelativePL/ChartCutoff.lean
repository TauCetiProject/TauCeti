/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Geometry.Manifold.SmoothTriangulation.ManifoldRectification
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Chart.Secant

/-!
# Simultaneous chart secants with cutoff
-/

section

public section

noncomputable section

open Set Function AbstractSimplicialComplex PreAbstractSimplicialComplex

namespace TauCeti

variable {α β γ E M : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
  [AddCommGroup E] [Module ℝ E] {B : AbstractSimplicialComplex α}
  {K : AbstractSimplicialComplex β} {L : AbstractSimplicialComplex γ}
  {e : α ↪o β} {e' : α ↪o γ}
  (he : B.toPreAbstractSimplicialComplex.map e ≤ K.toPreAbstractSimplicialComplex)
  (he' : B.toPreAbstractSimplicialComplex.map e' ≤ L.toPreAbstractSimplicialComplex)
  (k : ℕ) [DecidableEq (K.EdgewiseVertex k)] [DecidableEq (L.EdgewiseVertex k)]

/-- The edgewise subdivisions of two complexes agree on the common subcomplex if their
original parametrizations agree there and both apply the same secant patch. The cutoffs
are evaluated on the common image in the target, including at the vertices. -/
theorem eq_patch_of_eq_comp_realizationMap
    {f : Realization K → M} {g : Realization L → M}
    (h : ∀ x : Realization B,
      f ((SimplicialMap.ofMapLE e he).realizationMap x) =
        g ((SimplicialMap.ofMapLE e' he').realizationMap x))
    (chart : M → E) (invChart : E → M) (cutoff : E → ℝ) (U : Set M)
    {F : Realization (K.edgewiseSubdivision k) → M} {G : Realization (L.edgewiseSubdivision k) → M}
    (hF : ∀ x, let π := edgewiseSubdivisionRealizationMap K k
      letI : Decidable (f (π x) ∈ U) := Classical.propDecidable _
      F x = if f (π x) ∈ U then invChart (AffineMap.lineMap (chart (f (π x)))
        ((K.edgewiseSubdivision k).secantMap (chart ∘ f ∘ π) x) (cutoff (chart (f (π x)))))
        else f (π x))
    (hG : ∀ x, let π := edgewiseSubdivisionRealizationMap L k
      letI : Decidable (g (π x) ∈ U) := Classical.propDecidable _
      G x = if g (π x) ∈ U then invChart (AffineMap.lineMap (chart (g (π x)))
        ((L.edgewiseSubdivision k).secantMap (chart ∘ g ∘ π) x) (cutoff (chart (g (π x)))))
        else g (π x)) :
    ∀ x : Realization (B.edgewiseSubdivision k),
      F ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le he)).realizationMap x) =
        G ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le he')).realizationMap x) := by
  let i := SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) he)
  let j := SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le (k := k) he')
  let f₀ := f ∘ edgewiseSubdivisionRealizationMap K k
  let g₀ := g ∘ edgewiseSubdivisionRealizationMap L k
  have hm (x : Realization (B.edgewiseSubdivision k)) :
      f₀ (i.realizationMap x) = g₀ (j.realizationMap x) := by
    dsimp only [f₀, g₀, i, j, Function.comp_apply]
    rw [edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE,
      edgewiseSubdivisionRealizationMap_realizationMap_ofMapLE]
    exact h _
  intro x
  have hh := eq_piecewise_chart_secant_of_eq_comp_realizationMap i j hm chart invChart cutoff U x
  change F (i.realizationMap x) = G (j.realizationMap x)
  rw [hF, hG]
  exact hh

end TauCeti

end

end

end

section

public section

open Set Function AbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff Manifold

namespace TauCeti

variable {ι E H M V : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : AbstractSimplicialComplex ι} {f : Realization K → M} {x₀ : M}

omit [LinearOrder ι] in
/-- A manifold map smooth on each closed simplex has C¹ coordinate extensions after a
smooth Euclidean-valued postcomposition, whether or not that map is an immersion. -/
theorem IsStarMImmersion.exists_contDiffOn_face_postcomp {n : WithTop ℕ∞}
    (hf : IsStarMImmersion I n f) (hn : 1 ≤ n) {a : M → V} (ha : ContMDiff I 𝓘(ℝ, V) n a)
    (σ : Face K) : ∃ F : (σ.val → ℝ) → V,
    (∀ z : StandardSimplex σ.val, F (fun v => z.val v) = a (f (faceInclusion K σ z))) ∧
      ContDiffOn ℝ 1 F (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights) := by
  obtain ⟨F, hFf, hF, _⟩ := isSimplexImmersion_iff.mp (hf.isSimplexImmersion σ)
  exact ⟨a ∘ F, fun z => congrArg a (hFf z),
    (contMDiffOn_iff_contDiffOn.mp (ha.comp_contMDiffOn hF)).of_le hn⟩

open ChartRectification in
omit [NormedSpace ℝ V] in
/-- If the global chart and cutoff extensions agree where the patch is evaluated, the ambient
displacement of the actual chart rectification equals the postcomposed secant displacement. -/
theorem ambient_error_eq_cutoff_secant_error {B U : Set E} {k : ℕ}
    (hBU : B ⊆ U)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    {a : M → E} {χ : M → ℝ} {θ : E → ℝ} {e : M → V} {R : E → V}
    (ha : EqOn a (extChartAt I x₀) (range (f ∘ (chartMap I f x₀).realizationMap)))
    (hχ : EqOn χ (θ ∘ extChartAt I x₀) ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B))
    (hχ₀ : EqOn χ (fun _ => 0) ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B)ᶜ)
    (hR : EqOn R (e ∘ (extChartAt I x₀).symm) U) {G : Realization (K.edgewiseSubdivision k) → M}
    (hG : let φ := extChartAt I x₀; let π := edgewiseSubdivisionRealizationMap K k
      ∀ x, f (π x) ∈ φ.source ∩ φ ⁻¹' B →
        let w := AffineMap.lineMap (φ (f (π x)))
          ((K.edgewiseSubdivision k).secantMap (φ ∘ f ∘ π) x) (θ (φ (f (π x))))
        w ∈ U ∧ G x = φ.symm w)
    (hG₀ : let φ := extChartAt I x₀; let π := edgewiseSubdivisionRealizationMap K k
      ∀ x, f (π x) ∉ φ.source ∩ φ ⁻¹' B → G x = f (π x))
    (x : Realization (K.edgewiseSubdivision k)) :
    let π := edgewiseSubdivisionRealizationMap K k
    e (G x) - e (f (π x)) = R (AffineMap.lineMap (a (f (π x)))
      ((K.edgewiseSubdivision k).secantMap ((a ∘ f) ∘ π) x) (χ (f (π x)))) - R (a (f (π x))) := by
  let φ := extChartAt I x₀
  let π := edgewiseSubdivisionRealizationMap K k
  change e (G x) - e (f (π x)) = R (AffineMap.lineMap (a (f (π x))) _ _) - R (a (f (π x)))
  by_cases hx : f (π x) ∈ φ.source ∩ φ ⁻¹' B
  · have hxU : f (π x) ∈ φ.source ∩ φ ⁻¹' U := ⟨hx.1, hBU hx.2⟩
    obtain ⟨y, rfl⟩ := mem_range_of_mem_preimage hfine x hxU
    let j := (edgewiseChartMap I f x₀ k).realizationMap
    have hbase (z) : a (f (π (j z))) = φ (f (π (j z))) := by
      apply ha
      exact ⟨_, congrArg f
        (edgewiseSubdivisionRealizationMap_realizationMap_edgewiseChartMap z).symm⟩
    have hcomp : ((a ∘ f) ∘ π) ∘ j = (φ ∘ f ∘ π) ∘ j := funext hbase
    have hsec : (K.edgewiseSubdivision k).secantMap ((a ∘ f) ∘ π) (j y) =
        (K.edgewiseSubdivision k).secantMap (φ ∘ f ∘ π) (j y) := by
      simp only [j, secantMap_realizationMap]
      exact congrArg (fun F => ((chartComplex I f x₀).edgewiseSubdivision k).secantMap F y) hcomp
    obtain ⟨hwU, hGy⟩ := hG (j y) hx
    have hrw := hR hwU
    have hrbase := hR (hBU hx.2)
    simp only [comp_apply] at hrw hrbase
    rw [hGy, hbase y, hχ hx, hsec]
    exact congrArg₂ (· - ·) hrw.symm (hrbase.trans (congrArg e (φ.left_inv hx.1))).symm
  · rw [hG₀ x hx, hχ₀ hx, AffineMap.lineMap_apply_zero, sub_self, sub_self]

end TauCeti

end

end
