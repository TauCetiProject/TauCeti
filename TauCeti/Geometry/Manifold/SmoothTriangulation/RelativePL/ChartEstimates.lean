/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Geometry.Manifold.SmoothTriangulation.Lipschitz.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Lipschitz
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Edgewise.Homeomorph
public import TauCeti.Geometry.Manifold.SmoothTriangulation.RelativePL.ChartCutoff

/-!
# Ambient Lipschitz error of rectification
-/

section

public section

noncomputable section

open Set Function
open scoped NNReal

namespace TauCeti

variable {X E V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An error small in both norm and Lipschitz constant remains small after smooth postcomposition.
The mixed argument stays in the convex chart domain if the chart error is smaller than its
buffer. -/
theorem lipschitzOnWith_comp_sub_of_chart_error
    {a b : X → E} {e : E → V} {D : Set X} {S : Set E}
    {A B C L η : ℝ≥0} (hS : Convex ℝ S)
    (he : ∀ z ∈ S, DifferentiableAt ℝ e z)
    (hC : ∀ z ∈ S, ‖fderiv ℝ e z‖ ≤ C)
    (hL : LipschitzOnWith L (fderiv ℝ e) S)
    (ha : LipschitzOnWith A a D) (hb : LipschitzOnWith B (b - a) D)
    (hη : ∀ x ∈ D, ‖b x - a x‖ ≤ η)
    (haS : MapsTo a D S) (hbS : MapsTo b D S)
    (hbuf : ∀ x ∈ D, ∀ y ∈ D, a x + (b y - a y) ∈ S) :
    LipschitzOnWith (C * B + L * η * A) (e ∘ b - e ∘ a) D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hL' (p : E) (hp : p ∈ S) (q : E) (hq : q ∈ S) :
      ‖fderiv ℝ e p - fderiv ℝ e q‖ ≤ (L : ℝ) * ‖p - q‖ := by
    simpa only [dist_eq_norm] using hL.dist_le_mul p hp q hq
  have h := hS.norm_image_sub_sub_sub_le_of_norm_fderiv_le he hC hL' (haS hx) (haS hy)
    (show a x + (b x - a x) ∈ S by simpa only [add_sub_cancel] using hbS hx)
    (hbuf x hx y hy)
    (show a y + (b y - a y) ∈ S by simpa only [add_sub_cancel] using hbS hy)
  simp only [add_sub_cancel] at h
  have hbase : ‖a x - a y‖ ≤ (A : ℝ) * dist x y := by
    simpa only [dist_eq_norm (a x) (a y)] using ha.dist_le_mul x hx y hy
  have herror : ‖(b x - a x) - (b y - a y)‖ ≤ (B : ℝ) * dist x y := by
    simpa only [Pi.sub_apply, dist_eq_norm] using hb.dist_le_mul x hx y hy
  rw [dist_eq_norm]
  simp only [Pi.sub_apply, comp_apply, NNReal.coe_add, NNReal.coe_mul]
  refine h.trans ?_
  calc
    _ ≤ (C : ℝ) * ((B : ℝ) * dist x y) + ((L : ℝ) * η) * ((A : ℝ) * dist x y) := by
      gcongr
      exact hη y hy
    _ = _ := by ring

omit [NormedSpace ℝ V] in
/-- If all sufficiently near pairs touching an error's support lie in a region of Lipschitz
control, a small sup norm controls the remaining pairs. -/
theorem lipschitzWith_of_support_buffer {u : X → V} {D : Set X} {r : ℝ} {K : ℝ≥0}
    (hnear : ∀ x, u x ≠ 0 → ∀ y, dist x y < r → x ∈ D ∧ y ∈ D)
    (hD : LipschitzOnWith K u D) (hsmall : ∀ x, ‖u x‖ ≤ (K : ℝ) * r / 2) :
    LipschitzWith K u := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hxy : dist x y < r
  · by_cases hx : u x = 0
    · by_cases hy : u y = 0
      · simpa only [hx, hy, dist_self] using mul_nonneg K.coe_nonneg (dist_nonneg (x := x) (y := y))
      · have hyx := hnear y hy x ((dist_comm y x).trans_lt hxy)
        exact hD.dist_le_mul x hyx.2 y hyx.1
    · have hDx := hnear x hx y hxy
      exact hD.dist_le_mul x hDx.1 y hDx.2
  · rw [dist_eq_norm]
    calc
      _ ≤ ‖u x‖ + ‖u y‖ := norm_sub_le _ _
      _ ≤ (K : ℝ) * r / 2 + (K : ℝ) * r / 2 := add_le_add (hsmall x) (hsmall y)
      _ = (K : ℝ) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_gt hxy) K.coe_nonneg

end TauCeti

end

end

end

section

public section

open Set Function
open scoped ContDiff NNReal

namespace TauCeti

private theorem lipschitzWith_of_global_fderiv_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} {B : ℝ≥0} (hu : Differentiable ℝ u) (hB : ∀ z, ‖fderiv ℝ u z‖ ≤ B) :
    LipschitzWith B u := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hu z) (fun z _ => hB z)
    (mem_univ y) (mem_univ x)

variable {X E V : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [PseudoMetricSpace X] in
/-- A compactly supported C² map and its first derivative have global Lipschitz bounds. -/
theorem exists_ambient_derivative_bounds {R : E → V} (hR : ContDiff ℝ 2 R)
    (hc : HasCompactSupport R) :
    ∃ C L : ℝ≥0, (∀ z, ‖fderiv ℝ R z‖ ≤ C) ∧ LipschitzWith C R ∧
      LipschitzWith L (fderiv ℝ R) := by
  have hd₁ : ContDiff ℝ 1 (fderiv ℝ R) := hR.fderiv_right (m := 1) (by norm_num)
  have hc₁ := hc.fderiv ℝ
  obtain ⟨C, hC⟩ := hd₁.continuous.bounded_above_of_compact_support hc₁
  obtain ⟨L, hL⟩ :=
    (hd₁.continuous_fderiv one_ne_zero).bounded_above_of_compact_support (hc₁.fderiv ℝ)
  have h₁ z := (hC z).trans (Real.le_coe_toNNReal C)
  have h₂ z := (hL z).trans (Real.le_coe_toNNReal L)
  exact ⟨C.toNNReal, L.toNNReal, h₁,
    lipschitzWith_of_global_fderiv_bound (hR.differentiable (by norm_num)) h₁,
    lipschitzWith_of_global_fderiv_bound (hd₁.differentiable one_ne_zero) h₂⟩

/-- For fixed base map and compactly supported smooth postcomposition, a single positive
tolerance on the chart error ensures the desired uniform and Lipschitz bounds after
postcomposition. All Lipschitz bounds refer to the same metric on the source. -/
theorem exists_ambient_error_tolerance {R : E → V} (hR : ContDiff ℝ 2 R) (hc : HasCompactSupport R)
    {a : X → E} {A ε : ℝ≥0} (ha : LipschitzWith A a) (hε : 0 < ε) :
    ∃ η : ℝ≥0, 0 < η ∧ ∀ b : X → E, (∀ x, ‖b x - a x‖ ≤ η) →
      LipschitzWith η (b - a) →
      (∀ x, ‖R (b x) - R (a x)‖ < ε) ∧ LipschitzWith ε (R ∘ b - R ∘ a) := by
  obtain ⟨C, L, hC, hCR, hDL⟩ := exists_ambient_derivative_bounds hR hc
  let η := ε / (C + L * A + 1)
  have hden : 0 < C + L * A + 1 := by positivity
  have hsum : C * η + L * η * A < ε := by
    calc
      _ = (C + L * A) * η := by ring
      _ < (C + L * A + 1) * η :=
        mul_lt_mul_of_pos_right (lt_add_of_pos_right _ zero_lt_one) (div_pos hε hden)
      _ = ε := by rw [mul_comm]; exact div_mul_cancel₀ ε hden.ne'
  refine ⟨η, div_pos hε hden, fun b hη hb => ⟨fun x => ?_, ?_⟩⟩
  · have hnorm : ‖R (b x) - R (a x)‖ ≤ (C : ℝ) * ‖b x - a x‖ := by
      simpa only [dist_eq_norm] using hCR.dist_le_mul (b x) (a x)
    have hCη : C * η < ε := (le_add_of_nonneg_right (zero_le : 0 ≤ L * η * A)).trans_lt hsum
    exact (hnorm.trans (mul_le_mul_of_nonneg_left (hη x) C.coe_nonneg)).trans_lt
      (by exact_mod_cast hCη)
  · have h := lipschitzOnWith_comp_sub_of_chart_error (D := (univ : Set X))
      (S := (univ : Set E)) convex_univ
      (fun z _ => hR.differentiable (by norm_num) z) (fun z _ => hC z) hDL.lipschitzOnWith
      ha.lipschitzOnWith hb.lipschitzOnWith (fun x _ => hη x) (mapsTo_univ _ _) (mapsTo_univ _ _)
      (fun _ _ _ _ => mem_univ _)
    exact (show LipschitzWith _ (R ∘ b - R ∘ a) from lipschitzOnWith_univ.mp h).weaken hsum.le

end TauCeti

end

end

section

public section

open Set Filter Function AbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff NNReal

namespace TauCeti

variable {ι E V : Type*} [Fintype ι] [LinearOrder ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {K : AbstractSimplicialComplex ι}

/-- After compactly supported smooth postcomposition, the cutoff secant error can be made
arbitrarily small in norm and Lipschitz constant in the original coordinates. -/
theorem eventually_norm_ambient_cutoff_secant_error_le {a : Realization K → E}
    {θ : Realization K → ℝ} (ha : Continuous a)
    (ha₁ : ∀ σ : Face K, ∃ F : (σ.val → ℝ) → E,
      (∀ x : StandardSimplex σ.val, F (fun v => x.val v) = a (faceInclusion K σ x)) ∧
        ContDiffOn ℝ 1 F (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights))
    (hθ₁ : ∀ σ : Face K, ∃ F : (σ.val → ℝ) → ℝ,
      (∀ x : StandardSimplex σ.val, F (fun v => x.val v) = θ (faceInclusion K σ x)) ∧
        ContDiffOn ℝ 1 F (range fun t : Convexity.StdSimplex ℝ σ.val => ⇑t.weights))
    (hθ : ∀ x, θ x ∈ Icc 0 1) {R : E → V} (hR : ContDiff ℝ 2 R) (hRc : HasCompactSupport R)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ k in atTop, let π := edgewiseSubdivisionRealizationMap K k
      let u := fun x => R (AffineMap.lineMap (a (π x))
        ((K.edgewiseSubdivision k).secantMap (a ∘ π) x) (θ (π x))) - R (a (π x))
      (∀ x, ‖u x‖ < ε) ∧ ∀ x y, ‖u x - u y‖ ≤ (ε : ℝ) *
        ‖((π x).val : ι → ℝ) - (π y).val‖ := by
  let e := K.realizationHomeomorphRange (toFinite K.faces)
  let a₀ := a ∘ e.symm
  obtain ⟨A, hA⟩ := exists_norm_sub_le_mul_norm_sub_of_contDiffOn ha₁
  have ha₀ : LipschitzWith A.toNNReal a₀ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm_realizationHomeomorphRange_symm _ (toFinite K.faces)]
    exact (hA (e.symm x) (e.symm y)).trans
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal A) (norm_nonneg _))
  obtain ⟨η, hη, hpost⟩ := exists_ambient_error_tolerance hR hRc ha₀ hε
  have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
  filter_upwards [eventually_ne_atTop (0 : ℕ),
    ha.eventually_norm_secantMap_sub_lt_edgewiseSubdivision (toFinite K.faces) hη',
    eventually_norm_lineMap_secantMap_sub_sub_le_edgewiseSubdivision ha₁ hθ₁ hη']
    with k hk hclose hlip
  let π := edgewiseSubdivisionRealizationMap K k
  let q := (edgewiseSubdivisionRealizationHomeomorph K hk).trans e
  have hq (x) : e.symm (q x) = π x := by
    simp [q, π, edgewiseSubdivisionRealizationHomeomorph_apply]
  let d (x : Realization (K.edgewiseSubdivision k)) :=
    AffineMap.lineMap (a (π x)) ((K.edgewiseSubdivision k).secantMap (a ∘ π) x) (θ (π x))
  let b := d ∘ q.symm
  have hbase (x) : a₀ (q x) = a (π x) := congrArg a (hq x)
  have hdiff (x) : (b - a₀) (q x) = d x - a (π x) := by simp [b, hbase]
  have hdist (x y) : dist (q x) (q y) = ‖((π x).val : ι → ℝ) - (π y).val‖ := by
    rw [dist_eq_norm_realizationHomeomorphRange_symm _ (toFinite K.faces), hq, hq]
  obtain ⟨hnorm, hLip⟩ := hpost b (by
    intro z
    obtain ⟨x, rfl⟩ := q.surjective z
    rw [← Pi.sub_apply, hdiff]
    dsimp only [d]
    rw [← vsub_eq_sub, AffineMap.lineMap_vsub_left, vsub_eq_sub, norm_smul,
      Real.norm_of_nonneg (hθ (π x)).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hθ (π x)).2).trans (hclose x).le) (by
    apply LipschitzWith.of_dist_le_mul
    intro z w
    obtain ⟨x, rfl⟩ := q.surjective z
    obtain ⟨y, rfl⟩ := q.surjective w
    rw [dist_eq_norm, hdiff, hdiff, hdist]
    exact hlip x y)
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · simpa only [b, comp_apply, Homeomorph.symm_apply_apply, hbase] using hnorm (q x)
  · simpa only [Pi.sub_apply, comp_apply, dist_eq_norm (R _ - R _), b,
      Homeomorph.symm_apply_apply, hbase, hdist] using hLip.dist_le_mul (q x) (q y)

end TauCeti

end

end

section

public section

open Set Filter Function AbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {ι E H M V : Type*} [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : AbstractSimplicialComplex ι} {f : Realization K → M} {x₀ : M}

/-- Smooth representatives defining the ambient error of a chart patch. -/
structure AmbientChartData (I : ModelWithCorners ℝ E H) (n : WithTop ℕ∞)
    (f : Realization K → M) (x₀ : M) (B U : Set E) (θ : E → ℝ) (e : M → V) where
  /-- A global smooth representative of the chart coordinates on the image of the chart
    complex. -/
  coordinates : M → E
  /-- A global smooth representative of the cutoff `θ` read in the chart over `B`, vanishing off
    that part of the chart source. -/
  cutoff : M → ℝ
  /-- A compactly supported smooth representative of `e` read through the inverse chart on `U`. -/
  inverse : E → V
  smooth_coordinates : ContMDiff I 𝓘(ℝ, E) n coordinates
  smooth_cutoff : ContMDiff I 𝓘(ℝ) n cutoff
  cutoff_unit : ∀ x, cutoff x ∈ Icc 0 1
  smooth_inverse : ContDiff ℝ 2 inverse
  compact_inverse : HasCompactSupport inverse
  eq_coordinates : EqOn coordinates (extChartAt I x₀) (range (f ∘ (chartMap I f x₀).realizationMap))
  eq_cutoff : EqOn cutoff (θ ∘ extChartAt I x₀) ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B)
  eq_cutoff_zero : EqOn cutoff (fun _ => 0) ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' B)ᶜ
  eq_inverse : EqOn inverse (e ∘ (extChartAt I x₀).symm) U

variable [Fintype ι]

/-- At every sufficiently fine depth, the actual chart patch has both ambient error bounds.
The bound applies to any native rectification with the given active and stationary formulas,
so it applies at a common depth chosen for two parametrizations. -/
theorem IsStarMImmersion.eventually_ambient_error_le_for_rectification {n : WithTop ℕ∞}
    (hf : IsStarMImmersion I n f) (hn : 1 ≤ n) {B U : Set E} (hBU : B ⊆ U)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    {θ : E → ℝ} {e : M → V} (d : AmbientChartData I n f x₀ B U θ e) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ k in atTop, let φ := extChartAt I x₀; let π := edgewiseSubdivisionRealizationMap K k
      ∀ G : Realization (K.edgewiseSubdivision k) → M,
        (∀ x, f (π x) ∈ φ.source ∩ φ ⁻¹' B →
          let w := AffineMap.lineMap (φ (f (π x)))
            ((K.edgewiseSubdivision k).secantMap (φ ∘ f ∘ π) x) (θ (φ (f (π x))))
          w ∈ U ∧ G x = φ.symm w) →
        (∀ x, f (π x) ∉ φ.source ∩ φ ⁻¹' B → G x = f (π x)) →
        let u := fun x => e (G x) - e (f (π x))
        (∀ x, ‖u x‖ < ε) ∧ ∀ x y, ‖u x - u y‖ ≤ (ε : ℝ) *
          ‖((π x).val : ι → ℝ) - (π y).val‖ := by
  filter_upwards [eventually_norm_ambient_cutoff_secant_error_le
    (d.smooth_coordinates.continuous.comp hf.continuous)
    (hf.exists_contDiffOn_face_postcomp hn d.smooth_coordinates)
    (hf.exists_contDiffOn_face_postcomp hn d.smooth_cutoff)
    (fun x => d.cutoff_unit (f x)) d.smooth_inverse d.compact_inverse hε] with k hk
  dsimp only at hk ⊢
  intro G hG hG₀
  have hu := ambient_error_eq_cutoff_secant_error hBU hfine d.eq_coordinates d.eq_cutoff
    d.eq_cutoff_zero d.eq_inverse hG hG₀
  exact ⟨fun x => by rw [hu x]; exact hk.1 x, fun x y => by rw [hu x, hu y]; exact hk.2 x y⟩

end TauCeti

end

end

section

public section

noncomputable section

open Set Function Filter Metric AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.SetLike
open scoped ContDiff Manifold NNReal

namespace TauCeti

variable {α ι κ : Type*} [LinearOrder α] [LinearOrder ι] [LinearOrder κ] [Fintype ι] [Fintype κ]
  {B : AbstractSimplicialComplex α} {K : AbstractSimplicialComplex ι}
  {L : AbstractSimplicialComplex κ} {i : α ↪o ι} {j : α ↪o κ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {n : WithTop ℕ∞} [IsManifold I n M] {f : Realization K → M} {g : Realization L → M}

/-- Two injective parametrizations that agree on an ordered common subcomplex admit simultaneous
local rectifications. On each source the closed simplices meeting the chart core are affine in
chart coordinates, and the two parametrizations still agree pointwise on the refined common
subcomplex. -/
theorem eventually_exists_synchronized_manifold_rectifications
    (hi : B.toPreAbstractSimplicialComplex.map i ≤ K.toPreAbstractSimplicialComplex)
    (hj : B.toPreAbstractSimplicialComplex.map j ≤ L.toPreAbstractSimplicialComplex)
    (hmatch : ∀ x : Realization B,
      f ((SimplicialMap.ofMapLE i hi).realizationMap x) =
        g ((SimplicialMap.ofMapLE j hj).realizationMap x))
    (hf : IsStarMImmersion I n f) (hg : IsStarMImmersion I n g) (hn : 1 ≤ n)
    (hfi : Injective f) (hgi : Injective g) {x₀ : M} {A U : Set E}
    {δ r : ℝ} (hδ : 0 < δ) (hδU : cthickening δ A ⊆ U) (hr : 0 < r)
    {θ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ01 : MapsTo θ univ (Icc 0 1))
    (hθsup : Function.support θ ⊆ thickening (δ / 2) A)
    (hθone : EqOn θ (fun _ => 1) (cthickening r A))
    (hAU : A ⊆ U) (hUt : U ∩ range I ⊆ (extChartAt I x₀).target)
    (hfine : ∀ σ : Face K,
      (∃ z, f (faceInclusion K σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (f ∘ faceInclusion K σ) ⊆ (extChartAt I x₀).source)
    (hgine : ∀ σ : Face L,
      (∃ z, g (faceInclusion L σ z) ∈ (extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' U) →
      range (g ∘ faceInclusion L σ) ⊆ (extChartAt I x₀).source)
    {e : M → V} (df : AmbientChartData I n f x₀ (thickening (δ / 2) A) U θ e)
    (dg : AmbientChartData I n g x₀ (thickening (δ / 2) A) U θ e)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ (F : Realization (K.edgewiseSubdivision k) → M)
        (G : Realization (L.edgewiseSubdivision k) → M),
      let φ := extChartAt I x₀
      let π := edgewiseSubdivisionRealizationMap K k
      let π' := edgewiseSubdivisionRealizationMap L k
      let u := fun x => e (F x) - e (f (π x))
      let v := fun x => e (G x) - e (g (π' x))
      IsStarMImmersion I (min n ∞) F ∧ Injective F ∧
      IsStarMImmersion I (min n ∞) G ∧ Injective G ∧
      (∀ x, ‖u x‖ < ε) ∧
      (∀ x y, ‖u x - u y‖ ≤ (ε : ℝ) * ‖((π x).val : ι → ℝ) - (π y).val‖) ∧
      (∀ x, ‖v x‖ < ε) ∧
      (∀ x y, ‖v x - v y‖ ≤ (ε : ℝ) * ‖((π' x).val : κ → ℝ) - (π' y).val‖) ∧
      (∀ ρ : Face (K.edgewiseSubdivision k),
        (∃ z, F (faceInclusion _ ρ z) ∈ φ.source ∩ φ ⁻¹' A) →
        ∀ z : StandardSimplex ρ.val, F (faceInclusion _ ρ z) ∈ φ.source ∧
          φ (F (faceInclusion _ ρ z)) = ∑ a : ρ.val, z.val a • φ (F (vertex _ a))) ∧
      (∀ ρ : Face (L.edgewiseSubdivision k),
        (∃ z, G (faceInclusion _ ρ z) ∈ φ.source ∩ φ ⁻¹' A) →
        ∀ z : StandardSimplex ρ.val, G (faceInclusion _ ρ z) ∈ φ.source ∧
          φ (G (faceInclusion _ ρ z)) = ∑ a : ρ.val, z.val a • φ (G (vertex _ a))) ∧
      ∀ z : Realization (B.edgewiseSubdivision k),
        F ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le hi)).realizationMap z) =
          G ((SimplicialMap.ofMapLE _ (map_edgewiseSubdivision_le hj)).realizationMap z) := by
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have hBU : thickening (δ / 2) A ⊆ U :=
    (thickening_subset_cthickening _ _).trans ((cthickening_mono (half_le_self hδ.le) _).trans hδU)
  filter_upwards [hf.eventually_exists_manifold_rectification_of_cutoff hn hfi hδ hδU hr
    hθ hθ01 hθsup hθone hAU hUt hfine hε',
    hg.eventually_exists_manifold_rectification_of_cutoff hn hgi hδ hδU hr
      hθ hθ01 hθsup hθone hAU hUt hgine hε',
    hf.eventually_ambient_error_le_for_rectification hn hBU hfine df hε,
    hg.eventually_ambient_error_le_for_rectification hn hBU hgine dg hε]
    with k ⟨F, hF, hFi, _, _, hFaff, hFon, hFoff, _, _⟩
      ⟨G, hG, hGi, _, _, hGaff, hGon, hGoff, _, _⟩ hFE hGE
  obtain ⟨hFnorm, hFlip⟩ := hFE F hFon hFoff
  obtain ⟨hGnorm, hGlip⟩ := hGE G hGon hGoff
  refine ⟨F, G, hF, hFi, hG, hGi, hFnorm, hFlip, hGnorm, hGlip, hFaff, hGaff, ?_⟩
  refine eq_patch_of_eq_comp_realizationMap hi hj k hmatch (extChartAt I x₀)
    (extChartAt I x₀).symm θ ((extChartAt I x₀).source ∩ extChartAt I x₀ ⁻¹' thickening
      (δ / 2) A) ?_ ?_
  · intro x
    dsimp only
    split_ifs with hx
    · exact (hFon x hx).2
    · exact hFoff x hx
  · intro x
    dsimp only
    split_ifs with hx
    · exact (hGon x hx).2
    · exact hGoff x hx

end TauCeti

end

end

end
