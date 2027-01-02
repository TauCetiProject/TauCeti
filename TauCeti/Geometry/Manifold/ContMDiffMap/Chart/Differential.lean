/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Evaluation
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Joint continuity of coordinate differentials

The first coordinate derivative varies continuously with the map and the chart point in the
weak Whitney topology. The derivative is taken within the extended chart target, including
boundary and corner points. This is the operator-valued form of joint chart-jet evaluation,
used when inverting the differential of a diffeomorphism. Consequently a condition on the map and
the point which holds exactly when the derivative in preferred charts lies in a fixed open set of
operators, such as nonvanishing or injectivity of the differential, is open
(`TauCeti.isOpen_setOf_of_forall_fderivWithin_mem_iff`). The proof of joint continuity specializes
`ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt` to order one and uses Mathlib's
`continuousMultilinearCurryFin1` to obtain a continuous linear operator.

First coordinate derivatives, as linear operators, and second coordinate derivatives, as bilinear
operators, converge uniformly on compact subsets of the chart target
(`TauCeti.tendstoUniformlyOn_fderivWithin_extChartAt`,
`TauCeti.tendstoUniformlyOn_fderivWithin_fderivWithin_extChartAt`). This is the form of `C²`
closeness used for the persistence of nondegenerate critical points. Quantitatively, on a compact
subset `K` of the chart target, the first and second coordinate derivatives of two vector-valued
maps differ at most by the compact chart derivative seminorms of order one and two on `K` of their
difference (`ContMDiffMap.norm_fderivWithin_sub_le_chartDerivativeSeminorm`,
`ContMDiffMap.norm_fderivWithin_fderivWithin_sub_le_chartDerivativeSeminorm`), so a ball for the
compact chart `C²` seminorm of `K`, as in the neighbourhoods of the strong Whitney topology,
controls both on `K`.

For `1 ≤ n` and a point `x` of `M`, taking the derivative at `x` of vector-valued `C^n` maps is
therefore a continuous linear map `h ↦ dh_x : C^n(M, F) →L T_x M →L F` for the weak Whitney topology
(`ContMDiffMap.mvfderivCLM`). For maps between normed spaces this says that `h ↦ fderiv 𝕜 h x` is
continuous (`ContMDiffMap.continuous_fderiv_manifoldWeakWhitney`). It holds on manifolds with
boundary or corners and in any regularity `n ≥ 1`, including the finite orders `C^k` on which the
Banach space structure of a compact manifold lives.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [LocallyCompactSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold J n N]

omit [LocallyCompactSpace E] [IsManifold I n M] in
/-- On the extended chart target, the first iterated derivative is the differential, read through
`continuousMultilinearCurryFin1`. -/
private theorem continuousMultilinearCurryFin1_iteratedFDerivWithin_extChartAt_target {x : M}
    (f : E → F) {w : E} (hw : w ∈ (extChartAt I x).target) :
    continuousMultilinearCurryFin1 𝕜 E F
        (iteratedFDerivWithin 𝕜 1 f (extChartAt I x).target w) =
      fderivWithin 𝕜 f (extChartAt I x).target w := by
  ext v
  exact iteratedFDerivWithin_one_apply ((uniqueDiffOn_extChartAt_target x) w hw) _

/-- Coordinate differentials vary continuously in the map and the chart point. -/
theorem tendsto_fderivWithin_extChartAt {f₀ : C^n⟮I, M; J, N⟯} {x : M} {y : N} {w₀ : E}
    (hn : 1 ≤ n) (hw₀ : w₀ ∈ (extChartAt I x).target)
    (hf₀ : f₀ ((extChartAt I x).symm w₀) ∈ (extChartAt J y).source) :
    Tendsto (fun p : C^n⟮I, M; J, N⟯ × E ↦
      fderivWithin 𝕜 (extChartAt J y ∘ p.1 ∘ (extChartAt I x).symm)
        (extChartAt I x).target p.2)
      (𝓝 f₀ ×ˢ 𝓝[(extChartAt I x).target] w₀)
      (𝓝 (fderivWithin 𝕜 (extChartAt J y ∘ f₀ ∘ (extChartAt I x).symm)
        (extChartAt I x).target w₀)) := by
  have h := (continuousMultilinearCurryFin1 𝕜 E F).continuous.continuousAt.tendsto.comp
    (ContMDiffMap.tendsto_iteratedFDerivWithin_extChartAt hw₀ hf₀ hn)
  rw [continuousMultilinearCurryFin1_iteratedFDerivWithin_extChartAt_target _ hw₀] at h
  apply h.congr'
  filter_upwards [prod_mem_prod (Filter.univ_mem : Set.univ ∈ 𝓝 f₀)
    self_mem_nhdsWithin] with p hp
  exact continuousMultilinearCurryFin1_iteratedFDerivWithin_extChartAt_target _ hp.2

/-- **Open conditions on the differential are open in the weak Whitney topology.** Let `U` be an
open set of operators and `P` a condition on a `C^n` map `g`, `1 ≤ n`, and a point `y`. If `P`
holds exactly when the derivative of `g` at `y` in preferred charts lies in `U`, for all preferred
charts around `y` and `g y`, then `P` is an open condition on the pair `(g, y)`. -/
theorem isOpen_setOf_of_forall_fderivWithin_mem_iff (hn : 1 ≤ n) {U : Set (E →L[𝕜] F)}
    (hU : IsOpen U) {P : C^n⟮I, M; J, N⟯ → M → Prop}
    (hP : ∀ (g : C^n⟮I, M; J, N⟯) {x y : M} {z : N}, y ∈ (extChartAt I x).source →
      g y ∈ (extChartAt J z).source →
      (fderivWithin 𝕜 (extChartAt J z ∘ g ∘ (extChartAt I x).symm) (range I)
        (extChartAt I x y) ∈ U ↔ P g y)) :
    IsOpen {p : C^n⟮I, M; J, N⟯ × M | P p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr fun ⟨f, x⟩ h ↦ ?_
  -- Use the same two charts for all nearby maps and points.
  have hφ : Tendsto (extChartAt I x) (𝓝 x) (𝓝[(extChartAt I x).target] (extChartAt I x x)) := by
    rw [Tendsto, map_extChartAt_nhds, nhdsWithin_extChartAt_target_eq]
  have hψ : f ((extChartAt I x).symm (extChartAt I x x)) ∈ (extChartAt J (f x)).source := by
    rw [extChartAt_to_inv]
    exact mem_extChartAt_source _
  have hd := tendsto_fderivWithin_extChartAt (f₀ := f) hn (mem_extChartAt_target x) hψ
  have hiff (g : C^n⟮I, M; J, N⟯) {y : M} (hy : y ∈ (extChartAt I x).source)
      (hgy : g y ∈ (extChartAt J (f x)).source) :
      fderivWithin 𝕜 (extChartAt J (f x) ∘ g ∘ (extChartAt I x).symm)
        (extChartAt I x).target (extChartAt I x y) ∈ U ↔ P g y := by
    rw [fderivWithin_congr_set (extChartAt_target_eventuallyEqSet' hy)]
    exact hP g hy hgy
  have hmem := hd.eventually (hU.mem_nhds
    ((hiff f (mem_extChartAt_source x) (mem_extChartAt_source (f x))).mpr h))
  have heval : Continuous (fun p : C^n⟮I, M; J, N⟯ × M ↦ p.1 p.2) :=
    ContMDiffMap.continuous_eval_manifoldWeakWhitney
  have ht := (continuousAt_fst (p := (f, x))).tendsto.prodMk (hφ.comp continuousAt_snd.tendsto)
  filter_upwards [ht.eventually hmem,
    continuousAt_snd (extChartAt_source_mem_nhds (I := I) x),
    heval.continuousAt (extChartAt_source_mem_nhds (I := J) (f x))] with ⟨g, y⟩ hg hy hgy
  exact (hiff g hy hgy).mp hg

omit [LocallyCompactSpace E] in
/-- On a compact subset of a source chart target which `f₀` maps into a target chart, the
coordinate differentials of maps near `f₀` converge uniformly to those of `f₀`. -/
theorem tendstoUniformlyOn_fderivWithin_extChartAt {f₀ : C^n⟮I, M; J, N⟯} {x : M} {y : N}
    {C : Set E} (hn : 1 ≤ n) (hC : IsCompact C) (hCx : C ⊆ (extChartAt I x).target)
    (hCy : ∀ w ∈ C, f₀ ((extChartAt I x).symm w) ∈ (extChartAt J y).source) :
    TendstoUniformlyOn (fun (f : C^n⟮I, M; J, N⟯) w ↦
        fderivWithin 𝕜 (extChartAt J y ∘ f ∘ (extChartAt I x).symm) (extChartAt I x).target w)
      (fun w ↦ fderivWithin 𝕜 (extChartAt J y ∘ f₀ ∘ (extChartAt I x).symm)
        (extChartAt I x).target w) (𝓝 f₀) C := by
  have hc (f : E → F) {w : E} (hw : w ∈ C) :=
    continuousMultilinearCurryFin1_iteratedFDerivWithin_extChartAt_target f (hCx hw)
  exact (((continuousMultilinearCurryFin1 𝕜 E F).isometry.uniformContinuous.comp_tendstoUniformlyOn
    (ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt hC hCx hCy hn)).congr
      (Eventually.of_forall fun _ _ hw ↦ hc _ hw)).congr_right fun _ hw ↦ hc _ hw

omit [LocallyCompactSpace E] in
/-- On a compact subset of a source chart target which `f₀` maps into a target chart, the second
coordinate derivatives of maps near `f₀` converge uniformly to those of `f₀`. -/
theorem tendstoUniformlyOn_fderivWithin_fderivWithin_extChartAt {f₀ : C^n⟮I, M; J, N⟯} {x : M}
    {y : N} {C : Set E} (hn : 2 ≤ n) (hC : IsCompact C) (hCx : C ⊆ (extChartAt I x).target)
    (hCy : ∀ w ∈ C, f₀ ((extChartAt I x).symm w) ∈ (extChartAt J y).source) :
    TendstoUniformlyOn (fun (f : C^n⟮I, M; J, N⟯) w ↦
        fderivWithin 𝕜 (fderivWithin 𝕜 (extChartAt J y ∘ f ∘ (extChartAt I x).symm)
          (extChartAt I x).target) (extChartAt I x).target w)
      (fun w ↦ fderivWithin 𝕜 (fderivWithin 𝕜 (extChartAt J y ∘ f₀ ∘ (extChartAt I x).symm)
        (extChartAt I x).target) (extChartAt I x).target w) (𝓝 f₀) C := by
  -- The second derivative is the order-two iterated derivative, curried twice.
  let c := (ContinuousLinearMap.compL 𝕜 E (E [×1]→L[𝕜] F) (E →L[𝕜] F)
      (continuousMultilinearCurryFin1 𝕜 E F).toContinuousLinearEquiv.toContinuousLinearMap).comp
    ((continuousMultilinearCurryLeftEquiv 𝕜 (fun _ : Fin 2 ↦ E) F).toContinuousLinearEquiv :
      (E [×2]→L[𝕜] F) →L[𝕜] E →L[𝕜] E [×1]→L[𝕜] F)
  have hc (f : E → F) {w : E} (hw : w ∈ (extChartAt I x).target) :
      c (iteratedFDerivWithin 𝕜 2 f (extChartAt I x).target w) =
        fderivWithin 𝕜 (fderivWithin 𝕜 f (extChartAt I x).target) (extChartAt I x).target w := by
    ext v v'
    rw [← iteratedFDerivWithin_two_apply' f (uniqueDiffOn_extChartAt_target x) hw v v']
    simp [c]
  exact ((c.uniformContinuous.comp_tendstoUniformlyOn
    (ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt hC hCx hCy hn)).congr
      (Eventually.of_forall fun f w hw ↦ hc _ (hCx hw))).congr_right fun w hw ↦ hc _ (hCx hw)

end TauCeti

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} [IsManifold I n M]

/-- The **derivative at `x`** of vector-valued `C^n` maps, `1 ≤ n`, as a continuous linear map for
the weak Whitney topology. -/
noncomputable def mvfderivCLM (hn : 1 ≤ n) (x : M) :
    C^n⟮I, M; 𝓘(𝕜, F), F⟯ →L[𝕜] TangentSpace I x →L[𝕜] F where
  toFun f := mvfderiv I f x
  map_add' f g := mvfderiv_add (f.contMDiff.mdifferentiableAt (zero_lt_one.trans_le hn).ne')
    (g.contMDiff.mdifferentiableAt (zero_lt_one.trans_le hn).ne')
  map_smul' c f := TauCeti.mvfderiv_const_smul_field f x c
  cont := by
    refine (continuous_congr fun f : C^n⟮I, M; 𝓘(𝕜, F), F⟯ ↦
      TauCeti.mvfderiv_eq_fderivWithin_extChartAt_target
        (f.contMDiff.mdifferentiableAt (zero_lt_one.trans_le hn).ne')).2
      (continuous_iff_continuousAt.2 fun f₀ ↦ ?_)
    -- The coordinate differentials converge uniformly on the compact set `{φ x}`.
    have h := (TauCeti.tendstoUniformlyOn_fderivWithin_extChartAt (J := 𝓘(𝕜, F)) (y := f₀ x)
      (f₀ := f₀) hn isCompact_singleton (singleton_subset_iff.2 (mem_extChartAt_target x))
      (fun _ _ ↦ by simp)).tendsto_at (mem_singleton _)
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    -- `ContinuousAt` is this limit, with `TangentSpace I x` read as the model space `E`.
    exact h

/-- The derivative at `x` of a `C^n` map. -/
@[simp]
theorem mvfderivCLM_apply (hn : 1 ≤ n) (x : M) (f : C^n⟮I, M; 𝓘(𝕜, F), F⟯) :
    mvfderivCLM hn x f = mvfderiv I f x :=
  (rfl)

/-- For `1 ≤ n` and a fixed point `x`, the map `f ↦ fderiv 𝕜 f x` on the `C^n` maps between normed
spaces is continuous, from the weak Whitney topology to the operator norm. -/
theorem continuous_fderiv_manifoldWeakWhitney (hn : 1 ≤ n) (x : E) :
    Continuous fun f : C^n⟮𝓘(𝕜, E), E; 𝓘(𝕜, F), F⟯ ↦ fderiv 𝕜 f x := by
  -- `mvfderivCLM hn x f` is an operator on `TangentSpace 𝓘(𝕜, E) x`, which is by definition `E`.
  refine Continuous.congr (f := fun f ↦ (mvfderivCLM (I := 𝓘(𝕜, E)) (F := F) hn x f : E →L[𝕜] F))
    (mvfderivCLM (I := 𝓘(𝕜, E)) (F := F) hn x).continuous fun f ↦ ?_
  ext v
  rw [mvfderivCLM_apply]
  exact TauCeti.mvfderiv_eq_fderiv_apply f x v

/-- On a compact coordinate set `K`, the first coordinate derivatives of two `C^n` maps differ at
most by the first-order derivative seminorm on `K` of their difference. -/
theorem norm_fderivWithin_sub_le_chartDerivativeSeminorm {x : M}
    (K : TopologicalSpace.Compacts (extChartAt I x).target) (hn : ((1 : ℕ) : ℕ∞ω) ≤ n)
    (f g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) {z : (extChartAt I x).target} (hz : z ∈ K) :
    ‖fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x).target z -
        fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x).target z‖ ≤
      chartDerivativeSeminorm x K 1 hn (g - f) := by
  have hK := (chartDerivativeSeminorm_le_iff x K 1 hn (g - f) (apply_nonneg _ _)).1 le_rfl z hz
  rw [chartIteratedFDeriv_sub, sub_apply, chartIteratedFDeriv_self_target_apply,
    chartIteratedFDeriv_self_target_apply] at hK
  have hu := uniqueDiffOn_extChartAt_target (I := I) x z z.property
  refine ContinuousLinearMap.opNorm_le_bound _ (apply_nonneg _ _) fun v ↦ ?_
  calc _ = ‖(iteratedFDerivWithin 𝕜 1 (g ∘ (extChartAt I x).symm) (extChartAt I x).target z -
          iteratedFDerivWithin 𝕜 1 (f ∘ (extChartAt I x).symm) (extChartAt I x).target z)
            ![v]‖ := by
        simp only [sub_apply, iteratedFDerivWithin_one_apply hu, Matrix.cons_val_fin_one]
    _ ≤ _ * ∏ i, ‖(![v] : Fin 1 → E) i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hK (norm_nonneg v)

/-- On a compact coordinate set `K`, the second coordinate derivatives of two `C^n` maps differ at
most by the second-order derivative seminorm on `K` of their difference. -/
theorem norm_fderivWithin_fderivWithin_sub_le_chartDerivativeSeminorm {x : M}
    (K : TopologicalSpace.Compacts (extChartAt I x).target) (hn : ((2 : ℕ) : ℕ∞ω) ≤ n)
    (f g : C^n⟮I, M; 𝓘(𝕜, F), F⟯) {z : (extChartAt I x).target} (hz : z ∈ K) :
    ‖fderivWithin 𝕜 (fderivWithin 𝕜 (g ∘ (extChartAt I x).symm) (extChartAt I x).target)
          (extChartAt I x).target z -
        fderivWithin 𝕜 (fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x).target)
          (extChartAt I x).target z‖ ≤
      chartDerivativeSeminorm x K 2 hn (g - f) := by
  have hK := (chartDerivativeSeminorm_le_iff x K 2 hn (g - f) (apply_nonneg _ _)).1 le_rfl z hz
  rw [chartIteratedFDeriv_sub, sub_apply, chartIteratedFDeriv_self_target_apply,
    chartIteratedFDeriv_self_target_apply] at hK
  have hu := uniqueDiffOn_extChartAt_target (I := I) x
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (apply_nonneg _ _) fun v w ↦ ?_
  calc _ = ‖(iteratedFDerivWithin 𝕜 2 (g ∘ (extChartAt I x).symm) (extChartAt I x).target z -
          iteratedFDerivWithin 𝕜 2 (f ∘ (extChartAt I x).symm) (extChartAt I x).target z)
            ![v, w]‖ := by
        simp only [sub_apply, iteratedFDerivWithin_two_apply' _ hu z.property]
    _ ≤ _ * ∏ i, ‖(![v, w] : Fin 2 → E) i‖ := ContinuousMultilinearMap.le_opNorm _ _
    _ ≤ _ := by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_right hK (mul_nonneg (norm_nonneg v) (norm_nonneg w))

end ContMDiffMap
