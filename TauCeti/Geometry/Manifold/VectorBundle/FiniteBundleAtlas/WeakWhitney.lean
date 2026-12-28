/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Differential
import TauCeti.Geometry.Diffeomorphism.NearSection
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Opens
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.TotalSpace
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Sections near the zero section in the weak Whitney topology

Let `V` be a vector bundle over a manifold `M` with a finite bundle atlas `A`. The coordinate
representatives `A.coord i s` of the sections `s` of `V` whose graph `x ↦ (x, s x)` is close to the
zero section, in the weak Whitney topology on the `C^n` maps from `M` to the total space,
`1 ≤ n`, are `C¹`-small, uniformly on the compact closures of the chart images
(`TauCeti.FiniteBundleAtlas.eventually_norm_coord_lt`). In the preferred chart of the total space
at the zero vector over the centre of the chart, the graph of `s` reads `z ↦ (z, A.coord i s z)`, so
the difference with the zero section, and that of the differentials, are `(0, A.coord i s z)` and
`(0, d(A.coord i s)_z)`.

Consequently, if a tube around a map `f : M → X` is parametrized by the total space of `V`, with `f`
as the image of the zero section, then every map near `f` is, up to a diffeomorphism of `M`, the
graph of a section with `C¹`-small coordinates
(`TauCeti.FiniteBundleAtlas.eventually_exists_diffeomorph_eq_section`).

## Main results

* `TauCeti.FiniteBundleAtlas.eventually_norm_coord_lt`: sections near the zero section have
  `C¹`-small coordinates.
* `TauCeti.FiniteBundleAtlas.eventually_exists_diffeomorph_eq_section`: maps near the core of a
  tube are reparametrized graphs of sections with `C¹`-small coordinates.

## References

* M. W. Hirsch, *Differential Topology*, Graduate Texts in Mathematics 33, Springer, 1976,
  Chapter 2, §1.
-/

public section

open Bundle Filter Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace TauCeti.FiniteBundleAtlas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]

omit [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V] in
/-- The graph of a section in the preferred chart of the total space at a zero vector. -/
private theorem extChartAt_zeroSection_mk (A : FiniteBundleAtlas E M F V) (i : Fin A.n)
    (s : ∀ x, V x) {z : E}
    (hz : z ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :
    extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (zeroSection F V (A.center i))
        (TotalSpace.mk' F ((A.chart i).symm z) (s ((A.chart i).symm z))) =
      (z, A.coord i s z) :=
  A.extend_chartAt_mk_chart_symm s i hz.1 hz.2

omit [NormedSpace ℝ E] in
/-- The coordinates of the zero section vanish. -/
private theorem coord_zero_of_mem (A : FiniteBundleAtlas E M F V) (i : Fin A.n) {z : E}
    (hz : z ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :
    A.coord i (fun x ↦ (0 : V x)) z = 0 := by
  rw [A.coord_def]
  exact congrArg Prod.snd ((A.triv i).zeroSection ℝ hz.2)

variable {n : ℕ∞ω} [IsManifold 𝓘(ℝ, E) n M] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)]

/-- The differential of the graph of a section in the preferred chart of the total space at a zero
vector. -/
private theorem fderivWithin_extChartAt_zeroSection (A : FiniteBundleAtlas E M F V) (hn : 1 ≤ n)
    (i : Fin A.n) {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x)) {z : E}
    (hz : z ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :
    fderivWithin ℝ (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (zeroSection F V (A.center i)) ∘
        (fun x ↦ TotalSpace.mk' F x (s x)) ∘ (extChartAt 𝓘(ℝ, E) (A.center i)).symm)
        (extChartAt 𝓘(ℝ, E) (A.center i)).target z =
      (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (A.coord i s) z) := by
  have hO : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet
  have ht : (extChartAt 𝓘(ℝ, E) (A.center i)).target ∈ 𝓝 z :=
    (isOpen_extChartAt_target _).mem_nhds (by simpa using hz.1)
  have hd : DifferentiableAt ℝ (A.coord i s) z :=
    ((A.contDiffOn_coord hs i).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by rintro rfl; exact absurd hn (by simp))
  rw [fderivWithin_of_mem_nhds ht]
  refine (((hasFDerivAt_id z).prodMk hd.hasFDerivAt).congr_of_eventuallyEq ?_).fderiv
  filter_upwards [hO.mem_nhds hz] with w hw
  exact A.extChartAt_zeroSection_mk i s hw

omit [IsManifold 𝓘(ℝ, E) n M] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)] in
/-- The derivatives of the coordinates of the zero section vanish. -/
private theorem fderiv_coord_zero (A : FiniteBundleAtlas E M F V) (i : Fin A.n) {z : E}
    (hz : z ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :
    fderiv ℝ (A.coord i (fun x ↦ (0 : V x))) z = 0 := by
  have hO : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet
  refine (Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : F)) ?_).trans (fderiv_const_apply 0)
  filter_upwards [hO.mem_nhds hz] with w hw using A.coord_zero_of_mem i hw

omit [IsManifold 𝓘(ℝ, E) n M] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)] [∀ x, Module ℝ (V x)]
  [VectorBundle ℝ F V] in
/-- Over the closure of a chart image, the zero section lies in the preferred chart of the total
space at the zero vector over the centre. -/
private theorem zeroSection_mem_source (A : FiniteBundleAtlas E M F V) (i : Fin A.n) {z : E}
    (hz : z ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :
    zeroSection F V ((extChartAt 𝓘(ℝ, E) (A.center i)).symm z) ∈
      (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (zeroSection F V (A.center i))).source :=
  (Bundle.mem_extChartAt_source_iff _ _).2
    ⟨hz.2, (extChartAt 𝓘(ℝ, E) (A.center i)).map_target (by simpa using hz.1)⟩

/-- **Sections near the zero section have `C¹`-small coordinates.** Let `A` be a finite bundle atlas
of a `C^n` vector bundle `V`, `1 ≤ n`, and let `h₀` be the zero section, as a map into the total
space. For every `r > 0`, the sections `s` of `V` whose graph is close enough to `h₀` in the weak
Whitney topology have coordinate representatives which are smaller than `r`, together with
their first derivatives, on the closure of each chart image of `A`. -/
theorem eventually_norm_coord_lt (A : FiniteBundleAtlas E M F V) (hn : 1 ≤ n)
    {h₀ : C^n⟮𝓘(ℝ, E), M; 𝓘(ℝ, E).prod 𝓘(ℝ, F), TotalSpace F V⟯}
    (hh₀ : ∀ x, h₀ x = zeroSection F V x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ h : C^n⟮𝓘(ℝ, E), M; 𝓘(ℝ, E).prod 𝓘(ℝ, F), TotalSpace F V⟯ in 𝓝 h₀,
      ∀ i, ∀ s : ∀ x, V x, (∀ x, h x = TotalSpace.mk' F x (s x)) →
        ∀ z ∈ closure (A.image i : Set E),
          ‖A.coord i s z‖ < r ∧ ‖fderiv ℝ (A.coord i s) z‖ < r := by
  have hsub (i : Fin A.n) := A.closure_image_subset_target_inter_preimage_baseSet i
  have hfun₀ : ⇑h₀ = fun x ↦ TotalSpace.mk' F x (0 : V x) := funext hh₀
  have hs₀ := h₀.contMDiff
  rw [hfun₀] at hs₀
  refine eventually_all.2 fun i ↦ ?_
  have hK := A.isCompact_closure_image i
  have hsrc : ∀ z ∈ closure (A.image i : Set E),
      h₀ ((extChartAt 𝓘(ℝ, E) (A.center i)).symm z) ∈
        (extChartAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (zeroSection F V (A.center i))).source := by
    intro z hz
    rw [hh₀]
    exact A.zeroSection_mem_source i (hsub i hz)
  have hKt : closure (A.image i : Set E) ⊆ (extChartAt 𝓘(ℝ, E) (A.center i)).target :=
    fun z hz ↦ by simpa using (hsub i hz).1
  have h0 := Metric.tendstoUniformlyOn_iff.1
    (ContMDiffMap.tendstoUniformlyOn_iteratedFDerivWithin_extChartAt hK hKt hsrc (m := 0)
      (by simp)) r hr
  have h1 := Metric.tendstoUniformlyOn_iff.1
    (tendstoUniformlyOn_fderivWithin_extChartAt hn hK hKt hsrc) r hr
  filter_upwards [h0, h1] with h h0 h1 s hs z hz
  have hfun : ⇑h = fun x ↦ TotalSpace.mk' F x (s x) := funext hs
  have hsm := h.contMDiff
  rw [hfun] at hsm
  have h0 := h0 z hz
  have h1 := h1 z hz
  rw [hfun, hfun₀, A.fderivWithin_extChartAt_zeroSection hn i hs₀ (hsub i hz),
    A.fderivWithin_extChartAt_zeroSection hn i hsm (hsub i hz),
    A.fderiv_coord_zero i (hsub i hz), dist_comm, dist_eq_norm] at h1
  rw [hfun, hfun₀, iteratedFDerivWithin_zero_eq_comp, iteratedFDerivWithin_zero_eq_comp] at h0
  have h0' : dist ((z, A.coord i (fun x ↦ (0 : V x)) z) : E × F) (z, A.coord i s z) < r := by
    rw [← A.extChartAt_zeroSection_mk i _ (hsub i hz),
      ← A.extChartAt_zeroSection_mk i s (hsub i hz)]
    exact ((continuousMultilinearCurryFin0 ℝ E (E × F)).symm.dist_map _ _).symm.trans_lt h0
  constructor
  · rw [A.coord_zero_of_mem i (hsub i hz), dist_comm, dist_eq_norm] at h0'
    simpa using (norm_snd_le _).trans_lt h0'
  · let T : E →L[ℝ] E × F := (ContinuousLinearMap.id ℝ E).prod (fderiv ℝ (A.coord i s) z) -
      (ContinuousLinearMap.id ℝ E).prod 0
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_).trans_lt h1
    have h2 : (T v).2 = fderiv ℝ (A.coord i s) z v := sub_zero (fderiv ℝ (A.coord i s) z v)
    rw [← h2]
    exact (norm_snd_le (T v)).trans (T.le_opNorm v)

section Tube

variable [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M]
  {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J n X]

/-- **Maps near the core of a tube are reparametrized graphs of small sections.** Let `Φ` be a `C^n`
diffeomorphism, `1 ≤ n`, from the total space of a `C^n` vector bundle `V` over a compact manifold
`M` onto an open subset `W` of a manifold `X`, let `f : M → X` be the image under `Φ` of the zero
section, and let `A` be a finite bundle atlas of `V`. For every `r > 0`, every `C^n` map `w : M → X`
close enough to `f` in the weak Whitney topology has the form `w x = Φ (φ x, s (φ x))` for a `C^n`
diffeomorphism `φ` of `M` and a `C^n` section `s` of `V` whose coordinates in `A`, and their first
derivatives, are smaller than `r`. -/
theorem eventually_exists_diffeomorph_eq_section (A : FiniteBundleAtlas E M F V) (hn : 1 ≤ n)
    {W : Opens X} (Φ : TotalSpace F V ≃ₘ^n⟮𝓘(ℝ, E).prod 𝓘(ℝ, F), J⟯ W) {f : C^n⟮𝓘(ℝ, E), M; J, X⟯}
    (hΦ : ∀ x, (Φ (zeroSection F V x) : X) = f x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ w : C^n⟮𝓘(ℝ, E), M; J, X⟯ in 𝓝 f, ∃ φ : M ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, ∃ s : ∀ x, V x,
      ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) ∧
      (∀ i, ∀ z ∈ closure (A.image i : Set E),
        ‖A.coord i s z‖ < r ∧ ‖fderiv ℝ (A.coord i s) z‖ < r) ∧
      ∀ x, w x = Φ (TotalSpace.mk' F (φ x) (s (φ x))) := by
  have : ProperSpace E := FiniteDimensional.proper_rclike ℝ E
  let σ₀ : C^n⟮𝓘(ℝ, E), M; 𝓘(ℝ, E).prod 𝓘(ℝ, F), TotalSpace F V⟯ :=
    ⟨zeroSection F V, contMDiff_zeroSection ℝ V⟩
  let p : C^n⟮𝓘(ℝ, E).prod 𝓘(ℝ, F), TotalSpace F V; 𝓘(ℝ, E), M⟯ :=
    ⟨TotalSpace.proj, contMDiff_proj V⟩
  -- Read the maps into `W` in the total space.
  let L := ContMDiffMap.compOpens (I := 𝓘(ℝ, E)) Φ.symm.toContMDiffMap σ₀
  have hfW (x : M) : f x ∈ W := hΦ x ▸ (Φ _).property
  have hL₀ : L f = σ₀ := ContMDiffMap.ext fun x ↦
    (ContMDiffMap.compOpens_apply _ _ hfW x).trans
      (Φ.symm_apply_eq.2 (Subtype.ext (hΦ x).symm))
  have hL : ContinuousAt L f := ContMDiffMap.continuousAt_compOpens_manifoldWeakWhitney _ _ hfW
  have hev := ContMDiffMap.eventually_exists_diffeomorph_comp_eq hn p (σ₀ := σ₀)
    (fun _ ↦ rfl) (A.eventually_norm_coord_lt hn (h₀ := σ₀) (fun _ ↦ rfl) hr)
  rw [← hL₀] at hev
  filter_upwards [hL.eventually hev, (ContMDiffMap.isOpen_setOf_forall_mem W).mem_nhds hfW]
    with w ⟨φ, σ, hσU, hσ, hw⟩ hwW
  -- The section `σ` of the projection is given by a family of vectors `s`.
  choose s hs using fun x ↦ Eq.rec (motive := fun b _ ↦ ∃ v : V b, σ x = TotalSpace.mk' F b v)
    ⟨(σ x).snd, rfl⟩ (hσ x)
  refine ⟨φ, s, σ.contMDiff.congr fun x ↦ (hs x).symm, fun i ↦ hσU i s hs, fun x ↦ ?_⟩
  rw [← hs, ← hw x, ContMDiffMap.compOpens_apply _ _ hwW x]
  exact (congrArg Subtype.val (Φ.apply_symm_apply ⟨w x, hwW x⟩)).symm

end Tube

end TauCeti.FiniteBundleAtlas
