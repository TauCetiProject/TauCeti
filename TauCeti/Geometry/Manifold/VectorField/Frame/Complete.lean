/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import Mathlib.Data.Set.Finite.List
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Complete
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame.Pullback
import TauCeti.Geometry.Manifold.VectorField.Frame.Bound
import TauCeti.Geometry.Manifold.VectorField.Frame.ChartJet
import TauCeti.Geometry.Manifold.VectorField.Frame.Operations
import TauCeti.Geometry.Manifold.VectorField.LocalDiffeomorph

/-!
# Limits of smooth functions whose frame derivatives converge

Let `M` be a boundaryless manifold with a finite smooth global frame
`V : ι → Π x, TangentSpace I x`,
and let `f a : M → F` be a net of smooth functions into a Banach space. If, for every word `w` in
`ι`, the iterated frame derivatives `L_w (f a)` (`TauCeti.frameDerivWord`) are uniformly Cauchy on
the compact subsets of `M`, then the net converges to a smooth function `h`, and
`L_w (f a) → L_w h` uniformly on compact subsets for every word `w`.

The frame derivatives bound the coordinate derivatives on compact subsets of the chart targets
(`IsLocalFrameOn.exists_norm_iteratedFDerivWithin_extChartAt_symm_le`), so the latter are uniformly
Cauchy too, and their limits are the coordinate derivatives of a smooth function
(`ContMDiffMap.exists_chartIteratedFDeriv_eq_of_tendstoLocallyUniformlyOn`). Convergence of the
coordinate derivatives gives back that of the frame derivatives
(`TauCeti.tendsto_norm_iteratedFDerivWithin_frameDerivWord_zero`). This argument needs a
boundaryless model with corners. In general the frame is pulled back to the copy of `M` with charts
in the interior of the model (`TauCeti.BoundarylessModel.interiorDiffeomorph`).

On a Lie group this applies to the invariant vector fields of a basis of the Lie algebra.

## Main results

* `IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord`: the convergence statement.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι A : Type*} [Finite ι] {V : ι → Π x : M, TangentSpace I x} {l : Filter A} {f : A → M → F}

/-- If the frame derivatives of a net of smooth functions are uniformly Cauchy on compact sets, then
so are the coordinate derivatives on compact subsets of the chart targets. -/
private theorem uniformCauchySeqOn_iteratedFDerivWithin (hV : IsLocalFrameOn I E ∞ V univ)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, F) ∞ (f a))
    (hc : ∀ (w : List ι) (K : Set M), IsCompact K →
      UniformCauchySeqOn (fun a ↦ frameDerivWord I V w (f a)) l K)
    (x : M) (m : ℕ) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
    UniformCauchySeqOn (fun a ↦ iteratedFDerivWithin ℝ m (f a ∘ (extChartAt I x).symm)
      (extChartAt I x).target) l K := by
  obtain ⟨C, hC⟩ := hV.exists_norm_iteratedFDerivWithin_extChartAt_symm_le (F := F) isOpen_univ
    x m hK (by simpa using hKT)
  have hK' : IsCompact ((extChartAt I x).symm '' K) :=
    hK.image_of_continuousOn ((continuousOn_extChartAt_symm x).mono hKT)
  have hsm (a : A) : ContDiffOn ℝ m (f a ∘ (extChartAt I x).symm) (extChartAt I x).target :=
    (ContMDiffMap.contDiffOn_comp_extend_symm ⟨f a, hf a⟩
      (IsManifold.chart_mem_maximalAtlas x)).of_le (by simp)
  intro u hu
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨δ, hδ, hCδ⟩ := exists_pos_mul_lt hε C
  have hev : ∀ᶠ p : A × A in l ×ˢ l, ∀ w ∈ {w : List ι | w.length ≤ m},
      ∀ z ∈ (extChartAt I x).symm '' K,
        dist (frameDerivWord I V w (f p.1) z) (frameDerivWord I V w (f p.2) z) < δ :=
    ((List.finite_length_le ι m).eventually_all).2 fun w _ ↦
      hc w _ hK' _ (Metric.dist_mem_uniformity hδ)
  filter_upwards [hev] with p hp y hy
  refine hεu ?_
  rw [dist_eq_norm, ← iteratedFDerivWithin_sub_apply (hsm p.1 y (hKT hy)) (hsm p.2 y (hKT hy))
    (uniqueDiffOn_extChartAt_target x) (hKT hy)]
  refine (hC (f p.1 - f p.2) ((hf p.1).sub (hf p.2)).contMDiffOn δ (fun w hw z hz ↦ ?_) y
    hy).trans_lt hCδ
  rw [frameDerivWord_sub (fun j ↦ contMDiffOn_univ.1 (hV.contMDiffOn j)) w (hf _) (hf _),
    Pi.sub_apply, ← dist_eq_norm]
  exact (hp w hw _ ⟨z, hz, rfl⟩).le

/-- `IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord` for a boundaryless model
with corners. -/
private theorem exists_contMDiff_tendstoUniformlyOn_frameDerivWord_of_boundaryless
    [LocallyCompactSpace E] [CompleteSpace F] [l.NeBot] (hV : IsLocalFrameOn I E ∞ V univ)
    (hf : ∀ a, ContMDiff I 𝓘(ℝ, F) ∞ (f a))
    (hc : ∀ (w : List ι) (K : Set M), IsCompact K →
      UniformCauchySeqOn (fun a ↦ frameDerivWord I V w (f a)) l K) :
    ∃ h : M → F, ContMDiff I 𝓘(ℝ, F) ∞ h ∧ ∀ (w : List ι) (K : Set M), IsCompact K →
      TendstoUniformlyOn (fun a ↦ frameDerivWord I V w (f a)) (frameDerivWord I V w h) l K := by
  let D (x : M) (m : ℕ) (a : A) (y : E) : E [×m]→L[ℝ] F :=
    iteratedFDerivWithin ℝ m (f a ∘ (extChartAt I x).symm) (extChartAt I x).target y
  have hUC (x : M) (m : ℕ) {K : Set E} (hK : IsCompact K) (hKT : K ⊆ (extChartAt I x).target) :
      UniformCauchySeqOn (D x m) l K :=
    uniformCauchySeqOn_iteratedFDerivWithin hV hf hc x m hK hKT
  have hlim (x : M) (m : ℕ) {y : E} (hy : y ∈ (extChartAt I x).target) :
      Tendsto (fun a ↦ D x m a y) l (𝓝 (limUnder l fun a ↦ D x m a y)) :=
    tendsto_nhds_limUnder (cauchy_map_iff_exists_tendsto.1
      ((hUC x m isCompact_singleton (singleton_subset_iff.2 hy)).cauchy_map rfl))
  obtain ⟨h, hh⟩ := ContMDiffMap.exists_chartIteratedFDeriv_eq_of_tendstoLocallyUniformlyOn
    (r := ⊤) (f := fun a ↦ (⟨f a, hf a⟩ : C^∞⟮I, M; 𝓘(ℝ, F), F⟯))
    (q := fun x y m ↦ limUnder l fun a ↦ D x m a y) (l := l) fun x m _ ↦ by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_extChartAt_target x)]
      exact fun K hKT hK ↦ (hUC x m hK hKT).tendstoUniformlyOn_of_tendsto fun y hy ↦
        hlim x m (hKT hy)
  have hVs (j : ι) := contMDiffOn_univ.1 (hV.contMDiffOn j)
  refine ⟨h, h.contMDiff, fun w K hK ↦ (hc w K hK).tendstoUniformlyOn_of_tendsto fun x _ ↦ ?_⟩
  -- At `x`, all coordinate derivatives of `f a - h` tend to zero, hence so do its frame
  -- derivatives.
  have hx := mem_extChartAt_target (I := I) x
  have hsm {φ : M → F} (hφ : ContMDiff I 𝓘(ℝ, F) ∞ φ) (m : ℕ) :
      ContDiffWithinAt ℝ m (φ ∘ (extChartAt I x).symm) (extChartAt I x).target (extChartAt I x x) :=
    (ContMDiffMap.contDiffOn_comp_extend_symm ⟨φ, hφ⟩
      (IsManifold.chart_mem_maximalAtlas x) _ hx).of_le (by simp)
  have h0 := tendsto_norm_iteratedFDerivWithin_frameDerivWord_zero (W := V) (l := l)
    (f := fun a ↦ f a - ⇑h) w 0 (fun j ↦ (hVs j).contMDiffOn.of_le (by simp))
    (fun a ↦ ((hf a).sub h.contMDiff).contMDiffOn.of_le (by simp)) hx fun m _ ↦ by
      have hm := tendsto_iff_norm_sub_tendsto_zero.1 (hlim x m hx)
      refine hm.congr fun a ↦ ?_
      rw [← hh x m (by simp) ⟨_, hx⟩, ContMDiffMap.chartIteratedFDeriv_self_target_apply]
      exact congrArg norm (iteratedFDerivWithin_sub_apply (hsm (hf a) m) (hsm h.contMDiff m)
        (uniqueDiffOn_extChartAt_target x) hx).symm
  refine tendsto_iff_norm_sub_tendsto_zero.2 (h0.congr fun a ↦ ?_)
  rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, extChartAt_to_inv,
    frameDerivWord_sub hVs w (hf a) h.contMDiff, Pi.sub_apply]

omit [I.Boundaryless] in
/-- **Smooth limits along a frame.** On a boundaryless manifold with a finite smooth global frame
`V`, let `f a` be a net of smooth functions into a Banach space whose iterated frame derivatives
`L_w (f a)` are uniformly Cauchy on compact sets, for every word `w`. Then there is a smooth
function `h` such that `L_w (f a)` converges to `L_w h` uniformly on compact sets, for every `w`.
The model with corners need not be boundaryless. -/
public theorem _root_.IsLocalFrameOn.exists_contMDiff_tendstoUniformlyOn_frameDerivWord
    [BoundarylessManifold I M] [LocallyCompactSpace E] [CompleteSpace F]
    (hV : IsLocalFrameOn I E ∞ V univ) (hf : ∀ a, ContMDiff I 𝓘(ℝ, F) ∞ (f a))
    (hc : ∀ (w : List ι) (K : Set M), IsCompact K →
      UniformCauchySeqOn (fun a ↦ frameDerivWord I V w (f a)) l K) :
    ∃ h : M → F, ContMDiff I 𝓘(ℝ, F) ∞ h ∧ ∀ (w : List ι) (K : Set M), IsCompact K →
      TendstoUniformlyOn (fun a ↦ frameDerivWord I V w (f a)) (frameDerivWord I V w h) l K := by
  obtain rfl | _ := l.eq_or_neBot
  · exact ⟨0, contMDiff_const, fun w K _ u _ ↦ Filter.eventually_bot⟩
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  let _ : ChartedSpace E (BoundarylessModel I M) := BoundarylessModel.interiorChartedSpace I
  have : IsManifold 𝓘(ℝ, E) 1 (BoundarylessModel I M) := .of_le (n := ∞) (by simp)
  -- Let `φ` be the identity from the copy of `M` with charts in `E`. Pull everything back.
  let φ := (BoundarylessModel.interiorDiffeomorph I (M := M) ∞).symm
  let V' (j : ι) := VectorField.mpullback 𝓘(ℝ, E) I φ (V j)
  have hV' : IsLocalFrameOn 𝓘(ℝ, E) E ∞ V' univ := by
    simpa only [preimage_univ] using
      hV.mpullback_vectorField isOpen_univ (fun z _ ↦ φ.isLocalDiffeomorph z) (by simp)
  have hword (w : List ι) {g : M → F} (hg : ContMDiff I 𝓘(ℝ, F) ∞ g) :
      frameDerivWord 𝓘(ℝ, E) V' w (g ∘ φ) = frameDerivWord I V w g ∘ φ := by
    simpa using frameDerivWord_comp (fun j ↦ contMDiffOn_univ.1 (hV.contMDiffOn j)) id hg
      (φ.contMDiff.mdifferentiable (by simp))
      (fun j z ↦ (φ.isLocalDiffeomorph z).mfderiv_mpullback_apply (by simp) (V j)) w
  obtain ⟨h, hh, hlim⟩ := exists_contMDiff_tendstoUniformlyOn_frameDerivWord_of_boundaryless
    (f := fun a ↦ f a ∘ φ) hV' (fun a ↦ (hf a).comp φ.contMDiff) fun w K hK ↦ by
      simp only [hword w (hf _)]
      exact ((hc w _ (hK.image φ.continuous)).comp φ).mono (subset_preimage_image φ K)
  have hhφ : (h ∘ φ.symm) ∘ φ = h := funext fun z ↦ congrArg h (φ.symm_apply_apply z)
  refine ⟨h ∘ φ.symm, hh.comp φ.symm.contMDiff, fun w K hK ↦ ?_⟩
  have := (hlim w _ (hK.image φ.symm.continuous)).comp φ.symm
  rw [← hhφ, hword w (hh.comp φ.symm.contMDiff)] at this
  simp only [hword w (hf _)] at this
  simpa [Function.comp_def] using this.mono (subset_preimage_image φ.symm K)

end TauCeti
