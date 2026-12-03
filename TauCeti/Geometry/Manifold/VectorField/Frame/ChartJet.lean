/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorField.Frame.Deriv
import TauCeti.Analysis.Calculus.ContDiff.Bounds

/-!
# Chart jets under iterated differentiation along vector fields

At a fixed point of a chart target, convergence of the norms of the chart derivatives
through order `n + w.length` to zero implies convergence to zero at order `n` after
differentiating along the word `w` of vector fields. The function and fields need
only the indicated finite regularity on the chart source; for a single field, class `Cⁿ`
suffices.

The comparison transfers convergence of coordinate jets to convergence of iterated frame
derivatives. For a Lie-group orbit, evaluating these derivatives at the identity recovers the
derived word operators, so convergence of the chart jets recovers convergence in the word
seminorm topology.
-/

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι A : Type*} {l : Filter A} {x : M} {y : E}

/-- At one point of a chart target, the norm of the order-`n` chart derivative tends to zero
after differentiating along the single field `W j` if the input derivatives through order
`n + 1` do. The field need only be of class `Cⁿ` on the chart source. -/
public theorem tendsto_norm_iteratedFDerivWithin_frameDeriv_zero
    {W : ι → Π z : M, TangentSpace I z} (j : ι) (n : ℕ)
    (hW : ContMDiffOn I I.tangent n (fun z ↦ (W j z : TangentBundle I M))
      (extChartAt I x).source)
    {f : A → M → F}
    (hf : ∀ a, ContMDiffOn I 𝓘(𝕜, F) (n + 1 : ℕ) (f a) (extChartAt I x).source)
    (hy : y ∈ (extChartAt I x).target)
    (h : ∀ k : ℕ, k ≤ n + 1 → Tendsto (fun a ↦ ‖iteratedFDerivWithin 𝕜 k
      (f a ∘ (extChartAt I x).symm) (extChartAt I x).target y‖) l (𝓝 0)) :
    Tendsto (fun a ↦ ‖iteratedFDerivWithin 𝕜 n (frameDeriv I W j (f a) ∘ (extChartAt I x).symm)
      (extChartAt I x).target y‖) l (𝓝 0) := by
  let ψ := extChartAt I x
  let T := ψ.target
  let g a := f a ∘ ψ.symm
  let Z := VectorField.mpullback 𝓘(𝕜, E) I ψ.symm (W j)
  let L (z : E) : (E →L[𝕜] F) →L[𝕜] F := ContinuousLinearMap.apply 𝕜 F (Z z)
  have hT : IsOpen T := isOpen_extChartAt_target x
  have hTD : UniqueDiffOn 𝕜 T := hT.uniqueDiffOn
  have hmaps : MapsTo ψ.symm T ψ.source := fun _ hz ↦ ψ.map_target hz
  have hZ : ContDiffOn 𝕜 n Z T := by
    have hpre := hW.contDiffOn_mpullback_extChartAt_symm (x := x)
      (by simp : (n : ℕ∞ω) + 1 ≤ ∞)
    exact hpre.mono fun z hz ↦ ⟨hT.interior_eq.symm ▸ hz, hmaps hz⟩
  have hL : ContDiffOn 𝕜 n L T := by
    let A : E →L[𝕜] ((E →L[𝕜] F) →L[𝕜] F) := ContinuousLinearMap.apply 𝕜 F
    -- The coefficient map sends a vector to evaluation at that vector, so `L = A ∘ Z`.
    change ContDiffOn 𝕜 n (A ∘ Z) T
    exact (ContinuousLinearMap.contDiff (F := (E →L[𝕜] F) →L[𝕜] F) A).comp_contDiffOn hZ
  have horder : ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞ := by simp
  have hg (a : A) : ContDiffOn 𝕜 (n + 1 : ℕ) (g a) T :=
    ((hf a).comp ((contMDiffOn_extChartAt_symm x).of_le horder) hmaps).contDiffOn
  have hφ₀ (k : ℕ) (hk : k ≤ n) :
      TendstoUniformlyOn (fun a z ↦ iteratedFDerivWithin 𝕜 k (fderivWithin 𝕜 (g a) T) T (id z))
        (fun _ ↦ 0) l ({y} : Set E) := by
    apply tendstoUniformlyOn_singleton_iff_tendsto.2
    apply tendsto_zero_iff_norm_tendsto_zero.2
    simpa only [id_eq, norm_iteratedFDerivWithin_fderivWithin hTD hy] using h (k + 1) (by omega)
  have hlim := hL.tendstoUniformlyOn_iteratedFDerivWithin_clm_apply_comp
    (τ := id) (t := T) (K := {y}) contDiffOn_id hTD hTD (mapsTo_id T)
    isCompact_singleton (singleton_subset_iff.2 hy)
    (φ := fun a ↦ fderivWithin 𝕜 (g a) T)
    (.of_forall fun a ↦ (hg a).fderivWithin hTD (by simp)) hφ₀
  have he (a : A) : EqOn (frameDeriv I W j (f a) ∘ ψ.symm)
      (fun z ↦ L z (fderivWithin 𝕜 (g a) T z)) T := by
    intro z hz
    -- Unbundle the continuous linear evaluation `L z` and compose with `ψ.symm`.
    change frameDeriv I W j (f a) (ψ.symm z) = fderivWithin 𝕜 (g a) T z (Z z)
    rw [fderivWithin_of_isOpen hT hz]
    have hfa := (hf a).contMDiffAt ((isOpen_extChartAt_source x).mem_nhds (hmaps hz))
    exact (fderiv_comp_extChartAt_symm_mpullback_eq_frameDeriv W j hz
      (hfa.mdifferentiableAt (by simp))).symm
  have hn := (tendstoUniformlyOn_singleton_iff_tendsto.1 hlim).norm
  have heq (a : A) : iteratedFDerivWithin 𝕜 n (frameDeriv I W j (f a) ∘ ψ.symm) T y =
      iteratedFDerivWithin 𝕜 n (fun z ↦ L z (fderivWithin 𝕜 (g a) T z)) T y :=
    iteratedFDerivWithin_congr (he a) hy n
  -- Write the goal with the same chart and point abbreviations as the congruence.
  change Tendsto (fun a ↦ ‖iteratedFDerivWithin 𝕜 n
    (frameDeriv I W j (f a) ∘ ψ.symm) T y‖) l (𝓝 0)
  simp_rw [heq]
  simpa only [id_eq, norm_zero] using hn

/-- At one point of a chart target, the norm of the order-`n` chart derivative tends to zero
after differentiating along `w` if the input derivatives through order `n + w.length` do. -/
public theorem tendsto_norm_iteratedFDerivWithin_frameDerivWord_zero
    {W : ι → Π z : M, TangentSpace I z} (w : List ι) (n : ℕ)
    (hW : ∀ j, ContMDiffOn I I.tangent (n + w.length : ℕ)
      (fun z ↦ (W j z : TangentBundle I M)) (extChartAt I x).source)
    {f : A → M → F}
    (hf : ∀ a, ContMDiffOn I 𝓘(𝕜, F) (n + w.length : ℕ) (f a) (extChartAt I x).source)
    (hy : y ∈ (extChartAt I x).target)
    (h : ∀ k : ℕ, k ≤ n + w.length → Tendsto (fun a ↦ ‖iteratedFDerivWithin 𝕜 k
      (f a ∘ (extChartAt I x).symm) (extChartAt I x).target y‖) l (𝓝 0)) :
    Tendsto (fun a ↦ ‖iteratedFDerivWithin 𝕜 n (frameDerivWord I W w (f a) ∘ (extChartAt I x).symm)
      (extChartAt I x).target y‖) l (𝓝 0) := by
  induction w generalizing n with
  | nil => simpa only [frameDerivWord_nil] using h n (Nat.le_add_right _ _)
  | cons j w ih =>
    have hn : n + (j :: w).length = n + 1 + w.length := by simp; omega
    rw [hn] at hW hf h
    have horder : n ≤ n + 1 + w.length := by omega
    have hfield : ContMDiffOn I I.tangent n
        (fun z ↦ (W j z : TangentBundle I M)) _ :=
      (hW j).of_le (by exact_mod_cast horder)
    simp only [frameDerivWord_cons]
    refine tendsto_norm_iteratedFDerivWithin_frameDeriv_zero j n hfield
      (fun a ↦ (hf a).frameDerivWord_finite (isOpen_extChartAt_source x) w (n + 1) hW)
      hy (fun k hk ↦ ?_)
    have hk' : k + w.length ≤ n + 1 + w.length := by omega
    exact ih k (fun a ↦ (hW a).of_le (by exact_mod_cast hk'))
      (fun a ↦ (hf a).of_le (by exact_mod_cast hk')) (fun m hm ↦ h m (hm.trans hk'))

end TauCeti
