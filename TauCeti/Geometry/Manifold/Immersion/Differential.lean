/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Immersion.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.Prod
public import TauCeti.Geometry.Manifold.ContMDiff.Atlas
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

/-!
# Immersion normal forms from split differentials

A map from a real or complex normed space to a Banach space with a continuous left inverse to
its derivative has the local normal form of an immersion. The map need only be `C^n` on
an open neighbourhood, with `1 ≤ n`. This turns a differential splitting into
actual slice charts, as needed to extend data from the image of an embedded map.

The construction adds a closed complement to the source and applies the inverse
function theorem to the resulting map. It uses Mathlib's
`ContinuousLinearMap.HasLeftInverse.complement` and
`ContinuousLinearMap.coprodSubtypeLEquivOfIsCompl`, and Tau Ceti's smooth inverse
function theorem on an open neighbourhood.

The same criterion holds for maps between manifolds without boundary. A normal form of a map read
in the preferred extended charts is carried back to the manifolds by composing its charts with the
preferred charts (`Manifold.IsImmersionAtOfComplement.of_writtenInExtChartAt`); on a boundaryless
model the manifold derivative is the derivative of the map read in these charts. So, for a
finite-dimensional target model, a smooth map with injective differential everywhere is an
immersion (`ContMDiff.isImmersion_of_injective_mfderiv`). A parameter-preserving map
`(p, x) ↦ (p, G (p, x))` is then an immersion at every point where its slice `x ↦ G (p, x)` is
one in the sense of differentials, as for the space-time track of a moving embedded submanifold.
Immersions and smooth embeddings of class `C^n`, `1 ≤ n`, between manifolds whose source and final
target are boundaryless, the latter with finite-dimensional model, compose
(`Manifold.IsImmersion.comp`, `Manifold.IsSmoothEmbedding.comp`).
Likewise, postcomposing an immersion with a diffeomorphism onto a manifold
with a different finite-dimensional model gives an immersion (`Diffeomorph.isImmersion_comp`), for
example after exchanging the factors of a product.
In particular, a `C^n` map with a left inverse near a point, differentiable at the image of that
point, is an immersion there (`ContMDiffOn.isImmersionAt_of_comp_eventuallyEq_id`), and a `C^n`
map with a global left inverse differentiable along its image is an immersion
(`ContMDiff.isImmersion_of_leftInverse`). More generally, a `C^n` map into a manifold with
finite-dimensional model is an immersion when its composite with a map differentiable along its
image is one
(`ContMDiff.isImmersion_of_isImmersion_comp`). So a map whose composite with a smooth embedding is
an immersion is itself one, with no separate smoothness hypothesis
(`Manifold.IsSmoothEmbedding.isImmersion_of_isImmersion_comp`). Pairing an immersion with any
`C^n` map into a finite-dimensional manifold gives an immersion (`Manifold.IsImmersion.prodMk`).
Conversely, since its differential is injective, an immersion into a manifold with
finite-dimensional model has finite-dimensional tangent spaces
(`Manifold.IsImmersion.finiteDimensional_tangentSpace`), and over a complete field its source model
space is complete (`Manifold.IsImmersion.completeSpace`).

Reference: M. Hirsch, *Differential Topology*, Chapter 1, §3 (the local immersion
theorem), and Chapter 8, §1 (its use in isotopy extension).
-/

public section

noncomputable section

open Set Function Topology Manifold
open scoped ContDiff Manifold

section Euclidean

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {n : ℕ∞ω} {f : E → F} {s : Set E} {x : E}

/-- A `C^n` map on an open set has an immersion normal form at any point where its
derivative admits a continuous linear left inverse. Both spaces may be infinite dimensional. -/
theorem ContDiffOn.isImmersionAt_of_hasLeftInverse
    (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hdf : (fderiv 𝕜 f x).HasLeftInverse) :
    IsImmersionAt 𝓘(𝕜, E) 𝓘(𝕜, F) n f x := by
  -- `E` is complete, as a retract of `F` through the derivative and its left inverse.
  have : CompleteSpace E := hdf.completeSpace
  -- Adjoin the closed complement so that the augmented derivative is invertible.
  let G := hdf.complement
  have : CompleteSpace G := hdf.isClosed_complement.completeSpace_coe
  let e : (E × G) ≃L[𝕜] F :=
    (fderiv 𝕜 f x).coprodSubtypeLEquivOfIsCompl hdf.isCompl_complement
      (LinearMap.ker_eq_bot.mpr hdf.injective)
  let g : E × G → F := fun p => f p.1 + (p.2 : F)
  let t : Set (E × G) := Prod.fst ⁻¹' s
  have ht : IsOpen t := hs.preimage continuous_fst
  have hg : ContDiffOn 𝕜 n g t :=
    (hf.comp contDiffOn_fst (fun _ hp => hp)).add
      (G.subtypeL.contDiff.comp contDiff_snd).contDiffOn
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hderiv : HasFDerivAt g (e : (E × G) →L[𝕜] F) (x, 0) :=
    (((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt hn0).hasFDerivAt.comp_fst_add_comp_snd
      G.subtypeL.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.coe_coprodSubtypeLEquivOfIsCompl _ _ _).symm
  obtain ⟨Θ, hΘ, hxΘ, hsub, hinv⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hg ht hx hn hderiv.fderiv.symm
  have hforward : ContDiffOn 𝕜 n Θ Θ.source := hΘ ▸ hg.mono hsub
  -- The inverse chart straightens the image; the source chart restricts the identity.
  let ψ := Θ.symm.transHomeomorph e.toHomeomorph
  let u : Set E := (fun y => (y, (0 : G))) ⁻¹' Θ.source
  have hu : IsOpen u := Θ.open_source.preimage (continuous_id.prodMk continuous_const)
  let φ := (OpenPartialHomeomorph.refl E).restrOpen u hu
  have hφsource : φ.source = u := by simp [φ]
  have hφtarget : (φ.extend 𝓘(𝕜, E)).target = u := by simp [φ, mfld_simps]
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(𝕜, F) n F := by
    apply ψ.mem_maximalAtlas_of_contMDiffOn
    · exact contMDiffOn_iff_contDiffOn.mpr (e.contDiff.comp_contDiffOn hinv)
    · exact contMDiffOn_iff_contDiffOn.mpr
        (hforward.comp e.symm.contDiff.contDiffOn (fun _ hy => hy))
  refine IsImmersionAt.mk_of_charts e φ ψ (hφsource.symm ▸ hxΘ) ?_
    (φ.mem_maximalAtlas_of_contMDiffOn contMDiffOn_id contMDiffOn_id) hψ ?_ ?_
  · have h := Θ.map_source hxΘ
    simpa [ψ, hΘ, g] using h
  · intro y hy
    have h := Θ.map_source (hφsource ▸ hy)
    simpa [φ, ψ, hΘ, g] using h
  · intro y hy
    have h := Θ.left_inv (hφtarget ▸ hy)
    simpa [φ, ψ, hΘ, g, mfld_simps] using congrArg e h

/-- For a `C^n` map on an open subset of a normed space with values in a Banach space, the
immersion normal form is equivalent to the derivative having a continuous linear left inverse. -/
theorem ContDiffOn.isImmersionAt_iff_hasLeftInverse
    (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsImmersionAt 𝓘(𝕜, E) 𝓘(𝕜, F) n f x ↔ (fderiv 𝕜 f x).HasLeftInverse := by
  refine ⟨fun h => ?_, hf.isImmersionAt_of_hasLeftInverse hs hx hn⟩
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.mp (h.isDiffImmersionAt hn0)
  -- Transport the left inverse through the canonical tangent-space identifications.
  refine ⟨(NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).toContinuousLinearMap.comp
    (L.comp
      (NormedSpace.fromTangentSpace (𝕜 := 𝕜) (f x)).symm.toContinuousLinearMap), ?_⟩
  intro v
  have hleft := hL ((NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm v)
  simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hleft
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using
    congrArg (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x) hleft

omit [CompleteSpace F] in
/-- For a finite-dimensional target, a `C^n` map on an open set has the immersion
normal form exactly when its derivative is injective. -/
theorem ContDiffOn.isImmersionAt_iff_injective_fderiv [FiniteDimensional 𝕜 F]
    (hf : ContDiffOn 𝕜 n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsImmersionAt 𝓘(𝕜, E) 𝓘(𝕜, F) n f x ↔ Injective (fderiv 𝕜 f x) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine ⟨fun h => ?_, fun hdf => ?_⟩
  · intro u v huv
    have h' := h.mfderiv_injective hn0 (a₁ := (NormedSpace.fromTangentSpace x).symm u)
      (a₂ := (NormedSpace.fromTangentSpace x).symm v) (by
      simp only [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, huv])
    exact (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm.injective h'
  · have : FiniteDimensional 𝕜 E :=
      FiniteDimensional.of_injective (fderiv 𝕜 f x).toLinearMap hdf
    have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
    exact hf.isImmersionAt_of_hasLeftInverse hs hx hn
      (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hdf)

end Euclidean

namespace Manifold.IsImmersionAtOfComplement

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N} {x : M}

/-- An immersion normal form of a map between boundaryless manifolds, read in the preferred
extended charts, is an immersion normal form of the map itself, with the same complement. -/
theorem of_writtenInExtChartAt [I.Boundaryless] [J.Boundaryless]
    [IsManifold I n M] [IsManifold J n N] (hf : ContinuousAt f x)
    (h : IsImmersionAtOfComplement F 𝓘(𝕜, E) 𝓘(𝕜, E') n (writtenInExtChartAt I J x f)
      (extChartAt I x x)) :
    IsImmersionAtOfComplement F I J n f x := by
  -- The charts of the normal form in the model spaces, read through the preferred charts.
  let φ : OpenPartialHomeomorph M H :=
    (((chartAt H x).transHomeomorph I.toHomeomorph).trans h.domChart).transHomeomorph
      I.toHomeomorph.symm
  let ψ : OpenPartialHomeomorph N G :=
    (((chartAt G (f x)).transHomeomorph J.toHomeomorph).trans h.codChart).transHomeomorph
      J.toHomeomorph.symm
  refine mk_of_continuousAt hf h.equiv φ ψ ?_ ?_ ?_ ?_ ?_
  · simpa [φ] using h.mem_domChart_source
  · simpa [ψ, writtenInExtChartAt] using h.mem_codChart_source
  · exact TauCeti.conj_chartAt_mem_maximalAtlas x h.domChart_mem_maximalAtlas
  · exact TauCeti.conj_chartAt_mem_maximalAtlas (f x) h.codChart_mem_maximalAtlas
  · intro u hu
    -- Extending `φ` and `ψ` cancels their final `I.symm` and `J.symm`.
    simp only [φ, ψ, OpenPartialHomeomorph.extend_transHomeomorph_toHomeomorph_symm] at hu ⊢
    have hu' : u ∈ h.domChart.target ∧ I.symm (h.domChart.symm u) ∈ (chartAt H x).target := by
      simpa using hu
    have := h.writtenInCharts (by simpa [OpenPartialHomeomorph.extend] using hu'.1)
    simpa [OpenPartialHomeomorph.extend, writtenInExtChartAt, extChartAt] using this

end Manifold.IsImmersionAtOfComplement

section Manifold

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [CompleteSpace E']
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N]
  {f : M → N} {s : Set M} {x : M}

/-- A `C^n` map on an open subset of a boundaryless manifold, with values in a boundaryless
manifold, is an immersion at any point where its manifold derivative admits a continuous linear
left inverse. -/
theorem ContMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hdf : (mfderiv I J f x).HasLeftInverse) :
    IsImmersionAt I J n f x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hfx : ContMDiffAt I J n f x := hf.contMDiffAt (hs.mem_nhds hx)
  -- Read `f` in the preferred extended charts, on an open set around the chart image of `x`.
  let t := (extChartAt I x).target ∩
    (extChartAt I x).symm ⁻¹' (s ∩ f ⁻¹' (extChartAt J (f x)).source)
  have ht : IsOpen t :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hf.continuousOn.isOpen_inter_preimage hs (isOpen_extChartAt_source (f x)))
  have hxt : extChartAt I x x ∈ t := by
    refine ⟨mem_extChartAt_target x, ?_⟩
    simp [hx]
  have hft : ContDiffOn 𝕜 n (writtenInExtChartAt I J x f) t :=
    (contMDiffOn_iff.mp hf).2 x (f x)
  -- On a boundaryless model the manifold derivative is literally the derivative in charts.
  have hderiv : fderiv 𝕜 (writtenInExtChartAt I J x f) (extChartAt I x x) =
      mfderiv I J f x := by
    rw [(hfx.mdifferentiableAt hn0).mfderiv_abuse, I.range_eq_univ, fderivWithin_univ]
  have h := hft.isImmersionAt_of_hasLeftInverse ht hxt hn (hderiv ▸ hdf)
  exact (IsImmersionAtOfComplement.of_writtenInExtChartAt hfx.continuousAt
    h.isImmersionAtOfComplement_complement).isImmersionAt

/-- For a `C^n` map on an open subset of a boundaryless manifold, with values in a boundaryless
manifold, the immersion normal form is equivalent to the manifold derivative having a continuous
linear left inverse. -/
theorem ContMDiffOn.isImmersionAt_iff_hasLeftInverse_mfderiv
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsImmersionAt I J n f x ↔ (mfderiv I J f x).HasLeftInverse := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  exact ⟨fun h => isDiffImmersionAt_iff.mp (h.isDiffImmersionAt hn0),
    hf.isImmersionAt_of_hasLeftInverse_mfderiv hs hx hn⟩

omit [CompleteSpace E'] in
/-- For a finite-dimensional target model, a `C^n` map on an open subset of a boundaryless
manifold, with values in a boundaryless manifold, has the immersion normal form exactly when its
manifold derivative is injective. -/
theorem ContMDiffOn.isImmersionAt_iff_injective_mfderiv [FiniteDimensional 𝕜 E']
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) :
    IsImmersionAt I J n f x ↔ Injective (mfderiv I J f x) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine ⟨fun h => h.mfderiv_injective hn0, fun hdf => ?_⟩
  have : FiniteDimensional 𝕜 E :=
    FiniteDimensional.of_injective (mfderiv I J f x).toLinearMap hdf
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  exact hf.isImmersionAt_of_hasLeftInverse_mfderiv hs hx hn
    (ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hdf)

omit [CompleteSpace E'] in
/-- A `C^n` map between boundaryless manifolds, with a finite-dimensional target model, is an
immersion when its manifold derivative is injective at every point. -/
theorem ContMDiff.isImmersion_of_injective_mfderiv [FiniteDimensional 𝕜 E']
    (hf : ContMDiff I J n f) (hn : 1 ≤ n) (hdf : ∀ x, Injective (mfderiv I J f x)) :
    IsImmersion I J n f :=
  TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun x =>
    (hf.contMDiffOn.isImmersionAt_iff_injective_mfderiv isOpen_univ (mem_univ x) hn).mpr (hdf x)

/-- A `C^n` map on an open subset of a boundaryless manifold, with values in a boundaryless
manifold, is an immersion at any point `x` near which it has a left inverse `g` differentiable at
`f x`: the manifold derivative of `g` at `f x` is then a continuous linear left inverse of that of
`f` at `x`. -/
theorem ContMDiffOn.isImmersionAt_of_comp_eventuallyEq_id {g : N → M}
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hg : MDifferentiableAt J I g (f x)) (hgf : g ∘ f =ᶠ[𝓝 x] id) :
    IsImmersionAt I J n f x := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hcomp := mfderiv_comp x hg ((hf.contMDiffAt (hs.mem_nhds hx)).mdifferentiableAt hn0)
  rw [hgf.mfderiv_eq, mfderiv_id] at hcomp
  exact hf.isImmersionAt_of_hasLeftInverse_mfderiv hs hx hn ⟨_, fun u ↦ congr($hcomp u).symm⟩

omit [CompleteSpace E'] in
/-- A `C^n` map between boundaryless manifolds, with `1 ≤ n`, which has a left inverse
differentiable along its image is an immersion. -/
theorem ContMDiff.isImmersion_of_leftInverse [FiniteDimensional 𝕜 E'] {g : N → M}
    (hf : ContMDiff I J n f) (hn : 1 ≤ n) (hg : ∀ x, MDifferentiableAt J I g (f x))
    (hgf : LeftInverse g f) : IsImmersion I J n f :=
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun x ↦
    hf.contMDiffOn.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ (mem_univ x) hn (hg x)
      (Filter.Eventually.of_forall hgf)

omit [CompleteSpace E'] in
/-- A `C^n` map between boundaryless manifolds, with finite-dimensional target model and `1 ≤ n`,
is an immersion when its composite with some map differentiable along its image is an immersion:
the differential of the composite factors through that of the map. -/
theorem ContMDiff.isImmersion_of_isImmersion_comp [FiniteDimensional 𝕜 E'] {EP HP P : Type*}
    [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
    {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P] {g : N → P}
    (hf : ContMDiff I J n f) (hn : 1 ≤ n) (hg : ∀ x, MDifferentiableAt J IP g (f x))
    (hgf : IsImmersion I IP n (g ∘ f)) : IsImmersion I J n f := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  exact TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun x ↦
    hf.contMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv isOpen_univ (mem_univ x) hn
      (isDiffImmersionAt_iff.mp ((hgf.isDiffImmersionAt hn0 x).of_comp
        ((hf x).mdifferentiableAt hn0) (hg x)))

omit [CompleteSpace E'] in
/-- A map between boundaryless manifolds, with finite-dimensional target model and `1 ≤ n`, is a
`C^n` immersion when its composite with a `C^n` smooth embedding is one. -/
theorem Manifold.IsSmoothEmbedding.isImmersion_of_isImmersion_comp [FiniteDimensional 𝕜 E']
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [TopologicalSpace HP]
    {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P] {φ : N → P}
    (hφ : IsSmoothEmbedding J IP n φ) (hn : 1 ≤ n) (h : IsImmersion I IP n (φ ∘ f)) :
    IsImmersion I J n f := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  exact (hφ.contMDiff_iff_comp.2 h.contMDiff).isImmersion_of_isImmersion_comp hn
    (fun _ ↦ hφ.contMDiff.mdifferentiableAt hn0) h

variable {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IP.Boundaryless] [IsManifold IP n P]

omit [CompleteSpace E'] [J.Boundaryless] in
/-- **Composites of immersions.** For `C^n` immersions `f : M → N` and `g : N → P`, with `1 ≤ n`,
`M` and `P` boundaryless and `P` modelled on a finite-dimensional space, the composite `g ∘ f` is a
`C^n` immersion: at every point the
differential `dg ∘ df` has a continuous linear left inverse, since `dg` and `df` do. -/
theorem Manifold.IsImmersion.comp [FiniteDimensional 𝕜 EP] {g : N → P}
    (hg : IsImmersion J IP n g)
    (hf : IsImmersion I J n f) (hn : 1 ≤ n) : IsImmersion I IP n (g ∘ f) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  exact TauCeti.isImmersion_iff_forall_isImmersionAt.2 fun x ↦
    (hg.contMDiff.comp hf.contMDiff).contMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv
      isOpen_univ (mem_univ x) hn <| isDiffImmersionAt_iff.mp <|
        (hg.isDiffImmersionAt hn0 (f x)).comp (hf.isDiffImmersionAt hn0 x)

omit [CompleteSpace E'] [J.Boundaryless] in
/-- **Composites of smooth embeddings.** For `C^n` smooth embeddings `f : M → N` and `g : N → P`,
with `1 ≤ n`, `M` and `P` boundaryless and `P` modelled on a finite-dimensional space, the
composite `g ∘ f` is a `C^n` smooth embedding. -/
theorem Manifold.IsSmoothEmbedding.comp [FiniteDimensional 𝕜 EP] {g : N → P}
    (hg : IsSmoothEmbedding J IP n g)
    (hf : IsSmoothEmbedding I J n f) (hn : 1 ≤ n) : IsSmoothEmbedding I IP n (g ∘ f) :=
  ⟨hg.isImmersion.comp hf.isImmersion hn, hg.isEmbedding.comp hf.isEmbedding⟩

/-- A `C^n` parameter-preserving map `(p, x) ↦ (p, G (p, x))` between boundaryless manifolds is an
immersion at every point where its slice at the fixed parameter is an immersion in the sense of
differentials. -/
theorem ContMDiff.isImmersionAt_fst_prod {G : P × M → N} (hG : ContMDiff (IP.prod I) J n G)
    (hn : 1 ≤ n) {q : P × M} (hq : IsDiffImmersionAt I J (fun x => G (q.1, x)) q.2) :
    IsImmersionAt (IP.prod I) (IP.prod J) n (fun q => (q.1, G q)) q := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine (contMDiff_fst.prodMk hG).contMDiffOn.isImmersionAt_of_hasLeftInverse_mfderiv
    isOpen_univ (mem_univ q) hn ?_
  exact ((hG q).mdifferentiableAt hn0).hasLeftInverse_mfderiv_fst_prod_iff.mpr
    (isDiffImmersionAt_iff.mp hq)

omit [CompleteSpace E'] [CompleteSpace EP] [J.Boundaryless] [IsManifold J n N] in
/-- Postcomposing an immersion from a boundaryless manifold with a diffeomorphism of the target
onto a boundaryless manifold gives an immersion, also when the new target has a different model,
provided that model is finite dimensional. -/
theorem Diffeomorph.isImmersion_comp [FiniteDimensional 𝕜 EP] (Φ : N ≃ₘ^n⟮J, IP⟯ P)
    (hn : 1 ≤ n) (hf : IsImmersion I J n f) : IsImmersion I IP n (Φ ∘ f) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine (Φ.contMDiff.comp hf.contMDiff).isImmersion_of_injective_mfderiv hn fun x => ?_
  rw [mfderiv_comp x (Φ.mdifferentiable hn0 _) (hf.contMDiff.mdifferentiableAt hn0),
    ContinuousLinearMap.coe_comp, ← Φ.mfderivToContinuousLinearEquiv_coe hn0]
  exact (Φ.mfderivToContinuousLinearEquiv hn0 (f x)).injective.comp (hf.mfderiv_injective hn0 x)

omit [CompleteSpace E'] [CompleteSpace EP] in
/-- Pairing an immersion from a boundaryless manifold with a `C^n` map, both with values in
boundaryless manifolds with finite-dimensional models, gives an immersion
`x ↦ (f x, g x)`. -/
theorem Manifold.IsImmersion.prodMk [FiniteDimensional 𝕜 E'] [FiniteDimensional 𝕜 EP]
    {g : M → P} (hf : IsImmersion I J n f) (hg : ContMDiff I IP n g) (hn : 1 ≤ n) :
    IsImmersion I (J.prod IP) n (fun x ↦ (f x, g x)) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.mpr fun x => ?_
  refine ((hf.contMDiff.prodMk hg).contMDiffOn.isImmersionAt_iff_injective_mfderiv
    isOpen_univ (mem_univ x) hn).mpr ?_
  rw [mfderiv_prodMk (hf.contMDiff.mdifferentiableAt hn0) (hg.mdifferentiableAt hn0)]
  exact fun u v huv ↦ hf.mfderiv_injective hn0 x congr(($huv).1)

end Manifold

namespace Manifold.IsImmersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N}

/-- The tangent spaces of a positive-regularity immersion into a manifold with
finite-dimensional model space are finite-dimensional, since the differential is injective. -/
theorem finiteDimensional_tangentSpace (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0)
    [FiniteDimensional 𝕜 F] : FiniteDimensional 𝕜 (TangentSpace I x) :=
  .of_injective (mfderiv I J f x).toLinearMap (hf.mfderiv_injective hn x)

/-- Over a complete field, the model space of the source of a positive-regularity immersion into a
manifold with finite-dimensional model space is complete, being finite-dimensional. The point `x`
witnesses that the source is nonempty. -/
theorem completeSpace [CompleteSpace 𝕜] (hf : IsImmersion I J n f) (x : M) (hn : n ≠ 0)
    [FiniteDimensional 𝕜 F] : CompleteSpace E :=
  -- The tangent space `TangentSpace I x` is `E` by definition.
  have : FiniteDimensional 𝕜 E := hf.finiteDimensional_tangentSpace x hn
  FiniteDimensional.completeSpace 𝕜 E

end Manifold.IsImmersion

end
