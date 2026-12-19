/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Class
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.NormalBundle
public import TauCeti.Topology.VectorBundle.Complex.Orientation
public import TauCeti.Topology.VectorBundle.Complex.Subbundle
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.CompatibleMetric

/-!
# Complex negative and positive normal bundles of Morse–Bott functions

Let `i : S → M` be a nondegenerate critical submanifold of a smooth function `f`, and let `K` be
a smooth almost complex structure on `M` that preserves the Hessian of `f` along `S`:
`Hess f (K u, K v) = Hess f (u, v)` at every point of `S`. This is the situation of the components
of a moment map, whose Hessians are `σ(A ·, ·)` for an infinitesimal symplectic isometry `A`
commuting with an invariant compatible `K`.

The kernel of the Hessian, which is the tangent space of `S`, is then `K`-invariant
(`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.mapsTo_tangentRange`), so `K`
descends to a complex structure `K_N` on the normal bundle
(`TauCeti.SmoothEmbedding.normalComplexStructure`), which preserves the normal Hessian
(`normalHessian_normalComplexStructureAt_normalComplexStructureAt`). For a fibre metric `g` on the
normal bundle for which `K_N` is an isometry, `K_N` therefore preserves every eigenspace of the
normal Hessian relative to `g`, in particular the negative and positive normal spaces `ν⁻` and
`ν⁺` (`normalComplexStructureAt_mem_negativeNormalSpace` and
`normalComplexStructureAt_mem_positiveNormalSpace`). So the negative and positive normal bundles
are complex vector bundles (`negativeNormalComplexStructure` and
`positiveNormalComplexStructure`), and their complex orientations
(`TauCeti.Bundle.ContinuousComplexStructure.orientation`) orient them. Such fibre metrics exist:
the metric induced on the normal bundle by a smooth metric on `M` for which `K` is an isometry
(`exists_nonempty_negativeNormalBundleOrientation` and
`exists_nonempty_positiveNormalBundleOrientation`). Unqualified names are in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`.

Oriented negative normal bundles have Thom classes with coefficients in every field, so the
Morse–Bott inequalities of a function with such critical submanifolds hold over every field, such
as `ℚ` (`TauCeti.IsMorseBottFamily.bettiNumber_le_sum_of_orientation`), without assuming the
critical submanifolds simply connected.

## Main definitions

* `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalComplexStructure` and
  `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.positiveNormalComplexStructure`: the
  complex structures of the negative and positive normal bundles.

## Main results

All in the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`.

* `mapsTo_tangentRange`: the tangent spaces of `S` are `K`-invariant.
* `normalHessian_normalComplexStructureAt_normalComplexStructureAt`: `K_N` preserves the normal
  Hessian.
* `normalComplexStructureAt_mem_negativeNormalSpace` and
  `normalComplexStructureAt_mem_positiveNormalSpace`: `K_N` preserves the negative and positive
  normal spaces relative to a fibre metric for which it is an isometry.
* `exists_nonempty_negativeNormalBundleOrientation` and
  `exists_nonempty_positiveNormalBundleOrientation`: the negative and positive normal bundles
  relative to some smooth fibre metric are oriented.

## References

* F. C. Kirwan, *Cohomology of quotients in symplectic and algebraic geometry*, Mathematical Notes
  31, Princeton University Press, 1984, Section 4 (the negative normal bundles of the critical sets
  of moment map components are complex).
* M. F. Atiyah and R. Bott, *The Yang–Mills equations over Riemann surfaces*, Philosophical
  Transactions of the Royal Society of London A 308 (1983), 523–615, Section 1 (orientability of
  the negative normal bundles and perfection over every field).
-/

public section

noncomputable section

open Bundle Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E H M E' H' P S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace S] [ChartedSpace H' S] {f : M → ℝ}

/-! ### The normal complex structure -/

section Fibre

variable {n : ℕ∞ω} {i : SmoothEmbedding J I n S M} {hn : n ≠ 0}
  (h : i.IsNondegenerateCriticalSubmanifold f) {K : SmoothAlmostComplexStructure I M}
  (hK : ∀ s (u v : TangentSpace I (i s)),
    criticalHessian I f (i s) (K (i s) u) (K (i s) v) = criticalHessian I f (i s) u v)

include h hK

/-- **The tangent spaces of a critical submanifold are invariant under a complex structure
preserving the Hessian.** Along a nondegenerate critical submanifold `i` of `f`, the tangent space
is the kernel of the Hessian, so an almost complex structure `K` with
`Hess f (K u, K v) = Hess f (u, v)` maps it into itself. -/
theorem mapsTo_tangentRange (s : S) :
    MapsTo (K (i s)) (i.isImmersion.tangentRange s hn) (i.isImmersion.tangentRange s hn) := by
  intro v hv
  rw [SetLike.mem_coe, ← h.ker_criticalHessian hn s, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe] at hv ⊢
  ext w
  -- `Hess (K v) w = Hess (K v) (K (K (-w))) = Hess v (K (-w)) = 0`.
  simpa [hv] using hK s v (K (i s) (-w))

/-- **The normal complex structure preserves the normal Hessian.** If an almost complex structure
`K` preserves the Hessian of `f` along a nondegenerate critical submanifold, then the complex
structure `K_N` it induces on the normal spaces preserves the normal Hessian. -/
theorem normalHessian_normalComplexStructureAt_normalComplexStructureAt (s : S)
    (ν ν' : i.isImmersion.NormalSpace s hn) :
    h.normalHessian hn s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
        (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') =
      h.normalHessian hn s ν ν' := by
  obtain ⟨u, rfl⟩ := i.isImmersion.normalClass_surjective s hn ν
  obtain ⟨v, rfl⟩ := i.isImmersion.normalClass_surjective s hn ν'
  rw [normalComplexStructureAt_normalClass, normalComplexStructureAt_normalClass,
    IsCriticalSubmanifold.normalHessian_normalClass,
    IsCriticalSubmanifold.normalHessian_normalClass, hK]

/-- **The normal complex structure preserves the negative normal spaces.** If an almost complex
structure `K` preserves the Hessian of `f` along a nondegenerate critical submanifold, and the
complex structure `K_N` it induces on the normal spaces is an isometry of a fibre metric `g`, then
`K_N` maps the negative normal space relative to `g` into itself. -/
theorem normalComplexStructureAt_mem_negativeNormalSpace
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) {s : S}
    (hg : ∀ ν ν' : i.isImmersion.NormalSpace s hn,
      g.inner s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
          (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') = g.inner s ν ν')
    {ν : i.isImmersion.NormalSpace s hn} (hν : ν ∈ h.negativeNormalSpace hn g s) :
    i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν ∈
      h.negativeNormalSpace hn g s := by
  rw [IsCriticalSubmanifold.negativeNormalSpace_def] at hν ⊢
  exact LinearMap.BilinForm.mapsTo_relativeSpectralSubspace
    (T := (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s)).toLinearMap)
    (fun ν ↦ ⟨-i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν, by simp⟩)
    hg (h.normalHessian_normalComplexStructureAt_normalComplexStructureAt hK s) hν

/-- **The normal complex structure preserves the positive normal spaces.** If an almost complex
structure `K` preserves the Hessian of `f` along a nondegenerate critical submanifold, and the
complex structure `K_N` it induces on the normal spaces is an isometry of a fibre metric `g`, then
`K_N` maps the positive normal space relative to `g` into itself. -/
theorem normalComplexStructureAt_mem_positiveNormalSpace
    (g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn) {s : S}
    (hg : ∀ ν ν' : i.isImmersion.NormalSpace s hn,
      g.inner s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
          (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') = g.inner s ν ν')
    {ν : i.isImmersion.NormalSpace s hn} (hν : ν ∈ h.positiveNormalSpace hn g s) :
    i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν ∈
      h.positiveNormalSpace hn g s := by
  rw [IsCriticalSubmanifold.positiveNormalSpace_def] at hν ⊢
  exact LinearMap.BilinForm.mapsTo_relativeSpectralSubspace
    (T := (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s)).toLinearMap)
    (fun ν ↦ ⟨-i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν, by simp⟩)
    hg (h.normalHessian_normalComplexStructureAt_normalComplexStructureAt hK s) hν

end Fibre

/-! ### The complex negative normal bundle -/

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0) (h : i.IsNondegenerateCriticalSubmanifold f)
  (hfs : ContMDiff I 𝓘(ℝ) ∞ f) (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
  {K : SmoothAlmostComplexStructure I M}
  (hK : ∀ s (u v : TangentSpace I (i s)),
    criticalHessian I f (i s) (K (i s) u) (K (i s) v) = criticalHessian I f (i s) u v)
  {r : ℕ} (hr : ∀ s, manifoldMorseIndex I f (i s) = r)

/-- **The complex structure of the negative normal bundle.** Let `K` be an almost complex
structure preserving the Hessian of `f` along a nondegenerate critical submanifold of constant
index `r`, and let `g` be a smooth fibre metric on the normal bundle for which the induced normal
complex structure `K_N` is an isometry. Then `K_N` restricts to a continuous complex structure on
the negative normal bundle `ν⁻` relative to `g`, a real vector bundle of rank `r`. -/
def negativeNormalComplexStructure
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (hg : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s (ν ν' : i.isImmersion.NormalSpace s hn),
        g.inner s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
          (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') = g.inner s ν ν') :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := (h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr).fiberBundle
    haveI := (h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr).vectorBundle
    Bundle.ContinuousComplexStructure (Fin r → ℝ)
      (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  (h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr).subbundleComplexStructure
    (i.normalComplexStructure hn K hdim (h.mapsTo_tangentRange hK))
    fun s _ hν ↦ by
      rw [normalComplexStructure_apply]
      exact h.normalComplexStructureAt_mem_negativeNormalSpace hK g.toRiemannianMetric (hg s) hν

/-- The complex structure of the negative normal bundle is the normal complex structure `K_N` on
the underlying normal vectors. -/
@[simp]
theorem negativeNormalComplexStructure_coe_apply
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (hg : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s (ν ν' : i.isImmersion.NormalSpace s hn),
        g.inner s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
          (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') = g.inner s ν ν')
    (s : S) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := (h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr).fiberBundle
    haveI := (h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr).vectorBundle
    ∀ ν : h.negativeNormalSpace hn g.toRiemannianMetric s,
    (h.negativeNormalComplexStructure hn hfs hdim hK hr g hg s ν :
        i.isImmersion.NormalSpace s hn) =
      i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  intro ν
  rw [negativeNormalComplexStructure, HasLocalSubbundleFrames.subbundleComplexStructure_coe_apply,
    normalComplexStructure_apply]

/-! ### The complex positive normal bundle -/

/-- **The complex structure of the positive normal bundle.** Let `K` be an almost complex
structure preserving the Hessian of `f` along a nondegenerate critical submanifold along which
`-f` has constant index `r'`, and let `g` be a smooth fibre metric on the normal bundle for which
the induced normal complex structure `K_N` is an isometry. Then `K_N` restricts to a continuous
complex structure on the positive normal bundle `ν⁺` relative to `g`, a real vector bundle of
rank `r'`. -/
def positiveNormalComplexStructure {r' : ℕ} (hr' : ∀ s, manifoldMorseIndex I (-f) (i s) = r')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (hg : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s (ν ν' : i.isImmersion.NormalSpace s hn),
        g.inner s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
          (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') = g.inner s ν ν') :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r' → ℝ) (h.positiveNormalSpace hn g.toRiemannianMetric)
    letI := (h.hasLocalSubbundleFrames_positiveNormalSpace hn hfs hdim g hr').fiberBundle
    haveI := (h.hasLocalSubbundleFrames_positiveNormalSpace hn hfs hdim g hr').vectorBundle
    Bundle.ContinuousComplexStructure (Fin r' → ℝ)
      (fun s ↦ h.positiveNormalSpace hn g.toRiemannianMetric s) :=
  letI := i.normalSpaceFiberBundle hn hdim
  letI := i.normalSpaceVectorBundle hn hdim
  (h.hasLocalSubbundleFrames_positiveNormalSpace hn hfs hdim g hr').subbundleComplexStructure
    (i.normalComplexStructure hn K hdim (h.mapsTo_tangentRange hK))
    fun s _ hν ↦ by
      rw [normalComplexStructure_apply]
      exact h.normalComplexStructureAt_mem_positiveNormalSpace hK g.toRiemannianMetric (hg s) hν

/-- The complex structure of the positive normal bundle is the normal complex structure `K_N` on
the underlying normal vectors. -/
@[simp]
theorem positiveNormalComplexStructure_coe_apply {r' : ℕ}
    (hr' : ∀ s, manifoldMorseIndex I (-f) (i s) = r')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    (hg : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ∀ s (ν ν' : i.isImmersion.NormalSpace s hn),
        g.inner s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
          (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') = g.inner s ν ν')
    (s : S) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r' → ℝ) (h.positiveNormalSpace hn g.toRiemannianMetric)
    letI := (h.hasLocalSubbundleFrames_positiveNormalSpace hn hfs hdim g hr').fiberBundle
    haveI := (h.hasLocalSubbundleFrames_positiveNormalSpace hn hfs hdim g hr').vectorBundle
    ∀ ν : h.positiveNormalSpace hn g.toRiemannianMetric s,
    (h.positiveNormalComplexStructure hn hfs hdim hK hr' g hg s ν :
        i.isImmersion.NormalSpace s hn) =
      i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  intro ν
  rw [positiveNormalComplexStructure,
    HasLocalSubbundleFrames.subbundleComplexStructure_coe_apply, normalComplexStructure_apply]

/-! ### Complex orientations -/

include hK in
/-- A smooth metric on `M` for which `K` is an isometry induces a smooth fibre metric on the
normal bundle for which the normal complex structure `K_N` is an isometry. -/
private theorem exists_contMDiffRiemannianMetric_inner_normalComplexStructureAt [T2Space M]
    [SigmaCompactSpace M] :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J ∞ P (fun s ↦ i.isImmersion.NormalSpace s hn),
      ∀ s (ν ν' : i.isImmersion.NormalSpace s hn),
        g.inner s (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν)
          (i.normalComplexStructureAt hn K s (h.mapsTo_tangentRange hK s) ν') = g.inner s ν ν' := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  obtain ⟨gM, hgM⟩ := K.exists_contMDiffRiemannianMetric_compatible (n := ⊤)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gM
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  refine ⟨i.normalContMDiffRiemannianMetric hn (m := ∞) (by simp) hdim, fun s ν ν' ↦ ?_⟩
  have := inner_normalComplexStructureAt_normalComplexStructureAt
    (h.mapsTo_tangentRange hK s) (fun u v ↦ hgM (i s) u v) ν ν'
  rwa [← i.toRiemannianMetric_normalContMDiffRiemannianMetric hn (m := ∞) (by simp) hdim]
    at this

include hK in
/-- **The negative normal bundle of a critical submanifold with a Hessian-preserving complex
structure is oriented.** Let `M` be Hausdorff and σ-compact, and let `K` be an almost complex
structure preserving the Hessian of `f` along a nondegenerate critical submanifold of constant
index `r`. Then there is a smooth fibre metric `g` on the normal bundle relative to which the
negative normal bundle `ν⁻` is oriented. -/
theorem exists_nonempty_negativeNormalBundleOrientation [T2Space M] [SigmaCompactSpace M] :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J ∞ P (fun s ↦ i.isImmersion.NormalSpace s hn),
      Nonempty (h.NegativeNormalBundleOrientation hn hfs hdim g hr) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  -- For a normal metric `g` for which `K_N` is an isometry, the complex orientation of `ν⁻` for
  -- `negativeNormalComplexStructure` orients it.
  obtain ⟨g, hg⟩ := h.exists_contMDiffRiemannianMetric_inner_normalComplexStructureAt hn hdim hK
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := (h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr).fiberBundle
  have := (h.hasLocalSubbundleFrames_negativeNormalSpace hn hfs hdim g hr).vectorBundle
  exact ⟨g, ⟨(h.negativeNormalComplexStructure hn hfs hdim hK hr g hg).orientation
    (finrank_fin_fun ℝ)⟩⟩

include hK in
/-- **The positive normal bundle of a critical submanifold with a Hessian-preserving complex
structure is oriented.** Let `M` be Hausdorff and σ-compact, and let `K` be an almost complex
structure preserving the Hessian of `f` along a nondegenerate critical submanifold along which
`-f` has constant index `r'`. Then there is a smooth fibre metric `g` on the normal bundle relative
to which the positive normal bundle `ν⁺` is oriented. -/
theorem exists_nonempty_positiveNormalBundleOrientation [T2Space M] [SigmaCompactSpace M]
    {r' : ℕ} (hr' : ∀ s, manifoldMorseIndex I (-f) (i s) = r') :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ∃ g : ContMDiffRiemannianMetric J ∞ P (fun s ↦ i.isImmersion.NormalSpace s hn),
      Nonempty (h.PositiveNormalBundleOrientation hn hfs hdim g hr') := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  -- For a normal metric `g` for which `K_N` is an isometry, the complex orientation of `ν⁺` for
  -- `positiveNormalComplexStructure` orients it.
  obtain ⟨g, hg⟩ := h.exists_contMDiffRiemannianMetric_inner_normalComplexStructureAt hn hdim hK
  let := subbundleTopology P (F' := Fin r' → ℝ) (h.positiveNormalSpace hn g.toRiemannianMetric)
  let := (h.hasLocalSubbundleFrames_positiveNormalSpace hn hfs hdim g hr').fiberBundle
  have := (h.hasLocalSubbundleFrames_positiveNormalSpace hn hfs hdim g hr').vectorBundle
  exact ⟨g, ⟨(h.positiveNormalComplexStructure hn hfs hdim hK hr' g hg).orientation
    (finrank_fin_fun ℝ)⟩⟩

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
