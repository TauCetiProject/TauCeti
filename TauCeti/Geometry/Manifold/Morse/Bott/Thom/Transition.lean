/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.CharacteristicMap
public import TauCeti.Geometry.Manifold.VectorBundle.VerticalLinearization
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
import TauCeti.Geometry.Manifold.Morse.Bott.Transition

/-!
# The characteristic maps of two Morse–Bott normal forms

Let `i : S → M` be a compact nondegenerate critical submanifold of a smooth function `f` on a
boundaryless manifold, with a smooth fibre metric `g` on its normal bundle `ν`, and let `Θ₀` and
`Θ₁` be two Morse–Bott normal forms of `f` along `i`: partial diffeomorphisms from a neighbourhood
of the zero section of `ν` to `M`, sending `0_s` to `i s`, with `f (Θ v) = c + ½ Hessₛ (v, v)`.
Crossing the level `c`, each attaches the negative disc bundle `D_ε` through its characteristic
map `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`).

Let `L` be the vertical linearization of the transition `Θ₀⁻¹ ∘ Θ₁` along the zero section
(`TauCeti.verticalLinearization`). Near the zero section, `Θ₁` is homotopic to `v ↦ Θ₀ (L v)`
through maps along which `f` is constant at each point
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.exists_homotopy_normalForm_verticalLinearization`).
This file restricts that homotopy to the small negative disc bundles. For all small `ε > 0`, the
map `v ↦ Θ₀ (L v)` is again continuous on `D_ε` and in the normal form
`f (Θ₀ (L v)) = c + ½ Hessₛ (v, v)` there, so it has a characteristic map as well, and the
characteristic maps of `Θ₁` and of `v ↦ Θ₀ (L v)` are homotopic as maps of pairs
(`exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`). Along the homotopy `f` keeps its
value, so `D_ε` stays below the level `c` and `S_ε` stays on the level `c - ε` (in the namespace
`TauCeti.SmoothEmbedding.IsCriticalSubmanifold`,
`nonempty_homotopy_negativeDiscCharacteristicMap_of_homotopy`). Hence the two characteristic maps
induce the same maps on relative singular homology and cohomology
(`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_verticalLinearization` and
`exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_verticalLinearization`).

This is the first stage of Milnor's comparison of the cells attached by two Morse charts
(*Morse Theory*, Lemma 3.6), carried out over a critical submanifold: it replaces the second normal
form `Θ₁` by the first one composed with a fibrewise linear map that preserves the normal Hessian
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.normalHessian_verticalLinearization`).

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* `exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization`: for all small `ε > 0`
  the characteristic maps of `Θ₁` and of `Θ₀ ∘ L` are homotopic as maps of pairs.
* `exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_verticalLinearization` and
  `exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_verticalLinearization`: they
  induce the same maps on relative singular homology and cohomology.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Remark 3.3 and Lemma 3.6.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold J ∞ S] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {f : M → ℝ} {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0) {k : ℕ∞ω}

/-- **The characteristic maps of two Morse–Bott normal forms are homotopic up to the vertical
linearization of their transition.** Let `i : S → M` be a nondegenerate critical submanifold of a
smooth function `f` on a boundaryless manifold, with `S` compact and Hausdorff, and let `g` be a
smooth fibre metric on its normal bundle. Let `Θ₀` and `Θ₁` be `C^k` partial diffeomorphisms
(`k ≥ 1`) from the total space of the normal bundle to `M`, each defined on a neighbourhood of the
zero section and sending `0_s` to `i s`, which put `f` in the Morse–Bott normal form
`f (Θ v) = c + ½ Hessₛ (v, v)`, and let `L` be the vertical linearization of `Θ₀⁻¹ ∘ Θ₁`.

Then there is a `δ > 0` such that `Θ₁` is defined on the negative disc bundle `D_δ`, and
`v ↦ Θ₀ (L v)` is continuous on `D_δ` and in the same normal form there. For every
`0 < ε ≤ δ`, the characteristic maps `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ₁` and of
`v ↦ Θ₀ (L v)` (`IsCriticalSubmanifold.negativeDiscCharacteristicMap`) are homotopic as maps of
pairs, for any model fibre `F'` labelling the negative normal spaces. The conditions under which the
characteristic maps are defined are taken as arguments, and any proofs of them may be supplied;
they follow from those on `D_δ` (`IsCriticalSubmanifold.negativeDiscBundle_mono`). -/
theorem exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization [T2Space S]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {c : ℝ} (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (F' : Type*) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ Θ₁.source ∧
      ContinuousOn (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
          Θ₀ ⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩)
        (h.negativeDiscBundle hn P g.toRiemannianMetric δ) ∧
      (∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric δ,
        f (Θ₀ ⟨x.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) x.proj x.snd⟩) =
          c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘ₁c : ContinuousOn Θ₁ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘ₁f' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘLc : ContinuousOn (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
            Θ₀ ⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩)
          (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘLf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₀ ⟨x.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) x.proj x.snd⟩) =
            c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd),
        Nonempty (TopPair.Homotopy
          (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε hΘ₁c hΘ₁f')
          (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε hΘLc hΘLf)) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
  obtain ⟨W, hWo, hzW, H, hH₀, hH₁, hHf⟩ :=
    h.exists_homotopy_normalForm_verticalLinearization hn hdim hk Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i
      hΘ₀f hΘ₁f
  obtain ⟨δ, hδ, hδW⟩ := h.exists_pos_negativeDiscBundle_subset hn hfs hdim g
    (hWo.inter Θ₁.open_source) fun s ↦ ⟨hzW s, hΘ₁z s⟩
  -- On `W`, the map `v ↦ Θ₀ (L v)` is the end of the homotopy, so it is continuous there.
  have hLc : ContinuousOn (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
      Θ₀ ⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (H.continuous.comp (continuous_const.prodMk continuous_id)).congr fun v ↦ hH₁ v
  refine ⟨δ, hδ, fun v hv ↦ (hδW hv).2, hLc.mono fun v hv ↦ (hδW hv).1,
    fun x hx ↦ (congrArg f (hH₁ ⟨x, (hδW hx).1⟩)).symm.trans
      ((hHf 1 ⟨x, (hδW hx).1⟩).trans (hΘ₁f _ (hδW hx).2)),
    fun ε hε hεδ hΘ₁c hΘ₁f' hΘLc hΘLf ↦ ?_⟩
  -- On `D_ε ⊆ D_δ ⊆ W`, the homotopy `H` from `Θ₁` to `Θ₀ ∘ L` fixes `f`.
  exact h.nonempty_homotopy_negativeDiscCharacteristicMap_of_homotopy hn g.toRiemannianMetric F' hε
    hΘ₁c hΘ₁f' hΘLc hΘLf (fun v hv ↦ (hδW (h.negativeDiscBundle_mono hn P g.toRiemannianMetric
      hεδ hv)).1) H hH₀ hH₁ hHf

/-- **The characteristic maps of two Morse–Bott normal forms agree on homology up to the vertical
linearization of their transition.** Under the hypotheses of
`exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization`, there is a `δ > 0` such that
for every `0 < ε ≤ δ` the characteristic maps `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ₁` and
of `v ↦ Θ₀ (L v)` induce the same map on relative singular homology, in every degree and with
coefficients in any preadditive category with coproducts and homology, where `L` is the vertical
linearization of `Θ₀⁻¹ ∘ Θ₁`. -/
theorem exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_verticalLinearization
    [T2Space S]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {c : ℝ} (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (F' : Type*) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ Θ₁.source ∧
      ContinuousOn (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
          Θ₀ ⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩)
        (h.negativeDiscBundle hn P g.toRiemannianMetric δ) ∧
      (∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric δ,
        f (Θ₀ ⟨x.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) x.proj x.snd⟩) =
          c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘ₁c : ContinuousOn Θ₁ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘ₁f' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘLc : ContinuousOn (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
            Θ₀ ⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩)
          (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘLf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₀ ⟨x.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) x.proj x.snd⟩) =
            c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Preadditive C]
        [CategoryWithHomology C] (R : C) (n : ℕ),
        TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε hΘ₁c hΘ₁f') R n =
          TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε hΘLc hΘLf) R n := by
  obtain ⟨δ, hδ, hsub, hLc, hLf, hH⟩ :=
    exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization hn h hfs hdim g hk Θ₀ Θ₁
      hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f F'
  exact ⟨δ, hδ, hsub, hLc, hLf, fun ε hε hεδ hΘ₁c hΘ₁f' hΘLc hΘLf _ _ _ _ _ R n ↦
    (hH ε hε hεδ hΘ₁c hΘ₁f' hΘLc hΘLf).some.congr_singularHomologyMap R n⟩

/-- **The characteristic maps of two Morse–Bott normal forms agree on cohomology up to the vertical
linearization of their transition.** Under the hypotheses of
`exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization`, there is a `δ > 0` such that
for every `0 < ε ≤ δ` the characteristic maps `(D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ₁` and
of `v ↦ Θ₀ (L v)` induce the same map on relative singular cohomology, in every degree, where `L`
is the vertical linearization of `Θ₀⁻¹ ∘ Θ₁`. -/
theorem exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_verticalLinearization
    [T2Space S]
    [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {c : ℝ} (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (F' : Type*) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := F') (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ Θ₁.source ∧
      ContinuousOn (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
          Θ₀ ⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩)
        (h.negativeDiscBundle hn P g.toRiemannianMetric δ) ∧
      (∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric δ,
        f (Θ₀ ⟨x.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) x.proj x.snd⟩) =
          c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘ₁c : ContinuousOn Θ₁ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘ₁f' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘLc : ContinuousOn (fun v : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) ↦
            Θ₀ ⟨v.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) v.proj v.snd⟩)
          (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘLf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₀ ⟨x.proj, verticalLinearization (fun w ↦ Θ₀.symm (Θ₁ w)) x.proj x.snd⟩) =
            c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C)
        (k : Type*) [Ring k] [Linear k C] (N : C) (n : ℕ),
        TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε hΘ₁c hΘ₁f') n =
          TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric F' hε hΘLc hΘLf) n := by
  obtain ⟨δ, hδ, hsub, hLc, hLf, hH⟩ :=
    exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization hn h hfs hdim g hk Θ₀ Θ₁
      hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f F'
  exact ⟨δ, hδ, hsub, hLc, hLf, fun ε hε hεδ hΘ₁c hΘ₁f' hΘLc hΘLf _ _ _ _ R k _ _ N n ↦
    (hH ε hε hεδ hΘ₁c hΘ₁f' hΘLc hΘLf).some.congr_singularCohomologyMap R k N n⟩

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
