/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.NegativeBlock
public import TauCeti.Geometry.Manifold.Morse.Bott.Transition
import TauCeti.Geometry.Manifold.Morse.Bott.DiscBundle
import TauCeti.Geometry.Manifold.Morse.Bott.Thom.LinearMap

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
induce the same maps on relative singular homology and cohomology, by
`TopPair.Homotopy.congr_singularHomologyMap` and
`TopPair.Homotopy.congr_singularCohomologyMap`.

This is the first stage of Milnor's comparison of the cells attached by two Morse charts
(*Morse Theory*, Lemma 3.6), carried out over a critical submanifold: it replaces the second normal
form `Θ₁` by the first one composed with a fibrewise linear map that preserves the normal Hessian
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.normalHessian_verticalLinearization`), and which is
continuous on the total space (`TauCeti.continuous_verticalLinearization_symm_comp`).

The second stage computes the effect of such a linear map on homology across the level
(`exists_singularHomologyMap_negativeDiscCharacteristicMap_comp_eq`, in
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.NegativeBlock`). Together they compare the two normal
forms on homology. Suppose that the negative normal spaces of `g` form a vector bundle `ν⁻` of
rank `r`, with local frames, and let `A` be the negative block of `L`, the fibrewise automorphism
`v ↦ P⁻ (L v)` of `ν⁻` where `P⁻` projects onto `ν⁻` along the positive normal bundle
(`negativeBlockContinuousLinearEquiv`). Then for all small `ε > 0` the characteristic maps `χ₀`
and `χ₁` of `Θ₀` and `Θ₁` satisfy

`(χ₁)_* = j_* ≫ A_* ≫ j_*⁻¹ ≫ (χ₀)_*`

on relative singular homology, with coefficients in any abelian category with coproducts, where
`j : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion into the Thom pair (`TauCeti.gaugeDiscSpherePairMap`),
an isomorphism on homology, and `A_*` is induced by the map of Thom pairs of `A`
(`TauCeti.thomPairMapOfFiberwise`)
(`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock`); dually,
`(χ₁)^* = (χ₀)^* ≫ (j^*)⁻¹ ≫ A^* ≫ j^*` on relative singular cohomology
(`exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock`). So on homology two
normal forms attach `D_ε` in the same way up to the action of a bundle automorphism of `ν⁻` on its
Thom pair, which the Thom isomorphism computes. No orientation of `ν⁻` is assumed, and `A` need not
preserve the disc bundles `D_ε`.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* `exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization`: for all small `ε > 0`
  the characteristic maps of `Θ₁` and of `Θ₀ ∘ L` are homotopic as maps of pairs.
* `continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp`: the negative
  block of `L` is continuous on the total space of `ν⁻`.
* `exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock`: for all small
  `ε > 0` the characteristic maps of `Θ₁` and `Θ₀` differ on homology by the map of Thom pairs of
  the negative block of `L`.
* `exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock`: the same on
  cohomology.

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

/-- **The negative block of the transition between two Morse–Bott normal forms is continuous.**
Let `i : S → M` be a nondegenerate critical submanifold of `f`, with `f` smooth along it, and let
`g` be a smooth fibre metric on its normal bundle. Let `Θ₀` and `Θ₁` be `C^k` partial
diffeomorphisms (`k ≥ 1`) from the total space of the normal bundle to `M`, each defined on a
neighbourhood of the zero section and sending `0_s` to `i s`, which put `f` in the Morse–Bott normal
form `f (Θ v) = c + ½ Hessₛ (v, v)`. Then the negative block `v ↦ P⁻ (L v)` of the vertical
linearization `L` of `Θ₀⁻¹ ∘ Θ₁` (`negativeBlockContinuousLinearEquiv`) is continuous on the total
space of the negative normal bundle, for any model fibre `F'` labelling the negative normal spaces.
-/
theorem continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp
    (h : i.IsNondegenerateCriticalSubmanifold f) (hf : ∀ s, ContMDiffAt I 𝓘(ℝ) ∞ f (i s))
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
    Continuous fun v : TotalSpace F' (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) ↦
      TotalSpace.mk' F' (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) v.proj
        (h.negativeBlockContinuousLinearEquiv hn g.toRiemannianMetric
          (fun s v hv hv0 ↦ (h.normalHessian_verticalLinearization hn hdim hk Θ₀ Θ₁
            hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f s v).trans_lt
              (h.normalHessian_apply_self_neg_of_mem_negativeNormalSpace hn _ hv hv0))
          v.proj v.snd) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  exact h.continuous_negativeBlockContinuousLinearEquiv hn hf hdim g
    (continuous_verticalLinearization_symm_comp hk Θ₀ Θ₁ hΘ₀z hΘ₁z
      fun s ↦ (hΘ₁i s).trans (hΘ₀i s).symm) _ F'

/-- **The characteristic maps of two Morse–Bott normal forms differ on homology by the negative
block of their transition.** Let `i : S → M` be a nondegenerate critical submanifold of a smooth
function `f` on a boundaryless manifold, with `S` compact and Hausdorff, and let `g` be a smooth
fibre metric on its normal bundle, whose negative normal spaces have continuous local frames
indexed by a finite type `κ`, so that they form a vector bundle `ν⁻` of rank `|κ|`. Let `Θ₀` and
`Θ₁` be `C^k` partial diffeomorphisms (`k ≥ 1`) from the total space of the normal bundle to `M`,
each defined on a neighbourhood of the zero section and sending `0_s` to `i s`, which put `f` in
the Morse–Bott normal form `f (Θ v) = c + ½ Hessₛ (v, v)`. Let `L` be the vertical linearization
of `Θ₀⁻¹ ∘ Θ₁` and `A` its negative block (`negativeBlockContinuousLinearEquiv`), a fibrewise
automorphism of `ν⁻`, continuous on its total space.

Then there is a `δ > 0` such that both `Θ₀` and `Θ₁` are defined on the negative disc bundle `D_δ`,
and for every `0 < ε ≤ δ` the characteristic maps `χ₀, χ₁ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`
of `Θ₀` and `Θ₁` (`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), read on the disc-sphere
pair of the gauge of size `ε` of `ν⁻`, satisfy

`(χ₁)_* = j_* ≫ A_* ≫ j_*⁻¹ ≫ (χ₀)_*`

on relative singular homology, with coefficients in any abelian category with coproducts, in every
degree. Here `j : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion into the Thom pair
(`TauCeti.gaugeDiscSpherePairMap`), an isomorphism on homology
(`TauCeti.isIso_singularHomologyMap_gaugeDiscSpherePairMap`), and `A_*` is induced by the map of
Thom pairs of `A` (`TauCeti.thomPairMapOfFiberwise`). The conditions under which these maps are
defined are taken as arguments, and any proofs of them may be supplied: the continuity and
normal-form conditions of the characteristic maps follow from those of `Θ₀` and `Θ₁` on `D_δ`,
and the gauge is a fibre gauge (`IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge`). -/
theorem exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g.toRiemannianMetric))
    (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ Θ₀.source ∧
      h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ Θ₁.source ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘ₀c : ContinuousOn Θ₀ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘ₀f' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘ₁c : ContinuousOn Θ₁ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘ₁f' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε))
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
        letI := hV.fiberBundle
        haveI := Fintype.ofFinite κ
        haveI := hV.vectorBundle
        haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
        TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘ₁c hΘ₁f')
            R n =
          TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n ≫
            TopPair.singularHomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S)
              (h.continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp hn
                (fun s ↦ hfs (i s)) hdim g hk Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f
                (κ → ℝ))) R n ≫
              inv (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n) ≫
                TopPair.singularHomologyMap
                  (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘ₀c
                    hΘ₀f') R n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  -- `Θ₀ ∘ L` attaches `D_ε` as `Θ₀` does, up to the negative block of `L` on the Thom pair.
  obtain ⟨δ₀, hδ₀, hδ₀Θ, -, hL⟩ :=
    h.exists_singularHomologyMap_negativeDiscCharacteristicMap_comp_eq hn hfs hdim g hV
      Θ₀.open_source hΘ₀z Θ₀.contMDiffOn.continuousOn hΘ₀f
      (continuous_verticalLinearization_symm_comp hk Θ₀ Θ₁ hΘ₀z hΘ₁z
        fun s ↦ (hΘ₁i s).trans (hΘ₀i s).symm)
      fun s v _ ↦ h.normalHessian_verticalLinearization hn hdim hk Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i
        hΘ₀f hΘ₁f s v
  -- `Θ₁` attaches `D_ε` through a map of pairs homotopic to that of `Θ₀ ∘ L`.
  obtain ⟨δ₁, hδ₁, hδ₁Θ, hΘLc, hΘLf, hH⟩ :=
    exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization hn h hfs hdim g hk Θ₀ Θ₁
      hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f (κ → ℝ)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁,
    (h.negativeDiscBundle_mono hn P _ (min_le_left _ _)).trans hδ₀Θ,
    (h.negativeDiscBundle_mono hn P _ (min_le_right _ _)).trans hδ₁Θ,
    fun ε hε hεδ hΘ₀c hΘ₀f' hΘ₁c hΘ₁f' hρ C _ _ _ R n ↦ ?_⟩
  have hD := h.negativeDiscBundle_mono hn P g.toRiemannianMetric (hεδ.trans (min_le_right _ _))
  obtain ⟨G⟩ := hH ε hε (hεδ.trans (min_le_right _ _)) hΘ₁c hΘ₁f' (hΘLc.mono hD)
    fun x hx ↦ hΘLf x (hD hx)
  rw [G.congr_singularHomologyMap R n]
  exact hL ε hε (hεδ.trans (min_le_left _ _)) hΘ₀c hΘ₀f' _ _ hρ R n

/-- **The characteristic maps of two Morse–Bott normal forms differ on cohomology by the negative
block of their transition.** Under the hypotheses of
`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock`, there is a `δ > 0`
such that both `Θ₀` and `Θ₁` are defined on the negative disc bundle `D_δ`, and for every
`0 < ε ≤ δ` the characteristic maps `χ₀, χ₁ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ₀` and
`Θ₁` satisfy

`(χ₁)^* = (χ₀)^* ≫ (j^*)⁻¹ ≫ A^* ≫ j^*`

on relative singular cohomology, with arbitrary coefficients, in every degree, where
`j : (D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` is the inclusion into the Thom pair and `A^*` is induced by the map of
Thom pairs of the negative block `A` of the vertical linearization of `Θ₀⁻¹ ∘ Θ₁`. -/
theorem exists_singularCohomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))
    (hk : 1 ≤ k)
    (Θ₀ Θ₁ : letI := i.normalSpaceFiberBundle hn hdim
      PartialDiffeomorph (J.prod 𝓘(ℝ, P)) I
        (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₀.source)
    (hΘ₁z : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ Θ₁.source)
    (hΘ₀i : ∀ s, Θ₀ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₁i : ∀ s, Θ₁ (zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s) = i s)
    (hΘ₀f : ∀ x ∈ Θ₀.source, f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ x ∈ Θ₁.source, f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ Θ₀.source ∧
      h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ Θ₁.source ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘ₀c : ContinuousOn Θ₀ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘ₀f' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₀ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘ₁c : ContinuousOn Θ₁ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘ₁f' : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ₁ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (Fin r → ℝ) ε))
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (K : Type*)
        [Ring K] [Linear K C] (N : C) (n : ℕ),
        letI := hV.fiberBundle
        haveI := hV.vectorBundle
        haveI := isIso_singularCohomologyMap_gaugeDiscSpherePairMap hρ R K N n
        TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε hΘ₁c hΘ₁f')
            n =
          TopPair.singularCohomologyMap
              (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε hΘ₀c hΘ₀f')
              n ≫
            inv (TopPair.singularCohomologyMap (R := R) (k := K) (M := N)
              (gaugeDiscSpherePairMap hρ) n) ≫
              TopPair.singularCohomologyMap (thomPairMapOfFiberwise (g := ContinuousMap.id S)
                (h.continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp hn
                  (fun s ↦ hfs (i s)) hdim g hk Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f
                  (Fin r → ℝ))) n ≫
                TopPair.singularCohomologyMap (gaugeDiscSpherePairMap hρ) n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  -- `Θ₀ ∘ L` attaches `D_ε` as `Θ₀` does, up to the negative block of `L` on the Thom pair.
  obtain ⟨δ₀, hδ₀, hδ₀Θ, hL⟩ :=
    h.exists_singularCohomologyMap_eq_comp_negativeDiscCharacteristicMap hn hfs hdim g hV
      Θ₀.open_source hΘ₀z Θ₀.contMDiffOn.continuousOn hΘ₀f _
      (continuous_verticalLinearization_symm_comp hk Θ₀ Θ₁ hΘ₀z hΘ₁z
        fun s ↦ (hΘ₁i s).trans (hΘ₀i s).symm)
      (fun s v _ ↦ (h.normalHessian_verticalLinearization hn hdim hk Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i
        hΘ₀f hΘ₁f s v).le)
      (h.continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp hn
        (fun s ↦ hfs (i s)) hdim g hk Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f (Fin r → ℝ))
      fun s v ↦ coe_negativeBlockContinuousLinearEquiv_apply hn _ s v
  -- `Θ₁` attaches `D_ε` through a map of pairs homotopic to that of `Θ₀ ∘ L`.
  obtain ⟨δ₁, hδ₁, hδ₁Θ, hΘLc, hΘLf, hH⟩ :=
    exists_homotopy_negativeDiscCharacteristicMap_verticalLinearization hn h hfs hdim g hk Θ₀ Θ₁
      hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f (Fin r → ℝ)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁,
    (h.negativeDiscBundle_mono hn P _ (min_le_left _ _)).trans hδ₀Θ,
    (h.negativeDiscBundle_mono hn P _ (min_le_right _ _)).trans hδ₁Θ,
    fun ε hε hεδ hΘ₀c hΘ₀f' hΘ₁c hΘ₁f' hρ C _ _ _ R K _ _ N n ↦ ?_⟩
  have hD := h.negativeDiscBundle_mono hn P g.toRiemannianMetric (hεδ.trans (min_le_right _ _))
  obtain ⟨G⟩ := hH ε hε (hεδ.trans (min_le_right _ _)) hΘ₁c hΘ₁f' (hΘLc.mono hD)
    fun x hx ↦ hΘLf x (hD hx)
  rw [G.congr_singularCohomologyMap R K N n]
  exact hL ε hε (hεδ.trans (min_le_left _ _))
    (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (Fin r → ℝ) hε (hΘLc.mono hD)
      fun x hx ↦ hΘLf x (hD hx))
    (IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply hn _ _ _ hε _ _) R K N n

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
