/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Transition
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair

/-!
# The twisted description of a Morse–Bott level under a change of normal form

Let `i : S → M` be a compact nondegenerate critical submanifold of a smooth function `f` with
critical value `c`, let `g` be a smooth fibre metric on its normal bundle, whose negative normal
spaces form a vector bundle `ν⁻` of rank `r`, and let `Θ` be a Morse–Bott normal form,
`f (Θ v) = c + ½ Hessₛ (v, v)` near the zero section of the normal bundle. Its characteristic maps
`χ : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`), together with the
Thom isomorphism with coefficients in the orientation local system `o(ν⁻)`, over any commutative
ring `K`, `ℤ` included,

`Hₚ(S; o(ν⁻) ⊗ K) ≅ Hₚ₊ᵣ(D_ε, S_ε; K)`

(`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`),
give Bott's description of the homology across the level. The metric and the disc bundles do not
involve the normal form, but the characteristic maps do.

Let `Θ₀` and `Θ₁` be two normal forms along `i`, let `L` be the vertical linearization of their
transition `Θ₀⁻¹ ∘ Θ₁`, and let `A` be its negative block, the fibrewise automorphism
`v ↦ P⁻ (L v)` of `ν⁻`, where `P⁻` projects onto `ν⁻` along the positive normal bundle
(`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv`).
On homology the characteristic maps of `Θ₀` and `Θ₁` differ by the action of `A` on the Thom pair
of `ν⁻` (`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock`, in the
namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`), and the twisted Thom
isomorphism turns that action into the change of coefficients along the automorphism of `o(ν⁻)`
induced by `A` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). So for all
small `ε` the twisted reading through `Θ₁` is that change of coefficients followed by the twisted
reading through `Θ₀` (`exists_inv_comp_negativeDiscCharacteristicMap_eq_negativeBlock`, in the same
namespace).

The same holds at a whole critical level. Let finitely many such submanifolds `i j : S j → M` lie on
the level `c`, with negative normal bundles `ν⁻ j` of ranks `r j`, and suppose that in degree `n`
the characteristic maps of normal forms `Θ₀ j` decompose the homology across the level, giving

`Hₙ({f ≤ c + ε}, {f ≤ c - ε}; K) ≅ ⨁_{r j ≤ n} H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`

(in the namespace `TauCeti.VectorBundleOrientationCover`,
`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`). Then the characteristic maps
of any other normal forms `Θ₁ j` decompose it as well, and the identification through the `Θ₁ j`,
followed by the direct sum of the changes of coefficients along the automorphisms of the
`o(ν⁻ j)` induced by the negative blocks, is the identification through the `Θ₀ j` (the theorem
`…_hom_comp_map_negativeBlock` in the namespace `TauCeti.SmoothEmbedding`, named after its
metric-change counterpart
`exists_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_comp_map`).
So Bott's twisted description of the homology across a critical level depends on the normal forms
only through these automorphisms of the coefficient systems. No orientation of the negative normal
bundles is assumed. The disc-bundle size and the fibre metric are compared in
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Shrink` and
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.MetricChange`.

## Main results

* `exists_inv_comp_negativeDiscCharacteristicMap_eq_negativeBlock`, in the namespace
  `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`: the twisted readings of the
  characteristic maps of two normal forms differ by the change of coefficients along the
  automorphism of `o(ν⁻)` induced by the negative block of their transition.
* `…_hom_comp_map_negativeBlock`, in the namespace `TauCeti.SmoothEmbedding`: the twisted
  descriptions of the homology across a level with several critical submanifolds, through two
  families of normal forms, differ by the direct sum of these changes of coefficients.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3, Lemma 3.6.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module Set
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S] [ChartedSpace H' S]
  [IsManifold J ∞ S] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {f : M → ℝ} {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0) {k : ℕ∞ω}

/-- **The twisted readings of the characteristic maps of two Morse–Bott normal forms differ by the
change of coefficients along the negative block of their transition.** Let `i` be a compact
nondegenerate critical submanifold of a smooth function `f` on a boundaryless manifold, and let `g`
be a smooth fibre metric on its normal bundle, whose negative normal spaces have continuous local
frames indexed by a finite type `κ`, so that they form a vector bundle `ν⁻` of rank `r = |κ|`. Let
`Θ₀` and `Θ₁` be `C^k` partial diffeomorphisms (`k ≥ 1`) from the total space of the normal bundle
to `M`, each defined on a neighbourhood of the zero section and sending `0_s` to `i s`, which put
`f` in the Morse–Bott normal form `f (Θ v) = c + ½ Hessₛ (v, v)`, and let `A` be the negative block
of the vertical linearization of `Θ₀⁻¹ ∘ Θ₁` (`negativeBlockContinuousLinearEquiv`).

Then there is a `δ > 0` such that both `Θ₀` and `Θ₁` are defined on the negative disc bundle
`D_δ`, and for every `0 < ε ≤ δ`, every commutative ring `K` and every degree `p` the following
holds. Read `Hₚ₊ᵣ(D_ε, S_ε; K)` as `Hₚ(S; o(ν⁻) ⊗ K)`
(`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`, for
an orientation `o` of the model fibre). Then this reading followed by the characteristic map `χ₁` of
`Θ₁` is the change of coefficients along the automorphism of `o(ν⁻)` induced by `A`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`), followed by the reading and
the characteristic map `χ₀` of `Θ₀`, as maps into `Hₚ₊ᵣ({f ≤ c + ε}, {f ≤ c - ε}; K)`. No
orientation of `ν⁻` is assumed. The conditions under which the maps are defined are taken as
arguments, and any proofs of them may be supplied, as in
`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock`. -/
theorem exists_inv_comp_negativeDiscCharacteristicMap_eq_negativeBlock
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type u} [Fintype κ]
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
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    haveI hκ : Fintype.card (Fin (Fintype.card κ)) = finrank ℝ (κ → ℝ) :=
      (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm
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
        (K : Type u) [CommRing K] (o : Orientation ℝ (κ → ℝ) (Fin (Fintype.card κ))) (p : ℕ),
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hκ K o hρ p).inv ≫
          TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘ₁c hΘ₁f')
            (ModuleCat.of K K) (p + finrank ℝ (κ → ℝ)) =
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise K hκ hκ
            (h.continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp hn
              (fun s ↦ hfs (i s)) hdim g hk Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f
              (κ → ℝ))).inv p ≫
          (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology hκ K o hρ p).inv ≫
            TopPair.singularHomologyMap
              (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘ₀c hΘ₀f')
              (ModuleCat.of K K) (p + finrank ℝ (κ → ℝ)) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  obtain ⟨δ, hδ, hδ₀, hδ₁, hχ⟩ :=
    h.exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock hn hfs hdim g hV hk
      Θ₀ Θ₁ hΘ₀z hΘ₁z hΘ₀i hΘ₁i hΘ₀f hΘ₁f
  refine ⟨δ, hδ, hδ₀, hδ₁, fun ε hε hεδ hΘ₀c hΘ₀f' hΘ₁c hΘ₁f' hρ K _ o p ↦ ?_⟩
  have hκ := (Fintype.card_fin (Fintype.card κ)).trans (finrank_fintype_fun_eq_card ℝ).symm
  -- On homology `χ₁ = j_* ≫ A_* ≫ j_*⁻¹ ≫ χ₀`, and `j_* ≫ A_* ≫ j_*⁻¹` is the change of
  -- coefficients along `A` under the twisted Thom isomorphism.
  rw [hχ ε hε hεδ hΘ₀c hΘ₀f' hΘ₁c hΘ₁f' hρ (ModuleCat.of K K), Iso.inv_comp_eq,
    ← gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom_naturality_thomPair_assoc hκ K o hρ
      _ hρ p, Iso.hom_inv_id_assoc]

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

namespace TauCeti.SmoothEmbedding

open IsNondegenerateCriticalSubmanifold

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {F G P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (G j)] {J : ∀ j, ModelWithCorners ℝ (F j) (G j)}
  [∀ j, (J j).Boundaryless]
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (G j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0) {k : ℕ∞ω}

/-- **The twisted description of the homology across a Morse–Bott level under a change of normal
forms.** Let `i j : S j → M`, for `j` in a finite type, be compact nondegenerate critical
submanifolds of a smooth function `f` on a boundaryless manifold, and for each `j` let `g j` be a
smooth fibre metric on the normal bundle of `i j`, whose negative normal spaces have continuous
local frames indexed by a finite type `κ j`, so that they form a vector bundle `ν⁻ j` of rank
`|κ j|`. For each `j` let `Θ₀ j` and `Θ₁ j` be `C^k` partial diffeomorphisms (`k ≥ 1`) from the
total space of the normal bundle of `i j` to `M`, each defined on a neighbourhood of the zero
section and sending `0_s` to `i j s`, which put `f` in the Morse–Bott normal form
`f (Θ v) = c + ½ Hessₛ (v, v)`, and let `A j` be the negative block of the vertical linearization
of `(Θ₀ j)⁻¹ ∘ Θ₁ j` (`IsNondegenerateCriticalSubmanifold.negativeBlockContinuousLinearEquiv`).

Then there is a `δ > 0` such that `Θ₀ j` and `Θ₁ j` are defined on the negative disc bundle `D_δ`
of every `i j`, and for every `0 < ε ≤ δ`, every commutative ring `K`, for instance `ℤ`, and every
degree `d` the following holds. Suppose that the characteristic maps of the `Θ₀ j` decompose
`H_d({f ≤ c + ε}, {f ≤ c - ε}; K)` as the direct sum of the homologies of the disc-sphere pairs,
which identifies it with `⨁_{|κ j| ≤ d} H_{d - |κ j|}(S j; o(ν⁻ j) ⊗ K)` (in the namespace
`TauCeti.VectorBundleOrientationCover`,
`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`). Then the characteristic maps
of the `Θ₁ j` decompose it as well, and the identification through the `Θ₁ j`, followed by the
direct sum of the changes of coefficients along the automorphisms of the `o(ν⁻ j)` induced by the
`A j` (`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`), is the
identification through the `Θ₀ j`. No orientation of the negative normal bundles is assumed. The
conditions under which the maps are defined are taken as arguments, and any proofs of them may be
supplied. -/
theorem
exists_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_comp_map_negativeBlock
    [Finite ι] [∀ j, T2Space (S j)] [∀ j, CompactSpace (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {c : ℝ}
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
    (g : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      letI := (i j).normalSpaceVectorBundle hn (hdim j)
      ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      letI := (i j).normalSpaceVectorBundle hn (hdim j)
      HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (hk : 1 ≤ k)
    (Θ₀ Θ₁ : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M k)
    (hΘ₀z : ∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ₀ j).source)
    (hΘ₁z : ∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ₁ j).source)
    (hΘ₀i : ∀ j s, Θ₀ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s)
    (hΘ₁i : ∀ j s, Θ₁ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s)
    (hΘ₀f : ∀ j, ∀ x ∈ (Θ₀ j).source,
      f (Θ₀ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
    (hΘ₁f : ∀ j, ∀ x ∈ (Θ₁ j).source,
      f (Θ₁ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    haveI hκ : ∀ j, Fintype.card (Fin (Fintype.card (κ j))) = finrank ℝ (κ j → ℝ) :=
      fun _ ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm
    ∃ δ > 0, (∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric δ ⊆ (Θ₀ j).source ∧
        (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric δ ⊆ (Θ₁ j).source) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘ₀c : ∀ j,
          ContinuousOn (Θ₀ j) ((h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))
        (hΘ₀f' : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε,
          f (Θ₀ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
        (hΘ₁c : ∀ j,
          ContinuousOn (Θ₁ j) ((h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))
        (hΘ₁f' : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε,
          f (Θ₁ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
        (hρ : ∀ j, IsFiberGauge ((h j).negativeNormalGauge hn (g j).toRiemannianMetric (κ j → ℝ) ε))
        (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))
        (d : ℕ),
        ∀ (hψ₀ : IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
          ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ) hε (hΘ₀c j)
            (hΘ₀f' j)) (ModuleCat.of K K) d)),
        ∃ hψ₁ : IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
          ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ) hε (hΘ₁c j)
            (hΘ₁f' j)) (ModuleCat.of K K) d),
          (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              hκ K o hρ (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ)
                hε (hΘ₁c j) (hΘ₁f' j)) d).hom ≫
            biproduct.map (fun j : {j // Fintype.card (κ j) ≤ d} ↦
              twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise K (hκ j) (hκ j)
                ((h j).continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp
                  hn (fun s ↦ hfs (i j s)) (hdim j) (g j) hk (Θ₀ j) (Θ₁ j) (hΘ₀z j) (hΘ₁z j)
                  (hΘ₀i j) (hΘ₁i j) (hΘ₀f j) (hΘ₁f j) (κ j → ℝ))).inv
                (d - Fintype.card (κ j))) =
          (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              hκ K o hρ (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ)
                hε (hΘ₀c j) (hΘ₀f' j)) d).hom := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ)
    ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  choose δ₀ hδ₀ hδ₀Θ₀ hδ₀Θ₁ hχ using fun j ↦
    (h j).exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeBlock hn hfs (hdim j)
      (g j) (hV j) hk (Θ₀ j) (Θ₁ j) (hΘ₀z j) (hΘ₁z j) (hΘ₀i j) (hΘ₁i j) (hΘ₀f j) (hΘ₁f j)
  obtain ⟨δ, hδ, hδj⟩ : ∃ δ > 0, ∀ j, δ ≤ δ₀ j :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and <| nhdsWithin_le_nhds <|
      Filter.eventually_all.2 fun j ↦ eventually_le_nhds (hδ₀ j)).exists
  refine ⟨δ, hδ, fun j ↦ ⟨((h j).negativeDiscBundle_mono hn (P j) _ (hδj j)).trans (hδ₀Θ₀ j),
      ((h j).negativeDiscBundle_mono hn (P j) _ (hδj j)).trans (hδ₀Θ₁ j)⟩,
    fun ε hε hεδ hΘ₀c hΘ₀f' hΘ₁c hΘ₁f' hρ K _ o d hψ₀ ↦ ?_⟩
  have hχε (j : ι) := hχ j ε hε (hεδ.trans (hδj j)) (hΘ₀c j) (hΘ₀f' j) (hΘ₁c j) (hΘ₁f' j) (hρ j)
    (ModuleCat.of K K) d
  -- On each piece the characteristic map of `Θ₁ j` is the isomorphism `j_* ≫ A_* ≫ j_*⁻¹` followed
  -- by that of `Θ₀ j`, so the characteristic maps of the `Θ₁ j` decompose the homology as well.
  let e (j : ι) :=
    haveI := isIso_singularHomologyMap_gaugeDiscSpherePairMap (hρ j) (ModuleCat.of K K) d
    let hA := (h j).continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp
      hn (fun s ↦ hfs (i j s)) (hdim j) (g j) hk (Θ₀ j) (Θ₁ j) (hΘ₀z j) (hΘ₁z j) (hΘ₀i j) (hΘ₁i j)
      (hΘ₀f j) (hΘ₁f j) (κ j → ℝ)
    asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ j)) (ModuleCat.of K K) d) ≪≫
      TopPair.singularHomologyMapIso (ModuleCat.of K K)
        (thomPairIsoOfFiberwise hA (continuous_bundle_symm _ hA)) d ≪≫
      (asIso
        (TopPair.singularHomologyMap (gaugeDiscSpherePairMap (hρ j)) (ModuleCat.of K K) d)).symm
  have hψ₁ : IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
      ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ) hε (hΘ₁c j)
        (hΘ₁f' j)) (ModuleCat.of K K) d) :=
    (isIso_biproductDesc_iff_of_comp_eq (fun j ↦ (e j).hom) (𝟙 _) fun j ↦ by
      simp [e, hχε j]).2 hψ₀
  refine ⟨hψ₁, ?_⟩
  -- The naturality of the level-wide identification along the identity of the level, through the
  -- Thom pairs, reduces the claim to the comparison `hχ` of the characteristic maps of each piece.
  have hnat :=
    singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_thomPair
      (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o hρ
      (fun _ ↦ finrank_fintype_fun_eq_card ℝ) (fun j ↦ (h j).negativeDiscCharacteristicMap hn
        (g j).toRiemannianMetric (κ j → ℝ) hε (hΘ₀c j) (hΘ₀f' j)) hρ
      (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ) hε
        (hΘ₁c j) (hΘ₁f' j))
      (fun j ↦ (h j).continuous_negativeBlockContinuousLinearEquiv_verticalLinearization_symm_comp
        hn (fun s ↦ hfs (i j s)) (hdim j) (g j) hk (Θ₀ j) (Θ₁ j) (hΘ₀z j) (hΘ₁z j) (hΘ₀i j)
        (hΘ₁i j) (hΘ₀f j) (hΘ₁f j) (κ j → ℝ))
      (𝟙 _) d fun j ↦ by rw [TopPair.singularHomologyMap_id, Category.comp_id, hχε j]
  simpa only [TopPair.singularHomologyMap_id, Category.id_comp] using hnat.symm

end TauCeti.SmoothEmbedding
