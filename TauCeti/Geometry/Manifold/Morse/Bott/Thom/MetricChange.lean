/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.NegativeBlock
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair

/-!
# The twisted description of a Morse–Bott level does not depend on the fibre metric

Let `i : S → M` be a compact nondegenerate critical submanifold of a smooth function `f` with
critical value `c`, and let `Θ` be a Morse–Bott normal form, `f (Θ v) = c + ½ Hessₛ (v, v)` near
the zero section of the normal bundle. A smooth fibre metric `g` on the normal bundle selects the
negative normal bundle `ν⁻_g`, of rank `r`, its negative disc-sphere pairs `(D_ε, S_ε)` and the
characteristic maps `ψ_g : (D_ε, S_ε) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` of `Θ`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscCharacteristicMap`). Through the
Thom isomorphism with coefficients in the orientation local system `o(ν⁻_g)`, over any commutative
ring `K`, `ℤ` included,

`Hₚ(S; o(ν⁻_g) ⊗ K) ≅ Hₚ₊ᵣ(D_ε, S_ε; K)`

(`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`),
and `ψ_g` carries this into the homology across the level. This is Bott's description of that
homology. The normal form does not involve the metric, but `ν⁻_g`, its disc bundles and so this
reading do.

For a second smooth fibre metric `g'`, projecting along the positive normal bundle of `g'` is an
isomorphism `B : ν⁻_g ≃ ν⁻_{g'}`
(`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquiv`), and it
induces an isomorphism of orientation local systems `o(ν⁻_g) ≅ o(ν⁻_{g'})`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`). This file shows that the
two readings differ exactly by the change of coefficients along it: for all small `ε`, the
twisted reading through `g` is the change of coefficients followed by the twisted reading through
`g'` (in the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`,
`exists_inv_comp_negativeDiscCharacteristicMap_eq_twistedHomologyCoefficientMap_comp`). On the
Thom pairs, the characteristic maps for `g` and `g'` differ by the map of Thom pairs of `B`
(`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv`), and the
twisted Thom isomorphism is natural along `B` (in the namespace
`TauCeti.VectorBundleOrientationCover`,
`thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise`).
Since `B` is a homeomorphism of Thom pairs, `ψ_g` is also an isomorphism between the homologies of
the disc-sphere pairs for `g` and `g'` followed by `ψ_{g'}`, in any coefficients
(`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_hom_comp`), so `ψ_g` and `ψ_{g'}`
are isomorphisms on homology together.

The same holds at a whole critical level. Let finitely many such submanifolds `i j : S j → M` lie on
the level `c`, with negative normal bundles `ν⁻_g j` of ranks `r j`, and suppose that in degree `n`
the characteristic maps for the metrics `g j` decompose the homology across the level, giving

`Hₙ({f ≤ c + ε}, {f ≤ c - ε}; K) ≅ ⨁_{r j ≤ n} H_{n - r j}(S j; o(ν⁻_g j) ⊗ K)`

(in the namespace `TauCeti.VectorBundleOrientationCover`,
`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`). Then the characteristic
maps for any other metrics `g' j` decompose it as well, and the two identifications differ by the
direct sum of the changes of coefficients along `o(ν⁻_g j) ≅ o(ν⁻_{g'} j)` (in the namespace
`TauCeti.SmoothEmbedding`,
`exists_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_comp_map`).
So Bott's twisted description of the homology across a critical level does not depend on the
fibre metrics, up to the canonical identification of the coefficient systems. No orientation of
the negative normal bundles is assumed.

## Main results

* `exists_inv_comp_negativeDiscCharacteristicMap_eq_twistedHomologyCoefficientMap_comp`,
  in the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`: the twisted
  readings of the characteristic maps of one normal form for two fibre metrics differ by the
  change of coefficients along `o(ν⁻_g) ≅ o(ν⁻_{g'})`.
* `exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_hom_comp`, in the same namespace:
  on homology, the characteristic maps for two fibre metrics differ by an isomorphism between the
  homologies of the disc-sphere pairs.
* `exists_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_comp_map`, in the
  namespace `TauCeti.SmoothEmbedding`: the twisted descriptions of the homology across a level
  with several critical submanifolds, through two families of fibre metrics, differ by the direct
  sum of these changes of coefficients.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module Set
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' H' P : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] [IsManifold J ∞ S]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {f : M → ℝ}
  {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- **The twisted readings of a Morse–Bott characteristic map for two fibre metrics differ by the
change of coefficients.** Let `i` be a compact nondegenerate critical submanifold of a smooth
function `f` on a boundaryless manifold, and let `g` and `g'` be two smooth fibre metrics on its
normal bundle, whose negative normal spaces have continuous local frames indexed by a finite type
`κ`, so that they form vector bundles `ν⁻_g` and `ν⁻_{g'}` of rank `r = |κ|`. Let `Θ` be a map
from the total space of the normal bundle to `M`, continuous on an open neighbourhood `O` of the
zero section, with `f (Θ x) = c + ½ Hessₛ (x, x)` on `O`, and let
`B : ν⁻_g ≃ ν⁻_{g'}` be the projection along the positive normal bundle of `g'`
(`negativeNormalSpaceEquiv`).

Then there is a `δ > 0` such that the negative disc bundles `D_δ` for `g` and for `g'` lie in `O`,
and for every `0 < ε ≤ δ`, every commutative ring `K` and every degree `p` the following holds.
Read `Hₚ₊ᵣ(D_ε, S_ε; K)` as `Hₚ(S; o(ν⁻_g) ⊗ K)` for `g` and as `Hₚ(S; o(ν⁻_{g'}) ⊗ K)` for `g'`
(`TauCeti.VectorBundleOrientationCover.gaugeDiscSpherePairSingularHomologyIsoTwistedHomology`,
for an orientation `o` of the model fibre). Then the reading for `g` followed by the
characteristic map `ψ_g` is the change of coefficients along the isomorphism
`o(ν⁻_g) ≅ o(ν⁻_{g'})` induced by `B`
(`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`), followed by the reading for
`g'` and `ψ_{g'}`, as maps into `Hₚ₊ᵣ({f ≤ c + ε}, {f ≤ c - ε}; K)`. No orientation of the
negative normal bundles is assumed. The conditions under which the maps are defined are taken as
arguments, and any proofs of them may be supplied, as in
`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv`. -/
theorem exists_inv_comp_negativeDiscCharacteristicMap_eq_twistedHomologyCoefficientMap_comp
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type u} [Fintype κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g.toRiemannianMetric))
    (hV' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g'.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
    letI := hV'.fiberBundle
    haveI := hV'.vectorBundle
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O ∧
      h.negativeDiscBundle hn P g'.toRiemannianMetric δ ⊆ O ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘc' : ContinuousOn Θ (h.negativeDiscBundle hn P g'.toRiemannianMetric ε))
        (hΘf' : ∀ x ∈ h.negativeDiscBundle hn P g'.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hρ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε))
        (hρ' : IsFiberGauge (h.negativeNormalGauge hn g'.toRiemannianMetric (κ → ℝ) ε))
        (K : Type u) [CommRing K] (o : Orientation ℝ (κ → ℝ) (Fin (Fintype.card κ))) (p : ℕ),
        haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
        haveI : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
        (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology
            ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o hρ p).inv ≫
          TopPair.singularHomologyMap
            (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘc hΘf)
            (ModuleCat.of K K) (p + finrank ℝ (κ → ℝ)) =
        twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise K
            ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm)
            ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm)
            (φ := fun s ↦ (h.negativeNormalSpaceEquiv hn g.toRiemannianMetric
              g'.toRiemannianMetric s).toContinuousLinearEquiv)
            (h.continuous_negativeNormalSpaceEquiv hn (k := ∞) (by simp)
              (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g' g
              (h.manifoldMorseIndex_eq_card_of_hasLocalSubbundleFrames hn _ hV'))).inv p ≫
          (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology
            ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o hρ' p).inv ≫
            TopPair.singularHomologyMap
              (h.negativeDiscCharacteristicMap hn g'.toRiemannianMetric (κ → ℝ) hε hΘc' hΘf')
              (ModuleCat.of K K) (p + finrank ℝ (κ → ℝ)) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
  let := hV'.fiberBundle
  have := hV'.vectorBundle
  obtain ⟨δ, hδ, hδO, hδO', hχ⟩ :=
    h.exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv hn hfs
      hdim g g' hV' hO hzO hΘ hΘf
  refine ⟨δ, hδ, hδO, hδO', fun ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ' K _ o p ↦ ?_⟩
  have hκ := (Fintype.card_fin (Fintype.card κ)).trans (finrank_fintype_fun_eq_card ℝ).symm
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ' (ModuleCat.of K K)
    (p + finrank ℝ (κ → ℝ))
  -- The Thom isomorphism `T'` of `ν⁻_{g'}` is `j'_*⁻¹` followed by the reading through `g'`.
  have hT' := (IsIso.eq_inv_comp _).2
    (gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom hκ K o hρ' p).symm
  -- On the Thom pairs `ψ_g = j_* ≫ B_* ≫ j'_*⁻¹ ≫ ψ_{g'}`, and `B_*` intertwines the twisted Thom
  -- isomorphisms of `ν⁻_g` and `ν⁻_{g'}` with the change of coefficients.
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  have hnat :=
    thomPairSingularHomologyIsoTwistedHomologyOfClass_twistedThomClass_thomPairMapOfFiberwise hκ
      (φ := fun s ↦ (h.negativeNormalSpaceEquiv hn g.toRiemannianMetric
        g'.toRiemannianMetric s).toContinuousLinearEquiv)
      (h.continuous_negativeNormalSpaceEquiv hn (k := ∞) (by simp)
        (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g' g
        (h.manifoldMorseIndex_eq_card_of_hasLocalSubbundleFrames hn _ hV')) K o p
  rw [Iso.inv_comp_eq, hχ ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ',
    gaugeDiscSpherePairSingularHomologyIsoTwistedHomology_hom, Category.assoc,
    ← reassoc_of% hnat, hT', Category.assoc, Iso.hom_inv_id_assoc]

/-- **The characteristic maps of a Morse–Bott normal form for two fibre metrics agree on homology up
to an isomorphism.** Under the hypotheses of
`exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv`, with local
frames indexed by `κ` for the negative normal spaces of both metrics `g` and `g'`, there is a
`δ > 0` such that for every `0 < ε ≤ δ`, with coefficients in any abelian category with
coproducts and in every degree, the characteristic map `ψ_g` of `Θ` for `g` is an isomorphism
`Hₙ(D_ε, S_ε) ≅ Hₙ(D'_ε, S'_ε)` between the homologies of the negative disc-sphere pairs for `g` and
for `g'`, followed by the characteristic map `ψ_{g'}` for `g'`. So `ψ_g` and `ψ_{g'}` have the
same image on homology, and one is an isomorphism on homology exactly when the other is. -/
theorem exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_hom_comp
    [T2Space S] [CompactSpace S] (h : i.IsNondegenerateCriticalSubmanifold f)
    (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ E')
    (g g' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn)
    {κ : Type*} [Finite κ]
    (hV : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g.toRiemannianMetric))
    (hV' : letI := i.normalSpaceFiberBundle hn hdim
      letI := i.normalSpaceVectorBundle hn hdim
      HasLocalSubbundleFrames P κ (h.negativeNormalSpace hn g'.toRiemannianMetric))
    {c : ℝ} {Θ : TotalSpace P (fun s ↦ i.isImmersion.NormalSpace s hn) → M}
    {O : Set (TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn)}
    (hO : letI := i.normalSpaceFiberBundle hn hdim
      IsOpen O)
    (hzO : ∀ s, zeroSection P (fun s ↦ i.isImmersion.NormalSpace s hn) s ∈ O)
    (hΘ : letI := i.normalSpaceFiberBundle hn hdim
      ContinuousOn Θ O)
    (hΘf : ∀ x ∈ O, f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) :
    letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
    ∃ δ > 0, h.negativeDiscBundle hn P g.toRiemannianMetric δ ⊆ O ∧
      h.negativeDiscBundle hn P g'.toRiemannianMetric δ ⊆ O ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ContinuousOn Θ (h.negativeDiscBundle hn P g.toRiemannianMetric ε))
        (hΘf : ∀ x ∈ h.negativeDiscBundle hn P g.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (hΘc' : ContinuousOn Θ (h.negativeDiscBundle hn P g'.toRiemannianMetric ε))
        (hΘf' : ∀ x ∈ h.negativeDiscBundle hn P g'.toRiemannianMetric ε,
          f (Θ x) = c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd)
        (_ : IsFiberGauge (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε))
        (_ : IsFiberGauge (h.negativeNormalGauge hn g'.toRiemannianMetric (κ → ℝ) ε))
        {C : Type v} [Category.{w} C] [HasCoproducts.{u} C] [Abelian C] (R : C) (n : ℕ),
        haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
        haveI : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
        ∃ e : TopPair.singularHomology
              (gaugeDiscSpherePair (h.negativeNormalGauge hn g.toRiemannianMetric (κ → ℝ) ε)) R n ≅
            TopPair.singularHomology
              (gaugeDiscSpherePair (h.negativeNormalGauge hn g'.toRiemannianMetric (κ → ℝ) ε)) R n,
          TopPair.singularHomologyMap
              (h.negativeDiscCharacteristicMap hn g.toRiemannianMetric (κ → ℝ) hε hΘc hΘf) R n =
            e.hom ≫ TopPair.singularHomologyMap
              (h.negativeDiscCharacteristicMap hn g'.toRiemannianMetric (κ → ℝ) hε hΘc' hΘf')
              R n := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := subbundleTopology P (F' := κ → ℝ) (h.negativeNormalSpace hn g'.toRiemannianMetric)
  have := Fintype.ofFinite κ
  let := hV.fiberBundle
  have := hV.vectorBundle
  let := hV'.fiberBundle
  have := hV'.vectorBundle
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  obtain ⟨δ, hδ, hδO, hδO', hχ⟩ :=
    h.exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_negativeNormalSpaceEquiv hn hfs
      hdim g g' hV' hO hzO hΘ hΘf
  refine ⟨δ, hδ, hδO, hδO', fun ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ' C _ _ _ R n ↦ ?_⟩
  -- `B` is a homeomorphism of the Thom pairs, so `j_* ≫ B_* ≫ j'_*⁻¹` is an isomorphism.
  let φ (s : S) := (h.negativeNormalSpaceEquiv hn g.toRiemannianMetric
    g'.toRiemannianMetric s).toContinuousLinearEquiv
  have hB := h.continuous_negativeNormalSpaceEquiv hn (k := ∞) (by simp)
    (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g' g (F'' := κ → ℝ)
    (h.manifoldMorseIndex_eq_card_of_hasLocalSubbundleFrames hn _ hV')
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ R n
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMap hρ' R n
  refine ⟨asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ) R n) ≪≫
    TopPair.singularHomologyMapIso R
      (thomPairIsoOfFiberwise (φ := φ) hB (continuous_bundle_symm φ hB)) n ≪≫
    (asIso (TopPair.singularHomologyMap (gaugeDiscSpherePairMap hρ') R n)).symm, ?_⟩
  rw [hχ ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ' R n]
  simp only [Iso.trans_hom, asIso_hom, TopPair.singularHomologyMapIso_hom,
    thomPairIsoOfFiberwise_hom, Iso.symm_hom, asIso_inv, Category.assoc]

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

namespace TauCeti.SmoothEmbedding

open IsNondegenerateCriticalSubmanifold

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {F G P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (G j)] {J : ∀ j, ModelWithCorners ℝ (F j) (G j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (G j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- **The twisted description of the homology across a Morse–Bott level does not depend on the
fibre metrics.** Let `i j : S j → M`, for `j` in a finite type, be compact nondegenerate critical
submanifolds of a smooth function `f` on a boundaryless manifold, and for each `j` let `g j` and
`g' j` be two smooth fibre metrics on the normal bundle of `i j`, whose negative normal spaces have
continuous local frames indexed by a finite type `κ j`, so that they form vector bundles
`ν⁻_g j` and `ν⁻_{g'} j` of rank `|κ j|`. Let `Θ j` be continuous on an open neighbourhood `O j` of
the zero section, with `f (Θ j x) = c + ½ Hessₛ (x, x)` on `O j`.

Then there is a `δ > 0` such that the negative disc bundles `D_δ` of every `i j` for `g j` and for
`g' j` lie in `O j`, and for every `0 < ε ≤ δ`, every commutative ring `K`, for instance `ℤ`, and
every degree `d` the following holds. Suppose that the characteristic maps of the `Θ j` for the
metrics `g j` decompose `H_d({f ≤ c + ε}, {f ≤ c - ε}; K)` as the direct sum of the homologies of
the disc-sphere pairs, which identifies it with `⨁_{|κ j| ≤ d} H_{d - |κ j|}(S j; o(ν⁻_g j) ⊗ K)`
(in the namespace `TauCeti.VectorBundleOrientationCover`,
`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`). Then the characteristic maps
for the metrics `g' j` decompose it as well, and the identification through the `g j`, followed
by the direct sum of the changes of coefficients along the isomorphisms `o(ν⁻_g j) ≅ o(ν⁻_{g'} j)`
induced by the projections `ν⁻_g j ≃ ν⁻_{g'} j` along the positive normal bundles of the `g' j`
(`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquiv`,
`TauCeti.VectorBundleOrientationCover.signLocalSystemIsoOfFiberwise`), is the identification
through the `g' j`. No orientation of the negative normal bundles is assumed. The conditions under
which the maps are defined are taken as arguments, and any proofs of them may be supplied. -/
theorem exists_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_comp_map
    [Finite ι] [∀ j, T2Space (S j)] [∀ j, CompactSpace (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
    (g g' : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      letI := (i j).normalSpaceVectorBundle hn (hdim j)
      ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      letI := (i j).normalSpaceVectorBundle hn (hdim j)
      HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (hV' : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      letI := (i j).normalSpaceVectorBundle hn (hdim j)
      HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g' j).toRiemannianMetric))
    {c : ℝ} {Θ : ∀ j, TotalSpace (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) → M}
    {O : ∀ j, Set (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)}
    (hO : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      IsOpen (O j))
    (hzO : ∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ O j)
    (hΘ : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
      ContinuousOn (Θ j) (O j))
    (hΘf : ∀ j, ∀ x ∈ O j, f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) :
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
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g' j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g' j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g' j).toRiemannianMetric s :=
      fun j ↦ (hV' j).fiberBundle
    ∃ δ > 0, (∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric δ ⊆ O j ∧
        (h j).negativeDiscBundle hn (P j) (g' j).toRiemannianMetric δ ⊆ O j) ∧
      ∀ ε (hε : 0 < ε), ε ≤ δ →
      ∀ (hΘc : ∀ j,
          ContinuousOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))
        (hΘf : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε,
          f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
        (hΘc' : ∀ j,
          ContinuousOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g' j).toRiemannianMetric ε))
        (hΘf' : ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g' j).toRiemannianMetric ε,
          f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
        (hρ : ∀ j, IsFiberGauge ((h j).negativeNormalGauge hn (g j).toRiemannianMetric (κ j → ℝ) ε))
        (hρ' : ∀ j,
          IsFiberGauge ((h j).negativeNormalGauge hn (g' j).toRiemannianMetric (κ j → ℝ) ε))
        (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))
        (d : ℕ),
        haveI : ∀ j, VectorBundle ℝ (κ j → ℝ)
            fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
          fun j ↦ (hV j).vectorBundle
        haveI : ∀ j, VectorBundle ℝ (κ j → ℝ)
            fun s ↦ (h j).negativeNormalSpace hn (g' j).toRiemannianMetric s :=
          fun j ↦ (hV' j).vectorBundle
        haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
        haveI : ∀ j, IsManifold (J j) (∞ + 1) (S j) := fun _ ↦ .of_le (n := ∞) (by simp)
        ∀ (hψ : IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
          ((h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ) hε (hΘc j)
            (hΘf j)) (ModuleCat.of K K) d)),
        ∃ hψ' : IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
          ((h j).negativeDiscCharacteristicMap hn (g' j).toRiemannianMetric (κ j → ℝ) hε (hΘc' j)
            (hΘf' j)) (ModuleCat.of K K) d),
          (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o hρ
              (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ) hε
                (hΘc j) (hΘf j)) d).hom ≫
            biproduct.map (fun j : {j // Fintype.card (κ j) ≤ d} ↦
              twistedHomologyCoefficientMap (signLocalSystemIsoOfFiberwise K
                ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm)
                ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm)
                (φ := fun s ↦ ((h j).negativeNormalSpaceEquiv hn (g j).toRiemannianMetric
                  (g' j).toRiemannianMetric s).toContinuousLinearEquiv)
                ((h j).continuous_negativeNormalSpaceEquiv hn (k := ∞) (by simp)
                  (fun s ↦ (hfs (i j s)).of_le (by simp)) (hdim j) (g' j) (g j)
                  ((h j).manifoldMorseIndex_eq_card_of_hasLocalSubbundleFrames hn _
                    (hV' j)))).inv (d - Fintype.card (κ j))) =
          (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o hρ'
              (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
              (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g' j).toRiemannianMetric (κ j → ℝ)
                hε (hΘc' j) (hΘf' j)) d).hom := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ)
    ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ)
    ((h j).negativeNormalSpace hn (g' j).toRiemannianMetric)
  let _ (j : ι) := (hV' j).fiberBundle
  have _ (j : ι) := (hV' j).vectorBundle
  choose δ₁ hδ₁ hδ₁O hδ₁O' he using fun j ↦
    (h j).exists_singularHomologyMap_negativeDiscCharacteristicMap_eq_hom_comp hn hfs (hdim j)
      (g j) (g' j) (hV j) (hV' j) (hO j) (hzO j) (hΘ j) (hΘf j)
  choose δ₂ hδ₂ _ _ htw using fun j ↦
    (h j).exists_inv_comp_negativeDiscCharacteristicMap_eq_twistedHomologyCoefficientMap_comp hn
      hfs (hdim j) (g j) (g' j) (hV j) (hV' j) (hO j) (hzO j) (hΘ j) (hΘf j)
  obtain ⟨δ, hδ, hδj⟩ : ∃ δ > 0, ∀ j, δ ≤ δ₁ j ∧ δ ≤ δ₂ j := by
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨1, one_pos, isEmptyElim⟩
    obtain ⟨j₀, hj₀⟩ := Finite.exists_min fun j ↦ min (δ₁ j) (δ₂ j)
    exact ⟨_, lt_min (hδ₁ j₀) (hδ₂ j₀), fun j ↦ le_min_iff.1 (hj₀ j)⟩
  refine ⟨δ, hδ, fun j ↦ ⟨((h j).negativeDiscBundle_mono hn (P j) _ (hδj j).1).trans (hδ₁O j),
      ((h j).negativeDiscBundle_mono hn (P j) _ (hδj j).1).trans (hδ₁O' j)⟩,
    fun ε hε hεδ hΘc hΘf₁ hΘc' hΘf' hρ hρ' K _ o d hψ ↦ ?_⟩
  let R := ModuleCat.of K K
  -- On each piece the characteristic map for `g` is an isomorphism `e j` followed by the one for
  -- `g'`, so the characteristic maps for the `g' j` decompose the homology as well.
  choose e he using fun j ↦ he j ε hε (hεδ.trans (hδj j).1) (hΘc j) (hΘf₁ j) (hΘc' j) (hΘf' j)
    (hρ j) (hρ' j) R d
  have hψ' : IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
      ((h j).negativeDiscCharacteristicMap hn (g' j).toRiemannianMetric (κ j → ℝ) hε (hΘc' j)
        (hΘf' j)) R d) := (isIso_comp_left_iff (biproduct.mapIso e).hom _).1 <| by
    simpa only [biproduct.mapIso_hom, biproduct.map_desc, ← he] using hψ
  refine ⟨hψ', ?_⟩
  -- Compare the inverses summand by summand: on the summand of `j` both are the twisted reading of
  -- the piece followed by its characteristic map, in degree `(d - |κ j|) + |κ j|`, which is `d`
  -- only propositionally; `eqToHom_naturality` moves each `eqToHom` past the characteristic map,
  -- leaving the comparison of one piece.
  rw [← Iso.eq_inv_comp, ← Iso.comp_inv_eq]
  refine biproduct.hom_ext' _ _ fun ⟨j, hj⟩ ↦ ?_
  have hd : d - Fintype.card (κ j) + finrank ℝ (κ j → ℝ) = d := by simp [Nat.sub_add_cancel hj]
  have hκ (j : ι) :=
    (Fintype.card_fin (Fintype.card (κ j))).trans (finrank_fintype_fun_eq_card ℝ).symm
  rw [biproduct.ι_map_assoc,
    ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv hκ K o hρ
      (fun _ ↦ finrank_fintype_fun_eq_card ℝ) (fun j ↦ (h j).negativeDiscCharacteristicMap hn
        (g j).toRiemannianMetric (κ j → ℝ) hε (hΘc j) (hΘf₁ j)) d j hj,
    ι_singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_inv hκ K o hρ'
      (fun _ ↦ finrank_fintype_fun_eq_card ℝ) (fun j ↦ (h j).negativeDiscCharacteristicMap hn
        (g' j).toRiemannianMetric (κ j → ℝ) hε (hΘc' j) (hΘf' j)) d j hj,
    ← eqToHom_naturality (fun m ↦ TopPair.singularHomologyMap _ R m) hd,
    ← eqToHom_naturality (fun m ↦ TopPair.singularHomologyMap _ R m) hd,
    reassoc_of% (htw j ε hε (hεδ.trans (hδj j).2) (hΘc j) (hΘf₁ j) (hΘc' j) (hΘf' j) (hρ j)
      (hρ' j) K (o j) (d - Fintype.card (κ j)))]

end TauCeti.SmoothEmbedding
