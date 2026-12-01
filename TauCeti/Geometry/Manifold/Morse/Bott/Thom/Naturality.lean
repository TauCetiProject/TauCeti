/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Diffeomorph
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# Negative disc-sphere pairs and Thom pairs along a map

Let `σ : M → M'` be a `C¹` map between boundaryless manifolds, `f : M' → ℝ`, and let `i : S → M`
and `i' : S → M'` be embeddings with `σ ∘ i = i'`, such that `i` is a critical submanifold of
`f ∘ σ` and `i'` one of `f`, and suppose that `σ` is `C²` with invertible differential at the
points of `i`. The main case is a diffeomorphism `σ` and a critical submanifold `i'` of `f`, with
`i = σ⁻¹ ∘ i'`. Let `g` and `g'` be fibre metrics on the normal bundles of `i` and `i'` which
correspond under the normal maps induced by `dσ`; for every `g'` there is such a `g`, namely `g'`
pulled back along these normal maps.

The map of normal bundles induced by `dσ` (`TauCeti.SmoothEmbedding.normalBundleMap`) then carries
the negative disc bundle `D_ε` of `f ∘ σ` into that of `f`, and the negative sphere bundle `S_ε`
into that of `f`, because it carries the normal Hessian of `f` back to that of `f ∘ σ`. So it is
a map of negative disc-sphere pairs
`(D_ε(f ∘ σ), S_ε(f ∘ σ)) ⟶ (D_ε(f), S_ε(f))`
(`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairMap`).

When both submanifolds are nondegenerate, their negative normal bundles `ν⁻` are identified by
the fibrewise isomorphisms `negativeNormalSpaceEquivOfComp`, the normal map induced by `dσ`
followed by the projection onto the negative normal space of `g'`. For corresponding metrics the
normal map already carries negative normal vectors to negative normal vectors, so these
isomorphisms are the normal map itself
(`IsNondegenerateCriticalSubmanifold.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq`), and
they are continuous on the total spaces of the negative normal bundles, whatever model fibre
labels them
(`IsNondegenerateCriticalSubmanifold.continuous_negativeNormalSpaceEquivOfComp`).
The inclusions of the negative disc-sphere pairs into the Thom pairs `(ν⁻, ν⁻₀)` of the negative
normal bundles then form a commutative square with the map of disc-sphere pairs above and the map
of Thom pairs of these fibrewise isomorphisms (`TauCeti.thomPairMapOfFiberwise`)
(`IsNondegenerateCriticalSubmanifold.negativeDiscSpherePairMap_comp_negativeDiscThomPairMap`).

The relative homology across a critical level is computed through the negative disc-sphere pair,
its inclusion into the Thom pair of `ν⁻`, and the twisted Thom isomorphism of `ν⁻`. The square
here is the step of the comparison of these identifications for `f ∘ σ` and for `f` that passes
from the disc-sphere pairs to the Thom pairs; on the Thom pairs, the fibrewise isomorphisms
`negativeNormalSpaceEquivOfComp` are those which identify the orientation local systems of the
two negative normal bundles
(`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceSignLocalSystemIsoOfComp`).

For corresponding metrics, these fibrewise isomorphisms also carry the gauge
`v ↦ √(-½ Hessₛ (v, v) / ε)` of the negative disc bundles of `f ∘ σ` to that of `f`
(`IsNondegenerateCriticalSubmanifold.negativeNormalGauge_negativeNormalSpaceEquivOfComp`), so they
map the disc-sphere pairs of these gauges, the sources of the characteristic maps
(`IsCriticalSubmanifold.negativeDiscCharacteristicMap`), to one another. For a diffeomorphism `σ`,
a Morse–Bott normal form `Θ` of `f` pulls back to the normal form `Θ_σ = σ⁻¹ ∘ Θ ∘ dσ` of `f ∘ σ`
(`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`). On the negative disc bundles, `σ`
carries the characteristic map of `Θ_σ` at a vector to the characteristic map of `Θ` at its image
under these isomorphisms (`apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph`,
in the namespace `IsNondegenerateCriticalSubmanifold`).
This is the comparison, through `σ`, of the attachments of the negative disc bundles of `f ∘ σ`
and of `f` across a critical level, by which the relative homology across the level is identified
with that of the disc-sphere pairs. As maps of pairs, the characteristic map `ψ'` of `Θ_σ` followed
by the map of sublevel pairs `σ_*` induced by `σ` (`TauCeti.sublevelPairMap`) is the map `φ_*` of
gauge disc-sphere pairs of these isomorphisms (`TauCeti.gaugeDiscSpherePairMapOfFiberwise`)
followed by the characteristic map `ψ` of `Θ`, `ψ' ≫ σ_* = φ_* ≫ ψ`
(`negativeDiscCharacteristicMap_comp_sublevelPairMap`, in the namespace
`IsNondegenerateCriticalSubmanifold`). This is the hypothesis under which the twisted homology of
disc-bundle attachments is natural along bundle isomorphisms
(`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality`, in the namespace
`TauCeti.VectorBundleOrientationCover`), so through it `σ` acts on the twisted description of the
homology across the level by the change of coefficients along the identification of the
orientation local systems.

## Main definitions

* `TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairMap`: the map of negative
  disc-sphere pairs induced by `dσ`.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* `negativeDiscSpherePairMap_comp_negativeDiscThomPairMap`: the square of maps of pairs
  `(D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` commutes.
* `negativeNormalGauge_negativeNormalSpaceEquivOfComp` and
  `mk_negativeNormalSpaceEquivOfComp_mem_gaugeDiscBundle_iff`: the identifications of the negative
  normal bundles preserve the gauges of the negative disc bundles and their disc bundles.
* `apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph`: `σ` carries the
  characteristic map of the pulled-back normal form to that of the normal form.
* `negativeDiscCharacteristicMap_comp_sublevelPairMap`: the same comparison as a square of maps of
  pairs, `ψ' ≫ σ_* = φ_* ≫ ψ`.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §3 (bundle maps) and §9 (the Thom pair `(E, E₀)`).
-/

public section

noncomputable section

open Bundle CategoryTheory Set
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothEmbedding

variable {E : Type u} {H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]
  {E' : Type u} {H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']
  {F G : Type*} {S : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S]
  {f : M' → ℝ} {n n' : ℕ∞ω} {i : SmoothEmbedding J I n S M} {i' : SmoothEmbedding J I' n' S M'}
  (hn : n ≠ 0) (hn' : n' ≠ 0) {σ : M → M'} (hσi : σ ∘ i = i')
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
  {g' : RiemannianMetric fun s ↦ i'.isImmersion.NormalSpace s hn'} (P P' : Type*) {ε : ℝ}

namespace IsCriticalSubmanifold

variable (h : i.IsCriticalSubmanifold (f ∘ σ)) (h' : i'.IsCriticalSubmanifold f)

include h h' in
/-- For corresponding metrics, the map of normal bundles induced by `σ` carries the subspace
`D_ε ∩ {-½ Hessₛ (v, v) = ε}` of the negative disc-sphere pair of `f ∘ σ` relative to `g` into
that of `f` relative to `g'`. -/
private theorem normalBundleMap_mem_negativeDiscBundle_inter
    (hσ : ∀ s, ContMDiffAt I I' 2 σ (i s)) (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    {x : TotalSpace P fun s ↦ i.isImmersion.NormalSpace s hn}
    (hx : x ∈ h.negativeDiscBundle hn P g ε ∩
      {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε}) :
    i.normalBundleMap (K' := P') i' hn hn' (u := fun s ↦ s) hσi x ∈
      h'.negativeDiscBundle hn' P' g' ε ∩
        {x | -(2⁻¹ * h'.normalHessian hn' x.proj x.snd x.snd) = ε} := by
  refine ⟨(h.preimage_normalBundleMap_negativeDiscBundle hn hn' hσi h' hσ hσs hg ε).ge hx.1, ?_⟩
  rw [Set.mem_ofPred_eq, normalBundleMap_apply,
    h.normalHessian_normalMap hn hn' hσi h' (hσ x.proj)]
  exact hx.2

/-- **The map of negative disc-sphere pairs along a map.** Let `σ` be a `C¹` map with
`σ ∘ i = i'`, where `i` is a critical submanifold of `f ∘ σ` and `i'` one of `f`, and suppose that
`σ` is `C²` with invertible differential at the points of `i` and that the normal maps induced by
`dσ` carry the fibre metric `g` to `g'`. Then the map of normal bundles induced by `dσ` is a map of
negative disc-sphere pairs `(D_ε(f ∘ σ), S_ε(f ∘ σ)) ⟶ (D_ε(f), S_ε(f))`, the pairs taken relative
to `g` and to `g'`. -/
def negativeDiscSpherePairMap (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    h.negativeDiscSpherePair hn P g ε ⟶ h'.negativeDiscSpherePair hn' P' g' ε :=
  TopPair.ofInclusionMap _ _
    ⟨fun x ↦ ⟨i.normalBundleMap (K' := P') i' hn hn' (u := fun s ↦ s) hσi x.val,
        (h.preimage_normalBundleMap_negativeDiscBundle hn hn' hσi h' hσ₂ hσs hg
          ε).ge x.property⟩,
      ((i.continuous_normalBundleMap i' hn hn' hσ hσi).comp
        continuous_subtypeVal).subtype_mk _⟩
    fun _ hx ↦ normalBundleMap_mem_negativeDiscBundle_inter hn hn' hσi P P' h h'
      hσ₂ hσs hg hx

/-- On the negative disc bundle, the map of negative disc-sphere pairs along `σ` is the map of
normal bundles induced by `dσ`. -/
@[simp]
theorem coe_negativeDiscSpherePairMap_fst_apply (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    (x : h.negativeDiscBundle hn P g ε) :
    (TopPair.Hom.fst (h.negativeDiscSpherePairMap hn hn' hσi P P' h' hσ hσ₂ hσs hg ε) x).val =
      i.normalBundleMap i' hn hn' (u := fun s ↦ s) hσi x.val := by
  rw [negativeDiscSpherePairMap, TopPair.ofInclusionMap_fst_apply]
  rfl

/-- On the negative sphere bundle, the map of negative disc-sphere pairs along `σ` is the map of
normal bundles induced by `dσ`. -/
@[simp]
theorem coe_negativeDiscSpherePairMap_snd_apply (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    (x : ↥(h.negativeDiscBundle hn P g ε ∩
      {x | -(2⁻¹ * h.normalHessian hn x.proj x.snd x.snd) = ε})) :
    (TopPair.Hom.snd (h.negativeDiscSpherePairMap hn hn' hσi P P' h' hσ hσ₂ hσs hg ε) x).val =
      i.normalBundleMap i' hn hn' (u := fun s ↦ s) hσi x.val := by
  rw [negativeDiscSpherePairMap, TopPair.ofInclusionMap_snd_apply]
  rfl

end IsCriticalSubmanifold

namespace IsNondegenerateCriticalSubmanifold

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
  (h : i.IsNondegenerateCriticalSubmanifold (f ∘ σ))
  (h' : i'.IsNondegenerateCriticalSubmanifold f)

/-- **The negative disc-sphere pairs and the Thom pairs along a map.** Let `σ` be a `C¹` map with
`σ ∘ i = i'`, where `i` is a Morse–Bott submanifold of `f ∘ σ` and `i'` one of `f`, and suppose
that `σ` is `C²` with invertible differential at the points of `i` and that the normal maps induced
by `dσ` carry the fibre metric `g` to `g'`. Let `r` be the rank of the negative normal bundles and
`ε > 0`. Then the inclusions `(D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` of the negative disc-sphere pairs into the
Thom pairs of the negative normal bundles intertwine the map of disc-sphere pairs induced by `dσ`
with the map of Thom pairs of the fibrewise isomorphisms `negativeNormalSpaceEquivOfComp`. -/
@[reassoc]
theorem negativeDiscSpherePairMap_comp_negativeDiscThomPairMap (hσ : ContMDiff I I' 1 σ)
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (r : ℕ)
    (hε : 0 < ε) :
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
    letI := subbundleTopology P' (F' := Fin r → ℝ) (h'.negativeNormalSpace hn' g')
    h.negativeDiscSpherePairMap hn hn' hσi P P' h'.toIsCriticalSubmanifold hσ hσ₂ hσs hg ε ≫
        h'.negativeDiscThomPairMap hn' P' g' r hε =
      h.negativeDiscThomPairMap hn P g r hε ≫
        thomPairMapOfFiberwise (g := ContinuousMap.id S)
          (φ := fun s ↦ (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ s)
            (isRegularPoint_iff.2 (hσs s).surjective)).toContinuousLinearEquiv)
          (h.continuous_negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' P P' hσ hσ₂ hσs hg
            (Fin r → ℝ)) := by
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g)
  let := subbundleTopology P' (F' := Fin r → ℝ) (h'.negativeNormalSpace hn' g')
  refine TopPair.hom_ext_of_fst _
    (TopCat.ext fun (x : h.negativeDiscBundle hn P g ε) ↦ ?_)
  -- The carriers of the pairs are the disc bundles and total spaces only up to unfolding, so
  -- first split each composite into its evaluations at `x`.
  change TopPair.Hom.fst (h'.negativeDiscThomPairMap hn' P' g' r hε)
      (TopPair.Hom.fst (h.negativeDiscSpherePairMap hn hn' hσi P P' h'.toIsCriticalSubmanifold hσ
        hσ₂ hσs hg ε) x) =
    TopPair.Hom.fst (thomPairMapOfFiberwise (g := ContinuousMap.id S)
      (φ := fun s ↦ (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ s)
        (isRegularPoint_iff.2 (hσs s).surjective)).toContinuousLinearEquiv)
      (h.continuous_negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' P P' hσ hσ₂ hσs hg
        (Fin r → ℝ)))
      (TopPair.Hom.fst (h.negativeDiscThomPairMap hn P g r hε) x)
  refine (IsCriticalSubmanifold.negativeDiscThomPairMap_fst_apply hn' _ P' g' r hε _).trans ?_
  rw [IsCriticalSubmanifold.negativeDiscThomPairMap_fst_apply]
  refine Eq.trans ?_ (thomPairMapOfFiberwise_fst_apply _ _).symm
  -- Compare the two vectors in the normal bundle of `i'`, where both are `dσ` of `x`.
  refine injective_totalSpace_subbundle P' (Fin r → ℝ) (h'.negativeNormalSpace hn' g') ?_
  refine (h.coe_negativeDiscSpherePairMap_fst_apply hn hn' hσi P P' h'.toIsCriticalSubmanifold hσ
    hσ₂ hσs hg x).trans ?_
  rw [normalBundleMap_apply]
  simp only [ContinuousMap.id_apply]
  exact congrArg (TotalSpace.mk _)
    ((h.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq hn hn' hσi h' g g' (hσ₂ x.val.proj)
      (hσs x.val.proj) (hg x.val.proj)
        ⟨x.val.snd, IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn
          x.property⟩).symm.trans
      (congrArg Subtype.val
        (congrFun (LinearEquiv.coe_toContinuousLinearEquiv' _) _).symm))

/-- **The gauges of the negative disc bundles along a map.** Let `σ` be `C²` with invertible
differential at the points of `i`, with `σ ∘ i = i'`, where `i` is a Morse–Bott submanifold of
`f ∘ σ` and `i'` one of `f`, and let the normal maps induced by `dσ` carry the fibre metric `g` to
`g'`. Then the identifications `negativeNormalSpaceEquivOfComp` of the negative normal bundles
carry the gauge `v ↦ √(-½ Hessₛ (v, v) / ε)` of the negative disc bundles of `f ∘ σ` relative to
`g` to that of `f` relative to `g'`, whatever model fibre `F''` labels the negative normal bundles.
So they carry the disc and sphere bundles of the one gauge onto those of the other. -/
theorem negativeNormalGauge_negativeNormalSpaceEquivOfComp
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (F'' : Type*)
    (ε : ℝ) (v : TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g s) :
    h'.negativeNormalGauge hn' g' F'' ε (TotalSpace.mk' F'' v.proj
        (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ v.proj)
          (isRegularPoint_iff.2 (hσs v.proj).surjective) v.snd)) =
      h.negativeNormalGauge hn g F'' ε v := by
  simp only [IsCriticalSubmanifold.negativeNormalGauge_apply]
  rw [h.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq hn hn' hσi h' g g' (hσ₂ v.proj)
      (hσs v.proj) (hg v.proj),
    h.normalHessian_normalMap hn hn' hσi h'.toIsCriticalSubmanifold (hσ₂ v.proj)]

/-- In the setting of `negativeNormalGauge_negativeNormalSpaceEquivOfComp`, the identification
`negativeNormalSpaceEquivOfComp` of the negative normal bundles carries a vector into the disc
bundle of the gauge of size `ε` of `f` exactly when the vector lies in that of `f ∘ σ`. -/
theorem mk_negativeNormalSpaceEquivOfComp_mem_gaugeDiscBundle_iff
    (hσ₂ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (F'' : Type*)
    (ε : ℝ) {v : TotalSpace F'' fun s ↦ h.negativeNormalSpace hn g s} :
    TotalSpace.mk' F'' v.proj (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' (hσ₂ v.proj)
        (isRegularPoint_iff.2 (hσs v.proj).surjective) v.snd) ∈
        gaugeDiscBundle (h'.negativeNormalGauge hn' g' F'' ε) ↔
      v ∈ gaugeDiscBundle (h.negativeNormalGauge hn g F'' ε) := by
  rw [mem_gaugeDiscBundle, mem_gaugeDiscBundle,
    h.negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' hσi h' hσ₂ hσs hg]

end IsNondegenerateCriticalSubmanifold

end TauCeti.SmoothEmbedding

/-! ### The characteristic map of a pulled-back normal form -/

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

variable {E M E' M' S : Type u} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']
  {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S]
  {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  {f : M' → ℝ} {n n' r m : ℕ∞ω} {i : SmoothEmbedding J I n S M}
  {i' : SmoothEmbedding J I' n' S M'} [IsManifold J (r + 1) S] [IsManifold I (r + 1) M]
  [IsManifold I' (r + 1) M'] (hn : n ≠ 0) (hn' : n' ≠ 0) (hnr : r + 1 ≤ n) (hnr' : r + 1 ≤ n')
  (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ F)
  (hdim' : Module.finrank ℝ P' = Module.finrank ℝ E' - Module.finrank ℝ F)
  (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : r + 1 ≤ m) (hm2 : 2 ≤ m) (hσi : σ ∘ i = i')
  (h : i.IsNondegenerateCriticalSubmanifold (f ∘ σ))
  (h' : i'.IsNondegenerateCriticalSubmanifold f)
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
  {g' : RiemannianMetric fun s ↦ i'.isImmersion.NormalSpace s hn'}
  (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
    (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
  (Θ : haveI : IsManifold J 1 S := .of_le (n := r + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
    letI := i'.normalSpaceFiberBundle hn' hdim'
    PartialDiffeomorph (J.prod 𝓘(ℝ, P')) I'
      (TotalSpace P' (fun s ↦ i'.isImmersion.NormalSpace s hn')) M' r)
  (F'' : Type*) {c ε : ℝ} (hε : 0 < ε)
  (hΘc : ContinuousOn Θ (h'.negativeDiscBundle hn' P' g' ε))
  (hΘf : ∀ x ∈ h'.negativeDiscBundle hn' P' g' ε,
    f (Θ x) = c + 2⁻¹ * h'.normalHessian hn' x.proj x.snd x.snd)

include hg in
/-- **The characteristic maps of a normal form and of its pullback along a diffeomorphism.** Let
`σ : M → M'` be a diffeomorphism with `σ ∘ i = i'`, where `i` is a Morse–Bott submanifold of
`f ∘ σ` and `i'` one of `f`, and let the normal maps induced by `dσ` carry the fibre metric `g` to
`g'`. Let `Θ` be a partial diffeomorphism from the normal bundle of `i'` to `M'` which is
continuous on the negative disc bundle `D_ε(f)`, `ε > 0`, and puts `f` in the Morse–Bott normal
form there, and let `Θ_σ = σ⁻¹ ∘ Θ ∘ dσ` be its pullback, which does the same for `f ∘ σ` on
`D_ε(f ∘ σ)`. Then `σ` carries the characteristic map
`(D_ρ(ν⁻), S_ρ(ν⁻)) ⟶ ({f ∘ σ ≤ c + ε}, {f ∘ σ ≤ c - ε})` of `Θ_σ` at each vector `v` to the
characteristic map of `Θ` at the image of `v` under the identification
`negativeNormalSpaceEquivOfComp` of the negative normal bundles, which preserves the gauges
(`negativeNormalGauge_negativeNormalSpaceEquivOfComp`). This is the square comparing the
attachments of the negative disc bundles of `f ∘ σ` and of `f` across the level `c` through `σ`,
read on the disc bundle. -/
theorem apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph
    (v : gaugeDiscBundle (h.negativeNormalGauge hn g F'' ε)) :
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g)
    letI := subbundleTopology P' (F' := F'') (h'.negativeNormalSpace hn' g')
    σ (TopPair.Hom.fst (h.negativeDiscCharacteristicMap hn g F'' hε
        (h.continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr hnr'
          hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘc)
        (h.comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn' hnr
          hnr' hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘf)) v).val =
      (TopPair.Hom.fst (h'.negativeDiscCharacteristicMap hn' g' F'' hε hΘc hΘf)
        ⟨_, (h.mk_negativeNormalSpaceEquivOfComp_mem_gaugeDiscBundle_iff hn hn' hσi h'
          (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
          (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'' ε).2
          v.property⟩).val := by
  rw [IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply,
    IsCriticalSubmanifold.coe_negativeDiscCharacteristicMap_fst_apply,
    apply_comapNormalBundlePartialDiffeomorph, normalBundleMap_apply]
  exact congrArg Θ (congrArg (TotalSpace.mk _)
    (h.coe_negativeNormalSpaceEquivOfComp_apply_of_inner_eq hn hn' hσi h' g g' _
      (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg _) _).symm)

include hg in
/-- **The characteristic maps of a normal form and of its pullback, as maps of pairs.** In the
setting of `apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph`, the
characteristic map `ψ'` of the pulled-back normal form `Θ_σ = σ⁻¹ ∘ Θ ∘ dσ`, followed by the map of
sublevel pairs `({f ∘ σ ≤ c + ε}, {f ∘ σ ≤ c - ε}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` induced by `σ`, is
the map of disc-sphere pairs `φ_*` of the identification `φ = negativeNormalSpaceEquivOfComp` of the
negative normal bundles, followed by the characteristic map `ψ` of `Θ`:

`ψ' ≫ σ_* = φ_* ≫ ψ`.

So `σ` intertwines the attachments of the negative disc bundles of `f ∘ σ` and of `f` across the
level `c`, and with it the identifications of the relative homology across the level that these
attachments give. -/
@[reassoc]
theorem negativeDiscCharacteristicMap_comp_sublevelPairMap :
    letI := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g)
    letI := subbundleTopology P' (F' := F'') (h'.negativeNormalSpace hn' g')
    h.negativeDiscCharacteristicMap hn g F'' hε
        (h.continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr hnr'
          hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘc)
        (h.comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn' hnr
          hnr' hdim hdim' σ hm hm2 hσi h'.toIsCriticalSubmanifold Θ hg hΘf) ≫
        sublevelPairMap (f := f ∘ σ) (f' := f) (σ.toHomeomorph : C(M, M'))
          (fun _ ↦ le_rfl) _ =
      gaugeDiscSpherePairMapOfFiberwise (F := F'') (F' := F'')
          (E := fun s ↦ h'.negativeNormalSpace hn' g' s)
          (E' := fun s ↦ h.negativeNormalSpace hn g s) (g := ContinuousMap.id S)
          (φ := fun s ↦ (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g'
            (σ.contMDiff.of_le hm2).contMDiffAt
            (isRegularPoint_iff.2
              (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
            ).toContinuousLinearEquiv)
          (h.continuous_negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' P P'
            (σ.contMDiff.of_le (one_le_two.trans hm2))
            (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
            (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'')
          (h.negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' hσi h'
            (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
            (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'' ε) ≫
        h'.negativeDiscCharacteristicMap hn' g' F'' hε hΘc hΘf := by
  let := subbundleTopology P (F' := F'') (h.negativeNormalSpace hn g)
  let := subbundleTopology P' (F' := F'') (h'.negativeNormalSpace hn' g')
  refine TopPair.hom_ext_of_fst _
    (TopCat.ext fun (v : gaugeDiscBundle (h.negativeNormalGauge hn g F'' ε)) ↦ Subtype.ext ?_)
  -- Both sides evaluate composites of maps of pairs at `v`. The carriers of the pairs are the
  -- sublevels and disc bundles only up to unfolding, so the evaluation lemmas of `σ_*` and `φ_*`
  -- are chained by `Eq.trans` and `congrArg` instead of rewriting the composites.
  refine ((coe_sublevelPairMap_fst_apply _ _ _ _).trans
    (h.apply_negativeDiscCharacteristicMap_comapNormalBundlePartialDiffeomorph hn hn' hnr hnr'
      hdim hdim' σ hm hm2 hσi h' hg Θ F'' hε hΘc hΘf v)).trans
    (congrArg (fun w ↦ (TopPair.Hom.fst (h'.negativeDiscCharacteristicMap hn' g' F'' hε hΘc
      hΘf) w).val) (Subtype.ext ?_))
  exact (coe_gaugeDiscSpherePairMapOfFiberwise_fst_apply (F := F'') (F' := F'')
    (E := fun s ↦ h'.negativeNormalSpace hn' g' s) (E' := fun s ↦ h.negativeNormalSpace hn g s)
    (g := ContinuousMap.id S)
    (φ := fun s ↦ (h.negativeNormalSpaceEquivOfComp hn hn' hσi h' g g'
      (σ.contMDiff.of_le hm2).contMDiffAt (isRegularPoint_iff.2
        (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
      ).toContinuousLinearEquiv)
    (h.continuous_negativeNormalSpaceEquivOfComp hn hn' hσi h' g g' P P'
      (σ.contMDiff.of_le (one_le_two.trans hm2)) (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
      (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'')
    (h.negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' hσi h'
      (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
      (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg F'' ε) v).symm

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold
