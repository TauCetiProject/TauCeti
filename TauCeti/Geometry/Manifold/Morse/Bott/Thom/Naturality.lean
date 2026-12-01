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

## Main definitions

* `TauCeti.SmoothEmbedding.IsCriticalSubmanifold.negativeDiscSpherePairMap`: the map of negative
  disc-sphere pairs induced by `dσ`.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* `negativeDiscSpherePairMap_comp_negativeDiscThomPairMap`: the square of maps of pairs
  `(D_ε, S_ε) ⟶ (ν⁻, ν⁻₀)` commutes.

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

end IsNondegenerateCriticalSubmanifold

end TauCeti.SmoothEmbedding
