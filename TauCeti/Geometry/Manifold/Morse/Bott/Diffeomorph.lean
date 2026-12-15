/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.Naturality
public import TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Map
import Mathlib.Topology.Homeomorph.Lemmas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Morse.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Morse.Submersion

/-!
# Morse–Bott functions under diffeomorphisms

The Morse–Bott property is natural: composing with a diffeomorphism carries critical
submanifolds, their nondegeneracy, the Morse–Bott families exhibiting a function and the indices
of their pieces from one manifold to the other. These are the Morse–Bott counterparts of the
invariance of critical bands (`TauCeti.IsCriticalBandCut.comp_diffeomorph`) and of the spectral
sequence of a sublevel filtration (`TauCeti.filteredSpaceSpectralSequenceSublevelCompIso`) under
diffeomorphisms.

Let `π : M → M'` be a map between boundaryless manifolds, possibly with different models, let
`f : M' → ℝ`, and let `i : S → M` and `i' : S → M'` be smooth embeddings with `i' = π ∘ i`. If `π`
is a `C²` local diffeomorphism at each point of `i`, then

* `i` is a critical submanifold of `f ∘ π` exactly when `i'` is a critical submanifold of `f`
  (`TauCeti.SmoothEmbedding.isCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt`);
* `i` is a Morse–Bott critical submanifold of `f ∘ π` exactly when `i'` is one of `f`
  (`TauCeti.SmoothEmbedding.isNondegenerateCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt`).

Indeed, `dπ` carries the kernel of the critical Hessian of `f ∘ π` at `i s` onto that of `f` at
`i' s`, and the tangent space of `i` onto that of `i'`. This applies for instance to a covering map
`π`: a lift `i` of a submanifold `i'` along `π`, embedded in the cover, is a Morse–Bott critical
submanifold of `f ∘ π` exactly when `i'` is one of `f`.

For a smooth diffeomorphism `σ : M → M'` the global conditions of a Morse–Bott family, which
concern the connected components of the critical set and the local finiteness of the pieces, are
carried along too, since `σ` is a homeomorphism matching the critical sets
(`IsLocalDiffeomorph.criticalPoints_comp`). So a family `i'` exhibits `f` as a Morse–Bott
function exactly when the family `i = σ⁻¹ ∘ i'`, with the same pieces, exhibits `f ∘ σ` as one
(`TauCeti.isMorseBottFamily_comp_diffeomorph_iff`); then each piece keeps its index
(`TauCeti.IsMorseBottFamily.index_comp_diffeomorph`), so local frames of the negative normal spaces
of a piece for `f` give local frames of the same size for `f ∘ σ`
(`TauCeti.IsMorseBottFamily.hasLocalSubbundleFrames_negativeNormalSpace_comp_diffeomorph`), and the
Morse–Bott counts of the two families agree
(`TauCeti.IsMorseBottFamily.morseBottCount_comp_diffeomorph`).

The twisted homology of the pieces, which they contribute to the first page of the critical-band
spectral sequence over every commutative ring, `ℤ` included, is invariant as well. The
contribution of a piece is its homology with coefficients in the orientation local system `o(ν⁻)`
of its negative normal bundle. The differential of `σ` identifies the negative normal bundle of a
piece of `f ∘ σ` with that of the corresponding piece of `f`
(`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp`),
whatever fibre metrics and local frames define them, so their orientation local systems are
isomorphic, and so are the twisted homologies of the piece with these coefficients, over every
ring `R` (`TauCeti.IsMorseBottFamily.twistedHomologyIsoCompDiffeomorph`). When these
identifications are continuous on the total spaces, as for fibre metrics corresponding under `dσ`,
this isomorphism is the change of coefficients along the isomorphism of orientation local systems
that they induce (`twistedHomologyIsoCompDiffeomorph_hom_eq_twistedHomologyCoefficientMap_inv`, in
the namespace `TauCeti.IsMorseBottFamily`): the change of coefficients by which maps of disc-sphere
pairs along bundle isomorphisms act on twisted homology. Over `ℤ` these groups can have torsion,
as `H₀(S¹; o(ν⁻)) ≅ ℤ/2` for a Möbius negative normal line, so the integral isomorphism says more
than any count of dimensions. Over any ring it gives the equality of the
twisted Betti numbers of the two families, the twisted Morse–Bott counts that enter the Morse–Bott
inequalities (`TauCeti.IsMorseBottFamily.twistedBettiNumber_comp_diffeomorph`), even for
non-orientable negative normal bundles, where they can differ from the ordinary Betti numbers of
the pieces.

The attachment across a critical level is compatible with diffeomorphisms as well. The map of
normal bundles induced by `dσ` carries the negative disc and sphere bundles of a piece of `f ∘ σ`
onto those of the corresponding piece of `f`, for fibre metrics that correspond under it. A
Morse–Bott normal form `Θ` of `f`, a partial diffeomorphism from the normal bundle of a piece with
`f (Θ v) = c + ½ Hess (v, v)`, pulls back to the normal form `σ⁻¹ ∘ Θ ∘ dσ` of `f ∘ σ`
(`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`), and `σ` carries the image of a
negative disc bundle under this normal form, the set that crossing the level attaches for `f ∘ σ`,
onto the image under `Θ` of the corresponding negative disc bundle of `f`.

## Main definitions

* `TauCeti.IsMorseBottFamily.twistedHomologyIsoCompDiffeomorph`: the isomorphism of the homologies
  of the pieces with coefficients in the orientation local systems of their negative normal
  bundles, over any ring.

## Main results

* `TauCeti.SmoothEmbedding.isCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt`: critical
  submanifolds under a local diffeomorphism.
* `TauCeti.SmoothEmbedding.isNondegenerateCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt`:
  Morse–Bott critical submanifolds under a local diffeomorphism.
* `TauCeti.IsMorseBottFamily.comp_diffeomorph`: a Morse–Bott family of `f` pulls back to a
  Morse–Bott family of `f ∘ σ`.
* `TauCeti.isMorseBottFamily_comp_diffeomorph_iff`: the two families are Morse–Bott together.
* `TauCeti.IsMorseBottFamily.index_comp_diffeomorph`: the pieces keep their indices.
* `TauCeti.IsMorseBottFamily.hasLocalSubbundleFrames_negativeNormalSpace_comp_diffeomorph`: the
  negative normal bundles of the pieces have frames of the same size.
* `TauCeti.IsMorseBottFamily.morseBottCount_comp_diffeomorph`: the Morse–Bott counts agree.
* `twistedHomologyIsoCompDiffeomorph_hom_eq_twistedHomologyCoefficientMap_inv`, in the namespace
  `TauCeti.IsMorseBottFamily`: the isomorphism of twisted homologies is the change of coefficients
  along the identifications of the negative normal bundles.
* `TauCeti.IsMorseBottFamily.twistedBettiNumber_comp_diffeomorph`: the twisted Betti numbers of
  the pieces over any ring agree.

In the namespace `TauCeti.SmoothEmbedding.IsCriticalSubmanifold`:

* `preimage_normalBundleMap_negativeDiscBundle`, `image_normalBundleMap_negativeDiscBundle` and
  their sphere-bundle counterparts: for corresponding fibre metrics, `dσ` carries negative disc and
  sphere bundles onto negative disc and sphere bundles.
* `comp_apply_comapNormalBundlePartialDiffeomorph`: a Morse–Bott normal form of `f` pulls back to
  one of `f ∘ σ`.
* `comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle` and
  `continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle`: for corresponding fibre
  metrics, a normal form of `f` that is continuous on a negative disc bundle pulls back to one of
  `f ∘ σ` with the same properties on the corresponding negative disc bundle, as the
  characteristic maps of the attachments require.
* `image_image_comapNormalBundlePartialDiffeomorph_negativeDiscBundle` and
  `image_image_comapNormalBundlePartialDiffeomorph_negativeSphereBundle`: `σ` carries the attached
  disc and sphere bundles of `f ∘ σ` onto those of `f`.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
-/

public section

open Function Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {f : M' → ℝ} {m : ℕ∞ω}

/-! ### Critical submanifolds under a local diffeomorphism -/

namespace SmoothEmbedding

variable {F G S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G]
  {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S] {n n' : ℕ∞ω}
  {i : SmoothEmbedding J I n S M} {i' : SmoothEmbedding J I' n' S M'} {π : M → M'}

/-- **Critical submanifolds under a local diffeomorphism.** Let `i : S → M` and `i' : S → M'` be
smooth embeddings with `i' = π ∘ i`, where `π` is a `C^m` local diffeomorphism, `2 ≤ m`, at each
point of `i`. Then `i` is a critical submanifold of `f ∘ π` exactly when `i'` is a critical
submanifold of `f`. -/
theorem isCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt
    (hπ : ∀ s, IsLocalDiffeomorphAt I I' m π (i s)) (hm : 2 ≤ m) (hi : ⇑i' = π ∘ i) :
    i.IsCriticalSubmanifold (f ∘ π) ↔ i'.IsCriticalSubmanifold f := by
  have hC (s : S) : ContMDiffAt I 𝓘(ℝ) 2 (f ∘ π) (i s) ↔ ContMDiffAt I' 𝓘(ℝ) 2 f (i' s) := by
    rw [hi]
    exact (hπ s).contMDiffAt_comp_iff hm
  have hcrit (s : S) : i s ∈ criticalPoints I (f ∘ π) ↔ i' s ∈ criticalPoints I' f := by
    rw [hi]
    exact (hπ s).mem_criticalPoints_comp_iff (one_le_two.trans hm)
  exact ⟨fun h ↦ ⟨fun s ↦ (hC s).1 (h.contMDiffAt s), fun s ↦ (hcrit s).1 (h.mem_criticalPoints s)⟩,
    fun h ↦ ⟨fun s ↦ (hC s).2 (h.contMDiffAt s), fun s ↦ (hcrit s).2 (h.mem_criticalPoints s)⟩⟩

variable [I.Boundaryless] [I'.Boundaryless]

/-- Along a critical submanifold `i'` of `f` with `i' = π ∘ i`, where `π` is a `C²` local
diffeomorphism at `i s`, the kernel of the critical Hessian of `f ∘ π` at `i s` lies in the tangent
space of `i` exactly when the kernel of the critical Hessian of `f` at `i' s` lies in the tangent
space of `i'`: the invertible map `dπ` carries the first pair of subspaces onto the second. -/
private theorem ker_criticalHessian_comp_le_iff {s : S} (hπ : IsLocalDiffeomorphAt I I' m π (i s))
    (hm : 2 ≤ m) (hn : n ≠ 0) (hi : ⇑i' = π ∘ i) (h : i'.IsCriticalSubmanifold f) :
    (criticalHessian I (f ∘ π) (i s)).ker ≤ (mfderiv J I i s).toLinearMap.range ↔
      (criticalHessian I' f (i' s)).ker ≤ (mfderiv J I' i' s).toLinearMap.range := by
  have hm0 : m ≠ 0 := (two_pos.trans_le hm).ne'
  have hD := hπ.isInvertible_mfderiv hm0
  have his : i' s = π (i s) := congrFun hi s
  have hf : ContMDiffAt I' 𝓘(ℝ) 2 f (π (i s)) := his ▸ h.contMDiffAt s
  have hcrit : π (i s) ∈ criticalPoints I' f := his ▸ h.mem_criticalPoints s
  -- The tangent space of `i'` is the image under `dπ` of that of `i`.
  have hrange : (mfderiv J I' i' s).toLinearMap.range =
      (mfderiv J I i s).toLinearMap.range.map (mfderiv I I' π (i s)).toLinearMap := by
    rw [hi, mfderiv_comp s (hπ.mdifferentiableAt hm0) ((i.contMDiff s).mdifferentiableAt hn),
      ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp]
  -- The kernel of the Hessian of `f` is the image under `dπ` of that of `f ∘ π`.
  rw [(isRegularPoint_iff.2 hD.surjective).ker_criticalHessian_comp hf
      (hπ.contMDiffAt.of_le hm) hcrit, hrange, his,
    ← Submodule.map_le_map_iff_of_injective hD.injective,
    Submodule.map_comap_eq_of_surjective hD.surjective]

/-- **Morse–Bott critical submanifolds under a local diffeomorphism.** Let `i : S → M` and
`i' : S → M'` be smooth embeddings with `i' = π ∘ i` between boundaryless manifolds, where `π` is a
`C^m` local diffeomorphism, `2 ≤ m`, at each point of `i`. Then `i` is a Morse–Bott critical
submanifold of `f ∘ π` exactly when `i'` is a Morse–Bott critical submanifold of `f`. -/
theorem isNondegenerateCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt
    (hπ : ∀ s, IsLocalDiffeomorphAt I I' m π (i s)) (hm : 2 ≤ m) (hn : n ≠ 0)
    (hi : ⇑i' = π ∘ i) :
    i.IsNondegenerateCriticalSubmanifold (f ∘ π) ↔ i'.IsNondegenerateCriticalSubmanifold f := by
  have hC := isCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt (f := f) hπ hm hi
  refine ⟨fun h ↦ ⟨hC.1 h.toIsCriticalSubmanifold, fun s ↦ ?_⟩,
    fun h ↦ ⟨hC.2 h.toIsCriticalSubmanifold, fun s ↦ ?_⟩⟩
  · exact (ker_criticalHessian_comp_le_iff (hπ s) hm hn hi
      (hC.1 h.toIsCriticalSubmanifold)).1 (h.ker_criticalHessian_le s)
  · exact (ker_criticalHessian_comp_le_iff (hπ s) hm hn hi
      h.toIsCriticalSubmanifold).2 (h.ker_criticalHessian_le s)

end SmoothEmbedding

/-! ### Morse–Bott families under a diffeomorphism -/

section Family

variable {ι : Type*} {F : ι → Type*} [∀ a, NormedAddCommGroup (F a)] [∀ a, NormedSpace ℝ (F a)]
  {G : ι → Type*} [∀ a, TopologicalSpace (G a)] {J : ∀ a, ModelWithCorners ℝ (F a) (G a)}
  {S : ι → Type*} [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (G a) (S a)] {n n' : ℕ∞ω}
  {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {i' : ∀ a, SmoothEmbedding (J a) I' n' (S a) M'}
  [I.Boundaryless] [I'.Boundaryless]

/-- **Morse–Bott functions pull back along diffeomorphisms.** Let `σ : M → M'` be a smooth
diffeomorphism between boundaryless manifolds and let the family `i'` exhibit `f` as a Morse–Bott
function. Then a family `i` of embeddings of the same pieces with `i' a = σ ∘ i a`, that is,
`i a = σ⁻¹ ∘ i' a`, exhibits `f ∘ σ` as a Morse–Bott function. -/
theorem IsMorseBottFamily.comp_diffeomorph (h : IsMorseBottFamily i' f)
    (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m) (hn : n ≠ 0) (hi : ∀ a, ⇑(i' a) = σ ∘ i a) :
    IsMorseBottFamily i (f ∘ σ) := by
  have hm2 : 2 ≤ m := le_trans (by simp) hm
  have hrange (a : ι) : range (i a) = σ ⁻¹' range (i' a) := by
    rw [hi, range_comp, preimage_image_eq _ (EquivLike.injective σ)]
  have hcrit : criticalPoints I (f ∘ σ) = σ ⁻¹' criticalPoints I' f :=
    σ.isLocalDiffeomorph.criticalPoints_comp (one_le_two.trans hm2)
  refine
    { contMDiff := h.contMDiff.comp (σ.contMDiff.of_le hm)
      isNondegenerateCriticalSubmanifold := fun a ↦
        (SmoothEmbedding.isNondegenerateCriticalSubmanifold_comp_iff_of_isLocalDiffeomorphAt
          (fun s ↦ σ.isLocalDiffeomorph (i a s)) hm2 hn (hi a)).2
          (h.isNondegenerateCriticalSubmanifold a)
      nonempty := h.nonempty
      boundarylessManifold := h.boundarylessManifold
      range_eq_connectedComponentIn := fun a s ↦ ?_
      range_injective := fun a b hab ↦ h.range_injective <|
        preimage_injective.2 (EquivLike.surjective σ) <| by simpa only [hrange] using hab
      criticalPoints_subset_iUnion_range := ?_
      locallyFinite_range := ?_ }
  · -- `σ⁻¹` carries the connected component of the critical set of `f` through `i' a s` onto the
    -- connected component of the critical set of `f ∘ σ` through `i a s`.
    have hs : i' a s ∈ criticalPoints I' f := h.range_subset_criticalPoints a (mem_range_self s)
    have := σ.toHomeomorph.symm.image_connectedComponentIn hs
    rw [Diffeomorph.coe_toHomeomorph_symm, σ.symm_image_eq_preimage,
      σ.symm_image_eq_preimage, hi a, comp_apply, σ.symm_apply_apply] at this
    rw [hrange, hcrit, h.range_eq_connectedComponentIn a s, hi a, comp_apply, this]
  · rw [hcrit]
    simp_rw [hrange, ← preimage_iUnion]
    exact preimage_mono h.criticalPoints_subset_iUnion_range
  · simp_rw [hrange]
    exact h.locallyFinite_range.preimage_continuous σ.continuous

/-- **The Morse–Bott property is invariant under diffeomorphisms.** Let `σ : M → M'` be a smooth
diffeomorphism between boundaryless manifolds, and let `i` and `i'` be families of embeddings of
the same pieces into `M` and `M'` with `i' a = σ ∘ i a`. Then `i` exhibits `f ∘ σ` as a Morse–Bott
function exactly when `i'` exhibits `f` as one. -/
theorem isMorseBottFamily_comp_diffeomorph_iff (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m) (hn : n ≠ 0)
    (hn' : n' ≠ 0) (hi : ∀ a, ⇑(i' a) = σ ∘ i a) :
    IsMorseBottFamily i (f ∘ σ) ↔ IsMorseBottFamily i' f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_diffeomorph σ hm hn hi⟩
  have hi' (a : ι) : ⇑(i a) = σ.symm ∘ i' a := by
    funext s
    rw [hi, comp_apply, comp_apply, σ.symm_apply_apply]
  have hf : (f ∘ σ) ∘ σ.symm = f := by
    funext x
    rw [comp_apply, comp_apply, σ.apply_symm_apply]
  simpa only [hf] using h.comp_diffeomorph σ.symm hm hn' hi'

variable [FiniteDimensional ℝ E]

/-- **The pieces keep their indices under a diffeomorphism.** For the Morse–Bott family
`IsMorseBottFamily.comp_diffeomorph` of `f ∘ σ` obtained from one of `f`, each piece has the same
Morse index for `f ∘ σ` as for `f`. -/
theorem IsMorseBottFamily.index_comp_diffeomorph (h : IsMorseBottFamily i' f)
    (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m) (hn : n ≠ 0) (hi : ∀ a, ⇑(i' a) = σ ∘ i a) (a : ι) :
    (h.comp_diffeomorph σ hm hn hi).index a = h.index a := by
  have hm2 : 2 ≤ m := le_trans (by simp) hm
  have hσ : IsRegularPoint I I' σ (i a (h.nonempty a).some) :=
    isRegularPoint_iff.2 (σ.isInvertible_mfderiv (two_pos.trans_le hm2).ne').surjective
  have hs : σ (i a (h.nonempty a).some) = i' a (h.nonempty a).some := by rw [hi a, comp_apply]
  rw [index_def, index_def, ← hs]
  exact hσ.manifoldMorseIndex_comp (h.contMDiff.contMDiffAt.of_le (by simp))
    (σ.contMDiffAt.of_le hm2) (hs ▸ h.range_subset_criticalPoints a (mem_range_self _))

/-- **The Morse–Bott counts are invariant under diffeomorphisms.** For the Morse–Bott family
`IsMorseBottFamily.comp_diffeomorph` of `f ∘ σ` obtained from one of `f`, the Morse–Bott counts
agree in every degree and over every ring: the two families have the same pieces with the same
indices. -/
theorem IsMorseBottFamily.morseBottCount_comp_diffeomorph {S : ι → Type u}
    [∀ a, TopologicalSpace (S a)] [∀ a, ChartedSpace (G a) (S a)]
    {i : ∀ a, SmoothEmbedding (J a) I n (S a) M} {i' : ∀ a, SmoothEmbedding (J a) I' n' (S a) M'}
    (h : IsMorseBottFamily i' f) (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m) (hn : n ≠ 0)
    (hi : ∀ a, ⇑(i' a) = σ ∘ i a) (k : Type u) [Ring k] (j : ℕ) :
    (h.comp_diffeomorph σ hm hn hi).morseBottCount k j = h.morseBottCount k j := by
  have hindex : (h.comp_diffeomorph σ hm hn hi).index = h.index :=
    funext (h.index_comp_diffeomorph σ hm hn hi)
  rw [morseBottCount_def, morseBottCount_def, hindex]

end Family

end TauCeti

/-! ### Twisted homology and twisted Betti numbers under a diffeomorphism

The manifolds, their models and the pieces lie in one universe, as in the twisted identification
across a critical level; the coefficient ring of the twisted homology may lie in any universe, and
the twisted Betti numbers take a coefficient ring in the universe `u` of the manifolds. -/

open Bundle CategoryTheory Module TauCeti.VectorBundleOrientationCover
  TauCeti.LocalCoefficientSystem

namespace TauCeti.IsMorseBottFamily

variable {E M E' M' : Type u} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {ι : Type*} {F G P P' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (G j)] {J : ∀ j, ModelWithCorners ℝ (F j) (G j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (G j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  [∀ j, NormedAddCommGroup (P' j)] [∀ j, NormedSpace ℝ (P' j)] [∀ j, FiniteDimensional ℝ (P' j)]
  {f : M' → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  {i' : ∀ j, SmoothEmbedding (J j) I' ∞ (S j) M'} {m : ℕ∞ω}

section TwistedHomology

variable (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i' f) (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m)
  (hi : ∀ j, ⇑(i' j) = σ ∘ i j) (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {κ : ι → Type w} [∀ j, Fintype (κ j)]
  (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, HasLocalSubbundleFrames (P j) (κ j)
      (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
        hn (g j).toRiemannianMetric))
  (hdim' : ∀ j, finrank ℝ (P' j) = finrank ℝ E' - finrank ℝ (F j))
  (g' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn)
  (hV' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    ∀ j, HasLocalSubbundleFrames (P' j) (κ j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric))
  (R : Type v) [Ring R]

/-- **The twisted homology of the pieces is invariant under diffeomorphisms.** Let `σ : M → M'`
be a smooth diffeomorphism and let the family `i'` exhibit `f` as a Morse–Bott function, so that
the family `i = σ⁻¹ ∘ i'` of the same pieces exhibits `f ∘ σ` as one
(`TauCeti.IsMorseBottFamily.comp_diffeomorph`). Choose smooth fibre metrics `g` and `g'` on the
normal bundles of the pieces of `i` and of `i'`, whose negative normal spaces form bundles `ν⁻ j`
and `ν'⁻ j` with local frames indexed by a finite type `κ j`. For every ring `R`, `ℤ` included, and
every degree `k`, this is the isomorphism `Hₖ(S j; o(ν⁻ j) ⊗ R) ≅ Hₖ(S j; o(ν'⁻ j) ⊗ R)` induced
by the isomorphism of orientation local systems that `dσ` gives on the negative normal bundles
(`negativeNormalSpaceSignLocalSystemIsoOfComp`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`). The metrics `g` and `g'` need not
correspond under `σ`. When `R` is commutative and `R` and `κ j` lie in the universe of the
manifolds, these groups are the contributions of the pieces to the first page of the
critical-band spectral sequence over `R`
(`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology`, in the
namespace `TauCeti.IsMorseBottFamily`), so over `ℤ` they carry torsion, such as `ℤ/2` for a
Möbius negative normal line, that the twisted Betti numbers over fields do not see. -/
noncomputable def twistedHomologyIsoCompDiffeomorph (j : ι) (k : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    letI := subbundleTopology (P j) (F' := κ j → ℝ)
      (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
        hn (g j).toRiemannianMetric)
    letI := (hV j).fiberBundle
    haveI := (hV j).vectorBundle
    letI := subbundleTopology (P' j) (F' := κ j → ℝ)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
    letI := (hV' j).fiberBundle
    haveI := (hV' j).vectorBundle
    -- The universe of the coefficient modules is fixed as `max u v w`, so that for frames indexed
    -- by `Fin (r j)` and a ring in `Type u` it is `u`, as in
    -- `TauCeti.IsMorseBottFamily.twistedBettiNumber`.
    twistedHomology.{v, u, max u v w} (signLocalSystem (κ j → ℝ)
        (fun s ↦ ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
          j).negativeNormalSpace hn (g j).toRiemannianMetric s) R
        (finrank_fintype_fun_eq_card ℝ).symm) k ≅
      twistedHomology.{v, u, max u v w} (signLocalSystem (κ j → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s) R
        (finrank_fintype_fun_eq_card ℝ).symm) k :=
  haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  haveI : IsManifold I' (∞ + 2) M' := .of_le (n := ∞) (by simp)
  haveI : IsManifold (J j) (∞ + 1) (S j) := by
    simpa using (inferInstance : IsManifold (J j) ∞ (S j))
  asIso (twistedHomologyCoefficientMap
    (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
      j).negativeNormalSpaceSignLocalSystemIsoOfComp hn hn (hi j).symm R
        (h.isNondegenerateCriticalSubmanifold j) (by simp) (by simp)
        (σ.contMDiff.of_le ((by simp : (∞ : ℕ∞ω) + 2 ≤ ∞).trans hm))
        (fun _ ↦ isRegularPoint_iff.2 (σ.isInvertible_mfderiv
          (two_pos.trans_le ((by simp : (2 : ℕ∞ω) ≤ ∞).trans hm)).ne').surjective)
        (fun _ ↦ h.contMDiff.contMDiffAt.of_le (by simp)) (hdim j) (hdim' j) (g j) (g' j) (hV j)
        (hV' j)).hom k)

/-- The isomorphism of twisted homology groups of the pieces under a diffeomorphism is the map
induced by the isomorphism of orientation local systems of their negative normal bundles
(`negativeNormalSpaceSignLocalSystemIsoOfComp`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`). -/
@[simp]
theorem twistedHomologyIsoCompDiffeomorph_hom (j : ι) (k : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    haveI : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
    haveI : IsManifold I' (∞ + 2) M' := .of_le (n := ∞) (by simp)
    haveI : IsManifold (J j) (∞ + 1) (S j) := by
      simpa using (inferInstance : IsManifold (J j) ∞ (S j))
    (h.twistedHomologyIsoCompDiffeomorph hn σ hm hi hdim g hV hdim' g' hV' R j k).hom =
      twistedHomologyCoefficientMap
        (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
          j).negativeNormalSpaceSignLocalSystemIsoOfComp hn hn (hi j).symm R
            (h.isNondegenerateCriticalSubmanifold j) (by simp) (by simp)
            (σ.contMDiff.of_le ((by simp : (∞ : ℕ∞ω) + 2 ≤ ∞).trans hm))
            (fun _ ↦ isRegularPoint_iff.2 (σ.isInvertible_mfderiv
              (two_pos.trans_le ((by simp : (2 : ℕ∞ω) ≤ ∞).trans hm)).ne').surjective)
            (fun _ ↦ h.contMDiff.contMDiffAt.of_le (by simp)) (hdim j) (hdim' j) (g j) (g' j)
            (hV j) (hV' j)).hom k :=
  (rfl)

open SmoothEmbedding.IsNondegenerateCriticalSubmanifold in
/-- **The isomorphism of twisted homology groups of the pieces under a diffeomorphism is the change
of coefficients along the identifications of the negative normal bundles.** When the fibrewise
isomorphisms `negativeNormalSpaceEquivOfComp : ν⁻ j ≃ ν'⁻ j` induced by `dσ` are continuous on the
total spaces, which holds for metrics `g` and `g'` that correspond under `dσ`
(`continuous_negativeNormalSpaceEquivOfComp`, in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`), the isomorphism
`Hₖ(S j; o(ν⁻ j) ⊗ R) ≅ Hₖ(S j; o(ν'⁻ j) ⊗ R)` is the change of coefficients along the inverse of
the isomorphism `o(ν'⁻ j) ≅ o(ν⁻ j)` that they induce (`signLocalSystemIsoOfFiberwise`). This is
the change of coefficients by which a map of pairs intertwining the attachments of the negative disc
bundles acts on the twisted homology of disc-sphere pairs
(`singularHomologyIsoTwistedHomologyOfGaugeDiscSpherePair_hom_naturality`). -/
theorem twistedHomologyIsoCompDiffeomorph_hom_eq_twistedHomologyCoefficientMap_inv (j : ι) (k : ℕ)
    (hφ : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      letI := subbundleTopology (P j) (F' := κ j → ℝ)
        (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j).toRiemannianMetric)
      letI := subbundleTopology (P' j) (F' := κ j → ℝ)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
      Continuous fun v : TotalSpace (κ j → ℝ) (fun s ↦
          ((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
            hn (g j).toRiemannianMetric s) ↦
        TotalSpace.mk' (κ j → ℝ) (E := fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g' j).toRiemannianMetric s) v.proj
          ((((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
            j).negativeNormalSpaceEquivOfComp hn hn (hi j).symm
              (h.isNondegenerateCriticalSubmanifold j) (g j).toRiemannianMetric
              (g' j).toRiemannianMetric
              ((σ.contMDiff.of_le ((by simp : (2 : ℕ∞ω) ≤ ∞).trans hm)).contMDiffAt)
              (isRegularPoint_iff.2 (σ.isInvertible_mfderiv
                (two_pos.trans_le ((by simp : (2 : ℕ∞ω) ≤ ∞).trans hm)).ne').surjective)
            ).toContinuousLinearEquiv v.snd)) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    letI := subbundleTopology (P j) (F' := κ j → ℝ)
      (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
        hn (g j).toRiemannianMetric)
    letI := (hV j).fiberBundle
    haveI := (hV j).vectorBundle
    letI := subbundleTopology (P' j) (F' := κ j → ℝ)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
    letI := (hV' j).fiberBundle
    haveI := (hV' j).vectorBundle
    (h.twistedHomologyIsoCompDiffeomorph hn σ hm hi hdim g hV hdim' g' hV' R j k).hom =
      twistedHomologyCoefficientMap
        (signLocalSystemIsoOfFiberwise R (φ := fun s ↦
          (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold
            j).negativeNormalSpaceEquivOfComp hn hn (hi j).symm
              (h.isNondegenerateCriticalSubmanifold j) (g j).toRiemannianMetric
              (g' j).toRiemannianMetric
              ((σ.contMDiff.of_le ((by simp : (2 : ℕ∞ω) ≤ ∞).trans hm)).contMDiffAt)
              (isRegularPoint_iff.2 (σ.isInvertible_mfderiv
                (two_pos.trans_le ((by simp : (2 : ℕ∞ω) ≤ ∞).trans hm)).ne').surjective)
            ).toContinuousLinearEquiv)
          (finrank_fintype_fun_eq_card ℝ).symm (finrank_fintype_fun_eq_card ℝ).symm hφ).inv k := by
  rw [twistedHomologyIsoCompDiffeomorph_hom,
    negativeNormalSpaceSignLocalSystemIsoOfComp_eq_signLocalSystemIsoOfFiberwise_symm
      (R := R) (hφ := hφ), Iso.symm_hom]

end TwistedHomology

/-- **The negative normal bundles of the pieces stay framed under a diffeomorphism.** Let
`σ : M → M'` be a smooth diffeomorphism and let the family `i'` exhibit `f` as a Morse–Bott
function, so that the family `i = σ⁻¹ ∘ i'` of the same pieces exhibits `f ∘ σ` as one
(`TauCeti.IsMorseBottFamily.comp_diffeomorph`). If the negative normal spaces of the piece `j` for
`f`, relative to a smooth fibre metric `g'`, have local frames indexed by a finite type `κ`, then so
do those for `f ∘ σ`, relative to any smooth fibre metric `g`: the piece has the same index for both
functions (`TauCeti.IsMorseBottFamily.index_comp_diffeomorph`), and this index is the cardinality of
`κ`. The metrics `g` and `g'` need not correspond under `σ`. -/
theorem hasLocalSubbundleFrames_negativeNormalSpace_comp_diffeomorph (hn : (∞ : ℕ∞ω) ≠ 0)
    (h : IsMorseBottFamily i' f) (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m) (hi : ∀ j, ⇑(i' j) = σ ∘ i j)
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    (hdim' : ∀ j, finrank ℝ (P' j) = finrank ℝ E' - finrank ℝ (F j))
    (g' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn)
    (j : ι) {κ : Type w} [Finite κ]
    (hV' : letI := (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI := (i' j).normalSpaceVectorBundle hn (hdim' j)
      HasLocalSubbundleFrames (P' j) κ
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric)) :
    letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    HasLocalSubbundleFrames (P j) κ
      (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
        hn (g j).toRiemannianMetric) := by
  have := Fintype.ofFinite κ
  have hr (s : S j) : manifoldMorseIndex I (f ∘ σ) (i j s) = Fintype.card κ := by
    rw [(h.comp_diffeomorph σ hm hn hi).manifoldMorseIndex_eq_index hn j s,
      h.index_comp_diffeomorph σ hm hn hi j, ← h.manifoldMorseIndex_eq_index hn j s]
    exact (h.isNondegenerateCriticalSubmanifold j
      ).manifoldMorseIndex_eq_card_of_hasLocalSubbundleFrames hn _ hV' s
  exact (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j
    ).hasLocalSubbundleFrames_negativeNormalSpace hn (h.contMDiff.comp (σ.contMDiff.of_le hm))
    (hdim j) (g j) hr).of_equiv (Fintype.equivFin κ).symm

/-- **The twisted Betti numbers are invariant under diffeomorphisms.** Let `σ : M → M'` be a smooth
diffeomorphism and let the family `i'` exhibit `f` as a Morse–Bott function, so that the family
`i = σ⁻¹ ∘ i'` of the same pieces exhibits `f ∘ σ` as one
(`TauCeti.IsMorseBottFamily.comp_diffeomorph`). Choose smooth fibre metrics `g` and `g'` on the
normal bundles of the pieces of `i` and of `i'`, whose negative normal spaces form bundles `ν⁻ j`
and `ν'⁻ j` of rank `r j`. Then `rank Hₖ(S j; o(ν⁻ j) ⊗ K) = rank Hₖ(S j; o(ν'⁻ j) ⊗ K)` for every
piece, every degree and every ring `K`: the twisted Morse–Bott counts of `f ∘ σ` and of `f` agree.
The metrics `g` and `g'` need not correspond under `σ`. -/
theorem twistedBettiNumber_comp_diffeomorph (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i' f)
    (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m) (hi : ∀ j, ⇑(i' j) = σ ∘ i j)
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ}
    (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, HasLocalSubbundleFrames (P j) (Fin (r j))
        (((h.comp_diffeomorph σ hm hn hi).isNondegenerateCriticalSubmanifold j).negativeNormalSpace
          hn (g j).toRiemannianMetric))
    (hdim' : ∀ j, finrank ℝ (P' j) = finrank ℝ E' - finrank ℝ (F j))
    (g' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn)
    (hV' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j, HasLocalSubbundleFrames (P' j) (Fin (r j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric))
    (K : Type u) [Ring K] (j : ι) (k : ℕ) :
    (h.comp_diffeomorph σ hm hn hi).twistedBettiNumber hn hdim g hV K j k =
      h.twistedBettiNumber hn hdim' g' hV' K j k := by
  rw [twistedBettiNumber_def, twistedBettiNumber_def, negativeNormalOrientationSystem_fin,
    negativeNormalOrientationSystem_fin]
  exact (h.twistedHomologyIsoCompDiffeomorph hn σ hm hi hdim g hV hdim' g' hV' K j
    k).toLinearEquiv.finrank_eq

end TauCeti.IsMorseBottFamily

/-! ### Negative disc bundles and Morse–Bott normal forms under a diffeomorphism

Let `σ : M → M'` carry an embedding `i : S → M` to `i' = σ ∘ i`, a critical submanifold of
`f : M' → ℝ`, so that `i` is a critical submanifold of `f ∘ σ`. The differential of `σ` identifies
the normal bundles of `i` and `i'` and carries the normal Hessian of `f` along `i'` back to that of
`f ∘ σ` along `i` (`TauCeti.SmoothEmbedding.IsCriticalSubmanifold.normalHessian_normalMap`). When
the fibre metrics `g` on the normal bundle of `i` and `g'` on that of `i'` correspond under it, it
therefore carries the negative normal spaces, the negative disc bundles and the negative sphere
bundles of `f ∘ σ` relative to `g` onto those of `f` relative to `g'`. Such a `g` exists for every
`C^r` fibre metric `g'` when `σ` and the embeddings are `C^(r + 1)`: it is `g'` pulled back by the
normal maps, again a `C^r` metric (`TauCeti.SmoothEmbedding.comapNormalContMDiffRiemannianMetric`).

A Morse–Bott normal form `Θ` of `f` along `i'`, a partial diffeomorphism from the normal bundle of
`i'` with `f (Θ v) = c + ½ Hess (v, v)`, pulls back along a diffeomorphism `σ` to the partial
diffeomorphism `σ⁻¹ ∘ Θ ∘ dσ` from the normal bundle of `i`
(`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`), which is a Morse–Bott normal form
of `f ∘ σ` along `i` with the same critical value
(`IsCriticalSubmanifold.comp_apply_comapNormalBundlePartialDiffeomorph`). Since `σ ∘ (σ⁻¹ ∘ Θ ∘ dσ)`
is `Θ ∘ dσ`, the set that crossing the critical level attaches for `f ∘ σ`, the image of a negative
disc bundle, is carried by `σ` onto the one attached for `f`
(`IsCriticalSubmanifold.image_image_comapNormalBundlePartialDiffeomorph_negativeDiscBundle`). This
is the compatibility of the Morse–Bott attachment with diffeomorphisms. When `Θ` is continuous on a
negative disc bundle of `f` and a normal form there, `σ⁻¹ ∘ Θ ∘ dσ` is continuous on the
corresponding negative disc bundle of `f ∘ σ` and a normal form there
(`IsCriticalSubmanifold.continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle` and
`IsCriticalSubmanifold.comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle`),
so both have characteristic maps across the level. -/

namespace TauCeti.SmoothEmbedding.IsCriticalSubmanifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 2 M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 2 M']
  {F G S : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [TopologicalSpace S] [ChartedSpace G S]
  {f : M' → ℝ} {n n' : ℕ∞ω} {i : SmoothEmbedding J I n S M}
  {i' : SmoothEmbedding J I' n' S M'} (hn : n ≠ 0) (hn' : n' ≠ 0)
  {g : RiemannianMetric fun s ↦ i.isImmersion.NormalSpace s hn}
  {g' : RiemannianMetric fun s ↦ i'.isImmersion.NormalSpace s hn'} {P P' : Type*}

section Map

variable {σ : M → M'} (hσi : σ ∘ i = i') (h : i.IsCriticalSubmanifold (f ∘ σ))
  (h' : i'.IsCriticalSubmanifold f)

include hσi h h' in
/-- **Negative disc bundles along a map, for corresponding metrics.** If `σ ∘ i = i'`, with `i` a
critical submanifold of `f ∘ σ` and `i'` one of `f`, `σ` is `C²` with invertible differential at the
points of `i`, and the normal maps induced by `dσ` carry the fibre metric `g` to `g'`, then the map
of normal bundles induced by `σ` pulls the negative disc bundle of `f` of size `ε` relative to `g'`
back to that of `f ∘ σ` relative to `g`. -/
theorem preimage_normalBundleMap_negativeDiscBundle (hσ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    i.normalBundleMap (K := P) (K' := P') i' hn hn' (u := fun s ↦ s) hσi ⁻¹'
        h'.negativeDiscBundle hn' P' g' ε =
      h.negativeDiscBundle hn P g ε := by
  ext p
  rw [Set.mem_preimage, mem_negativeDiscBundle, mem_negativeDiscBundle, normalBundleMap_apply,
    h.normalMap_mem_negativeNormalSpace_iff hn hn' hσi h' (hσ p.proj) (hσs p.proj) (hg p.proj),
    h.normalHessian_normalMap hn hn' hσi h' (hσ p.proj)]

include hσi h h' in
/-- **Negative sphere bundles along a map, for corresponding metrics.** In the setting of
`preimage_normalBundleMap_negativeDiscBundle`, the map of normal bundles induced by `σ` pulls the
negative sphere bundle of `f` of size `ε` relative to `g'` back to that of `f ∘ σ` relative to
`g`. -/
theorem preimage_normalBundleMap_negativeSphereBundle (hσ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    i.normalBundleMap (K := P) (K' := P') i' hn hn' (u := fun s ↦ s) hσi ⁻¹'
        h'.negativeSphereBundle hn' P' g' ε =
      h.negativeSphereBundle hn P g ε := by
  ext p
  rw [Set.mem_preimage, mem_negativeSphereBundle, mem_negativeSphereBundle, normalBundleMap_apply,
    h.normalMap_mem_negativeNormalSpace_iff hn hn' hσi h' (hσ p.proj) (hσs p.proj) (hg p.proj),
    h.normalHessian_normalMap hn hn' hσi h' (hσ p.proj)]

include hσi h h' in
/-- In the setting of `preimage_normalBundleMap_negativeDiscBundle`, the map of normal bundles
induced by `σ` carries the negative disc bundle of `f ∘ σ` of size `ε` relative to `g` onto that of
`f` relative to `g'`. -/
theorem image_normalBundleMap_negativeDiscBundle (hσ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    i.normalBundleMap (K := P) (K' := P') i' hn hn' (u := fun s ↦ s) hσi ''
        h.negativeDiscBundle hn P g ε =
      h'.negativeDiscBundle hn' P' g' ε := by
  rw [← h.preimage_normalBundleMap_negativeDiscBundle hn hn' hσi h' hσ hσs hg,
    Set.image_preimage_eq _ (normalBundleMap_surjective i i' hn hn' hσs hσi)]

include hσi h h' in
/-- In the setting of `preimage_normalBundleMap_negativeDiscBundle`, the map of normal bundles
induced by `σ` carries the negative sphere bundle of `f ∘ σ` of size `ε` relative to `g` onto that
of `f` relative to `g'`. -/
theorem image_normalBundleMap_negativeSphereBundle (hσ : ∀ s, ContMDiffAt I I' 2 σ (i s))
    (hσs : ∀ s, (mfderiv I I' σ (i s)).IsInvertible)
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    i.normalBundleMap (K := P) (K' := P') i' hn hn' (u := fun s ↦ s) hσi ''
        h.negativeSphereBundle hn P g ε =
      h'.negativeSphereBundle hn' P' g' ε := by
  rw [← h.preimage_normalBundleMap_negativeSphereBundle hn hn' hσi h' hσ hσs hg,
    Set.image_preimage_eq _ (normalBundleMap_surjective i i' hn hn' hσs hσi)]

end Map

section NormalForm

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup P'] [NormedSpace ℝ P'] [FiniteDimensional ℝ P']
  {r m : ℕ∞ω} [IsManifold J (r + 1) S] [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M']
  (hnr : r + 1 ≤ n) (hnr' : r + 1 ≤ n')
  (hdim : Module.finrank ℝ P = Module.finrank ℝ E - Module.finrank ℝ F)
  (hdim' : Module.finrank ℝ P' = Module.finrank ℝ E' - Module.finrank ℝ F)
  (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : r + 1 ≤ m) (hm2 : 2 ≤ m) (hσi : σ ∘ i = i')
  (h : i.IsCriticalSubmanifold (f ∘ σ)) (h' : i'.IsCriticalSubmanifold f)
  (Θ : haveI : IsManifold J 1 S := .of_le (n := r + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
    letI := i'.normalSpaceFiberBundle hn' hdim'
    PartialDiffeomorph (J.prod 𝓘(ℝ, P')) I'
      (TotalSpace P' (fun s ↦ i'.isImmersion.NormalSpace s hn')) M' r)

include h h' hm2 in
/-- **Morse–Bott normal forms pull back along a diffeomorphism.** Let `σ : M → M'` be a
diffeomorphism with `σ ∘ i = i'`, where `i` is a critical submanifold of `f ∘ σ` and `i'` one of
`f`, and let `Θ` be a partial diffeomorphism from the normal bundle of `i'` to `M'` putting `f` in
the Morse–Bott normal form `f (Θ v) = c + ½ Hessₛ (v, v)` on a set `A` of normal vectors, with
`Hessₛ` the normal Hessian of `f` along `i'`. Then the pulled-back partial diffeomorphism
`Θ_σ = σ⁻¹ ∘ Θ ∘ dσ` (`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`) puts `f ∘ σ`
in the Morse–Bott normal form `(f ∘ σ) (Θ_σ v) = c + ½ Hessₛ (v, v)` on the preimage of `A` under
the map of normal bundles induced by `dσ`, with `Hessₛ` now the normal Hessian of `f ∘ σ` along
`i`. For `A` the source of `Θ` this preimage is the source of `Θ_σ`
(`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph_source`). -/
theorem comp_apply_comapNormalBundlePartialDiffeomorph {c : ℝ}
    {A : Set (TotalSpace P' fun s ↦ i'.isImmersion.NormalSpace s hn')}
    (hΘ : ∀ x ∈ A, f (Θ x) = c + 2⁻¹ * h'.normalHessian hn' x.proj x.snd x.snd) :
    ∀ x ∈ i.normalBundleMap (K := P) (K' := P') i' hn hn' (u := fun s ↦ s) hσi ⁻¹' A,
      (f ∘ σ) (i.comapNormalBundlePartialDiffeomorph i' hn hn' hnr hnr' hdim hdim' σ hm hσi Θ x) =
        c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd := by
  intro x hx
  rw [Function.comp_apply, apply_comapNormalBundlePartialDiffeomorph, hΘ _ hx,
    normalBundleMap_apply,
    h.normalHessian_normalMap hn hn' hσi h' (σ.contMDiff.of_le hm2).contMDiffAt]

include h h' hm2 in
/-- **Morse–Bott normal forms on negative disc bundles pull back along a diffeomorphism.** In the
setting of `comp_apply_comapNormalBundlePartialDiffeomorph`, let the fibre metrics `g` on the
normal bundle of `i` and `g'` on that of `i'` correspond under the normal maps induced by `dσ`. If
`Θ` puts `f` in the Morse–Bott normal form on the negative disc bundle `D_ε(f)` of size `ε`
relative to `g'`, then `σ⁻¹ ∘ Θ ∘ dσ` puts `f ∘ σ` in the Morse–Bott normal form on the negative
disc bundle `D_ε(f ∘ σ)` of size `ε` relative to `g`. These are the hypotheses on the normal form
of `IsCriticalSubmanifold.negativeDiscCharacteristicMap`. -/
theorem comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle {c ε : ℝ}
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    (hΘ : ∀ x ∈ h'.negativeDiscBundle hn' P' g' ε,
      f (Θ x) = c + 2⁻¹ * h'.normalHessian hn' x.proj x.snd x.snd) :
    ∀ x ∈ h.negativeDiscBundle hn P g ε,
      (f ∘ σ) (i.comapNormalBundlePartialDiffeomorph i' hn hn' hnr hnr' hdim hdim' σ hm hσi Θ x) =
        c + 2⁻¹ * h.normalHessian hn x.proj x.snd x.snd := by
  rw [← h.preimage_normalBundleMap_negativeDiscBundle hn hn' hσi h'
    (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg]
  exact h.comp_apply_comapNormalBundlePartialDiffeomorph hn hn' hnr hnr' hdim hdim' σ hm hm2 hσi
    h' Θ hΘ

include h h' hm2 in
/-- **Continuity of a pulled-back normal form on the negative disc bundle.** In the setting of
`comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle`, if `Θ` is continuous
on the negative disc bundle `D_ε(f)` relative to `g'`, then `σ⁻¹ ∘ Θ ∘ dσ` is continuous on the
negative disc bundle `D_ε(f ∘ σ)` relative to `g`. -/
theorem continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle {ε : ℝ}
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w)
    (hΘ : ContinuousOn Θ (h'.negativeDiscBundle hn' P' g' ε)) :
    ContinuousOn (i.comapNormalBundlePartialDiffeomorph i' hn hn' hnr hnr' hdim hdim' σ hm hσi Θ)
      (h.negativeDiscBundle hn P g ε) := by
  rw [← h.preimage_normalBundleMap_negativeDiscBundle hn hn' hσi h'
    (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg]
  exact continuousOn_comapNormalBundlePartialDiffeomorph i i' hn hn' hnr hnr' hdim hdim' σ hm hσi
    Θ hΘ

include h h' hm2 in
/-- **The Morse–Bott attachment is compatible with diffeomorphisms.** In the setting of
`comp_apply_comapNormalBundlePartialDiffeomorph`, let the fibre metrics `g` on the normal bundle of
`i` and `g'` on that of `i'` correspond under the normal maps induced by `dσ`. Then `σ` carries the
image of the negative disc bundle of `f ∘ σ` of size `ε` relative to `g` under the pulled-back
normal form `σ⁻¹ ∘ Θ ∘ dσ` onto the image of the negative disc bundle of `f` of size `ε` relative
to `g'` under `Θ`. These are the sets that crossing the critical level attaches to the lower
sublevels of `f ∘ σ` and of `f`. -/
theorem image_image_comapNormalBundlePartialDiffeomorph_negativeDiscBundle
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    σ '' (i.comapNormalBundlePartialDiffeomorph i' hn hn' hnr hnr' hdim hdim' σ hm hσi Θ ''
        h.negativeDiscBundle hn P g ε) =
      Θ '' h'.negativeDiscBundle hn' P' g' ε := by
  rw [image_image_comapNormalBundlePartialDiffeomorph,
    h.image_normalBundleMap_negativeDiscBundle hn hn' hσi h'
      (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
      (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg]

include h h' hm2 in
/-- In the setting of `image_image_comapNormalBundlePartialDiffeomorph_negativeDiscBundle`, `σ`
carries the image of the negative sphere bundle of `f ∘ σ` of size `ε` relative to `g` under the
pulled-back normal form onto the image of the negative sphere bundle of `f` of size `ε` relative to
`g'` under `Θ`. -/
theorem image_image_comapNormalBundlePartialDiffeomorph_negativeSphereBundle
    (hg : ∀ s v w, g'.inner s (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) v)
      (i.normalMap i' (u := fun s ↦ s) hn hn' (.of_eq hσi) w) = g.inner s v w) (ε : ℝ) :
    σ '' (i.comapNormalBundlePartialDiffeomorph i' hn hn' hnr hnr' hdim hdim' σ hm hσi Θ ''
        h.negativeSphereBundle hn P g ε) =
      Θ '' h'.negativeSphereBundle hn' P' g' ε := by
  rw [image_image_comapNormalBundlePartialDiffeomorph,
    h.image_normalBundleMap_negativeSphereBundle hn hn' hσi h'
      (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
      (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) hg]

end NormalForm

end TauCeti.SmoothEmbedding.IsCriticalSubmanifold
