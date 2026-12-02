/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Naturality
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair
public import TauCeti.Geometry.Manifold.Morse.SpectralSequence
import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Family

/-!
# The twisted homology across a Morse–Bott level under diffeomorphisms

Let `σ : M → M'` be a diffeomorphism and `f : M' → ℝ`. Let `i' j : S j → M'`, for `j` in a finite
type, be Morse–Bott submanifolds of `f` and `i j : S j → M` the corresponding Morse–Bott
submanifolds of `f ∘ σ`, with `σ ∘ i j = i' j`, and give their normal bundles fibre metrics `g j`
and `g' j` which correspond under the normal maps induced by `dσ`. Let `Θ j` be normal forms of `f`
on the negative disc bundles `D_ε(f)`, `f (Θ j v) = c + ½ Hessₛ (v, v)`, and
`Θ_σ j = σ⁻¹ ∘ Θ j ∘ dσ` their pullbacks, which are normal forms of `f ∘ σ` on `D_ε(f ∘ σ)`
(`TauCeti.SmoothEmbedding.comapNormalBundlePartialDiffeomorph`). Their characteristic maps `ψ j`
and `ψ' j` attach the negative disc bundles across the level `c`, and `σ` intertwines them:
`ψ' j ≫ σ_* = φ_* ≫ ψ j`, where `φ j` identifies the negative normal bundles of `i j` and `i' j`
(`IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap`,
`IsNondegenerateCriticalSubmanifold.negativeNormalSpaceEquivOfComp`).

Suppose that the negative normal spaces have local frames indexed by finite types `κ j`, so that
they form vector bundles `ν⁻ j` over `S j` for `f ∘ σ` and `ν'⁻ j` for `f`, of rank `|κ j|`, and
that the `ψ j` decompose the homology across the level of `f` with coefficients in a commutative
ring `K`, as the characteristic maps of small negative disc bundles do
(`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`, in the namespace
`TauCeti.SmoothEmbedding`).
Then this file proves, over every commutative ring `K`, `ℤ` included, and with no orientation of
the negative normal bundles:

* The `ψ' j` decompose the homology across the level of `f ∘ σ` as well
  (`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp`): `σ` induces
  an isomorphism of the sublevel pairs (`TauCeti.sublevelPairIsoOfHomeomorph`), and `φ j` an
  isomorphism on the homology of the disc-sphere pairs
  (`isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`, in the namespace
  `TauCeti.VectorBundleOrientationCover`).
* Bott's description of the homology across the level,
  `Hₙ({f ≤ c + ε}, {f ≤ c - ε}; K) ≅ ⨁_{|κ j| ≤ n} H_{n - |κ j|}(S j; o(ν'⁻ j) ⊗ K)`, read through
  the `ψ j` (`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the
  namespace `TauCeti.VectorBundleOrientationCover`), is natural in `σ`: the map `σ_*` of sublevel
  pairs corresponds to the direct sum of the changes of coefficients along the isomorphisms
  `o(ν⁻ j) ≅ o(ν'⁻ j)` of orientation local systems induced by `dσ`
  (`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp`).
* The same holds on the first page of the critical-band spectral sequence. Let `a : ℤ → ℝ` be
  monotone, with the band `f⁻¹[a q, a (q + 1)]` compact and its critical values in
  `(c - ε, c + ε) ⊆ [a q, a (q + 1)]`. Read the objects at `(p, q)` on the first pages of `f ∘ σ`
  and of `f` through the critical parts of the bands
  (`TauCeti.filteredSpaceSpectralSequenceFirstPageXIsoOfCollars`) and then through these
  descriptions. Then the isomorphism of spectral sequences induced by `σ`
  (`TauCeti.filteredSpaceSpectralSequenceSublevelCompIso`) is, at `(p, q)`, the direct sum of the
  changes of coefficients along `o(ν⁻ j) ≅ o(ν'⁻ j)`
  (`filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp`).

The identifications `φ j`, as continuous linear equivalences of the fibres, are
`negativeNormalSpaceEquivOfDiffeomorph`.

For a Morse–Bott function the remaining hypotheses follow from normal forms and frames of `f`
alone. If the family `i'` exhibits `f` as a Morse–Bott function, the family `i = σ⁻¹ ∘ i'`
exhibits `f ∘ σ` as one (`TauCeti.IsMorseBottFamily.comp_diffeomorph`). Let `c` be the only
critical value of a compact band, and suppose given normal forms `Θ j` of `f` along the pieces on
the level `c` and local frames, indexed by `κ j`, of the negative normal spaces of the pieces for
`f`. Then the negative normal spaces of the pieces of `f ∘ σ` have frames indexed by the same
`κ j`. For all small `ε > 0` the negative disc bundles lie in the sources of the `Θ j`, and their
characteristic maps decompose the homology across the level
(`exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap`). So the
first-page square holds for the pieces on that level and all small `ε`
(`TauCeti.IsMorseBottFamily.exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality`).

Over `ℤ` the twisted groups can have torsion, such as `H₀(S¹; o(ν⁻)) ≅ ℤ/2` for a Möbius negative
normal line, so these squares say more than any comparison of ranks.

## Main results

In the namespace `TauCeti.SmoothEmbedding`:

* `isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp`: the
  characteristic maps of pulled-back normal forms decompose the homology across the level of
  `f ∘ σ` when those of the normal forms decompose the homology across the level of `f`.
* `singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp`: the
  twisted description of the homology across a Morse–Bott level is natural under diffeomorphisms.
* `filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp`: so is its reading on the
  first page of the critical-band spectral sequence.

In the namespace `TauCeti.IsMorseBottFamily`:

* `exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality`: for a Morse–Bott function,
  the twisted description of the first page at a critical level is natural under diffeomorphisms,
  read through any normal forms of the pieces on that level and all small disc bundles.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorems 15.4 and 15.6.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §10 and §12.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Module Set
open TauCeti.LocalCoefficientSystem TauCeti.VectorBundleOrientationCover
open scoped ContDiff Manifold

universe u

namespace TauCeti.SmoothEmbedding

variable {E M E' M' : Type u} {H H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 2 M']
  {ι : Type*} {F G P P' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (F j)] [∀ j, NormedSpace ℝ (F j)] [∀ j, FiniteDimensional ℝ (F j)]
  [∀ j, TopologicalSpace (G j)] {J : ∀ j, ModelWithCorners ℝ (F j) (G j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (G j) (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  [∀ j, NormedAddCommGroup (P' j)] [∀ j, NormedSpace ℝ (P' j)] [∀ j, FiniteDimensional ℝ (P' j)]
  {f : M' → ℝ} {n n' r m : ℕ∞ω} {i : ∀ j, SmoothEmbedding (J j) I n (S j) M}
  {i' : ∀ j, SmoothEmbedding (J j) I' n' (S j) M'} [∀ j, IsManifold (J j) (r + 1) (S j)]
  [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] (hn : n ≠ 0) (hn' : n' ≠ 0)
  (hnr : r + 1 ≤ n) (hnr' : r + 1 ≤ n')
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
  (hdim' : ∀ j, finrank ℝ (P' j) = finrank ℝ E' - finrank ℝ (F j))
  (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : r + 1 ≤ m) (hm2 : 2 ≤ m) (hσi : ∀ j, σ ∘ i j = i' j)
  (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold (f ∘ σ))
  (h' : ∀ j, (i' j).IsNondegenerateCriticalSubmanifold f)
  {g : ∀ j, RiemannianMetric fun s ↦ (i j).isImmersion.NormalSpace s hn}
  {g' : ∀ j, RiemannianMetric fun s ↦ (i' j).isImmersion.NormalSpace s hn'}
  (hg : ∀ j s v w,
    (g' j).inner s ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn' (.of_eq (hσi j)) v)
      ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn' (.of_eq (hσi j)) w) = (g j).inner s v w)
  (Θ : ∀ j, haveI : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
    haveI : IsManifold I' 1 M' := .of_le (n := r + 1) le_add_self
    letI := (i' j).normalSpaceFiberBundle hn' (hdim' j)
    PartialDiffeomorph ((J j).prod 𝓘(ℝ, P' j)) I'
      (TotalSpace (P' j) (fun s ↦ (i' j).isImmersion.NormalSpace s hn')) M' r)
  {κ : ι → Type u} [∀ j, Fintype (κ j)]
  (hV : ∀ j, haveI : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
    letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    HasLocalSubbundleFrames (P j) (κ j) ((h j).negativeNormalSpace hn (g j)))
  (hV' : ∀ j, haveI : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
    letI := (i' j).normalSpaceFiberBundle hn' (hdim' j)
    letI := (i' j).normalSpaceVectorBundle hn' (hdim' j)
    HasLocalSubbundleFrames (P' j) (κ j) ((h' j).negativeNormalSpace hn' (g' j)))
  {c ε : ℝ} (hε : 0 < ε)
  (hΘc : ∀ j, ContinuousOn (Θ j) ((h' j).negativeDiscBundle hn' (P' j) (g' j) ε))
  (hΘf : ∀ j, ∀ x ∈ (h' j).negativeDiscBundle hn' (P' j) (g' j) ε,
    f (Θ j x) = c + 2⁻¹ * (h' j).normalHessian hn' x.proj x.snd x.snd)
  (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))

variable (g g') in
/-- The identification `negativeNormalSpaceEquivOfComp` of the negative normal spaces at `s` of
the Morse–Bott submanifolds `i j` of `f ∘ σ` and `i' j` of `f`, along the diffeomorphism `σ`, as a
continuous linear equivalence. -/
abbrev negativeNormalSpaceEquivOfDiffeomorph (j : ι) (s : S j) :
    (h j).negativeNormalSpace hn (g j) s ≃L[ℝ] (h' j).negativeNormalSpace hn' (g' j) s :=
  ((h j).negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
    (σ.contMDiff.of_le hm2).contMDiffAt
    (isRegularPoint_iff.2 (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
    ).toContinuousLinearEquiv

omit [∀ j, FiniteDimensional ℝ (F j)] [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] in
include hg in
/-- For fibre metrics corresponding under `dσ`, the identifications
`negativeNormalSpaceEquivOfDiffeomorph` form a continuous map between the total spaces of the
negative normal bundles of `i j` and `i' j`, each with the topology of a subspace of its normal
bundle (`TauCeti.subbundleTopology`), whatever model fibre `F''` labels them
(`IsNondegenerateCriticalSubmanifold.continuous_negativeNormalSpaceEquivOfComp`). -/
theorem continuous_negativeNormalSpaceEquivOfDiffeomorph (Q Q' : Type*) (j : ι) (F'' : Type*) :
    letI := subbundleTopology Q (F' := F'') ((h j).negativeNormalSpace hn (g j))
    letI := subbundleTopology Q' (F' := F'') ((h' j).negativeNormalSpace hn' (g' j))
    Continuous fun v : TotalSpace F'' (fun s ↦ (h j).negativeNormalSpace hn (g j) s) ↦
      TotalSpace.mk' F'' (E := fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) v.proj
        (negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j v.proj v.snd) :=
  (h j).continuous_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j) Q Q'
    (σ.contMDiff.of_le (one_le_two.trans hm2)) (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) F''

omit [∀ j, FiniteDimensional ℝ (F j)] [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] in
include hg in
/-- For fibre metrics corresponding under `dσ`, the identifications
`negativeNormalSpaceEquivOfDiffeomorph` carry the gauge of the negative disc bundles of `f ∘ σ`
to that of `f`
(`IsNondegenerateCriticalSubmanifold.negativeNormalGauge_negativeNormalSpaceEquivOfComp`). -/
theorem negativeNormalGauge_negativeNormalSpaceEquivOfDiffeomorph (j : ι) (F'' : Type*)
    (δ : ℝ) (v : TotalSpace F'' fun s ↦ (h j).negativeNormalSpace hn (g j) s) :
    (h' j).negativeNormalGauge hn' (g' j) F'' δ (TotalSpace.mk' F'' v.proj
        (negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j v.proj v.snd)) =
      (h j).negativeNormalGauge hn (g j) F'' δ v :=
  (h j).negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j)
    (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
    (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) F'' δ v

omit [IsManifold I (r + 1) M] [IsManifold I' (r + 1) M'] [∀ j, Fintype (κ j)] in
include hnr hnr' hdim hdim' hV hV' hε in
/-- **The identifications of the negative normal bundles along a diffeomorphism act by isomorphisms
on the homology of the negative disc-sphere pairs.** Let `σ : M → M'` be a diffeomorphism with
`σ ∘ i j = i' j`, where `i j` is a Morse–Bott submanifold of `f ∘ σ` and `i' j` one of `f`, with
fibre metrics `g j` and `g' j` corresponding under `dσ` and negative normal spaces with local frames
indexed by `κ j`. The identification `negativeNormalSpaceEquivOfComp` of the negative normal
bundles carries the gauge of the negative disc bundle of size `ε` of `f ∘ σ` to that of `f`, and
the map `(D_ε(f ∘ σ), S_ε(f ∘ σ)) ⟶ (D_ε(f), S_ε(f))` of disc-sphere pairs it induces is an
isomorphism on `H_d(-; K)` in every degree `d`, over every commutative ring `K`. -/
theorem
  isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise_negativeNormalSpaceEquivOfDiffeomorph
    [∀ j, Finite (κ j)] (j : ι) (d : ℕ) :
    letI := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
    letI := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
    IsIso (TopPair.singularHomologyMap
      (gaugeDiscSpherePairMapOfFiberwise (F := κ j → ℝ) (F' := κ j → ℝ)
        (E := fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s)
        (E' := fun s ↦ (h j).negativeNormalSpace hn (g j) s) (g := ContinuousMap.id (S j))
        (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j)
        (continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j) j _)
        (negativeNormalGauge_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg j _ ε))
      (ModuleCat.of K K) d) := by
  let := Fintype.ofFinite (κ j)
  have : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
  let := (i j).normalSpaceFiberBundle hn (hdim j)
  have := (i j).normalSpaceVectorBundle hn (hdim j)
  let := (i' j).normalSpaceFiberBundle hn' (hdim' j)
  have := (i' j).normalSpaceVectorBundle hn' (hdim' j)
  let := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
  let := (hV j).fiberBundle
  have := (hV j).vectorBundle
  let := (hV' j).fiberBundle
  have := (hV' j).vectorBundle
  exact isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise K
    (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn' (h' j).toIsCriticalSubmanifold
      (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt (hdim' j) hε) _
    (IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn (h j).toIsCriticalSubmanifold
      (g j) (le_add_self.trans hnr) (h j).contMDiffAt (hdim j) hε) _ d

omit [∀ j, Fintype (κ j)] in
include hg hV hV' in
/-- **Pulled-back characteristic maps decompose the homology across the level.** Let `σ : M → M'`
be a diffeomorphism with `σ ∘ i j = i' j`, where the `i j` are Morse–Bott submanifolds of `f ∘ σ`
and the `i' j` Morse–Bott submanifolds of `f`, with fibre metrics `g j` and `g' j` corresponding
under `dσ` and negative normal spaces with local frames indexed by `κ j`. Let `Θ j` be normal forms
of `f`, continuous on the negative disc bundles `D_ε(f)` with `f (Θ j v) = c + ½ Hessₛ (v, v)`
there, and let `K` be a commutative ring. If the characteristic maps of the `Θ j` induce an
isomorphism `⨁ j, H_d(D_ε j(f), S_ε j(f); K) ≅ H_d({f ≤ c + ε}, {f ≤ c - ε}; K)`, then so do the
characteristic maps of the pulled-back normal forms `σ⁻¹ ∘ Θ j ∘ dσ` for `f ∘ σ`. -/
theorem isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp
    [Finite ι] [∀ j, Finite (κ j)] (d : ℕ)
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
        fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        (ModuleCat.of K K) d)) :
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
      ((h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
        ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr hnr'
          (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
          (hΘc j))
        ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
          hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
          (hg j) (hΘf j)))
      (ModuleCat.of K K) d) := by
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let _ (j : ι) := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
  -- In homology, the square `ψ' j ≫ σ_* = φ_* ≫ ψ j` of characteristic maps exhibits the map
  -- `σ_*`, which is an isomorphism, as carrying the sum of the `ψ' j` to the sum of the `ψ j`
  -- precomposed with the sum of the maps `φ_*` of disc-sphere pairs, which are isomorphisms.
  have hsq (j : ι) := congrArg (TopPair.singularHomologyMap · (ModuleCat.of K K) d)
    (IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap hn hn'
      hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h j) (h' j) (hg j) (Θ j) (κ j → ℝ) hε (hΘc j)
      (hΘf j))
  simp only [TopPair.singularHomologyMap_comp] at hsq
  have :=
   isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise_negativeNormalSpaceEquivOfDiffeomorph
      hn hn' hnr hnr' hdim hdim' σ hm2 hσi h h' hg hV hV' hε K
  -- `σ` induces an isomorphism of the sublevel pairs, with inverse induced by `σ⁻¹`.
  have : IsIso (TopPair.singularHomologyMap (sublevelPairMap (f := f ∘ σ) (f' := f)
      (σ.toHomeomorph : C(M, M')) (fun _ ↦ le_rfl) (by linarith : c - ε ≤ c + ε))
      (ModuleCat.of K K) d) :=
    (TopPair.singularHomologyMapIso _ (sublevelPairIsoOfHomeomorph σ.toHomeomorph f _) d).isIso_hom
  exact (isIso_biproductDesc_iff_of_comp_eq _ _ hsq).2 hψ

include hg hV hV' in
/-- **The twisted description of the homology across a Morse–Bott level is natural under
diffeomorphisms.** In the setting of
`isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp`, the negative
normal spaces of the `i j` and of the `i' j` form vector bundles `ν⁻ j` and `ν'⁻ j` of rank `|κ j|`.
Through the characteristic maps of the normal forms `Θ j` of `f`, and of their pullbacks for
`f ∘ σ`, the homologies across the level are
`H_d({f ≤ c + ε}, {f ≤ c - ε}; K) ≅ ⨁_{|κ j| ≤ d} H_{d - |κ j|}(S j; o(ν'⁻ j) ⊗ K)` and
`H_d({f ∘ σ ≤ c + ε}, {f ∘ σ ≤ c - ε}; K) ≅ ⨁_{|κ j| ≤ d} H_{d - |κ j|}(S j; o(ν⁻ j) ⊗ K)`
(`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the namespace
`TauCeti.VectorBundleOrientationCover`, for the orientations `o j` of the model fibres). Under
these identifications the map of sublevel pairs induced by `σ` is the direct sum of the changes of
coefficients along the isomorphisms `o(ν⁻ j) ≅ o(ν'⁻ j)` of orientation local systems induced by
the identifications `negativeNormalSpaceEquivOfComp` of the negative normal bundles. This holds
over every commutative ring `K`, `ℤ` included, with no orientation of the negative normal
bundles. -/
@[reassoc]
theorem singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp
    [Finite ι] (d : ℕ)
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
        fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        (ModuleCat.of K K) d)) :
    haveI : ∀ j, IsManifold (J j) 1 (S j) := fun _ ↦ .of_le (n := r + 1) le_add_self
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn' (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn' (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
      fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).vectorBundle
    haveI := hψ
    haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp hn hn'
      hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K d hψ
    TopPair.singularHomologyMap (sublevelPairMap (f := f ∘ σ) (f' := f)
          (σ.toHomeomorph : C(M, M')) (fun _ ↦ le_rfl) (by linarith : c - ε ≤ c + ε))
        (ModuleCat.of K K) d ≫
      (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn'
          (h' j).toIsCriticalSubmanifold (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt
          (hdim' j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        d).hom =
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          (h j).toIsCriticalSubmanifold (g j) (le_add_self.trans hnr) (h j).contMDiffAt
          (hdim j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
          ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr
            hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
            (hΘc j))
          ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
            hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
            (hg j) (hΘf j)))
        d).hom ≫
      biproduct.map fun j : {j // Fintype.card (κ j) ≤ d} ↦ twistedHomologyCoefficientMap
        (signLocalSystemIsoOfFiberwise K _ _
          (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j)
          (continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j) j
            _)).inv
        (d - Fintype.card (κ j)) := by
  have (j : ι) : IsManifold (J j) 1 (S j) := .of_le (n := r + 1) le_add_self
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := (i' j).normalSpaceFiberBundle hn' (hdim' j)
  have _ (j : ι) := (i' j).normalSpaceVectorBundle hn' (hdim' j)
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
  let _ (j : ι) := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  let _ (j : ι) := (hV' j).fiberBundle
  have _ (j : ι) := (hV' j).vectorBundle
  have := hψ
  have := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp hn hn'
    hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K d hψ
  exact singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality
    (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
    (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn'
      (h' j).toIsCriticalSubmanifold (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt
      (hdim' j) hε)
    (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
    (fun j ↦ (h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
    (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
      (h j).toIsCriticalSubmanifold (g j) (le_add_self.trans hnr) (h j).contMDiffAt
      (hdim j) hε)
    (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
      ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr
        hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
        (hΘc j))
      ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
        hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
        (hg j) (hΘf j)))
    (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g')
    (fun j ↦ continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j)
      j _)
    (fun j ↦ negativeNormalGauge_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg j _
      ε)
    (sublevelPairMap (f := f ∘ σ) (f' := f) (σ.toHomeomorph : C(M, M')) (fun _ ↦ le_rfl)
      (by linarith : c - ε ≤ c + ε))
    (fun j ↦ IsNondegenerateCriticalSubmanifold.negativeDiscCharacteristicMap_comp_sublevelPairMap
      hn hn' hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h j) (h' j) (hg j) (Θ j) (κ j → ℝ) hε
      (hΘc j) (hΘf j)) d

include hg hV hV' in
/-- **The twisted description of the first page of the critical-band spectral sequence is natural
under diffeomorphisms.** In the setting of
`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp`, let
`σ` and `f` be smooth, and let `a : ℤ → ℝ` be monotone, with the band `f⁻¹[a q, a (q + 1)]`
compact and the critical values of `f` in `[a q, a (q + 1)]` lying in
`(c - ε, c + ε) ⊆ [a q, a (q + 1)]`; the same then holds for `f ∘ σ`. Read the objects at `(p, q)`,
`p + q = -d`, on the first pages of the spectral sequences of the sublevel filtrations of `f ∘ σ`
and of `f` with coefficients in `K` through the critical parts `H_d({· ≤ c + ε}, {· ≤ c - ε})` of
the bands (`TauCeti.filteredSpaceSpectralSequenceFirstPageXIsoOfCollars`) and then through the
twisted descriptions of the homology across the level. Under these identifications the isomorphism
of spectral sequences induced by `σ` (`TauCeti.filteredSpaceSpectralSequenceSublevelCompIso`) is,
at `(p, q)`, the direct sum of the changes of coefficients along the isomorphisms
`o(ν⁻ j) ≅ o(ν'⁻ j)` induced by `dσ`. -/
theorem filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp
    [IsManifold I ∞ M] [IsManifold I' ∞ M'] [T2Space M'] [Finite ι] (hm' : ∞ ≤ m)
    (hfs : ContMDiff I' 𝓘(ℝ) ∞ f) {a : ℤ → ℝ} (ha : Monotone a) (pq : ℤ × ℤ) (d : ℕ)
    (hpq : pq.1 + pq.2 = -d) (hcompact : IsCompact (f ⁻¹' Icc (a pq.2) (a (pq.2 + 1))))
    (hs : a pq.2 ≤ c - ε) (ht : c + ε ≤ a (pq.2 + 1))
    (hcrit : ∀ x ∈ criticalPoints I' f, f x ∈ Icc (a pq.2) (a (pq.2 + 1)) →
      f x ∈ Ioo (c - ε) (c + ε))
    (hψ : letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
        fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
      IsIso (biproduct.desc fun j ↦ TopPair.singularHomologyMap
        ((h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        (ModuleCat.of K K) d)) :
    haveI : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
    haveI : ∀ j, IsManifold (J j) 1 (S j) := fun _ ↦ .of_le (n := r + 1) le_add_self
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    haveI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn' (hdim' j)
    haveI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn' :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn' (hdim' j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j) s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j))
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s) :=
      fun j ↦ subbundleTopology (P' j) ((h' j).negativeNormalSpace hn' (g' j))
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h j).negativeNormalSpace hn (g j) s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s :=
      fun j ↦ (hV' j).vectorBundle
    haveI := hψ
    haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp hn hn'
      hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K d hψ
    ((filteredSpaceSpectralSequenceSublevelCompIso (ModuleCat.of K K) (f' := f) σ.toHomeomorph
          ha).hom.hom 2 le_rfl).f pq ≫
        (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K) hfs ha pq d hpq
          hcompact hs (by linarith) ht hcrit).hom ≫
        (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn'
          (h' j).toIsCriticalSubmanifold (g' j) (le_add_self.trans hnr') (h' j).contMDiffAt
          (hdim' j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h' j).negativeDiscCharacteristicMap hn' (g' j) (κ j → ℝ) hε (hΘc j) (hΘf j))
        d).hom =
      (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K)
          (hfs.comp (σ.contMDiff.of_le hm')) ha pq d hpq
          (σ.toHomeomorph.isCompact_preimage.2 hcompact) hs (by linarith) ht
          fun x hx hfx ↦ hcrit (σ x)
            (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (one_le_two.trans hm2)).1 hx)
            hfx).hom ≫
    (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
        (fun j ↦ (Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm) K o
        (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
          (h j).toIsCriticalSubmanifold (g j) (le_add_self.trans hnr) (h j).contMDiffAt
          (hdim j) hε)
        (fun _ ↦ finrank_fintype_fun_eq_card ℝ)
        (fun j ↦ (h j).negativeDiscCharacteristicMap hn (g j) (κ j → ℝ) hε
          ((h j).continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn' hnr
            hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j) (hg j)
            (hΘc j))
          ((h j).comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn'
            hnr hnr' (hdim j) (hdim' j) σ hm hm2 (hσi j) (h' j).toIsCriticalSubmanifold (Θ j)
            (hg j) (hΘf j)))
        d).hom ≫
      biproduct.map fun j : {j // Fintype.card (κ j) ≤ d} ↦ twistedHomologyCoefficientMap
        (signLocalSystemIsoOfFiberwise K _ _
          (φ := negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' g g' j)
          (continuous_negativeNormalSpaceEquivOfDiffeomorph hn hn' σ hm2 hσi h h' hg (P j) (P' j) j
            _)).inv
        (d - Fintype.card (κ j)) := by
  have : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
  -- The collar identifications turn the map of first pages into the map `σ_*` of the critical
  -- parts of the bands. The filtrations of `f ∘ σ.toHomeomorph` and of `f ∘ σ` agree by
  -- definition but not syntactically, so this naturality is applied through `Eq.trans` rather than
  -- rewritten with.
  have hcol := filteredSpaceSpectralSequenceFirstPageXIsoOfCollars_hom_naturality
    (ModuleCat.of K K) (hfs.comp (σ.contMDiff.of_le hm')) hfs (σ.toHomeomorph : C(M, M'))
    (fun _ ↦ le_rfl) ha pq d hpq (σ.toHomeomorph.isCompact_preimage.2 hcompact) hcompact hs
    (by linarith) ht (fun x hx hfx ↦ hcrit (σ x)
      (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (one_le_two.trans hm2)).1 hx) hfx)
    hcrit
  rw [filteredSpaceSpectralSequenceSublevelCompIso_hom, ← Category.assoc]
  refine (hcol =≫ _).trans ?_
  rw [Category.assoc,
    singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs_hom_naturality_of_comp
      hn hn' hnr hnr' hdim hdim' σ hm hm2 hσi h h' hg Θ hV hV' hε hΘc hΘf K o d hψ]

end TauCeti.SmoothEmbedding

/-! ### Morse–Bott families -/

namespace TauCeti.IsMorseBottFamily

open SmoothEmbedding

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

/-- **The twisted description of the first page of the critical-band spectral sequence of a
Morse–Bott function is natural under diffeomorphisms.** Let the family `i'` exhibit `f` as a
Morse–Bott function on a Hausdorff boundaryless manifold `M'`, let `σ : M → M'` be a smooth
diffeomorphism, and let `i j = σ⁻¹ ∘ i' j`, so that the family `i` exhibits `f ∘ σ` as a
Morse–Bott function (`TauCeti.IsMorseBottFamily.comp_diffeomorph`). Give the normal bundles of the
pieces smooth fibre metrics `g j` and `g' j` that correspond under the normal maps induced by `dσ`,
as `TauCeti.SmoothEmbedding.comapNormalContMDiffRiemannianMetric` pulls `g' j` back to one, and
suppose that the negative normal spaces of the pieces for `f` have local frames indexed by finite
types `κ j`. Then so do those for `f ∘ σ`, whose pieces have the same indices
(`TauCeti.IsMorseBottFamily.index_comp_diffeomorph`), so that they form negative normal bundles
`ν⁻ j` for `f ∘ σ` and `ν'⁻ j` for `f`, of rank `|κ j|`. Let
`a : ℤ → ℝ` be monotone and let `a q < c < a (q + 1)`, where `q = pq.2`, be such that the band
`f⁻¹[a q, a (q + 1)]` is compact and every critical point of `f` in it lies on the level `c`. Let
`Θ j` be any Morse–Bott normal forms of `f` along the pieces on the level `c`. Fix a commutative
ring `K`, `ℤ` included, and a degree `d` with `p + q = -d`, where `(p, q) = pq`.

Then there is an `ε₀ > 0` with the following property. For every `0 < ε < ε₀` with
`[c - ε, c + ε] ⊆ [a q, a (q + 1)]`, the negative disc bundles `D_ε(ν'⁻ j)` lie in the sources of
the `Θ j`, and the characteristic maps of the `Θ j` decompose the homology
`H_d({f ≤ c + ε}, {f ≤ c - ε}; K)` across the level. Read the objects at `(p, q)` of the first
pages of the spectral sequences of the sublevel filtrations of `f ∘ σ` and of `f` through the
critical parts of the bands (`TauCeti.filteredSpaceSpectralSequenceFirstPageXIsoOfCollars`) and
then through Bott's descriptions `⨁_{|κ j| ≤ d} H_{d - |κ j|}(S j; o(ν⁻ j) ⊗ K)` and
`⨁_{|κ j| ≤ d} H_{d - |κ j|}(S j; o(ν'⁻ j) ⊗ K)` given by the characteristic maps of the pullbacks
`σ⁻¹ ∘ Θ j ∘ dσ` and of the `Θ j`
(`singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs`, in the namespace
`TauCeti.VectorBundleOrientationCover`).
Under these identifications the isomorphism of spectral sequences induced by `σ`
(`TauCeti.filteredSpaceSpectralSequenceSublevelCompIso`) is, at `(p, q)`, the direct sum over the
pieces on the level `c` of the changes of coefficients along the isomorphisms
`o(ν⁻ j) ≅ o(ν'⁻ j)` of orientation local systems induced by `dσ`. No orientation of the negative
normal bundles is assumed. -/
theorem exists_filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality [T2Space M']
    (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i' f) (σ : M ≃ₘ^m⟮I, I'⟯ M') (hm : ∞ ≤ m)
    (hi : ∀ j, σ ∘ i j = i' j) (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (F j))
    (hdim' : ∀ j, finrank ℝ (P' j) = finrank ℝ E' - finrank ℝ (F j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    (g' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn)
    (hg : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j s v w,
        (g' j).inner s ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn (.of_eq (hi j)) v)
          ((i j).normalMap (i' j) (u := fun s ↦ s) hn hn (.of_eq (hi j)) w) = (g j).inner s v w)
    {κ : ι → Type u} [∀ j, Fintype (κ j)]
    (hV' : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
      ∀ j, HasLocalSubbundleFrames (P' j) (κ j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric))
    {a : ℤ → ℝ} (ha : Monotone a) (pq : ℤ × ℤ) {c : ℝ} (hc : c ∈ Ioo (a pq.2) (a (pq.2 + 1)))
    (hcompact : IsCompact (f ⁻¹' Icc (a pq.2) (a (pq.2 + 1))))
    (hcrit : ∀ x ∈ criticalPoints I' f, f x ∈ Icc (a pq.2) (a (pq.2 + 1)) → f x = c)
    (Θ : letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
      ∀ j : {j // ∀ s, f (i' j s) = c}, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P' j)) I'
        (TotalSpace (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn) M' ∞)
    (hΘz : ∀ j s, zeroSection (P' j) (fun s ↦ (i' j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source)
    (hΘi : ∀ j s, Θ j (zeroSection (P' j) (fun s ↦ (i' j).isImmersion.NormalSpace s hn) s) = i' j s)
    (hΘf : ∀ j, ∀ x ∈ (Θ j).source,
      f (Θ j x) = c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j).normalHessian hn x.proj
        x.snd x.snd)
    (K : Type u) [CommRing K] (o : ∀ j, Orientation ℝ (κ j → ℝ) (Fin (Fintype.card (κ j))))
    (d : ℕ) (hpq : pq.1 + pq.2 = -d) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, FiberBundle (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceFiberBundle hn (hdim' j)
    letI : ∀ j, VectorBundle ℝ (P' j) fun s ↦ (i' j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i' j).normalSpaceVectorBundle hn (hdim' j)
    -- The pieces of `f ∘ σ` have the indices of those of `f`, so their negative normal spaces have
    -- frames indexed by `κ j` too.
    have hV : ∀ j, HasLocalSubbundleFrames (P j) (κ j)
        (((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold
          j).negativeNormalSpace hn (g j).toRiemannianMetric) := fun j ↦
      ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold j
        |>.hasLocalSubbundleFrames_negativeNormalSpace hn (h.contMDiff.comp (σ.contMDiff.of_le hm))
          (hdim j) (g j) fun s ↦
          ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).manifoldMorseIndex_eq_index hn j
            s).trans <| (h.index_comp_diffeomorph σ hm hn (fun j ↦ (hi j).symm) j).trans <|
            (h.manifoldMorseIndex_eq_index hn j s).symm.trans <|
            IsNondegenerateCriticalSubmanifold.manifoldMorseIndex_eq_card_of_hasLocalSubbundleFrames
              hn (h.isNondegenerateCriticalSubmanifold j) _ (hV' j) s).of_equiv
        (Fintype.equivFin (κ j)).symm
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold
          j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        (((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold
          j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P' j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold
          j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold
          j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s :=
      fun j ↦ (hV' j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g' j).toRiemannianMetric s :=
      fun j ↦ (hV' j).vectorBundle
    haveI : T2Space M := σ.toHomeomorph.isEmbedding.t2Space
    -- The pieces on the level `c` lie in the compact band, so they are finitely many.
    haveI := h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
    ∃ ε₀ > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₀ →
      ∀ (hs : a pq.2 ≤ c - ε) (ht : c + ε ≤ a (pq.2 + 1)),
      ∃ (hD : ∀ j : {j // ∀ s, f (i' j s) = c},
          (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn (P' j)
            (g' j).toRiemannianMetric ε ⊆ (Θ j).source)
        (hψ : IsIso (biproduct.desc fun j : {j // ∀ s, f (i' j s) = c} ↦
          TopPair.singularHomologyMap
            ((h.isNondegenerateCriticalSubmanifold j).negativeDiscCharacteristicMap hn
              (g' j).toRiemannianMetric (κ j → ℝ) hε
              ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx))
            (ModuleCat.of K K) d)),
        haveI := hψ
        haveI := isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap_of_comp
          (ι := {j // ∀ s, f (i' j s) = c}) (F := fun j ↦ F j) (G := fun j ↦ G j)
          (P := fun j ↦ P j) (P' := fun j ↦ P' j) (S := fun j ↦ S j) (J := fun j ↦ J j)
          (i := fun j ↦ i j) (i' := fun j ↦ i' j) (κ := fun j ↦ κ j) hn hn
          (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (fun j ↦ hdim j)
          (fun j ↦ hdim' j) σ ((le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞).trans hm)
          ((WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞).trans hm) (fun j ↦ hi j)
          (fun j ↦
            (h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold j)
          (fun j ↦ h.isNondegenerateCriticalSubmanifold j)
          (g := fun j ↦ (g j).toRiemannianMetric) (g' := fun j ↦ (g' j).toRiemannianMetric)
          (fun j ↦ hg j) Θ (fun j ↦ hV j) (fun j ↦ hV' j) hε
          (fun j ↦ (Θ j).contMDiffOn.continuousOn.mono (hD j)) (fun j x hx ↦ hΘf j x (hD j hx))
          K d hψ
        ((filteredSpaceSpectralSequenceSublevelCompIso (ModuleCat.of K K) (f' := f) σ.toHomeomorph
              ha).hom.hom 2 le_rfl).f pq ≫
            (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K) h.contMDiff ha
              pq d hpq hcompact hs (by linarith) ht fun x hx hfx ↦ by
                rw [hcrit x hx hfx]; constructor <;> linarith).hom ≫
            (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j : {j // ∀ s, f (i' j s) = c} ↦ (Fintype.card_fin (Fintype.card (κ j))).trans
                (finrank_fintype_fun_eq_card (η := κ j) ℝ).symm) K (fun j ↦ o j)
              (fun j ↦ IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                (h.isNondegenerateCriticalSubmanifold j).toIsCriticalSubmanifold
                (g' j).toRiemannianMetric (le_add_self.trans (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞))
                (h.isNondegenerateCriticalSubmanifold j).contMDiffAt (hdim' j) hε)
              (fun j : {j // ∀ s, f (i' j s) = c} ↦ finrank_fintype_fun_eq_card (η := κ j) ℝ)
              (fun j ↦ (h.isNondegenerateCriticalSubmanifold j).negativeDiscCharacteristicMap hn
                (g' j).toRiemannianMetric (κ j → ℝ) hε
                ((Θ j).contMDiffOn.continuousOn.mono (hD j)) fun x hx ↦ hΘf j x (hD j hx))
              d).hom =
          (filteredSpaceSpectralSequenceFirstPageXIsoOfCollars (ModuleCat.of K K)
              (h.contMDiff.comp (σ.contMDiff.of_le hm)) ha pq d hpq
              (σ.toHomeomorph.isCompact_preimage.2 hcompact) hs (by linarith) ht
              fun x hx hfx ↦ by
                rw [Function.comp_apply, hcrit (σ x)
                  (((σ.isLocalDiffeomorph x).mem_criticalPoints_comp_iff (one_le_two.trans
                    ((WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞).trans hm))).1 hx) hfx]
                constructor <;> linarith).hom ≫
            (singularHomologyIsoBiproductTwistedHomologyOfGaugeDiscSpherePairs
              (fun j : {j // ∀ s, f (i' j s) = c} ↦ (Fintype.card_fin (Fintype.card (κ j))).trans
                (finrank_fintype_fun_eq_card (η := κ j) ℝ).symm) K (fun j ↦ o j)
              (fun j : {j // ∀ s, f (i' j s) = c} ↦
                IsCriticalSubmanifold.isFiberGauge_negativeNormalGauge hn
                  ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm)
                    |>.isNondegenerateCriticalSubmanifold j).toIsCriticalSubmanifold
                  (g j).toRiemannianMetric (le_add_self.trans (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞))
                  ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm)
                    |>.isNondegenerateCriticalSubmanifold j).contMDiffAt (hdim j) hε)
              (fun j : {j // ∀ s, f (i' j s) = c} ↦ finrank_fintype_fun_eq_card (η := κ j) ℝ)
              (fun j : {j // ∀ s, f (i' j s) = c} ↦
                ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold
                  j).negativeDiscCharacteristicMap hn (g j).toRiemannianMetric (κ j → ℝ) hε
                ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm)
                  |>.isNondegenerateCriticalSubmanifold j
                  |>.continuousOn_comapNormalBundlePartialDiffeomorph_negativeDiscBundle hn hn
                  (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (hdim j) (hdim' j) σ
                  ((le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞).trans hm)
                  ((WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞).trans hm) (hi j)
                  (h.isNondegenerateCriticalSubmanifold j).toIsCriticalSubmanifold (Θ j) (hg j)
                  ((Θ j).contMDiffOn.continuousOn.mono (hD j)))
                ((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm)
                  |>.isNondegenerateCriticalSubmanifold j
                  |>.comp_apply_comapNormalBundlePartialDiffeomorph_of_mem_negativeDiscBundle hn hn
                  (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (hdim j) (hdim' j) σ
                  ((le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞).trans hm)
                  ((WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞).trans hm) (hi j)
                  (h.isNondegenerateCriticalSubmanifold j).toIsCriticalSubmanifold (Θ j) (hg j)
                  fun x hx ↦ hΘf j x (hD j hx)))
              d).hom ≫
            biproduct.map fun j : {j : {j // ∀ s, f (i' j s) = c} // Fintype.card (κ j) ≤ d} ↦
              twistedHomologyCoefficientMap
                (signLocalSystemIsoOfFiberwise K (F := κ j → ℝ) (F' := κ j → ℝ)
                  ((Fintype.card_fin (Fintype.card (κ j))).trans
                    (finrank_fintype_fun_eq_card (η := κ j) ℝ).symm)
                  ((Fintype.card_fin (Fintype.card (κ j))).trans
                    (finrank_fintype_fun_eq_card (η := κ j) ℝ).symm)
                  (φ := negativeNormalSpaceEquivOfDiffeomorph (ι := {j // ∀ s, f (i' j s) = c})
                    (S := fun j ↦ S j) (J := fun j ↦ J j) (i := fun j ↦ i j) (i' := fun j ↦ i' j)
                    hn hn σ ((WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞).trans hm)
                    (fun j ↦ hi j)
                    (fun j ↦ (h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm)
                      |>.isNondegenerateCriticalSubmanifold j)
                    (fun j ↦ h.isNondegenerateCriticalSubmanifold j)
                    (fun j ↦ (g j).toRiemannianMetric) (fun j ↦ (g' j).toRiemannianMetric) j)
                  (continuous_negativeNormalSpaceEquivOfDiffeomorph
                    (ι := {j // ∀ s, f (i' j s) = c}) (S := fun j ↦ S j) (J := fun j ↦ J j)
                    (i := fun j ↦ i j) (i' := fun j ↦ i' j) hn hn σ
                    ((WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞).trans hm) (fun j ↦ hi j)
                    (fun j ↦ (h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm)
                      |>.isNondegenerateCriticalSubmanifold j)
                    (fun j ↦ h.isNondegenerateCriticalSubmanifold j)
                    (g := fun j ↦ (g j).toRiemannianMetric)
                    (g' := fun j ↦ (g' j).toRiemannianMetric)
                    (fun j ↦ hg j) (P j) (P' j) j (κ j → ℝ))).inv
                (d - Fintype.card (κ j)) := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  have _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ (j : ι) := (i' j).normalSpaceFiberBundle hn (hdim' j)
  have _ (j : ι) := (i' j).normalSpaceVectorBundle hn (hdim' j)
  intro hV
  let _ (j : ι) := subbundleTopology (P j) (F' := κ j → ℝ)
    (((h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold
      j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ (j : ι) := subbundleTopology (P' j) (F' := κ j → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric)
  let _ (j : ι) := (hV j).fiberBundle
  have _ (j : ι) := (hV j).vectorBundle
  let _ (j : ι) := (hV' j).fiberBundle
  have _ (j : ι) := (hV' j).vectorBundle
  -- The pieces on the level `c` lie in the compact band, so they are finitely many and compact.
  have := h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
  have (j : {j // ∀ s, f (i' j s) = c}) : CompactSpace (S j) :=
    h.compactSpace_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) j.property
  -- For all small `ε`, the characteristic maps of the normal forms `Θ j` decompose the homology
  -- across the level `c`.
  obtain ⟨ε₀, hε₀, hmain⟩ :=
    exists_isIso_biproductDesc_singularHomologyMap_negativeDiscCharacteristicMap
      (ι := {j // ∀ s, f (i' j s) = c}) (E' := fun j ↦ F j) (H' := fun j ↦ G j)
      (P := fun j ↦ P' j) (S := fun j ↦ S j) (J := fun j ↦ J j) (i := fun j ↦ i' j)
      hn (fun j ↦ h.isNondegenerateCriticalSubmanifold j) h.contMDiff
      (fun j k hjk ↦ h.pairwise_disjoint_range fun he ↦ hjk (Subtype.ext he)) (fun j ↦ hdim' j)
      (fun j ↦ g' j)
      (fun j ↦ (h.isNondegenerateCriticalSubmanifold j)
        |>.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _
          ((hV' j).of_equiv (Fintype.equivFin (κ j))))
      (fun j ↦ κ j → ℝ) Θ hΘz hΘi hΘf
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ hs ht ↦ ?_⟩
  -- The band around the level is a closed part of the compact band, and its critical points lie on
  -- the pieces on the level `c`.
  obtain ⟨hD, hiso⟩ := hmain ε hε hεε₀
    (hcompact.of_isClosed_subset (isClosed_Icc.preimage h.contMDiff.continuous)
      (preimage_mono (Icc_subset_Icc hs ht)))
    fun x ⟨hx, hfx⟩ ↦ h.mem_iUnion_range_of_apply_eq hn hx
      (hcrit x hx ⟨hs.trans hfx.1, hfx.2.trans ht⟩)
  refine ⟨hD, hiso (ModuleCat.of K K) d, ?_⟩
  exact filteredSpaceSpectralSequenceSublevelCompIso_hom_naturality_of_comp
    (ι := {j // ∀ s, f (i' j s) = c}) (F := fun j ↦ F j) (G := fun j ↦ G j)
    (P := fun j ↦ P j) (P' := fun j ↦ P' j) (S := fun j ↦ S j) (J := fun j ↦ J j)
    (i := fun j ↦ i j) (i' := fun j ↦ i' j) (κ := fun j ↦ κ j)
    hn hn (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞) (fun j ↦ hdim j)
    (fun j ↦ hdim' j) σ ((le_rfl : (∞ : ℕ∞ω) + 1 ≤ ∞).trans hm)
    ((WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞).trans hm) (fun j ↦ hi j)
    (fun j ↦ (h.comp_diffeomorph σ hm hn fun j ↦ (hi j).symm).isNondegenerateCriticalSubmanifold j)
    (fun j ↦ h.isNondegenerateCriticalSubmanifold j)
    (g := fun j ↦ (g j).toRiemannianMetric) (g' := fun j ↦ (g' j).toRiemannianMetric)
    (fun j ↦ hg j) Θ (fun j ↦ hV j) (fun j ↦ hV' j) hε
    (fun j ↦ (Θ j).contMDiffOn.continuousOn.mono (hD j)) (fun j x hx ↦ hΘf j x (hD j hx)) K
    (fun j ↦ o j) hm h.contMDiff ha pq d hpq hcompact hs ht
    (fun x hx hfx ↦ by rw [hcrit x hx hfx]; constructor <;> linarith) (hiso (ModuleCat.of K K) d)

end TauCeti.IsMorseBottFamily
