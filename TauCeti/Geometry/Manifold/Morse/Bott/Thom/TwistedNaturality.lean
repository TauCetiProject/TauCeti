/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Naturality
public import TauCeti.Topology.VectorBundle.Thom.Orientation.DiscSpherePair
public import TauCeti.Geometry.Manifold.Morse.SpectralSequence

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
  an isomorphism of the sublevel pairs, and `φ j` an isomorphism on the homology of the
  disc-sphere pairs (`isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise`, in the
  namespace `TauCeti.VectorBundleOrientationCover`).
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
theorem isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise_negativeNormalSpaceEquivOfComp
    [∀ j, Finite (κ j)] (j : ι) (d : ℕ) :
    letI := subbundleTopology (P j) (F' := κ j → ℝ) ((h j).negativeNormalSpace hn (g j))
    letI := subbundleTopology (P' j) (F' := κ j → ℝ) ((h' j).negativeNormalSpace hn' (g' j))
    IsIso (TopPair.singularHomologyMap
      (gaugeDiscSpherePairMapOfFiberwise (F := κ j → ℝ) (F' := κ j → ℝ)
        (E := fun s ↦ (h' j).negativeNormalSpace hn' (g' j) s)
        (E' := fun s ↦ (h j).negativeNormalSpace hn (g j) s) (g := ContinuousMap.id (S j))
        (φ := fun s ↦ ((h j).negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
          (σ.contMDiff.of_le hm2).contMDiffAt
          (isRegularPoint_iff.2
            (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
          ).toContinuousLinearEquiv)
        ((h j).continuous_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
          (P j) (P' j) (σ.contMDiff.of_le (one_le_two.trans hm2))
          (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
          (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) (κ j → ℝ))
        ((h j).negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j)
          (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
          (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) (κ j → ℝ)
          ε))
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
  have := isIso_singularHomologyMap_gaugeDiscSpherePairMapOfFiberwise_negativeNormalSpaceEquivOfComp
    hn hn' hnr hnr' hdim hdim' σ hm2 hσi h h' hg hV hV' hε K
  -- `σ` induces an isomorphism of the sublevel pairs, with inverse induced by `σ⁻¹`.
  have hτ : IsIso (sublevelPairMap (f := f ∘ σ) (f' := f) (σ.toHomeomorph : C(M, M'))
      (fun _ ↦ le_rfl) (by linarith : c - ε ≤ c + ε)) := by
    refine ⟨sublevelPairMap (f := f) (f' := f ∘ σ) (σ.toHomeomorph.symm : C(M', M))
      (fun _ ↦ by simp) _, TopPair.hom_ext_of_fst _ ?_, TopPair.hom_ext_of_fst _ ?_⟩ <;>
    · ext x
      apply Subtype.ext
      simp only [TopPair.Hom.fst_comp, TopPair.Hom.fst_id, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply]
      -- The evaluation lemma is applied through `congrArg`: rewriting with it would have to
      -- abstract a point whose type depends on the map.
      refine (coe_sublevelPairMap_fst_apply _ _ _ _).trans ?_
      refine (congrArg _ (coe_sublevelPairMap_fst_apply _ _ _ _)).trans ?_
      simp
  -- If `a' j ≫ t = u j ≫ a j` for isomorphisms `t` and `u j`, the sum of the `a' j` is an
  -- isomorphism when the sum of the `a j` is.
  have key {X X' : ι → ModuleCat.{u} K} {Y Y' : ModuleCat.{u} K} (a : ∀ j, X j ⟶ Y)
      (a' : ∀ j, X' j ⟶ Y') (u : ∀ j, X' j ⟶ X j) (t : Y' ⟶ Y) [IsIso t] [∀ j, IsIso (u j)]
      [IsIso (biproduct.desc a)] (hau : ∀ j, a' j ≫ t = u j ≫ a j) :
      IsIso (biproduct.desc a') := by
    have : IsIso (biproduct.map u) := (biproduct.mapIso fun j ↦ asIso (u j)).isIso_hom
    rw [show biproduct.desc a' = biproduct.map u ≫ biproduct.desc a ≫ inv t by
      refine biproduct.hom_ext' _ _ fun j ↦ ?_
      simp [← reassoc_of% hau j]]
    infer_instance
  have (Q Q' : TopPair.{u}) (e : Q ⟶ Q') [IsIso e] :
      IsIso (TopPair.singularHomologyMap e (ModuleCat.of K K) d) :=
    (TopPair.singularHomologyMapIso (ModuleCat.of K K) (asIso e) d).isIso_hom
  have := hψ
  exact key _ _ _ _ hsq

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
          (φ := fun s ↦ ((h j).negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
            (σ.contMDiff.of_le hm2).contMDiffAt
            (isRegularPoint_iff.2
              (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
            ).toContinuousLinearEquiv)
          ((h j).continuous_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
            (P j) (P' j) (σ.contMDiff.of_le (one_le_two.trans hm2))
            (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
            (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j)
            (κ j → ℝ))).inv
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
    (φ := fun j s ↦ ((h j).negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
      (σ.contMDiff.of_le hm2).contMDiffAt
      (isRegularPoint_iff.2
        (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
      ).toContinuousLinearEquiv)
    (fun j ↦ (h j).continuous_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
      (P j) (P' j) (σ.contMDiff.of_le (one_le_two.trans hm2))
      (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
      (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) (κ j → ℝ))
    (fun j ↦ (h j).negativeNormalGauge_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j)
      (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
      (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j) (κ j → ℝ) ε)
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
          (φ := fun s ↦ ((h j).negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
            (σ.contMDiff.of_le hm2).contMDiffAt
            (isRegularPoint_iff.2
              (σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)).surjective)
            ).toContinuousLinearEquiv)
          ((h j).continuous_negativeNormalSpaceEquivOfComp hn hn' (hσi j) (h' j) (g j) (g' j)
            (P j) (P' j) (σ.contMDiff.of_le (one_le_two.trans hm2))
            (fun _ ↦ (σ.contMDiff.of_le hm2).contMDiffAt)
            (fun _ ↦ σ.isInvertible_mfderiv (ne_bot_of_le_ne_bot (by simp) hm2)) (hg j)
            (κ j → ℝ))).inv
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
