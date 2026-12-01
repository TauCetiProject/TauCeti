/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
public import TauCeti.Topology.VectorBundle.Thom.Orientation.Cover.Descent
import TauCeti.Geometry.Manifold.Morse.Deformation.Cohomology

/-!
# The cohomology across a Morse–Bott level from the Thom isomorphism of the negative normal bundle

Let `i : S → M` be a nondegenerate critical submanifold of a smooth function `f` on a Hausdorff,
second-countable, finite-dimensional, boundaryless manifold, on the level `f = c`, and let `g` be a
smooth fibre metric on its normal bundle. When the negative normal spaces relative to `g` have
continuous local frames of size `r`, they form a vector bundle `ν⁻ → S` of rank `r`, the negative
normal bundle, and `r` is the Morse index of `f` along `i`. Let `a < c < b` be such that the band
`f⁻¹[a, b]` is compact and all its critical points lie on `i`. Then the relative cohomology
`Hⁿ({f ≤ b}, {f ≤ a})` is that of the Thom pair `(ν⁻, ν⁻₀)`, with arbitrary coefficients
(`nonempty_singularCohomology_sublevelPair_iso_thomPair` in
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Pair`). This file applies the cohomology Thom
isomorphism `a ↦ π^*a ⌣ u` over the compact base `S` (`TauCeti.thomEquivOfCompactSpace`) to it,
which gives Bott's description of the contribution of a critical submanifold of index `r`: the
cohomology of `S`, shifted up by the index.

* Given a Thom class `u` of `ν⁻` with coefficients in a commutative ring `K`,
  `Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N) ≅ Hᵖ(S; K, N)` for every `K`-module `N` and every degree `p`
  (`nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass`).
* Such a Thom class exists for every commutative ring `K` when `ν⁻` is oriented
  (`nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_orientation`), for instance
  `K = ℤ`, and with no orientation when `2 = 0` in `K`, as for `K = ZMod 2`
  (`nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_two_eq_zero`).
* For a non-orientable negative normal bundle the cohomology of `S` must be twisted by the
  orientation local system `o(ν⁻)`. For every commutative ring `K` and every `K`-module `N`, for
  instance `K = N = ℤ`, `Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N) ≅ Hᵖ(S; o(ν⁻) ⊗ K, N)` with no orientation
  of `ν⁻` (`nonempty_singularCohomology_sublevelPair_iso_twistedCohomology`), by the
  twisted Thom isomorphism in cohomology
  (`nonempty_singularCohomology_thomPair_iso_twistedCohomology_signLocalSystem`, in the namespace
  `TauCeti.VectorBundleOrientationCover`).

A level generally carries several critical submanifolds, and crossing it attaches all their
negative disc bundles at once. For finitely many compact pieces `i j : S j → M` on the level `c`,
with pairwise disjoint images and negative normal bundles `ν⁻ j` of ranks `r j`, the relative
cohomology across the level is the product of the cohomologies of the Thom pairs,
`Hⁿ({f ≤ b}, {f ≤ a}) ≅ ∏ j, Hⁿ(ν⁻ j, (ν⁻ j)₀)`, with arbitrary coefficients
(`TauCeti.SmoothEmbedding.nonempty_singularCohomology_sublevelPair_iso_pi_thomPair`): the
attachments split the cohomology of the lower sublevel with the disc bundles attached
(`nonempty_singularCohomology_union_iUnion_negativeDiscBundle_iso_pi_thomPair`, in the namespace
`TauCeti.SmoothEmbedding`).
The twisted Thom isomorphism then gives, for every commutative ring `K`, `ℤ` included, and every
`K`-module `N`, with no orientation of the bundles `ν⁻ j`,

`Hⁿ({f ≤ b}, {f ≤ a}; K, N) ≅ ∏_{r j ≤ n} H^{n - r j}(S j; o(ν⁻ j) ⊗ K, N)`

(`TauCeti.SmoothEmbedding.nonempty_singularCohomology_sublevelPair_iso_pi_twistedCohomology`). For a
Morse–Bott function (`TauCeti.IsMorseBottFamily`) these hold at every compact band with a single
critical value `c`, with the pieces on the level `c` as the family, on a manifold that need not be
compact (`TauCeti.IsMorseBottFamily.nonempty_singularCohomology_sublevelPair_iso_pi_thomPair` and
`TauCeti.IsMorseBottFamily.nonempty_singularCohomology_sublevelPair_iso_pi_twistedCohomology`).
These are the cohomology forms of Bott's description of a critical level in homology,
`TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology` in
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.TwistedHomology`.

The statements about one submanifold are the cohomology forms of the homology statements in
`TauCeti.Geometry.Manifold.Morse.Bott.Thom.Class`, and the actual-negative-bundle forms of
`TauCeti.nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass` and its
corollaries, which assume that `f` is already in a quadratic normal form on a tube and that the
negative disc bundle is parametrized by the disc bundle of some vector bundle.

In the statements with a Thom class, the manifolds, their models and the coefficient ring live in
`Type`. The cohomology Thom isomorphism `TauCeti.thomEquivOfCompactSpace` takes a model fibre in
any universe, but the existence of Thom classes for an oriented `ν⁻` or in characteristic two
(`TauCeti.VectorBundleOrientation.exists_isThomClass`,
`TauCeti.exists_isThomClass_of_two_eq_zero`) still needs the model fibre `Fin r → ℝ` of `ν⁻` in the
universe of its base. The twisted statements hold with the manifolds and the ring in any one
universe.

## Main results

In the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`:

* `nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass`: a Thom class of
  `ν⁻` identifies `Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N)` with `Hᵖ(S; K, N)`.
* `nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_orientation`: the same for an
  oriented `ν⁻` and every commutative ring `K`.
* `nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_two_eq_zero`: the same for
  every `ν⁻` when `2 = 0` in `K`.
* `nonempty_singularCohomology_sublevelPair_iso_twistedCohomology`: for every `ν⁻`, oriented or
  not, `Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N) ≅ Hᵖ(S; o(ν⁻) ⊗ K, N)` for every commutative ring `K` and
  every `K`-module `N`.

In the namespace `TauCeti.SmoothEmbedding`, for finitely many disjoint compact submanifolds on one
level:

* `nonempty_singularCohomology_union_iUnion_negativeDiscBundle_iso_pi_thomPair`: attaching their
  negative disc bundles through normal forms gives the product of the cohomologies of their Thom
  pairs.
* `nonempty_singularCohomology_sublevelPair_iso_pi_thomPair`: `Hⁿ({f ≤ b}, {f ≤ a})` is the product
  of the cohomologies `Hⁿ(ν⁻ j, (ν⁻ j)₀)` of the Thom pairs.
* `nonempty_singularCohomology_sublevelPair_iso_pi_twistedCohomology`: it is the product of the
  groups `H^{n - r j}(S j; o(ν⁻ j) ⊗ K, N)` over the submanifolds of index `r j ≤ n`.

In the namespace `TauCeti.IsMorseBottFamily`, for a compact band of a Morse–Bott function with a
single critical value `c`:

* `nonempty_singularCohomology_sublevelPair_iso_pi_thomPair` and
  `nonempty_singularCohomology_sublevelPair_iso_pi_twistedCohomology`: the same over the critical
  submanifolds on the level `c`.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorem 15.4.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), Theorem 10.4.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Module Set Topology
open scoped ContDiff Manifold

universe u v w

namespace TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

/-! ### The shifted cohomology of the critical submanifold -/

section ThomClass

variable {E : Type} {H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] {E' H' P : Type*} {S : Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J ∞ S] [Nonempty S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {f : M → ℝ} {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)
  (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
  (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)
  (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
  (g : letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
  (hV : letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))

include h hfs hc hac hcb hcompact hcrit in
/-- **A Thom class of the negative normal bundle computes the cohomology across a Morse–Bott
level.** Let `i : S → M` be a nondegenerate critical submanifold of a smooth function `f` on a
Hausdorff, second-countable, finite-dimensional, boundaryless manifold, with `S` nonempty and
`f = c` along `i`, and let `g` be a smooth fibre metric on its normal bundle. Let `a < c < b` be
such that the band `f⁻¹[a, b]` is compact and all its critical points lie on `i`. Suppose that the
negative normal spaces relative to `g` have continuous local frames of size `r`, so that they form
the negative normal bundle `ν⁻` of rank `r`, and let `u` be a Thom class of `ν⁻` with coefficients
in a commutative ring `K`. Then `Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N) ≅ Hᵖ(S; K, N)` for every `K`-module
`N` and every degree `p`. This is the cohomology form of
`nonempty_singularHomology_sublevelPair_iso_singularHomology_of_isThomClass`. -/
theorem nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass
    {K : Type} [CommRing K]
    (u : letI := i.normalSpaceFiberBundle hn hdim
      haveI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      letI := hV.fiberBundle
      (thomPair (Fin r → ℝ) fun s ↦
        h.negativeNormalSpace hn g.toRiemannianMetric s).singularCohomology
        (ModuleCat.of K K) K (ModuleCat.of K K) (finrank ℝ (Fin r → ℝ)))
    (hu : letI := i.normalSpaceFiberBundle hn hdim
      haveI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      letI := hV.fiberBundle
      IsThomClass (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) u)
    (N : ModuleCat.{0} K) {p m : ℕ} (hm : r + p = m) :
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology (ModuleCat.of K K) K N m ≅
      (TopCat.of S).singularCohomology (ModuleCat.of K K) K N p) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  have := h.toIsCriticalSubmanifold.compactSpace_of_isCompact_preimage_Icc (hfs.of_le (by simp))
    hc hac.le hcb.le hcompact hcrit
  -- The negative normal spaces have the dimension of the Morse index.
  have hr := h.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _ hV
  -- The band has the cohomology of the Thom pair of `ν⁻`, which the Thom class computes.
  obtain ⟨e⟩ := h.nonempty_singularCohomology_sublevelPair_iso_thomPair hn hfs hc hac hcb hcompact
    hcrit hdim g hr (ModuleCat.of K K) K N m
  exact ⟨e ≪≫ (thomEquivOfCompactSpace (Fin r → ℝ) _ N p m (by rw [finrank_fin_fun]; omega) u
    hu).toModuleIso.symm⟩

include h hfs hc hac hcb hcompact hcrit in
/-- **The cohomology across the level of a Morse–Bott submanifold with an oriented negative normal
bundle.** Under the hypotheses of
`nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass`, suppose that the
negative normal bundle `ν⁻` of rank `r` is oriented. Then for every commutative ring `K`, for
instance `ℤ`, and every `K`-module `N`, `Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N) ≅ Hᵖ(S; K, N)` in every
degree `p`. -/
theorem nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_orientation
    (o : letI := i.normalSpaceFiberBundle hn hdim
      haveI := i.normalSpaceVectorBundle hn hdim
      letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
      letI := hV.fiberBundle
      haveI := hV.vectorBundle
      VectorBundleOrientation (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s)
        (Fin r))
    (K : Type) [CommRing K] (N : ModuleCat.{0} K) {p m : ℕ} (hm : r + p = m) :
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology (ModuleCat.of K K) K N m ≅
      (TopCat.of S).singularCohomology (ModuleCat.of K K) K N p) := by
  let := i.normalSpaceFiberBundle hn hdim
  have := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  obtain ⟨u, hu⟩ := VectorBundleOrientation.exists_isThomClass (by simp) o K
  exact h.nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass hn hfs hc
    hac hcb hcompact hcrit hdim g hV u hu N hm

include h hfs hc hac hcb hcompact hcrit in
/-- **The cohomology across a Morse–Bott level in characteristic two.** Let `i : S → M` be a
nondegenerate critical submanifold of a smooth function `f` on a Hausdorff, second-countable,
finite-dimensional, boundaryless manifold, with `S` nonempty, `f = c` along `i` and Morse index `r`
at every point of `i`. Let `a < c < b` be such that the band `f⁻¹[a, b]` is compact and all its
critical points lie on `i`, and let `K` be a commutative ring in which `2 = 0`, such as `ZMod 2`.
Then with no orientation of the negative normal bundle, `Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N) ≅ Hᵖ(S; K, N)`
for every `K`-module `N` and every degree `p`. -/
theorem nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_two_eq_zero
    (hr : ∀ s, manifoldMorseIndex I f (i s) = r) (K : Type) [CommRing K] (h2 : (2 : K) = 0)
    (N : ModuleCat.{0} K) {p m : ℕ} (hm : r + p = m) :
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology (ModuleCat.of K K) K N m ≅
      (TopCat.of S).singularCohomology (ModuleCat.of K K) K N p) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have := h.toIsCriticalSubmanifold.compactSpace_of_isCompact_preimage_Icc (hfs.of_le (by simp))
    hc hac.le hcb.le hcompact hcrit
  have : T2Space S := i.isEmbedding.t2Space
  -- Choose a smooth fibre metric on the normal bundle; its negative normal spaces form `ν⁻`.
  let P := EuclideanSpace ℝ (Fin (finrank ℝ E - finrank ℝ E'))
  have hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E' := finrank_euclideanSpace_fin
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold J (∞ + 1) S := by simpa using (inferInstance : IsManifold J ∞ S)
  let := i.normalSpaceContMDiffVectorBundle (m := ∞) hn (by simp) hdim
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := ⊤) (F := P)
    (E := fun s ↦ i.isImmersion.NormalSpace s hn)
  have hV := (h.hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞) (by simp)
    (fun s ↦ (hfs (i s)).of_le (by simp)) hdim g hr).hasLocalSubbundleFrames
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  -- Every vector bundle has a Thom class with coefficients in `K`.
  obtain ⟨u, hu⟩ := exists_isThomClass_of_two_eq_zero (F := Fin r → ℝ)
    (E := fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) K h2
  exact h.nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass hn hfs hc
    hac hcb hcompact hcrit hdim g hV u hu N hm

end ThomClass

/-! ### Coefficients twisted by the orientation of the negative normal bundle -/

section Twisted

variable {E M S : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] {E' H' P : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace S]
  [ChartedSpace H' S] [IsManifold J ∞ S] [Nonempty S] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {f : M → ℝ} {i : SmoothEmbedding J I ∞ S M} (hn : (∞ : ℕ∞ω) ≠ 0)
  (h : i.IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f) {a b c : ℝ}
  (hc : ∀ s, f (i s) = c) (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ range i)
  (hdim : finrank ℝ P = finrank ℝ E - finrank ℝ E')
  (g : letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    ContMDiffRiemannianMetric J ∞ P fun s ↦ i.isImmersion.NormalSpace s hn) {r : ℕ}
  (hV : letI := i.normalSpaceFiberBundle hn hdim
    letI := i.normalSpaceVectorBundle hn hdim
    HasLocalSubbundleFrames P (Fin r) (h.negativeNormalSpace hn g.toRiemannianMetric))

include h hfs hc hac hcb hcompact hcrit in
/-- **The cohomology across a Morse–Bott level with coefficients twisted by the orientation of the
negative normal bundle.** Under the hypotheses of
`nonempty_singularCohomology_sublevelPair_iso_singularCohomology_of_isThomClass`, with the
manifolds and the ring in any one universe, let the negative normal bundle `ν⁻` of rank `r` be
orientable or not, with orientation local system `o(ν⁻)`
(`TauCeti.VectorBundleOrientationCover.signLocalSystem`). Then
`Hᵣ₊ₚ({f ≤ b}, {f ≤ a}; K, N) ≅ Hᵖ(S; o(ν⁻) ⊗ K, N)` in every degree `p`, for every commutative
ring `K` and every `K`-module `N`, for instance `K = N = ℤ`. -/
theorem nonempty_singularCohomology_sublevelPair_iso_twistedCohomology
    (K : Type u) [CommRing K] (N : ModuleCat.{u} K) {p m : ℕ} (hm : r + p = m) :
    letI := i.normalSpaceFiberBundle hn hdim
    haveI := i.normalSpaceVectorBundle hn hdim
    letI := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
    letI := hV.fiberBundle
    haveI := hV.vectorBundle
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology (ModuleCat.of K K) K N m ≅
      (VectorBundleOrientationCover.signLocalSystem (Fin r → ℝ)
        (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) K (ι := Fin r)
        (by simp)).twistedCohomology K N p) := by
  let := i.normalSpaceFiberBundle hn hdim
  let := i.normalSpaceVectorBundle hn hdim
  let := subbundleTopology P (F' := Fin r → ℝ) (h.negativeNormalSpace hn g.toRiemannianMetric)
  let := hV.fiberBundle
  have := hV.vectorBundle
  -- The negative normal spaces have the dimension of the Morse index.
  have hr := h.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _ hV
  -- The band has the cohomology of the Thom pair of `ν⁻`, which the twisted Thom isomorphism
  -- computes.
  obtain ⟨e⟩ := h.nonempty_singularCohomology_sublevelPair_iso_thomPair hn hfs hc hac hcb hcompact
    hcrit hdim g hr (ModuleCat.of K K) K N m
  obtain ⟨e'⟩ := open VectorBundleOrientationCover in
    nonempty_singularCohomology_thomPair_iso_twistedCohomology_signLocalSystem
      (Fin r → ℝ) (fun s ↦ h.negativeNormalSpace hn g.toRiemannianMetric s) (ι := Fin r) (by simp)
      K N p
  have hpm : p + finrank ℝ (Fin r → ℝ) = m := by rw [finrank_fin_fun]; omega
  rw [hpm] at e'
  exact ⟨e ≪≫ e'⟩

end Twisted

end TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold

namespace TauCeti

/-! ### Several critical submanifolds on one level -/

section Family

open VectorBundleOrientationCover
  (nonempty_singularCohomology_thomPair_iso_twistedCohomology_signLocalSystem signLocalSystem)

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

section Attach

variable [T2Space M] [∀ j, CompactSpace (S j)]
  (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {Θ : ∀ j, TotalSpace (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) → M} {c ε : ℝ}
  (hΘc : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContinuousOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))
  (hΘi : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, InjOn (Θ j) ((h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))
  (hΘf : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ∀ x ∈ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε,
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd)
  (hdisj : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    Pairwise (Disjoint on fun j ↦
      Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))

include hfs hΘc hΘi hΘf hdisj in
/-- The maps `Θ j` attach the negative disc bundles `D j ε` to the lower sublevel `{f ≤ c - ε}`,
giving `Z = {f ≤ c - ε} ∪ ⋃ j, Θ j (D j ε)`: they induce maps of pairs
`(D j ε, S j ε) ⟶ (Z, {f ≤ c - ε})` which are closed embeddings of `D j ε`, meet the lower sublevel
only along the sphere bundles, have pairwise disjoint images outside it and cover `Z` together with
it. These are the hypotheses of
`TauCeti.isIso_biproductLift_singularCohomologyMap_of_attach_negativeDiscBundles`. -/
private theorem exists_attach_union_iUnion_negativeDiscBundle :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ φ : ∀ j, (h j).negativeDiscSpherePair hn (P j) (g j).toRiemannianMetric ε ⟶
        TopPair.ofSubset (X := TopCat.of ↥({y | f y ≤ c - ε} ∪
          ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε))
          (Subtype.val ⁻¹' {y | f y ≤ c - ε}),
      (∀ j, IsClosedEmbedding (TopPair.Hom.fst (φ j))) ∧
      (∀ j (x : (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε),
        TopPair.Hom.fst (φ j) x ∈ Subtype.val ⁻¹' {y | f y ≤ c - ε} →
          -(2⁻¹ * (h j).normalHessian hn x.val.proj x.val.snd x.val.snd) = ε) ∧
      (Pairwise fun j l ↦
        Disjoint (range (TopPair.Hom.fst (φ j)) \ Subtype.val ⁻¹' {y | f y ≤ c - ε})
          (range (TopPair.Hom.fst (φ l)) \ Subtype.val ⁻¹' {y | f y ≤ c - ε})) ∧
      Subtype.val ⁻¹' {y | f y ≤ c - ε} ∪ ⋃ j, range (TopPair.Hom.fst (φ j)) = univ := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  have (j : ι) : T2Space (S j) := (i j).isEmbedding.t2Space
  let D := fun j ↦ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε
  let X : Set M := {y | f y ≤ c - ε}
  let Z : Set M := X ∪ ⋃ j, Θ j '' D j
  have (j : ι) : CompactSpace (D j) :=
    isCompact_iff_compactSpace.1 ((h j).isCompact_negativeDiscBundle hn hfs (hdim j) (g j) ε)
  let φ₀ (j : ι) : C(D j, Z) :=
    ⟨fun x ↦ ⟨Θ j x, Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem (Θ j) x.property⟩)⟩,
      ((hΘc j).comp_continuous continuous_subtypeVal Subtype.property).subtype_mk _⟩
  -- A point of `D j ε` is carried into `X` exactly when it lies in the sphere bundle.
  have hS (j : ι) (x : ↥(D j ∩
      {x | -(2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) = ε})) :
      φ₀ j (inclusion inter_subset_left x) ∈ Subtype.val ⁻¹' X :=
    (SmoothEmbedding.IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le (hΘf j)
      x.property.1).1 <|
      (SmoothEmbedding.IsCriticalSubmanifold.mem_negativeSphereBundle hn).2
        ⟨SmoothEmbedding.IsCriticalSubmanifold.mem_negativeNormalSpace_of_mem_negativeDiscBundle hn
          x.property.1, x.property.2⟩
  refine ⟨fun j ↦ TopPair.ofHom (TopCat.ofHom (φ₀ j)) (TopCat.ofHom ⟨fun x ↦ ⟨_, hS j x⟩,
      ((φ₀ j).continuous.comp (continuous_inclusion inter_subset_left)).subtype_mk _⟩)
      (by ext; rfl), fun j ↦ ?_, fun j x hx ↦ ?_, fun j l hjl ↦ ?_, ?_⟩
  · exact (φ₀ j).continuous.isClosedEmbedding fun x y hxy ↦
      Subtype.ext (hΘi j x.property y.property (congrArg Subtype.val hxy))
  · exact ((SmoothEmbedding.IsCriticalSubmanifold.mem_negativeSphereBundle hn).1
      ((SmoothEmbedding.IsCriticalSubmanifold.mem_negativeSphereBundle_iff_apply_le (hΘf j)
        x.property).2 hx)).2
  · -- Outside `X`, the images are those of the disjoint sets `Θ j (D j ε)`.
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨⟨⟨x, hx⟩, rfl⟩, -⟩ ⟨⟨⟨y, hy⟩, hxy⟩, -⟩
    exact Set.disjoint_left.1 (hdisj hjl) (mem_image_of_mem (Θ j) hx)
      ⟨y, hy, congrArg Subtype.val hxy⟩
  · refine eq_univ_of_forall fun y ↦ y.property.imp _root_.id fun hy ↦ ?_
    obtain ⟨j, x, hx, hxy⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨j, ⟨x, hx⟩, Subtype.ext hxy⟩

include hfs hΘc hΘi hΘf hdisj in
/-- **Attaching the negative disc bundles of finitely many Morse–Bott submanifolds through normal
forms gives the product of the cohomologies of their Thom pairs.** Let `i j : S j → M`, for `j` in
a finite index type, be compact nondegenerate critical submanifolds of a smooth function `f` on a
Hausdorff manifold, with Morse index `r j` at every point of `i j`, let `g j` be a smooth fibre
metric on the normal bundle of `i j` and `ε > 0`, and let `Θ j` be maps from the total spaces of the
normal bundles to `M`, each continuous and injective on the negative disc bundle `D j ε` and putting
`f` in the Morse–Bott normal form `f (Θ j v) = c + ½ Hessₛ (v, v)` there, with pairwise disjoint
images `Θ j (D j ε)`. Give the total space of the negative normal spaces relative to `g j` the
topology of a subspace of the normal bundle, so that they form a vector bundle `ν⁻ j` of rank `r j`.

Then the relative cohomology `Hⁿ({f ≤ c - ε} ∪ ⋃ j, Θ j (D j ε), {f ≤ c - ε})` of the lower
sublevel with the disc bundles attached is isomorphic to the product over `j` of the relative
cohomologies `Hⁿ(ν⁻ j, (ν⁻ j)₀)` of the Thom pairs, with arbitrary coefficients and in every degree.
This is the cohomology form, for several submanifolds, of
`nonempty_singularHomology_union_image_negativeDiscBundle_iso_thomPair` (in the namespace
`TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`). -/
theorem SmoothEmbedding.nonempty_singularCohomology_union_iUnion_negativeDiscBundle_iso_pi_thomPair
    [Finite ι] {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j) (hε : 0 < ε)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (N : C) (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    Nonempty ((TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
        {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
          ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε)
        ).singularCohomology R k N n ≅
      ∏ᶜ fun j ↦ (thomPair (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s).singularCohomology
          R k N n) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
    fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have (j : ι) : IsManifold (J j) (∞ + 1) (S j) := by
    simpa using (inferInstance : IsManifold (J j) ∞ (S j))
  -- The negative normal spaces form vector bundles of ranks the Morse indices.
  have hV (j : ι) := ((h j).hasLocalContMDiffSubbundleFrames_negativeNormalSpace hn (k := ∞)
    (by simp) (fun s ↦ (hfs (i j s)).of_le (by simp)) (hdim j) (g j) (hr j)).hasLocalSubbundleFrames
  -- The attachment splits the relative cohomology over the disc bundles, and each disc-sphere pair
  -- has the cohomology of the Thom pair of its negative normal bundle.
  obtain ⟨φ, hφ, hφX, hφdisj, hcover⟩ :=
    exists_attach_union_iUnion_negativeDiscBundle hn h hfs hdim g hΘc hΘi hΘf hdisj
  have hattach := isIso_biproductLift_singularCohomologyMap_of_attach_negativeDiscBundles
    (h := fun j ↦ (h j).toIsCriticalSubmanifold) hn hdim hV hε
    ((isClosed_le hfs.continuous continuous_const).preimage continuous_subtypeVal) hφ hφX hφdisj
    hcover R k N n
  have hthom (j : ι) := IsCriticalSubmanifold.isIso_singularCohomologyMap_negativeDiscThomPairMap
    (h := (h j).toIsCriticalSubmanifold) (P := P j) (g := (g j).toRiemannianMetric) hn (r j)
    (hdim j) (hV j) hε R k N n
  exact ⟨TopPair.singularCohomologyMapIso R k N
      (TopPair.ofSubsetPreimageValIso (X := TopCat.of M) subset_union_left) n ≪≫
    @asIso _ _ _ _ _ hattach ≪≫
    biproduct.mapIso (fun j ↦ (asIso (TopPair.singularCohomologyMap (R := R) (k := k) (M := N)
      ((h j).toIsCriticalSubmanifold.negativeDiscThomPairMap hn (P j) (g j).toRiemannianMetric
        (r j) hε) n)).symm) ≪≫ biproduct.isoProduct _⟩

end Attach

/-- **The relative cohomology across a level of finitely many Morse–Bott submanifolds is the
product of the cohomologies of the Thom pairs of their negative normal bundles.** Let
`i j : S j → M`, for `j` in a finite index type, be nondegenerate critical submanifolds of a smooth
function `f` on a Hausdorff, second-countable, finite-dimensional, boundaryless manifold, each
modelled on its own boundaryless model, with `S j` compact and nonempty, pairwise disjoint images,
`f = c` along each of them and Morse index `r j` at every point of `i j`. Let `g j` be a smooth
fibre metric on the normal bundle of `i j`, and give the total space of the negative normal spaces
relative to `g j` the topology of a subspace of the normal bundle, so that they form a vector
bundle `ν⁻ j` of rank `r j` over `S j`. Let `a < c < b` be such that the band `f⁻¹[a, b]` is
compact and all its critical points lie on the submanifolds.

Then the relative singular cohomology `Hⁿ({f ≤ b}, {f ≤ a})` is isomorphic to the product over `j`
of the relative cohomologies `Hⁿ(ν⁻ j, (ν⁻ j)₀)` of the Thom pairs, with arbitrary coefficients and
in every degree. This is the cohomology form of
`TauCeti.SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair`. -/
theorem SmoothEmbedding.nonempty_singularCohomology_sublevelPair_iso_pi_thomPair
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b c : ℝ} (hc : ∀ j s, f (i j s) = c) (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (N : C) (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology R k N n ≅
      ∏ᶜ fun j ↦ (thomPair (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s).singularCohomology
          R k N n) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  -- Every critical point of the band lies on one of the submanifolds, hence on the level `c`.
  have hlev : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c := fun x hx hfx ↦ by
    obtain ⟨j, s, rfl⟩ := mem_iUnion.1 (hcrit ⟨hx, hfx⟩)
    exact hc j s
  -- Crossing the level attaches the negative disc bundles `D j ε` through normal forms `Θ j`,
  -- for a width `ε` with `[c - ε, c + ε] ⊆ [a, b]`.
  obtain ⟨Θ, -, -, hΘf, ε₀, hε₀, hmain⟩ :=
    SmoothEmbedding.exists_sublevel_union_iUnion_negativeDiscBundle_deformation hn h hfs hc hd hdim
      g
  set ε := min ε₀ (min (c - a) (b - c)) / 2
  have hm : 0 < min ε₀ (min (c - a) (b - c)) := lt_min hε₀ (lt_min (by linarith) (by linarith))
  have hε : 0 < ε := half_pos hm
  have hεm : ε < min ε₀ (min (c - a) (b - c)) := half_lt_self hm
  have hεδ : ε ≤ min (c - a) (b - c) := (hεm.trans_le (min_le_right _ _)).le
  obtain ⟨hε', hcompact'⟩ := Icc_subset_and_isCompact_preimage_Icc hfs.continuous hcompact hεδ
  obtain ⟨hD, hdisj, ret, -, ⟨G⟩⟩ := hmain ε ⟨hε, hεm.trans_le (min_le_left _ _)⟩ hcompact'
    fun x hx ↦ hcrit ⟨hx.1, hε' hx.2⟩
  have hΘD (j : ι) (x)
      (hx : x ∈ (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε) :
      f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd :=
    hΘf j x (hD j hx)
  -- The disc bundles lie in the critical sublevel, so `{f ≤ c + ε}` deformation retracts onto
  -- `Z = {f ≤ c - ε} ∪ ⋃ j, Θ j (D j ε)`, relative to `Z`, and the inclusion
  -- `(Z, {f ≤ c - ε}) ⟶ ({f ≤ c + ε}, {f ≤ c - ε})` is an isomorphism on cohomology.
  have hA : {y | f y ≤ c - ε} ∪
      ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆
        {y | f y ≤ c + ε} :=
    union_subset (sublevel_mono f (by linarith)) <| iUnion_subset fun j ↦ by
      rintro _ ⟨x, hx, rfl⟩
      exact (IsCriticalSubmanifold.apply_le_of_mem_negativeDiscBundle (hΘD j) hx).trans
        (by linarith)
  have hret := TopPair.isIso_singularCohomologyMap_ofInclusionMap_inclusion_of_homotopyRel
    (X := TopCat.of M) subset_union_left hA
    ((ContinuousMap.inclusion inter_subset_right).comp ret)
    (G.cast (ContinuousMap.ext fun _ ↦ rfl) rfl) R k N n
  exact ⟨singularCohomologySublevelPairIsoSymmetricBand R k N hfs hac hcb hcompact hlev hε hεδ n ≪≫
    @asIso _ _ _ _ _ hret ≪≫
    (nonempty_singularCohomology_union_iUnion_negativeDiscBundle_iso_pi_thomPair hn h hfs
      hdim g (fun j ↦ (Θ j).contMDiffOn_toFun.continuousOn.mono (hD j))
      (fun j ↦ (Θ j).injOn.mono (hD j)) hΘD hdisj hr hε R k N n).some⟩

/-- **The relative cohomology across a critical level of a Morse–Bott function is the product of
the cohomologies of the Thom pairs of the negative normal bundles on that level.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function (`TauCeti.IsMorseBottFamily`) on a Hausdorff
second-countable boundaryless manifold, not necessarily compact, with pieces modelled on
boundaryless models and Morse index `r j` at every point of `i j`, and let `g j` be a smooth fibre
metric on the normal bundle of `i j`. Give the total space of the negative normal spaces relative to
`g j` the topology of a subspace of the normal bundle, so that they form a vector bundle `ν⁻ j` of
rank `r j` over `S j`. Let `a < c < b` be such that the band `f⁻¹[a, b]` is compact and `c` is its
only critical value, and index the pieces on the level `f = c` by `{j // ∀ s, f (i j s) = c}`; they
lie in the band, so they are finitely many and compact.

Then the relative singular cohomology `Hⁿ({f ≤ b}, {f ≤ a})` is isomorphic to the product over the
pieces on the level `c` of the relative cohomologies `Hⁿ(ν⁻ j, (ν⁻ j)₀)` of their Thom pairs, with
arbitrary coefficients and in every degree. If `c` is not a critical value there are no such
pieces, and the product is zero. This is the cohomology form of
`TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair`. -/
theorem IsMorseBottFamily.nonempty_singularCohomology_sublevelPair_iso_pi_thomPair
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C) (k : Type*) [Ring k]
    [Linear k C] (N : C) (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    -- The pieces are finitely many, so the product exists in the abelian category `C`.
    haveI := h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ id
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology R k N n ≅
      ∏ᶜ fun j : {j // ∀ s, f (i j s) = c} ↦ (thomPair (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s).singularCohomology R k N n) := by
  -- The pieces on the level `c` lie in the compact band, so they are finitely many and compact.
  have := h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ id
  have (j : ι) : Nonempty (S j) := h.nonempty j
  have (j : {j // ∀ s, f (i j s) = c}) : CompactSpace (S j) :=
    h.compactSpace_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ j.property
  refine SmoothEmbedding.nonempty_singularCohomology_sublevelPair_iso_pi_thomPair
    (ι := {j // ∀ s, f (i j s) = c}) (S := fun j ↦ S j) (P := fun j ↦ P j) (J := fun j ↦ J j)
    (i := fun j ↦ i j) hn (fun j ↦ h.isNondegenerateCriticalSubmanifold j) h.contMDiff
    (fun j ↦ j.property) (fun j k hjk ↦ h.pairwise_disjoint_range fun he ↦ hjk (Subtype.ext he))
    hac hcb hcompact (fun x ⟨hx, hfx⟩ ↦ ?_)
    (fun j ↦ hdim j) (fun j ↦ g j) (fun j ↦ hr j) R k N n
  -- A critical point in the band has value `c`, so its piece lies on the level `c`.
  exact h.mem_iUnion_range_of_apply_eq hn hx (hcrit _ hx hfx)

/-- **The Thom pairs of finitely many bundles, with orientation-twisted coefficients, in
cohomology.** For finitely many vector bundles `V j` over bases `S j`, of ranks `r j`, a
commutative ring `K` and a `K`-module `N`, the product of the cohomologies `Hⁿ(V j, (V j)₀; K, N)`
of the Thom pairs is the product, over the bundles of rank `r j ≤ n`, of the cohomologies
`H^{n - r j}(S j; o(V j) ⊗ K, N)` with coefficients in the orientation local systems. -/
private theorem nonempty_pi_singularCohomology_thomPair_iso_pi_twistedCohomology
    {ι : Type*} [Finite ι] {S : ι → Type u} [∀ j, TopologicalSpace (S j)] {r : ι → ℕ}
    {V : ∀ j, S j → Type u} [∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ) (V j))]
    [∀ j s, AddCommMonoid (V j s)] [∀ j s, Module ℝ (V j s)] [∀ j s, TopologicalSpace (V j s)]
    [∀ j, FiberBundle (Fin (r j) → ℝ) (V j)] [∀ j, VectorBundle ℝ (Fin (r j) → ℝ) (V j)]
    (K : Type u) [CommRing K] (N : ModuleCat.{u} K) (n : ℕ) :
    Nonempty ((∏ᶜ fun j ↦ (thomPair (Fin (r j) → ℝ) (V j)).singularCohomology
        (ModuleCat.of K K) K N n) ≅
      ∏ᶜ fun j : {j // r j ≤ n} ↦ (signLocalSystem (Fin (r j) → ℝ) (V j) K (ι := Fin (r j))
        (by simp)).twistedCohomology K N (n - r j)) := by
  let W (j : ι) : ModuleCat K :=
    (thomPair (Fin (r j) → ℝ) (V j)).singularCohomology (ModuleCat.of K K) K N n
  -- Below the rank the cohomology of a Thom pair vanishes, so only the bundles of rank `r j ≤ n`
  -- contribute.
  have hW (j : ι) (hj : ¬r j ≤ n) : IsZero (W j) :=
    isZero_singularCohomology_thomPair _ _ (by rw [finrank_fin_fun]; omega)
  -- From rank `r j` on, the twisted Thom isomorphism shifts the twisted cohomology of the base up
  -- by the rank.
  have T (j : {j // r j ≤ n}) : W j ≅ (signLocalSystem (Fin (r j) → ℝ) (V j) K (ι := Fin (r j))
      (by simp)).twistedCohomology K N (n - r j) :=
    eqToIso (by rw [finrank_fin_fun, Nat.sub_add_cancel j.property]) ≪≫
      (nonempty_singularCohomology_thomPair_iso_twistedCohomology_signLocalSystem
        (Fin (r j) → ℝ) (V j) (ι := Fin (r j)) (by simp) K N (n - r j)).some
  exact ⟨(biproduct.isoProduct W).symm ≪≫
    (biproductSubtypeIsoOfIsZero W (fun j ↦ r j ≤ n) hW).symm ≪≫
    biproduct.mapIso T ≪≫ biproduct.isoProduct _⟩

/-- **The relative cohomology across a level of finitely many Morse–Bott submanifolds, with
orientation-twisted coefficients.** Let `i j : S j → M`, for `j` in a finite index type, be
nondegenerate critical submanifolds of a smooth function `f` on a Hausdorff, second-countable,
finite-dimensional, boundaryless manifold, each modelled on its own boundaryless model, with `S j`
compact and nonempty, pairwise disjoint images and `f = c` along each of them. Let `g j` be a
smooth fibre metric on the normal bundle of `i j`, and suppose that the negative normal spaces
relative to `g j` have continuous local frames of size `r j`, so that they form the negative normal
bundle `ν⁻ j` of rank `r j`. Let `a < c < b` be such that the band `f⁻¹[a, b]` is compact and all
its critical points lie on the submanifolds, let `K` be a commutative ring, for instance `ℤ`, and
`N` a `K`-module. The manifolds and the ring lie in one universe.

Then `Hⁿ({f ≤ b}, {f ≤ a}; K, N)` is isomorphic to the product, over the submanifolds of index
`r j ≤ n`, of the cohomologies `H^{n - r j}(S j; o(ν⁻ j) ⊗ K, N)` with coefficients in the
orientation local systems `o(ν⁻ j)`. No orientation of the bundles `ν⁻ j` is assumed. This is the
cohomology form of
`TauCeti.SmoothEmbedding.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology`. -/
theorem SmoothEmbedding.nonempty_singularCohomology_sublevelPair_iso_pi_twistedCohomology
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a b c : ℝ} (hc : ∀ j s, f (i j s) = c) (hd : Pairwise (Disjoint on fun j ↦ range (i j)))
    (hac : a < c) (hcb : c < b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc a b ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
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
        ((h j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (K : Type u) [CommRing K] (N : ModuleCat.{u} K) (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (Fin (r j) → ℝ)
        fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology (ModuleCat.of K K) K N n ≅
      ∏ᶜ fun j : {j // r j ≤ n} ↦ (signLocalSystem (Fin (r j) → ℝ)
        (fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) K (ι := Fin (r j))
        (by simp)).twistedCohomology K N (n - r j)) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s) :=
    fun j ↦ subbundleTopology (P j) ((h j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, FiberBundle (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
    fun j ↦ (hV j).fiberBundle
  have (j : ι) : VectorBundle ℝ (Fin (r j) → ℝ)
      fun s ↦ (h j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
    (hV j).vectorBundle
  -- The band has the cohomology of the product of the Thom pairs of the submanifolds, whose ranks
  -- are the indices, and the twisted Thom isomorphism computes each factor.
  obtain ⟨e⟩ := SmoothEmbedding.nonempty_singularCohomology_sublevelPair_iso_pi_thomPair hn h hfs
    hc hd hac hcb hcompact hcrit hdim g
    (fun j ↦ (h j).manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _ (hV j))
    (ModuleCat.of K K) K N n
  exact ⟨e ≪≫ (nonempty_pi_singularCohomology_thomPair_iso_pi_twistedCohomology K N n).some⟩

/-- **The relative cohomology across a critical level of a Morse–Bott function, with
orientation-twisted coefficients.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott
function (`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless manifold, not
necessarily compact, with pieces modelled on boundaryless models, and let `g j` be a smooth fibre
metric on the normal bundle of `i j`. Suppose that the negative normal spaces relative to `g j` have
continuous local frames of size `r j`, so that they form the negative normal bundle `ν⁻ j` of rank
`r j`, the index of the piece. Let `a < c < b` be such that the band `f⁻¹[a, b]` is compact and `c`
is its only critical value, let `K` be a commutative ring, for instance `ℤ`, and `N` a `K`-module.
The manifolds and the ring lie in one universe.

Then `Hⁿ({f ≤ b}, {f ≤ a}; K, N)` is isomorphic to the product, over the pieces on the level
`f = c` of index `r j ≤ n`, of the cohomologies `H^{n - r j}(S j; o(ν⁻ j) ⊗ K, N)` with
coefficients in the orientation local systems `o(ν⁻ j)`. No orientation of the bundles `ν⁻ j` is
assumed. If `c` is not a critical value there are no such pieces, and the product is zero. This is
the cohomology form of
`TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology`. -/
theorem IsMorseBottFamily.nonempty_singularCohomology_sublevelPair_iso_pi_twistedCohomology
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcompact : IsCompact (f ⁻¹' Icc a b))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c)
    (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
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
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
    (K : Type u) [CommRing K] (N : ModuleCat.{u} K) (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (Fin (r j) → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (Fin (r j) → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    -- The pieces on the level `c` are finitely many, so the product exists.
    haveI : Finite {j // (∀ s, f (i j s) = c) ∧ r j ≤ n} :=
      h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ And.left
    Nonempty ((sublevelPair f (hac.trans hcb).le).singularCohomology (ModuleCat.of K K) K N n ≅
      ∏ᶜ fun j : {j // (∀ s, f (i j s) = c) ∧ r j ≤ n} ↦
        (signLocalSystem (Fin (r j) → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K (ι := Fin (r j)) (by simp)).twistedCohomology K N
          (n - r j)) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  set V : ∀ j, S j → Type u := fun j s ↦
    (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric s
  let _ : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ) (V j)) :=
    fun j ↦ subbundleTopology (P j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, FiberBundle (Fin (r j) → ℝ) (V j) := fun j ↦ (hV j).fiberBundle
  have (j : ι) : VectorBundle ℝ (Fin (r j) → ℝ) (V j) := (hV j).vectorBundle
  -- The pieces on the level `c` lie in the compact band, so they are finitely many.
  have := h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ id
  have : Finite {j // (∀ s, f (i j s) = c) ∧ r j ≤ n} :=
    h.finite_subtype_of_forall_apply_eq hcompact ⟨hac.le, hcb.le⟩ fun _ ↦ And.left
  -- The band has the cohomology of the product of the Thom pairs of the pieces on the level `c`,
  -- whose ranks are the indices, and the twisted Thom isomorphism computes each factor.
  obtain ⟨e⟩ := h.nonempty_singularCohomology_sublevelPair_iso_pi_thomPair hn hac hcb hcompact
    hcrit hdim g
    (fun j ↦ (h.isNondegenerateCriticalSubmanifold j)
      |>.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _ (hV j))
    (ModuleCat.of K K) K N n
  -- Reindex the pieces of index at most `n` among those on the level `c`.
  exact ⟨e ≪≫ (nonempty_pi_singularCohomology_thomPair_iso_pi_twistedCohomology
      (V := fun j : {j // ∀ s, f (i j s) = c} ↦ V j) K N n).some ≪≫
    Pi.reindex (C := ModuleCat.{u} K)
      (Equiv.subtypeSubtypeEquivSubtypeInter _ fun j ↦ r j ≤ n)
      fun j ↦ (signLocalSystem (Fin (r j) → ℝ) (V j) K (ι := Fin (r j)) (by simp)).twistedCohomology
        K N (n - r j)⟩

end Family

end TauCeti
