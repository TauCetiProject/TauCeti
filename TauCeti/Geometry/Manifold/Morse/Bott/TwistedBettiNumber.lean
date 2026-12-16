/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Count
public import TauCeti.Geometry.Manifold.Morse.Bott.Inequalities
public import TauCeti.Topology.VectorBundle.Orientation.BettiNumber
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.TwistedHomology
import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Compact
import TauCeti.Geometry.Manifold.Morse.Bott.NegativeOrientation
import TauCeti.Geometry.Manifold.Topology

/-!
# The twisted Betti numbers of the pieces of a Morse–Bott function

Let `f` be a Morse–Bott function on a boundaryless manifold `M`, exhibited by a family
`i j : S j → M` of critical submanifolds (`TauCeti.IsMorseBottFamily`), and let `g j` be smooth
fibre metrics on their normal bundles. The negative normal spaces of `S j` relative to `g j` form a
real vector bundle `ν⁻ j` of rank `r j`, the index of the piece, with orientation local system
`o(ν⁻ j)` (`TauCeti.VectorBundleOrientationCover.signLocalSystem`). Let `K` be a commutative
ring. This file defines the twisted Betti numbers `rank Hₖ(S j; o(ν⁻ j) ⊗ K)` of the pieces and
computes the homology of a critical band from them. These are the counts

`cₙ = ∑ⱼ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`,

the sum running over the pieces of index `r j ≤ n`, of the Morse–Bott inequalities with twisted
coefficients in `TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities`.

Over any commutative ring, the homology of a band with one critical value `c` is the direct sum,
over the pieces on the level `c`, of their homologies twisted by the orientation local systems of
their negative normal bundles and shifted by their indices
(`TauCeti.IsMorseBottFamily.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology`), so
over a commutative noetherian ring `K` with the rank-nullity property (`HasRankNullity`), such as a
field or `ℤ`, its rank is the sum of their twisted Betti numbers
(`TauCeti.IsMorseBottFamily.finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber`).
On a manifold that need not be compact, the same holds across a critical band
(`finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand`), whose
homology is moreover finitely generated
(`finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand`). A piece of index `r j` and
dimension `d` has `r j + d ≤ dim M`, and its twisted homology vanishes above `d`
(`twistedBettiNumber_eq_zero_of_finrank_lt`, from
`TauCeti.LocalCoefficientSystem.isZero_twistedHomology_of_lt`).

The twisted counts `cₙ` reduce to the untwisted ones where the twist is invisible. The twisted Betti
numbers of a piece are its ordinary Betti numbers over `K` when its negative normal bundle has a
Thom class with coefficients in `K`, when that bundle is oriented, when the piece is simply
connected, and when `2 = 0` in `K` (`twistedBettiNumber_eq_bettiNumber_of_isThomClass`, through
the Thom isomorphisms with twisted and with constant coefficients,
`twistedBettiNumber_eq_bettiNumber_of_orientation`,
`twistedBettiNumber_eq_bettiNumber_of_simplyConnectedSpace` and
`twistedBettiNumber_eq_bettiNumber_of_two_eq_zero`). So with oriented negative normal bundles
`cₙ` is the Morse–Bott count `∑ⱼ b_{n - r j}(S j; K)`
(`TauCeti.IsMorseBottFamily.morseBottCount`). For a
Morse function every piece is a point, so `cₙ` is the number of critical points of index `n`
(`sum_twistedBettiNumber_eq_criticalCount`).
Otherwise the twist is visible already in degree zero: if `2 ≠ 0` in `K`, the zeroth twisted Betti
number of a piece is `1` or `0` according as its negative normal bundle is orientable or not
(`twistedBettiNumber_zero`).

The hypothesis `hV` gives the negative normal spaces local frames of size `r j`, which makes them a
vector bundle of rank `r j`; such frames exist exactly when `r j` is the Morse index of `f` along
`S j` (in the namespace `TauCeti.SmoothEmbedding`,
`IsNondegenerateCriticalSubmanifold.hasLocalContMDiffSubbundleFrames_negativeNormalSpace`).
The negative normal spaces depend on the fibre metrics `g j`, but the twisted Betti numbers do
not: the negative normal bundles of two metrics are isomorphic, and so are their orientation local
systems (in the namespace `TauCeti.SmoothEmbedding.IsNondegenerateCriticalSubmanifold`,
`negativeNormalSpaceSignLocalSystemIso`), and so are the twisted homologies over every ring
(`TauCeti.LocalCoefficientSystem.twistedHomologyCoefficientIso`), whence
`twistedBettiNumber_congr_metric`.
So the counts `cₙ` do not depend on the metrics.
The manifolds, the pieces, the model space `E` of `M` and the coefficient ring lie in one
universe. The band computation reads `ν⁻ j` through frames relabelled by `ULift (Fin (r j))`, whose
model fibre lies in that universe, and the relabelling changes neither the orientation local system
nor its homology
(`TauCeti.VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_uLift`).

## Main results

In the namespace `TauCeti.IsMorseBottFamily`:

* `twistedBettiNumber`: the twisted Betti numbers `rank Hₖ(S j; o(ν⁻ j) ⊗ K)` of the pieces.
* `twistedBettiNumber_congr_metric`: the twisted Betti numbers do not depend on the fibre metrics.
* `twistedBettiNumber_eq_zero_of_finrank_lt`: the twisted Betti numbers of a piece vanish above
  its dimension.
* `finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand`: on a
  manifold that need not be compact, the rank of the homology of a critical band.
* `finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber`: the rank of the
  homology of a band with a single critical value.
* `twistedBettiNumber_eq_bettiNumber_of_isThomClass`,
  `twistedBettiNumber_eq_bettiNumber_of_orientation`,
  `twistedBettiNumber_eq_bettiNumber_of_simplyConnectedSpace` and
  `twistedBettiNumber_eq_bettiNumber_of_two_eq_zero`: the twisted Betti numbers of a piece are its
  ordinary Betti numbers when its negative normal bundle has a Thom class, when that bundle is
  oriented, when the piece is simply connected, and in characteristic two.
* `twistedBettiNumber_zero`: over a field not of characteristic two, the zeroth twisted Betti
  number of a piece detects the orientability of its negative normal bundle.
* `sum_twistedBettiNumber_eq_morseBottCount_of_orientation` and
  `sum_twistedBettiNumber_eq_criticalCount`: with oriented negative normal bundles the twisted
  counts are the Morse–Bott counts, and for a Morse function they are the critical counts.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorems 15.4 and 15.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Module Set Topology
open TauCeti.VectorBundleOrientationCover TauCeti.LocalCoefficientSystem
open Polynomial (monomial)
open scoped ContDiff Manifold Polynomial

universe u

namespace TauCeti.IsMorseBottFamily

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {E' H' P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, (J j).Boundaryless] [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i f)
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
  (K : Type u)

include hV

section CommRing

variable [CommRing K]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- **The twisted Betti numbers of a piece of a Morse–Bott function.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function, let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and let the negative normal spaces relative to `g j` have local frames
of size `r j`, so that they form the negative normal bundle `ν⁻ j` of rank `r j`. This is
`rank Hₖ(S j; o(ν⁻ j) ⊗ K)`, the rank of the homology of `S j` with coefficients in the
orientation local system `o(ν⁻ j)` of `ν⁻ j`. -/
def twistedBettiNumber (j : ι) (k : ℕ) : ℕ :=
  letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  letI : TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
      fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric s) :=
    subbundleTopology (P j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  letI : FiberBundle (Fin (r j) → ℝ) fun s ↦
      (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
    (hV j).fiberBundle
  haveI : VectorBundle ℝ (Fin (r j) → ℝ) fun s ↦
      (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
    (hV j).vectorBundle
  finrank K (twistedHomology (signLocalSystem (Fin (r j) → ℝ)
    (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
      (g j).toRiemannianMetric s) K ((Fintype.card_fin _).trans (finrank_fin_fun ℝ).symm)) k)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- The twisted Betti number `rank Hₖ(S j; o(ν⁻ j) ⊗ K)` is the rank of the twisted homology
of `S j` with coefficients in the orientation local system of `ν⁻ j`. -/
theorem twistedBettiNumber_def (j : ι) (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k =
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : FiberBundle (Fin (r j) → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      (hV j).fiberBundle
    haveI : VectorBundle ℝ (Fin (r j) → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      (hV j).vectorBundle
    finrank K (twistedHomology (signLocalSystem (Fin (r j) → ℝ)
      (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric s) K ((Fintype.card_fin _).trans (finrank_fin_fun ℝ).symm)) k) :=
  (rfl)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- **The twisted Betti numbers do not depend on the fibre metrics.** For two families `g` and
`g'` of smooth fibre metrics on the normal bundles of the pieces, each making the negative normal
spaces a vector bundle of rank `r j`, the twisted Betti numbers `rank Hₖ(S j; o(ν⁻ j) ⊗ K)`
computed from `g` and from `g'` agree. The negative normal bundles of `g` and `g'` are different
subbundles, but they are isomorphic, so their orientation local systems are isomorphic. -/
theorem twistedBettiNumber_congr_metric
    (g' : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    (hV' : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, HasLocalSubbundleFrames (P j) (Fin (r j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g' j).toRiemannianMetric))
    (j : ι) (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k = h.twistedBettiNumber hn hdim g' hV' K j k := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold (J j) (∞ + 1) (S j) := by
    simpa using (inferInstance : IsManifold (J j) ∞ (S j))
  rw [twistedBettiNumber_def, twistedBettiNumber_def]
  exact (twistedHomologyCoefficientIso
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpaceSignLocalSystemIso hn K
      (k := ∞) (by simp) (fun s ↦ (h.contMDiff (i j s)).of_le (by simp)) (hdim j) (g j) (g' j)
      (hV j) (hV' j)) k).toLinearEquiv.finrank_eq

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- **The twisted Betti numbers in characteristic two.** If `2 = 0` in `K`, as for `K = 𝔽₂`, the
orientation local system of every bundle is constant, so
`rank Hₖ(S j; o(ν⁻ j) ⊗ K) = bₖ(S j; K)` for every piece, oriented or not. -/
theorem twistedBettiNumber_eq_bettiNumber_of_two_eq_zero (h2 : (2 : K) = 0) (j : ι) (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  rw [twistedBettiNumber_def]
  exact VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_of_two_eq_zero _ h2 k

omit [SecondCountableTopology M] [CompactSpace M] [Fintype ι] in
/-- **The twisted Betti numbers of a piece vanish above its dimension.** For a piece `S j` modelled
on `E' j`, compact or not, `rank Hₖ(S j; o(ν⁻ j) ⊗ K) = 0` for every `k > dim S j`. -/
theorem twistedBettiNumber_eq_zero_of_finrank_lt [Nontrivial K] (j : ι) {k : ℕ}
    (hk : finrank ℝ (E' j) < k) : h.twistedBettiNumber hn hdim g hV K j k = 0 := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  have : T2Space (S j) := (i j).isEmbedding.t2Space
  rw [twistedBettiNumber_def]
  -- The piece is modelled on `E' j` itself through its extended charts, which is the charted
  -- space `BoundarylessModel (J j) (S j)`. The orientation local system on `S j` is used as a
  -- local system on that copy unchanged: `BoundarylessModel (J j) (S j)` is by definition `S j`
  -- (an exposed `def`), and its topology is that of `S j` (`inferInstanceAs`), so
  -- `TopCat.of (BoundarylessModel (J j) (S j))` and `TopCat.of (S j)` agree definitionally.
  -- If the copy ever stops being definitionally `S j`, transport along
  -- `BoundarylessModel.homeomorph (J j) (S j)` instead.
  exact ModuleCat.finrank_eq_zero_of_isZero
    (isZero_twistedHomology_of_lt (M := BoundarylessModel (J j) (S j)) _ rfl hk)

include h in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] [CompactSpace M]
  [Fintype ι] [∀ j, FiniteDimensional ℝ (E' j)] hV in
/-- A piece whose image lies in a compact set is compact, so it has finite CW type and its homology
with coefficients in a local system of finitely generated modules over a noetherian ring is
finitely generated. -/
private theorem finite_twistedHomology_of_range_subset [IsNoetherianRing K] {C : Set M}
    (hC : IsCompact C) {j : ι}
    (hj : range (i j) ⊆ C) (L : LocalCoefficientSystem.{u, u, u} K (TopCat.of (S j)))
    [∀ x, Module.Finite K (L.obj x)] (k : ℕ) : Module.Finite K (L.twistedHomology k) := by
  have : CompactSpace (S j) := h.compactSpace_of_range_subset hC hj
  have : T2Space (S j) := (i j).isEmbedding.t2Space
  have := FiniteCWType.of_isManifold (I := J j) (M := S j)
  exact finite_twistedHomology_of_finiteCWType (S j) L k

omit [CompactSpace M] [Fintype ι] in
/-- Across a critical band, on a manifold that need not be compact, the homology is
finitely generated and its rank is the sum of the twisted Betti numbers of the pieces in the
band, shifted by their indices. Both facts come from one identification with a finite coproduct. -/
theorem finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand
    [IsNoetherianRing K] [HasRankNullity.{u} K] {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    Module.Finite K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) ∧
      finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
          ModuleCat K) =
        ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n},
          h.twistedBettiNumber hn hdim g hV K j (n - r j) := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  set V : ∀ j, S j → Type u := fun j s ↦
    (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric s
  -- Relabel the frames by `ULift (Fin (r j))`, so that the model fibre lies in the universe of the
  -- pieces, as the twisted identification across the band needs.
  have hV' (j : ι) := (hV j).of_equiv (Equiv.ulift.{u}.symm : Fin (r j) ≃ ULift (Fin (r j)))
  let _ : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ) (V j)) := fun j ↦
    subbundleTopology (P j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, TopologicalSpace (TotalSpace (ULift (Fin (r j)) → ℝ) (V j)) := fun j ↦
    subbundleTopology (P j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ (j : ι) : FiberBundle (Fin (r j) → ℝ) (V j) := (hV j).fiberBundle
  have (j : ι) : VectorBundle ℝ (Fin (r j) → ℝ) (V j) := (hV j).vectorBundle
  let _ (j : ι) : FiberBundle (ULift (Fin (r j)) → ℝ) (V j) := (hV' j).fiberBundle
  have (j : ι) : VectorBundle ℝ (ULift (Fin (r j)) → ℝ) (V j) := (hV' j).vectorBundle
  have hcard (j : ι) : Fintype.card (ULift (Fin (r j))) = r j := by simp
  -- The band has the homology of the finite coproduct, over the pieces in the band of index at most
  -- `n`, of their twisted homologies shifted by the index.
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand
    hn hdim g hV' K hst n
  let p (j : ι) : Prop := (∀ x, f (i j x) ∈ Ioc s t) ∧ Fintype.card (ULift (Fin (r j))) ≤ n
  have : Finite {j // p j} :=
    h.finite_subtype_of_forall_mem_Icc hst.isCompact fun _ hj x ↦ Ioc_subset_Icc_self (hj.1 x)
  have := Fintype.ofFinite {j // p j}
  let W (j : ι) : ModuleCat K :=
    twistedHomology (signLocalSystem (ULift (Fin (r j)) → ℝ) (V j) K
      ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
      (n - Fintype.card (ULift (Fin (r j))))
  -- Each summand is finitely generated: it is the twisted homology of a compact piece.
  have (j : {j // p j}) : Module.Finite K (W j) :=
    h.finite_twistedHomology_of_range_subset K hst.isCompact
      (range_subset_iff.2 fun x ↦ Ioc_subset_Icc_self (j.property.1 x)) _ _
  have := ModuleCat.finite_coproduct_of_finite_support (fun j : {j // p j} ↦ W j) (Set.toFinite _)
  have := Module.Finite.equiv e.symm.toLinearEquiv
  refine ⟨this, ?_⟩
  rw [ModuleCat.finrank_eq_sum_of_iso_sigma e, ← finsum_eq_sum_of_fintype]
  refine (finsum_set_coe_eq_finsum_mem (s := {j | p j}) (f := fun j ↦ finrank K (W j))).trans
    (finsum_mem_congr (by ext j; simp [p]) fun j _ ↦ ?_)
  -- Relabelling the frames changes neither the orientation local system nor its homology.
  rw [finrank_twistedHomology_signLocalSystem_uLift
    ((subbundleTotalSpaceModelHomeomorph (P j) (ULift (Fin (r j)) → ℝ) (Fin (r j) → ℝ)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric)).continuous.congr
      fun v ↦ subbundleTotalSpaceModelHomeomorph_apply _ _ _ _ v), hcard, twistedBettiNumber_def]

omit [CompactSpace M] [Fintype ι] in
/-- **The homology of a critical band of a Morse–Bott function, with twisted coefficients.** Let the
family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold, not
necessarily compact, let `g j` be smooth fibre metrics on the normal bundles of the pieces, and let
the negative normal spaces relative to `g j` have local frames of size `r j`, so that they form the
negative normal bundle `ν⁻ j` of rank `r j`. Let `K` be a commutative noetherian ring with the
rank-nullity property (`HasRankNullity`), such as a field or `ℤ`, and `f⁻¹[s, t]` a critical band of
`f` (`TauCeti.IsCriticalBand`). Then
`rank Hₙ({f ≤ t}, {f ≤ s}; K) = ∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the
finitely many pieces with values in `(s, t]` and `r j ≤ n`, where `o(ν⁻ j)` is the orientation local
system of `ν⁻ j`. -/
theorem finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand
    [IsNoetherianRing K] [HasRankNullity.{u} K] {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n},
        h.twistedBettiNumber hn hdim g hV K j (n - r j) :=
  (finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand hn h hdim g hV K hst n).2

open scoped Classical in
/-- **The homology of a critical band of a Morse–Bott function, with twisted coefficients.** Let the
family `i j : S j → M` exhibit `f` as a Morse–Bott function on a compact boundaryless manifold, let
`g j` be smooth fibre metrics on the normal bundles of the pieces, and let the negative normal
spaces relative to `g j` have local frames of size `r j`, so that they form the negative normal
bundle `ν⁻ j` of rank `r j`. Let `K` be a commutative noetherian ring with the rank-nullity property
(`HasRankNullity`), such as a field or `ℤ`, and let `a < c < b` be such that `c` is the only
critical value of `f` in `[a, b]`. Then
`rank Hₙ({f ≤ b}, {f ≤ a}; K) = ∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the
pieces on the level `f = c` with `r j ≤ n`, where `o(ν⁻ j)` is the orientation local system of
`ν⁻ j`. If `c` is not a critical value, the sum is empty. -/
theorem finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber [IsNoetherianRing K]
    [HasRankNullity.{u} K] {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (n : ℕ) :
    finrank K ((sublevelPair f (hac.trans hcb).le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ j with (∀ s, f (i j s) = c) ∧ r j ≤ n, h.twistedBettiNumber hn hdim g hV K j (n - r j) := by
  refine (h.finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand hn
    hdim g hV K ⟨(isClosed_Icc.preimage h.contMDiff.continuous).isCompact, c, ⟨hac, hcb⟩, hcrit⟩
    n).trans ?_
  -- On the compact manifold the pieces in the band are those on the level `c`.
  rw [← finsum_mem_coe_finset]
  refine finsum_mem_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
    h.forall_mem_Ioc_iff_forall_eq ⟨hac, hcb⟩ hcrit j]

/-! ### Comparison with the untwisted counts -/

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- **The twisted Betti numbers of a piece with an oriented negative normal bundle.** If the
negative normal bundle `ν⁻ j` of the piece `S j` is oriented, then
`rank Hₖ(S j; o(ν⁻ j) ⊗ K) = bₖ(S j; K)`: the orientation trivializes the orientation local
system. -/
theorem twistedBettiNumber_eq_bettiNumber_of_orientation (j : ι)
    (o : (h.isNondegenerateCriticalSubmanifold j).NegativeNormalBundleOrientation hn h.contMDiff
      (hdim j) (g j)
      ((h.isNondegenerateCriticalSubmanifold j).manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn
        _ (hV j)))
    (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  rw [twistedBettiNumber_def]
  exact VectorBundleOrientation.finrank_twistedHomology_signLocalSystem _ o k

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- **The twisted Betti numbers of a piece whose negative normal bundle has a Thom class.** If the
negative normal bundle `ν⁻ j` of the piece `S j` has a Thom class with coefficients in `K`, then
`rank Hₖ(S j; o(ν⁻ j) ⊗ K) = bₖ(S j; K)`
(`TauCeti.VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_of_isThomClass`). -/
theorem twistedBettiNumber_eq_bettiNumber_of_isThomClass (j : ι)
    (hu : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
      letI := (hV j).fiberBundle
      ∃ u, IsThomClass (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (Fin (r j) → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) u)
    (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  obtain ⟨u, hu⟩ := hu
  rw [twistedBettiNumber_def]
  exact finrank_twistedHomology_signLocalSystem_of_isThomClass _ K hu k

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- **The twisted Betti numbers of a simply connected piece.** Over a simply connected piece
`S j`, for instance a point, the negative normal bundle is orientable, so
`rank Hₖ(S j; o(ν⁻ j) ⊗ K) = bₖ(S j; K)`. -/
theorem twistedBettiNumber_eq_bettiNumber_of_simplyConnectedSpace (j : ι)
    [SimplyConnectedSpace (S j)] (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k :=
  h.twistedBettiNumber_eq_bettiNumber_of_orientation hn hdim g hV K j
    ((h.isNondegenerateCriticalSubmanifold j).nonempty_negativeNormalBundleOrientation hn
      h.contMDiff (hdim j) (g j) _).some k

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [∀ j, (J j).Boundaryless] in
/-- **The twisted count of oriented negative normal bundles is the Morse–Bott count.** If the
negative normal bundle of every piece is oriented, then the coefficient
`∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` of `tⁿ` in the twisted Morse–Bott polynomial, the sum running
over the pieces with `r j ≤ n`, is the Morse–Bott count `∑ b_{n - r j}(S j; K)`
(`TauCeti.IsMorseBottFamily.morseBottCount`), the index of each piece being the rank `r j` of its
negative normal bundle. -/
theorem sum_twistedBettiNumber_eq_morseBottCount_of_orientation
    (o : ∀ j, (h.isNondegenerateCriticalSubmanifold j).NegativeNormalBundleOrientation hn
      h.contMDiff (hdim j) (g j)
      ((h.isNondegenerateCriticalSubmanifold j).manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn
        _ (hV j)))
    (n : ℕ) :
    (∑ p with r p ≤ n, h.twistedBettiNumber hn hdim g hV K p (n - r p) : ℕ∞) =
      h.morseBottCount K n := by
  have hr (p : ι) : h.index p = r p :=
    (h.index_def p).trans <|
      (h.isNondegenerateCriticalSubmanifold p).manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _
        (hV p) _
  simp only [h.morseBottCount_eq_sum, hr, Nat.cast_sum,
    h.twistedBettiNumber_eq_bettiNumber_of_orientation hn hdim g hV K _ (o _)]

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [∀ j, (J j).Boundaryless] in
/-- **The twisted count of a Morse function is its critical count.** If the Morse–Bott function
`f` is a Morse function, every piece is a point, whose negative normal bundle is orientable, so the
coefficient `∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` of `tⁿ` in the twisted Morse–Bott polynomial is
the number of critical points of `f` of index `n`: the twisted Morse–Bott inequalities specialize to
the Morse inequalities. -/
theorem sum_twistedBettiNumber_eq_criticalCount [StrongRankCondition K] (hf : IsMorse I f)
    (n : ℕ) :
    (∑ p with r p ≤ n, h.twistedBettiNumber hn hdim g hV K p (n - r p) : ℕ∞) =
      criticalCount I f n := by
  have (p : ι) : SimplyConnectedSpace (S p) := by
    have := h.subsingleton_of_isMorse hf p
    have := h.nonempty p
    infer_instance
  rw [← h.morseBottCount_eq_criticalCount K hf n]
  exact h.sum_twistedBettiNumber_eq_morseBottCount_of_orientation hn hdim g hV K
    (fun p ↦ ((h.isNondegenerateCriticalSubmanifold p).nonempty_negativeNormalBundleOrientation hn
      h.contMDiff (hdim p) (g p) _).some) n

end CommRing

section Field

variable [Field K]

open scoped Classical in
omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] [Fintype ι]
  [∀ j, (J j).Boundaryless] in
/-- **The twist in degree zero.** If `2 ≠ 0` in `K`, the zeroth twisted Betti number
`rank H₀(S j; o(ν⁻ j) ⊗ K)` of a piece is `1` when its negative normal bundle `ν⁻ j` is orientable
and `0` when it is not, whereas its ordinary zeroth Betti number is `1`, the piece being connected.
So over `ℚ` a piece of index `r j` whose negative normal bundle is not orientable, such as a
critical circle with a Möbius negative line, contributes nothing in degree `r j`. -/
theorem twistedBettiNumber_zero (h2 : (2 : K) ≠ 0) (j : ι) :
    h.twistedBettiNumber hn hdim g hV K j 0 =
      if Nonempty ((h.isNondegenerateCriticalSubmanifold j).NegativeNormalBundleOrientation hn
          h.contMDiff (hdim j) (g j)
          ((h.isNondegenerateCriticalSubmanifold j).manifoldMorseIndex_eq_of_hasLocalSubbundleFrames
            hn _ (hV j))) then 1 else 0 := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  have := h.preconnectedSpace j
  have : ConnectedSpace (S j) := ⟨h.nonempty j⟩
  have := (J j).locallyPathConnectedSpace_of_chartedSpace (S j)
  rw [twistedBettiNumber_def]
  exact VectorBundleOrientationCover.finrank_twistedHomology_zero_signLocalSystem _ h2

end Field

end TauCeti.IsMorseBottFamily
