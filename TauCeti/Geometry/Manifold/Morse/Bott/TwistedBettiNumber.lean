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
import TauCeti.Algebra.Category.ModuleCat.Finrank
import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Compact
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.Morse.Bott.Family.TwistedHomology
import TauCeti.Geometry.Manifold.Morse.Bott.NegativeOrientation
import TauCeti.Geometry.Manifold.Topology

/-!
# The twisted Betti numbers of the pieces of a Morse–Bott function

Let `f` be a Morse–Bott function on a boundaryless manifold `M`, exhibited by a family
`i j : S j → M` of critical submanifolds (`TauCeti.IsMorseBottFamily`), and let `g j` be smooth
fibre metrics on their normal bundles. The negative normal spaces of `S j` relative to `g j` form a
real vector bundle `ν⁻ j` of rank `r j`, the index of the piece, with orientation local system
`o(ν⁻ j)` (`TauCeti.VectorBundleOrientationCover.signLocalSystem`). For a ring `K`, this file
defines the twisted Betti numbers `rank Hₖ(S j; o(ν⁻ j) ⊗ K)` of the pieces and computes the
homology of a critical band from them. These give the counts

`cₙ = ∑ⱼ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`,

the sum running over the pieces of index `r j ≤ n`, of the Morse–Bott inequalities with twisted
coefficients in `TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities`.

The definition of `twistedBettiNumber` and its invariance under changes of metric
(`twistedBettiNumber_congr_metric`) work over any ring. The hypothesis `hV` supplies local frames
of size `r j` for the negative normal spaces. Such frames exist exactly when `r j` is the Morse
index along the piece. Changing the metric gives isomorphic negative normal bundles, hence
isomorphic orientation local systems and twisted homology groups.

An orientation, simple connectivity of the piece or `2 = 0` in the ring makes the twist invisible.
Over a commutative ring a Thom class suffices. For a Morse function each piece is a point, and
the twisted counts recover the critical counts (`sum_twistedBettiNumber_eq_criticalCount`).
Over a commutative ring with `2 ≠ 0`, `twistedBettiNumber_zero` detects whether the negative
normal bundle is orientable. A piece of index `r j` and dimension `d` has `r j + d ≤ dim M`, and
its twisted homology vanishes above `d` (`twistedBettiNumber_eq_zero_of_finrank_lt`).

Across a critical band, on a manifold that need not be compact, the relative homology is a finite
coproduct of the shifted twisted groups of the pieces in the band
(`nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand`). So over a
commutative noetherian ring `K` with the rank-nullity property (`HasRankNullity`), such as a field
or `ℤ`, it is finitely generated and its rank is the sum of their twisted Betti numbers. For this
computation the manifolds, pieces, model space `E` and coefficient ring share a universe.
Relabelling frames by `ULift (Fin (r j))` puts the model fibre in that universe, without changing
the orientation local system or its homology.

## Main results

In the namespace `TauCeti.IsMorseBottFamily`:

* `twistedBettiNumber`: the rank of `Hₖ(S j; o(ν⁻ j) ⊗ K)`, and `twistedBettiNumber_congr_metric`,
  its independence of the fibre metrics.
* `twistedBettiNumber_eq_bettiNumber_of_isThomClass`,
  `twistedBettiNumber_eq_bettiNumber_of_orientation`,
  `twistedBettiNumber_eq_bettiNumber_of_simplyConnectedSpace` and
  `twistedBettiNumber_eq_bettiNumber_of_two_eq_zero`: the cases in which the twisted Betti numbers
  are the ordinary ones, and `sum_twistedBettiNumber_eq_morseBottCount_of_orientation` and
  `sum_twistedBettiNumber_eq_criticalCount`, the resulting counts.
* `twistedBettiNumber_zero`: the twist in degree zero.
* `twistedBettiNumber_eq_zero_of_finrank_lt`: vanishing above the dimension of a piece.
* `finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand` and
  `finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber`: the rank of the homology of a
  band with one critical value.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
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
  [SecondCountableTopology M]
  {ι : Type*} {E' H' P : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, (J j).Boundaryless] [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  (hn : (∞ : ℕ∞ω) ≠ 0) (h : IsMorseBottFamily i f)

/-! ## Twisted Betti numbers of the critical pieces -/

section Twisted

variable (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)

section FiniteRank

variable {r : ι → ℕ}
  (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, HasLocalSubbundleFrames (P j) (Fin (r j))
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
  (K : Type u)

section Piece

omit [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]

section Ring

variable [Ring K]

/-- **The twisted Betti numbers of a piece of a Morse–Bott function.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function, let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and let the negative normal spaces relative to `g j` have local frames
of size `r j`, so that they form the negative normal bundle `ν⁻ j` of rank `r j`. For a ring `K`,
this is `rank Hₖ(S j; o(ν⁻ j) ⊗ K)`, computed with coefficients in the
orientation local system `o(ν⁻ j)` of `ν⁻ j`. By the convention of `Module.finrank`, this number
is zero when the twisted homology has infinite rank. -/
def twistedBettiNumber (j : ι) (k : ℕ) : ℕ :=
  finrank K (twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j) k)

/-- The twisted Betti number is `Module.finrank` of the homology of `S j` with coefficients in
the orientation local system of `ν⁻ j`. It is zero for homology of infinite rank. -/
theorem twistedBettiNumber_def (j : ι) (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k =
      finrank K (twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV K j) k) :=
  (rfl)

/-- **The twisted Betti numbers do not depend on the fibre metrics.** For two families `g` and
`g'` of smooth fibre metrics on the normal bundles of the pieces, each making the negative normal
spaces a vector bundle of rank `r j`, the twisted Betti numbers `rank Hₖ(S j; o(ν⁻ j) ⊗ K)`
computed from `g` and from `g'` agree. The negative normal bundles of `g` and `g'` may differ as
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
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  have : IsManifold I (∞ + 2) M := .of_le (n := ∞) (by simp)
  have : IsManifold (J j) (∞ + 1) (S j) := by
    simpa using (inferInstance : IsManifold (J j) ∞ (S j))
  rw [twistedBettiNumber_def, twistedBettiNumber_def, negativeNormalOrientationSystem_fin,
    negativeNormalOrientationSystem_fin]
  exact (twistedHomologyCoefficientIso
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpaceSignLocalSystemIso hn K
      (k := ∞) (by simp) (fun s ↦ (h.contMDiff (i j s)).of_le (by simp)) (hdim j) (g j) (g' j)
      (hV j) (hV' j)) k).toLinearEquiv.finrank_eq

/-! ### Comparison with the untwisted counts -/

/-- **The twisted Betti numbers in characteristic two.** If `2 = 0` in `K`, as for `K = 𝔽₂`, the
orientation local system of every bundle is constant, so
`rank Hₖ(S j; o(ν⁻ j) ⊗ K) = bₖ(S j; K)` for every piece, oriented or not. -/
theorem twistedBettiNumber_eq_bettiNumber_of_two_eq_zero (h2 : (2 : K) = 0) (j : ι) (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k := by
  let _ := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  rw [twistedBettiNumber_def, negativeNormalOrientationSystem_fin]
  exact VectorBundleOrientationCover.finrank_twistedHomology_signLocalSystem_of_two_eq_zero _ h2 k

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
  let _ := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  rw [twistedBettiNumber_def, negativeNormalOrientationSystem_fin]
  exact VectorBundleOrientation.finrank_twistedHomology_signLocalSystem _ o k

/-- **The twisted Betti numbers of a simply connected piece.** Over a simply connected piece
`S j`, for instance a point, the negative normal bundle is orientable, so
`rank Hₖ(S j; o(ν⁻ j) ⊗ K) = bₖ(S j; K)`. -/
theorem twistedBettiNumber_eq_bettiNumber_of_simplyConnectedSpace (j : ι)
    [SimplyConnectedSpace (S j)] (k : ℕ) :
    h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k :=
  h.twistedBettiNumber_eq_bettiNumber_of_orientation hn hdim g hV K j
    ((h.isNondegenerateCriticalSubmanifold j).nonempty_negativeNormalBundleOrientation hn
      h.contMDiff (hdim j) (g j) _).some k

section Counts

variable [Fintype ι]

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

end Counts

end Ring

variable [CommRing K]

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
  obtain ⟨u, hu⟩ := hu
  let _ := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  rw [twistedBettiNumber_def, negativeNormalOrientationSystem_fin]
  exact finrank_twistedHomology_signLocalSystem_of_isThomClass _ K hu k

open scoped Classical in
/-- **The twist in degree zero.** If `2 ≠ 0` in `K`, the zeroth twisted Betti number
`rank H₀(S j; o(ν⁻ j) ⊗ K)` of a piece is `1` when its negative normal bundle `ν⁻ j` is orientable
and `0` when it is not, whereas its ordinary zeroth Betti number is `1`, the piece being connected.
For example, a critical circle with a Möbius negative line contributes zero to the count in
degree `r j` over both `ℚ` and `ℤ`, although its twisted zeroth homology over `ℤ` is `ℤ/2ℤ`. -/
theorem twistedBettiNumber_zero (h2 : (2 : K) ≠ 0) (j : ι) :
    h.twistedBettiNumber hn hdim g hV K j 0 =
      if Nonempty ((h.isNondegenerateCriticalSubmanifold j).NegativeNormalBundleOrientation hn
          h.contMDiff (hdim j) (g j)
          ((h.isNondegenerateCriticalSubmanifold j).manifoldMorseIndex_eq_of_hasLocalSubbundleFrames
            hn _ (hV j))) then 1 else 0 := by
  have := h.preconnectedSpace j
  have : ConnectedSpace (S j) := ⟨h.nonempty j⟩
  have := (J j).locallyPathConnectedSpace_of_chartedSpace (S j)
  let _ := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
    ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ := (hV j).fiberBundle
  have := (hV j).vectorBundle
  rw [twistedBettiNumber_def, negativeNormalOrientationSystem_fin]
  exact VectorBundleOrientationCover.finrank_twistedHomology_zero_signLocalSystem _ h2

end Piece

/-! ### Dimension bounds -/

section Dimension

variable [Ring K] [Nontrivial K]

omit [SecondCountableTopology M] [∀ j, (J j).Boundaryless]

/-- **The twisted Betti numbers of a piece vanish above its dimension.** For a piece `S j` modelled
on `E' j`, compact or not, `rank Hₖ(S j; o(ν⁻ j) ⊗ K) = 0` for every `k > dim S j`. -/
theorem twistedBettiNumber_eq_zero_of_finrank_lt (j : ι) {k : ℕ}
    (hk : finrank ℝ (E' j) < k) : h.twistedBettiNumber hn hdim g hV K j k = 0 := by
  have : T2Space (S j) := (i j).isEmbedding.t2Space
  rw [twistedBettiNumber_def]
  -- Pull back the local system to the boundaryless model to use its interior charts.
  have := h.boundarylessManifold j
  let _ := BoundarylessModel.interiorChartedSpace (J j) (M := S j)
  let e := (BoundarylessModel.homeomorph (J j) (S j)).symm.toHomotopyEquiv
  refine ModuleCat.finrank_eq_zero_of_isZero (IsZero.of_iso ?_ (e.twistedHomologyIso _ k).symm)
  exact isZero_twistedHomology_of_lt (M := BoundarylessModel (J j) (S j)) _ rfl hk

end Dimension

/-! ### A single critical value -/

variable [CommRing K] [IsNoetherianRing K] [HasRankNullity.{u} K]

/-- Across a critical band, on a manifold that need not be compact, the homology is
finitely generated and its rank is the sum of the twisted Betti numbers of the pieces in the
band, shifted by their indices. Both facts come from one identification with a finite coproduct. -/
theorem finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand
    {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    Module.Finite K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) ∧
      finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
          ModuleCat K) =
        ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n},
          h.twistedBettiNumber hn hdim g hV K j (n - r j) := by
  -- Relabel the frames in the universe of the pieces for the critical-band identification.
  have hV' (j : ι) := (hV j).of_equiv (Equiv.ulift.{u}.symm : Fin (r j) ≃ ULift (Fin (r j)))
  -- The band has the homology of the finite coproduct, over the pieces in the band of index at most
  -- `n`, of their twisted homologies shifted by the index.
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand
    hn hdim g hV' K hst n
  let p (j : ι) : Prop := (∀ x, f (i j x) ∈ Ioc s t) ∧ Fintype.card (ULift (Fin (r j))) ≤ n
  have : Finite {j // p j} :=
    h.finite_subtype_of_forall_mem_Icc hst.isCompact fun _ hj x ↦ Ioc_subset_Icc_self (hj.1 x)
  have := Fintype.ofFinite {j // p j}
  let W (j : ι) : ModuleCat K :=
    twistedHomology (h.negativeNormalOrientationSystem hn hdim g hV' K j)
      (n - Fintype.card (ULift (Fin (r j))))
  -- Each summand is finitely generated: it is the twisted homology of a compact piece.
  have (j : {j // p j}) : Module.Finite K (W j) :=
    have : T2Space (S j) := (i j).isEmbedding.t2Space
    h.finite_twistedHomology_of_range_subset K hst.isCompact
      (range_subset_iff.2 fun x ↦ Ioc_subset_Icc_self (j.property.1 x)) _ _
  have := ModuleCat.finite_of_iso_sigma e
  refine ⟨this, ?_⟩
  rw [ModuleCat.finrank_eq_sum_of_iso_sigma e, ← finsum_eq_sum_of_fintype]
  refine (finsum_set_coe_eq_finsum_mem (s := {j | p j}) (f := fun j ↦ finrank K (W j))).trans
    (finsum_mem_congr (by ext j; simp [p]) fun j _ ↦ ?_)
  dsimp only [W]
  have hcard : Fintype.card (ULift.{u} (Fin (r j))) = r j := by simp
  rw [finrank_twistedHomology_negativeNormalOrientationSystem_uLift, twistedBettiNumber_def, hcard]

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
    {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n},
        h.twistedBettiNumber hn hdim g hV K j (n - r j) :=
  (h.finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand hn hdim g hV K hst n).2

variable [CompactSpace M] [Fintype ι] in
omit [SecondCountableTopology M] in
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
theorem finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber
    {a b c : ℝ} (hac : a < c) (hcb : c < b)
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) (n : ℕ) :
    finrank K ((sublevelPair f (hac.trans hcb).le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ j with (∀ s, f (i j s) = c) ∧ r j ≤ n, h.twistedBettiNumber hn hdim g hV K j (n - r j) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  refine (h.finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand hn
    hdim g hV K ⟨(isClosed_Icc.preimage h.contMDiff.continuous).isCompact, c, ⟨hac, hcb⟩, hcrit⟩
    n).trans ?_
  -- On the compact manifold the pieces in the band are those on the level `c`.
  rw [← finsum_mem_coe_finset]
  refine finsum_mem_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq,
    h.forall_mem_Ioc_iff_forall_eq ⟨hac, hcb⟩ hcrit j]

end FiniteRank

end Twisted

end TauCeti.IsMorseBottFamily
