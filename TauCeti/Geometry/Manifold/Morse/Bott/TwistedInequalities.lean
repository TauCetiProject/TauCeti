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
import TauCeti.Algebra.Category.ModuleCat.Noetherian
import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EulerCharacteristic
import TauCeti.AlgebraicTopology.Singular.Twisted.LocalHomology.Compact
import TauCeti.CategoryTheory.Abelian.SerreClass.Noetherian
import TauCeti.CategoryTheory.ObjectProperty.Extensions
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.ModelTransport.Interior
import TauCeti.Geometry.Manifold.Morse.Bott.NegativeOrientation
import TauCeti.Geometry.Manifold.Morse.CWModel
import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.Metric
import TauCeti.Geometry.Manifold.Topology

/-!
# The Morse–Bott inequalities with coefficients twisted by the negative orientation

Let `f` be a Morse–Bott function on a compact boundaryless manifold `M`, exhibited by a family
`i j : S j → M` of critical submanifolds (`TauCeti.IsMorseBottFamily`), and let `g j` be smooth
fibre metrics on their normal bundles. The negative normal spaces of `S j` relative to `g j` form a
real vector bundle `ν⁻ j` of rank `r j`, the index of the piece, with orientation local system
`o(ν⁻ j)` (`TauCeti.VectorBundleOrientationCover.signLocalSystem`). Let `K` be a commutative
noetherian ring with the rank-nullity property (`HasRankNullity`), such as a field or `ℤ`. Write
`bₙ = rank Hₙ(M; K)` and

`cₙ = ∑ⱼ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`,

the sum running over the pieces of index `r j ≤ n`. Over a field these ranks are dimensions; over
`ℤ` they are the ranks of finitely generated abelian groups, which do not see torsion. This file
proves the **Morse–Bott inequalities** for `b` and `c`: the weak inequalities `bₙ ≤ cₙ`, the strong
inequalities `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`, Euler's equality in degrees at least
`dim M`, the polynomial identity `∑ₙ cₙ tⁿ = ∑ₙ bₙ tⁿ + (1 + t) Q(t)` with `Q` having natural number
coefficients, and the lacunary principle: if no two consecutive `cₙ` are both nonzero, then
`bₙ = cₙ` for every `n`. No orientation of the negative normal bundles is assumed: the contribution
of a piece is its homology twisted by the orientation of its negative normal bundle, which is its
ordinary homology when that bundle is orientable. For instance, on the real projective plane the
function `[x : y : z] ↦ (x² + y²) / (x² + y² + z²)` has a minimum at `[0 : 0 : 1]` and a critical
circle of index `1` on which it is maximal, whose negative normal bundle is a Möbius line. Over `ℚ`
the circle contributes nothing, as its homology with coefficients in the orientation system of the
Möbius line vanishes, so `c = (1, 0, 0)` is the sequence of Betti numbers of the plane over `ℚ`; its
untwisted homology would contribute `t + t²`. Over a field of characteristic two, such as `𝔽₂`, the
twist disappears: the twisted Betti numbers are the ordinary ones
(`TauCeti.IsMorseBottFamily.twistedBettiNumber_eq_bettiNumber_of_two_eq_zero`), and the inequalities
are those of `TauCeti.Geometry.Manifold.Morse.Bott.Inequalities`.

## From pieces to bands

The definition of `twistedBettiNumber` and its invariance under changes of metric
(`twistedBettiNumber_congr_metric`) work over any ring. The hypothesis `hV` supplies local frames
of size `r j` for the negative normal spaces. Such frames exist exactly when `r j` is the Morse
index along the piece. Changing the metric gives isomorphic negative normal bundles, hence
isomorphic orientation local systems and twisted homology groups.

An orientation, simple connectivity of the piece or `2 = 0` in the ring makes the twist invisible.
Over a commutative ring a Thom class suffices. For a Morse function each piece is a point, and
the twisted counts recover the critical counts (`sum_twistedBettiNumber_eq_criticalCount`).
Over a commutative ring with `2 ≠ 0`, `twistedBettiNumber_zero` detects whether the negative
normal bundle is orientable.

More generally, take a compact band `f⁻¹[a, b]` between regular values of a Morse–Bott function.
The manifold can be noncompact and the family infinite. Use the ranks of the relative homology
of `({f ≤ b}, {f ≤ a})` for `bₙ` and count only pieces with values in `(a, b]` for `cₙ`. The latter
is a `finsum` because only finitely many pieces meet the band. For compact `M`, choosing regular
values outside the range of `f` recovers the absolute inequalities above.

We induct over the critical values as in Milnor's *Morse Theory*, §5. Across a critical band
the relative homology is a finite coproduct of the shifted twisted groups
(`nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand`).
Across a band without critical points both sides vanish. Along a triple of regular levels the
counts add, whereas the alternating sums of ranks are subadditive by the long exact sequence.
Finally `r j + dim (S j) ≤ dim M` and `twistedBettiNumber_eq_zero_of_finrank_lt` imply that
the shifted counts vanish above the dimension of `M`. This yields Euler's equality and the
polynomial identity from the strong inequalities.

For the inequalities the manifolds, pieces, model space `E` and coefficient ring share a universe.
Relabelling frames by `ULift (Fin (r j))` puts the model fibre in that universe for the band
computation, without changing the orientation local system or its homology.

## Main results

In the namespace `TauCeti.IsMorseBottFamily`, the main entry points are

* `finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand`
  for one critical value,
* `sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`
  for the strong inequalities on a compact band,
* `sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber` and
  `exists_sum_range_monomial_sum_twistedBettiNumber_eq_add_mul` for compact manifolds,
* `prop_singularHomology_sublevelPair_of_forall_prop_twistedHomology` and
  `prop_singularHomology_of_forall_prop_twistedHomology` for weak inequalities modulo a Serre
  class over any commutative ring. These can detect torsion such as `H₀(S¹; o(ν⁻)) ≅ ℤ/2` for
  the Möbius line. Taking the class of noetherian modules proves
  `finite_singularHomology_sublevelPair` over commutative noetherian rings without rank-nullity,
* the `_of_isThomClass` and `_of_orientation` theorems for untwisted counts on compact bands.
  With oriented negative bundles, even indices and vanishing odd Betti numbers in the band,
  `finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even` gives perfection.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorems 15.4 and 15.6.
* J.-P. Serre, *Groupes d'homotopie et classes de groupes abéliens*, Annals of Mathematics 58
  (1953), 258–294 (classes of abelian groups).
-/

public section

noncomputable section

open Bundle CategoryTheory Function Limits Module Set Topology
open TauCeti.VectorBundleOrientationCover TauCeti.LocalCoefficientSystem
open Polynomial (monomial)
open scoped ContDiff Manifold Polynomial

universe u v w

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

/-- The twisted Betti number is `Module.finrank` of the homology of `S j` with coefficients in
the orientation local system of `ν⁻ j`. It is zero for homology of infinite rank. -/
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
  rw [twistedBettiNumber_def, twistedBettiNumber_def]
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
  rw [twistedBettiNumber_def]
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
  rw [twistedBettiNumber_def]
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
  rw [twistedBettiNumber_def]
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
  rw [twistedBettiNumber_def]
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

/-- The index and dimension of a piece add up to at most `dim M`, so its shifted twisted
Betti numbers vanish above that bound. -/
private theorem twistedBettiNumber_sub_eq_zero_of_finrank_lt (j : ι) {n : ℕ}
    (hdimn : finrank ℝ E < n) : h.twistedBettiNumber hn hdim g hV K j (n - r j) = 0 := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  obtain ⟨x₀⟩ := h.nonempty j
  have hj' := h.isNondegenerateCriticalSubmanifold j
  have h₁ := hj'.manifoldMorseIndex_add_manifoldMorseIndex_neg_add_finrank hn x₀
  have h₂ := hj'.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _ (hV j) x₀
  exact h.twistedBettiNumber_eq_zero_of_finrank_lt hn hdim g hV K j (by omega)

end Dimension

/-! ## The twisted count on a compact band -/

section Additivity

variable [Ring K]

omit [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]

/-- The twisted count of a band is additive along `a ≤ m ≤ b`: a piece takes a single value, so a
piece with values in `(a, b]` has all its values in `(a, m]` or all of them in `(m, b]`. -/
private theorem finsum_twistedBettiNumber_add {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (n : ℕ) :
    ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n},
        h.twistedBettiNumber hn hdim g hV K j (n - r j) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a m) ∧ r j ≤ n},
          h.twistedBettiNumber hn hdim g hV K j (n - r j) +
        ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc m b) ∧ r j ≤ n},
          h.twistedBettiNumber hn hdim g hV K j (n - r j) := by
  have hfin {s t : ℝ} (hs : a ≤ s) (ht : t ≤ b) :
      {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n}.Finite :=
    (h.finite_setOf_range_subset hcompact).subset fun j hj ↦ range_subset_iff.2 fun x ↦
      ⟨hs.trans (hj.1 x).1.le, (hj.1 x).2.trans ht⟩
  have hconst (j : ι) (x x₀ : S j) : f (i j x) = f (i j x₀) :=
    h.subsingleton_image_range hn j (mem_image_of_mem f (mem_range_self x))
      (mem_image_of_mem f (mem_range_self x₀))
  rw [← finsum_mem_union ?_ (hfin le_rfl hmb) (hfin ham le_rfl)]
  · refine finsum_mem_congr (Set.ext fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩) fun _ _ ↦ rfl
    · obtain ⟨x₀⟩ := h.nonempty j
      by_cases hm : f (i j x₀) ≤ m
      · exact Or.inl ⟨fun x ↦ ⟨(hj.1 x).1, (hconst j x x₀).trans_le hm⟩, hj.2⟩
      · refine Or.inr ⟨fun x ↦ ⟨?_, (hj.1 x).2⟩, hj.2⟩
        rw [hconst j x x₀]
        exact not_le.1 hm
    · rcases hj with hj | hj
      · exact ⟨fun x ↦ Ioc_subset_Ioc_right hmb (hj.1 x), hj.2⟩
      · exact ⟨fun x ↦ Ioc_subset_Ioc_left ham (hj.1 x), hj.2⟩
  · refine Set.disjoint_left.2 fun j h₁ h₂ ↦ ?_
    obtain ⟨x₀⟩ := h.nonempty j
    exact (h₁.1 x₀).2.not_gt (h₂.1 x₀).1

end Additivity

/-! ### A single critical value -/

include h in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, (J j).Boundaryless] in
/-- A piece whose image lies in a compact set is compact, so it has finite CW type and its homology
with coefficients in a local system of finitely generated modules over a noetherian ring is
finitely generated. -/
theorem finite_twistedHomology_of_range_subset (K : Type v) [Ring K] [IsNoetherianRing K]
    {C : Set M} (hC : IsCompact C) {j : ι} (hj : range (i j) ⊆ C)
    (L : LocalCoefficientSystem.{v, u, max u w} K (TopCat.of (S j)))
    [∀ x, Module.Finite K (L.obj x)] (k : ℕ) : Module.Finite K (L.twistedHomology k) := by
  have : CompactSpace (S j) := h.compactSpace_of_range_subset hC hj
  have : T2Space (S j) := (i j).isEmbedding.t2Space
  have := h.boundarylessManifold j
  let _ := BoundarylessModel.interiorChartedSpace (J j) (M := S j)
  have := FiniteCWType.of_isManifold (BoundarylessModel (J j) (S j)) 𝓘(ℝ, E' j)
  have := (BoundarylessModel.homeomorph (J j) (S j)).finiteCWType
  exact finite_twistedHomology_of_finiteCWType (S j) L k

variable [CommRing K] [IsNoetherianRing K] [HasRankNullity.{u} K]

/-- Across a critical band, on a manifold that need not be compact, the homology is
finitely generated and its rank is the sum of the twisted Betti numbers of the pieces in the
band, shifted by their indices. Both facts come from one identification with a finite coproduct. -/
private theorem finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand
    {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    Module.Finite K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) ∧
      finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
          ModuleCat K) =
        ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n},
          h.twistedBettiNumber hn hdim g hV K j (n - r j) := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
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
  have := ModuleCat.finite_of_iso_sigma e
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

/-! ### The inequalities for a compact band -/

/-- Finiteness and the strong twisted Morse–Bott inequalities for a compact band between regular
values, by induction over its critical values: across a band without critical points both sides
vanish, across a critical band they agree, and along a triple of levels the alternating sums of
ranks are subadditive while the counts are additive. -/
private theorem finite_and_sum_range_le {a b : ℝ} (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) (n : ℕ) :
    Module.Finite K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) ∧
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
          finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) ≤
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
          ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
            h.twistedBettiNumber hn hdim g hV K j (k - r j) : ℕ) : ℤ) := by
  revert n
  refine band_induction_of_finite_image_criticalPoints (I := I)
    (P := fun s t hst ↦ ∀ n, Module.Finite K
      ((sublevelPair f hst).singularHomology (ModuleCat.of K K) n : ModuleCat K) ∧
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
          finrank K ((sublevelPair f hst).singularHomology (ModuleCat.of K K) k : ModuleCat K) ≤
        ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
          ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ k},
            h.twistedBettiNumber hn hdim g hV K j (k - r j) : ℕ) : ℤ))
    h.contMDiff.continuous hab hcompact ha hb (h.finite_image_criticalPoints_inter hn hcompact)
    ?_ ?_ ?_
  · -- Across a band without critical points there is no homology and no piece.
    intro s t hst hst' hcrit n
    have hzero (k : ℕ) := isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero h.contMDiff hst
      hst' (fun x hsx hxt hx ↦ hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) ⟨hsx, hxt⟩)
      (ModuleCat.of K K) k
    have hcount (k : ℕ) : {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ k} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun j hj ↦ ?_
      obtain ⟨x₀⟩ := h.nonempty j
      exact hcrit _ ((h.isNondegenerateCriticalSubmanifold j).mem_criticalPoints x₀)
        (Ioc_subset_Icc_self (hj.1 x₀))
    have hc (k : ℕ) : ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ k},
        h.twistedBettiNumber hn hdim g hV K j (k - r j) = 0 := by
      rw [hcount k, finsum_mem_empty]
    refine ⟨ModuleCat.finite_of_isZero (hzero n), ?_⟩
    simp only [hc, ModuleCat.finrank_eq_zero_of_isZero (hzero _), Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, le_refl]
  · -- Across a critical band the ranks are the counts.
    intro s t hst n
    refine ⟨(h.finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand hn hdim g hV K
      hst n).1, le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)⟩
    rw [(h.finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand hn hdim g hV K
      hst k).2]
  · -- Along a triple of levels the alternating sums are subadditive and the counts additive.
    intro s m t hsm hmt hst h₁ h₂ n
    refine (finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add
      (ModuleCat.of K K) hsm hmt h₁ h₂ n).imp_right (·.trans_eq ?_)
    simp only [h.finsum_twistedBettiNumber_add hn hdim g hV K hsm hmt hst, Nat.cast_add]

section CompactBand

variable {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)
include hcompact ha hb

/-- **The strong twisted Morse–Bott inequalities for a compact band.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold `M`, not necessarily
compact, let `g j` be smooth fibre metrics on the normal bundles of the pieces, and let the negative
normal spaces relative to `g j` have local frames of size `r j`, so that they form the negative
normal bundle `ν⁻ j` of rank `r j`. Let `K` be a commutative noetherian ring with the rank-nullity
property (`HasRankNullity`), such as a field or `ℤ`, and let `a ≤ b` be regular values of `f` with
compact band `f⁻¹[a, b]`. Write `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the finitely many pieces with
values in `(a, b]` and `r j ≤ k`, where `o(ν⁻ j)` is the orientation local system of `ν⁻ j`. Then
`bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) ≤
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          h.twistedBettiNumber hn hdim g hV K j (k - r j) : ℕ) : ℤ) :=
  (h.finite_and_sum_range_le hn hdim g hV K hab hcompact ha hb n).2

/-- **The weak twisted Morse–Bott inequalities for a compact band.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`,
`rank Hₙ({f ≤ b}, {f ≤ a}; K) ≤ ∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the
pieces with values in `(a, b]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) ≤
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n},
        h.twistedBettiNumber hn hdim g hV K j (n - r j) :=
  le_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb) n

/-- **Euler's equality for a compact band of a Morse–Bott function, with twisted coefficients.**
Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`,
for every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ (-1)ᵏ bₖ = ∑ₖ₌₀ⁿ (-1)ᵏ cₖ`, where
`bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and `cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces
with values in `(a, b]` and `r j ≤ k`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber
    {n : ℕ} (hdimn : finrank ℝ E ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          h.twistedBettiNumber hn hdim g hV K j (k - r j) : ℕ) : ℤ) :=
  sum_range_neg_one_pow_mul_eq_of_le_succ (fun m _ ↦
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb m)
    ((finsum_mem_of_eqOn_zero fun j _ ↦
      h.twistedBettiNumber_sub_eq_zero_of_finrank_lt hn hdim g hV K j
        (Nat.lt_succ_of_le hdimn)).trans_le (Nat.zero_le _))

/-- **The twisted Morse–Bott polynomial identity for a compact band.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`,
for every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ cₖ tᵏ = ∑ₖ₌₀ⁿ bₖ tᵏ + (1 + t) Q(t)` for a
polynomial `Q` with natural number coefficients, where `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with values in `(a, b]` and
`r j ≤ k`. -/
theorem exists_sum_range_monomial_finsum_twistedBettiNumber_eq_sublevelPair_add_mul {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∃ Q : ℕ[X], ∑ k ∈ Finset.range (n + 1),
        monomial k (∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          h.twistedBettiNumber hn hdim g hV K j (k - r j)) =
      ∑ k ∈ Finset.range (n + 1), monomial k
          (finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K)) +
        (1 + Polynomial.X) * Q := by
  obtain ⟨Q, hQ, -⟩ := exists_sum_range_monomial_eq_add_mul (fun m _ ↦
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb m)
    (h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb hdimn)
  exact ⟨Q, hQ⟩

/-- **The lacunary principle for a compact band of a Morse–Bott function, with twisted
coefficients.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`,
write `cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with values in `(a, b]` and
`r j ≤ k`. If of any two consecutive counts `cₖ` and `cₖ₊₁` one vanishes, then
`rank Hₙ({f ≤ b}, {f ≤ a}; K) = cₙ` for every `n`. -/
theorem
    finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_forall_eq_zero_or_eq_zero
    (hlac : ∀ k, ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
        h.twistedBettiNumber hn hdim g hV K j (k - r j) = 0 ∨
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k + 1},
        h.twistedBettiNumber hn hdim g hV K j (k + 1 - r j) = 0) (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n},
        h.twistedBettiNumber hn hdim g hV K j (n - r j) :=
  congrFun (eq_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb) hlac) n

end CompactBand

/-! ### The inequalities for a compact manifold -/

variable [CompactSpace M] [Fintype ι]

omit [SecondCountableTopology M]

/-- **The strong Morse–Bott inequalities with twisted coefficients.** Let `f` be a Morse–Bott
function on a compact boundaryless manifold with negative normal bundles `ν⁻ j` of ranks `r j`.
Let `K` be a commutative noetherian ring with the rank-nullity property, such as `ℚ` or `ℤ`.
Write `bₖ = bₖ(M; K)` and `cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over pieces of index
`r j ≤ k`. Thus `cₖ` is the coefficient of `tᵏ` in the twisted Morse–Bott polynomial
`∑ⱼ t^{r j} P_{S j; o(ν⁻ j)}(t)`. Then
`bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * bettiNumber K M k ≤
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        ((∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p) : ℕ) : ℤ) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- Pass to a compact band containing all of M and every critical piece.
  obtain ⟨a, b, hab, hcompact, ha, hb, hf⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) h.contMDiff.continuous
  have hf' (x : M) : f x ∈ Ioc a b := Ioo_subset_Ioc_self (hf x)
  have hbetti (k : ℕ) : bettiNumber K M k =
      finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) := by
    rw [bettiNumber_def]
    exact (singularHomologyIsoSublevelPair hab (fun x ↦ (hf' x).1) (fun x ↦ (hf' x).2)
      (ModuleCat.of K K) k).toLinearEquiv.finrank_eq
  have hcount (k : ℕ) : ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          h.twistedBettiNumber hn hdim g hV K j (k - r j) =
      ∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p) := by
    rw [← finsum_mem_coe_finset]
    refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [hf']
  simpa only [hbetti, hcount] using
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb n

/-- **The weak Morse–Bott inequalities with twisted coefficients.** Let the family `i j : S j → M`
exhibit `f` as a Morse–Bott function on a compact boundaryless manifold, let `g j` be smooth fibre
metrics on the normal bundles of the pieces, and let the negative normal spaces relative to `g j`
have local frames of size `r j`, so that they form the negative normal bundle `ν⁻ j` of rank `r j`.
Let `K` be a commutative noetherian ring with the rank-nullity property, such as `ℚ` or `ℤ`. Then
`bₙ(M; K) ≤ ∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the pieces with `r j ≤ n`,
where `o(ν⁻ j)` is the orientation local system of `ν⁻ j`. -/
theorem bettiNumber_le_sum_twistedBettiNumber (n : ℕ) :
    bettiNumber K M n ≤ ∑ p with r p ≤ n, h.twistedBettiNumber hn hdim g hV K p (n - r p) :=
  le_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber hn hdim g hV K) n

/-- **Euler's equality for a Morse–Bott function with twisted coefficients.** Under the hypotheses
of `TauCeti.IsMorseBottFamily.bettiNumber_le_sum_twistedBettiNumber`, for every `n` at least the
dimension of `M`, `∑ₖ₌₀ⁿ (-1)ᵏ bₖ = ∑ₖ₌₀ⁿ (-1)ᵏ cₖ`, where
`cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with `r j ≤ k`. -/
theorem sum_range_neg_one_pow_mul_bettiNumber_eq_sum_twistedBettiNumber {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * bettiNumber K M k =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p) : ℕ) : ℤ) :=
  sum_range_neg_one_pow_mul_eq_of_le_succ
    (fun m _ ↦ h.sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber hn hdim g hV K m)
    ((Finset.sum_eq_zero fun j _ ↦
      h.twistedBettiNumber_sub_eq_zero_of_finrank_lt hn hdim g hV K j
        (Nat.lt_succ_of_le hdimn)).trans_le (Nat.zero_le _))

/-- **The Morse–Bott polynomial identity with twisted coefficients.** Under the hypotheses of
`TauCeti.IsMorseBottFamily.bettiNumber_le_sum_twistedBettiNumber`, for every `n` at least the
dimension of `M`, `∑ₖ₌₀ⁿ cₖ tᵏ = ∑ₖ₌₀ⁿ bₖ tᵏ + (1 + t) Q(t)` for a polynomial `Q` with natural
number coefficients, where `cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with
`r j ≤ k`: the twisted Morse–Bott polynomial `∑ⱼ t^{r j} P_{S j; o(ν⁻ j)}(t)` exceeds the Poincaré
polynomial of `M` by `(1 + t) Q(t)`. -/
theorem exists_sum_range_monomial_sum_twistedBettiNumber_eq_add_mul {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∃ Q : ℕ[X], ∑ k ∈ Finset.range (n + 1),
        monomial k (∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p)) =
      ∑ k ∈ Finset.range (n + 1), monomial k (bettiNumber K M k) + (1 + Polynomial.X) * Q := by
  obtain ⟨Q, hQ, -⟩ := exists_sum_range_monomial_eq_add_mul
    (fun m _ ↦ h.sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber hn hdim g hV K m)
    (h.sum_range_neg_one_pow_mul_bettiNumber_eq_sum_twistedBettiNumber hn hdim g hV K hdimn)
  exact ⟨Q, hQ⟩

/-- **The lacunary principle for a Morse–Bott function with twisted coefficients.** Under the
hypotheses of `TauCeti.IsMorseBottFamily.bettiNumber_le_sum_twistedBettiNumber`, write
`cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with `r j ≤ k`. If of any two
consecutive counts `cₖ` and `cₖ₊₁` one vanishes, then `bₙ(M; K) = cₙ` for every `n`: the
Morse–Bott function is perfect over `K`. -/
theorem bettiNumber_eq_sum_twistedBettiNumber_of_forall_eq_zero_or_eq_zero
    (hlac : ∀ k, ∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p) = 0 ∨
      ∑ p with r p ≤ k + 1, h.twistedBettiNumber hn hdim g hV K p (k + 1 - r p) = 0) (n : ℕ) :
    bettiNumber K M n = ∑ p with r p ≤ n, h.twistedBettiNumber hn hdim g hV K p (n - r p) :=
  congrFun (eq_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber hn hdim g hV K) hlac) n

end FiniteRank

/-! ## The weak inequalities modulo a Serre class -/

section SerreClass

variable {κ : ι → Type u} [∀ j, Fintype (κ j)]
  (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, HasLocalSubbundleFrames (P j) (κ j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
  (K : Type u) [CommRing K]

/-- **The weak Morse–Bott inequalities over any commutative ring modulo a Serre class,
for a compact band.**
Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a Hausdorff second-countable
boundaryless manifold `M`, not necessarily compact, with pieces modelled on boundaryless models, let
`g j` be smooth fibre metrics on the normal bundles of the pieces, and let the negative normal
spaces relative to `g j` have continuous local frames indexed by a finite type `κ j`, so that they
form the negative normal bundle `ν⁻ j` of rank `|κ j|`, the index of the piece. Let `K` be a
commutative ring, for instance `ℤ`, let `Q` be a Serre class of `K`-modules, for instance the zero
modules, and let `a ≤ b` be regular values of `f` with compact band `f⁻¹[a, b]`. If every twisted
homology group `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` of a piece with values in `(a, b]` and of index at
most `n` lies in `Q`, then so does `Hₙ({f ≤ b}, {f ≤ a}; K)`. No orientation of the bundles `ν⁻ j`
is assumed.

This is the counterpart for Serre classes of the weak inequality between ranks for a compact band
(`TauCeti.IsMorseBottFamily.finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`).
-/
theorem prop_singularHomology_sublevelPair_of_forall_prop_twistedHomology
    (Q : ObjectProperty (ModuleCat.{u} K)) [Q.IsSerreClass] {a b : ℝ} (hab : a ≤ b)
    (hcompact : IsCompact (f ⁻¹' Icc a b)) (ha : IsRegularValue I 𝓘(ℝ) f a)
    (hb : IsRegularValue I 𝓘(ℝ) f b) (n : ℕ)
    (hQ : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j, (∀ x, f (i j x) ∈ Ioc a b) → Fintype.card (κ j) ≤ n →
        Q (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j)))) :
    Q ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n) := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  let _ : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
      fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric s) :=
    fun j ↦ subbundleTopology (P j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
  let _ : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
      (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
    fun j ↦ (hV j).fiberBundle
  have : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
      (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric s :=
    fun j ↦ (hV j).vectorBundle
  -- Induct over the critical values of the band. The hypothesis on the pieces in `(s, t]` is part
  -- of the property of the band `f⁻¹[s, t]`.
  revert hQ
  refine band_induction_of_finite_image_criticalPoints (I := I)
    (P := fun s t hst ↦ (∀ j, (∀ x, f (i j x) ∈ Ioc s t) → Fintype.card (κ j) ≤ n →
        Q (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j)))) →
      Q ((sublevelPair f hst).singularHomology (ModuleCat.of K K) n))
    h.contMDiff.continuous hab hcompact ha hb (h.finite_image_criticalPoints_inter hn hcompact)
    ?_ ?_ ?_
  · -- Across a band without critical points there is no homology.
    intro s t hst hst' hcrit _
    exact Q.prop_of_isZero (isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero h.contMDiff hst
      hst' (fun x hsx hxt hx ↦ hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) ⟨hsx, hxt⟩)
      (ModuleCat.of K K) n)
  · -- Across a critical band the homology is the coproduct of the twisted homologies of the pieces
    -- in the band, each of which lies in `Q`.
    intro s t hst hQ
    obtain ⟨e⟩ :=
      h.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand hn hdim
        g hV K hst n
    have : Finite {j // (∀ x, f (i j x) ∈ Ioc s t) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc hst.isCompact fun _ hj x ↦ Ioc_subset_Icc_self (hj.1 x)
    exact Q.prop_of_iso e.symm (Q.prop_coproduct fun j ↦ hQ j.val j.property.1 j.property.2)
  · -- Along a triple of levels the long exact sequence passes `Q` on.
    intro s m t hsm hmt _ h₁ h₂ hQ
    exact (TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f hsm)
      (sublevel_mono f hmt)).prop_singularHomology_totalPair _ Q n
      (h₁ fun j hj ↦ hQ j fun x ↦ Ioc_subset_Ioc_right hmt (hj x))
      (h₂ fun j hj ↦ hQ j fun x ↦ Ioc_subset_Ioc_left hsm (hj x))

omit [SecondCountableTopology M] in
/-- **The weak Morse–Bott inequalities over any commutative ring, modulo a Serre class.**
Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a compact boundaryless manifold, with
pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the normal bundles of
the pieces, and let the negative normal spaces relative to `g j` have continuous local frames
indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of rank `|κ j|`,
the index of the piece. Let `K` be a commutative ring, for instance `ℤ`, and let `Q` be a Serre
class of `K`-modules, for instance the zero modules. If every twisted homology group
`H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` of a piece of index at most `n` lies in `Q`, then so does
`Hₙ(M; K)`. No orientation of the bundles `ν⁻ j` is assumed.

This is the counterpart for Serre classes of the weak inequality `bₙ ≤ cₙ` between ranks
(`TauCeti.IsMorseBottFamily.bettiNumber_le_sum_twistedBettiNumber`). Over `ℤ` the twisted groups
can be nonzero torsion groups, such as `H₀(S¹; o(ν⁻)) ≅ ℤ/2` for a critical circle with Möbius
negative normal line, which the twisted Betti numbers, being ranks, do not see. -/
theorem prop_singularHomology_of_forall_prop_twistedHomology [CompactSpace M]
    (Q : ObjectProperty (ModuleCat.{u} K)) [Q.IsSerreClass] (n : ℕ)
    (hQ : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
          fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) :=
        fun j ↦ subbundleTopology (P j)
          ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric)
      letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).fiberBundle
      haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
          (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s :=
        fun j ↦ (hV j).vectorBundle
      ∀ j, Fintype.card (κ j) ≤ n → Q (twistedHomology (signLocalSystem (κ j → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) K
        ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
        (n - Fintype.card (κ j)))) :
    Q (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) n).obj
      (ModuleCat.of K K)).obj (TopCat.of M)) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  -- Take regular values `a < f < b`: the band `f⁻¹[a, b]` is all of `M`, its sublevel pair is
  -- `(M, ∅)`, and every piece has values in `(a, b]`.
  obtain ⟨a, b, hab, hcompact, ha, hb, hf⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) h.contMDiff.continuous
  exact Q.prop_of_iso
    (singularHomologyIsoSublevelPair hab (fun x ↦ (hf x).1) (fun x ↦ (hf x).2.le) _ n).symm
    (h.prop_singularHomology_sublevelPair_of_forall_prop_twistedHomology hn hdim g hV K Q hab
      hcompact ha hb n fun j _ ↦ hQ j)

end SerreClass

end Twisted

include h in
omit [∀ j, FiniteDimensional ℝ (E' j)] in
/-- **The homology of a compact band of a Morse–Bott function is finitely generated.**
For a commutative noetherian ring `K` and regular values `a ≤ b` with compact band
`f⁻¹[a, b]`, the relative homology `Hₙ({f ≤ b}, {f ≤ a}; K)` is finitely generated.
This follows from the Serre class of noetherian modules, without any rank assumption. -/
theorem finite_singularHomology_sublevelPair (K : Type u) [CommRing K] [IsNoetherianRing K]
    {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) (n : ℕ) :
    Module.Finite K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have (j : ι) : FiniteDimensional ℝ (E' j) :=
    finiteDimensional_of_injective_mfderiv ((i j).isImmersion.mfderiv_injective hn
      (h.nonempty j).some)
  have hdim (j : ι) := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := finrank ℝ E - finrank ℝ (E' j))
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  have (j : ι) : LocallyCompactSpace (S j) := Manifold.locallyCompact_of_finiteDimensional (J j)
  have (j : ι) : SecondCountableTopology (S j) :=
    (i j).isEmbedding.isInducing.secondCountableTopology
  let g (j : ι) := ((i j).nonempty_contMDiffRiemannianMetric_normalSpace hn (hdim j)).some
  -- Choose frames in the universe of the Serre class theorem.
  have hV (j : ι) :=
    ((h.isNondegenerateCriticalSubmanifold j).hasLocalSubbundleFrames_negativeNormalSpace hn
      h.contMDiff (hdim j) (g j) (h.manifoldMorseIndex_eq_index hn j)).of_equiv
        (Equiv.ulift.{u}.symm : Fin (h.index j) ≃ ULift (Fin (h.index j)))
  have hfinite (X : ModuleCat.{u} K) : isNoetherianObject X ↔ Module.Finite K X :=
    (isNoetherianObject.is_iff X).symm.trans <| (ModuleCat.isNoetherianObject_iff X).trans
      ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩
  refine (hfinite _).1 (h.prop_singularHomology_sublevelPair_of_forall_prop_twistedHomology
    hn hdim g hV K isNoetherianObject hab hcompact ha hb n fun j hj _ ↦ (hfinite _).2 ?_)
  exact h.finite_twistedHomology_of_range_subset K hcompact
    (range_subset_iff.2 fun x ↦ Ioc_subset_Icc_self (hj x)) _ _

/-! ## The inequalities for a compact band with untwisted coefficients -/

section Untwisted

variable (K : Type u) [CommRing K] [IsNoetherianRing K] [HasRankNullity.{u} K] {r : ι → ℕ}
  {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)

/-! ### Negative normal bundles with Thom classes -/

section ThomClass

variable (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (hK : ∀ j, letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ (g : ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
      (hV : HasLocalSubbundleFrames (P j) (Fin (r j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)),
      letI := subbundleTopology (P j) (F' := Fin (r j) → ℝ)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn g.toRiemannianMetric)
      letI := hV.fiberBundle
      ∃ u, IsThomClass (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (Fin (r j) → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          g.toRiemannianMetric s) u)

include hK

omit [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless] [IsNoetherianRing K]
  [HasRankNullity.{u} K] in
/-- When the negative normal bundles have Thom classes with coefficients in `K`, relative to the
fibre metrics given by `hK`, the twisted Betti numbers of the pieces are their Betti numbers. -/
private theorem exists_twistedBettiNumber_eq_bettiNumber :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ (g : ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
      (hV : ∀ j, HasLocalSubbundleFrames (P j) (Fin (r j))
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)),
      ∀ j k, h.twistedBettiNumber hn hdim g hV K j k = bettiNumber K (S j) k := by
  let _ (j : ι) := (i j).normalSpaceFiberBundle hn (hdim j)
  let _ (j : ι) := (i j).normalSpaceVectorBundle hn (hdim j)
  choose g hV u hu using hK
  exact ⟨g, hV, fun j ↦ h.twistedBettiNumber_eq_bettiNumber_of_isThomClass hn hdim g hV K j
    ⟨u j, hu j⟩⟩

/-- **The homology of a critical band of a Morse–Bott function whose negative normal bundles have
Thom classes.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a
boundaryless manifold `M`, not necessarily compact, and let `K` be a commutative noetherian ring
with the rank-nullity property, such as a field or `ℤ`. Suppose that for each piece `S j` the
negative normal bundle, relative to some smooth fibre metric, has rank `r j` and a Thom class with
coefficients in `K`. Let `f⁻¹[s, t]` be a critical band of `f` (`TauCeti.IsCriticalBand`). Then
`rank Hₙ({f ≤ t}, {f ≤ s}; K) = ∑ b_{n - r j}(S j; K)`, the sum running over the finitely many
pieces with values in `(s, t]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass_of_isCriticalBand
    {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand hn hdim
      g hV K hst n

include hcompact ha hb

/-- **The strong Morse–Bott inequalities for a compact band, with negative normal bundles having
Thom classes.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a
boundaryless manifold `M`, not necessarily compact, and let `K` be a commutative noetherian ring
with the rank-nullity property, such as a field or `ℤ`. Suppose that for each piece `S j` the
negative normal bundle, relative to some smooth fibre metric, has rank `r j` and a Thom class with
coefficients in `K`, as it does when it is oriented. Let `a ≤ b` be regular values of `f` with
compact band `f⁻¹[a, b]`. Write `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ b_{k - r j}(S j; K)`, the sum running over the finitely many pieces with values in `(a, b]`
and `r j ≤ k`. Then `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) ≤
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb n

/-- **The weak Morse–Bott inequalities for a compact band, with negative normal bundles having Thom
classes.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`,
`rank Hₙ({f ≤ b}, {f ≤ a}; K) ≤ ∑ b_{n - r j}(S j; K)`, the sum running over the pieces with values
in `(a, b]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) ≤
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) :=
  le_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn
      K hab hcompact ha hb hdim hK) n

/-- **Euler's equality for a compact band of a Morse–Bott function whose negative normal bundles
have Thom classes.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ (-1)ᵏ bₖ = ∑ₖ₌₀ⁿ (-1)ᵏ cₖ`, where
`bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and `cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in
`(a, b]` and `r j ≤ k`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass
    {n : ℕ} (hdimn : finrank ℝ E ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb hdimn

/-- **The Morse–Bott polynomial identity for a compact band, with negative normal bundles having
Thom classes.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ cₖ tᵏ = ∑ₖ₌₀ⁿ bₖ tᵏ + (1 + t) Q(t)` for a
polynomial `Q` with natural number coefficients, where `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in `(a, b]` and `r j ≤ k`. -/
theorem exists_sum_range_monomial_finsum_eq_sublevelPair_add_mul_of_isThomClass {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∃ Q : ℕ[X], ∑ k ∈ Finset.range (n + 1),
        monomial k (∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j)) =
      ∑ k ∈ Finset.range (n + 1), monomial k
          (finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K)) +
        (1 + Polynomial.X) * Q := by
  obtain ⟨g, hV, hbetti⟩ := h.exists_twistedBettiNumber_eq_bettiNumber hn K hdim hK
  simpa only [hbetti] using
    h.exists_sum_range_monomial_finsum_twistedBettiNumber_eq_sublevelPair_add_mul hn hdim g hV K
      hab hcompact ha hb hdimn

end ThomClass

/-! ### Oriented negative normal bundles -/

section Orientation

variable (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
  (o : ∀ j, (h.isNondegenerateCriticalSubmanifold j).NegativeNormalBundleOrientation hn
    h.contMDiff (hdim j) (g j) (hr j))

include o

/-- **The homology of a critical band of a Morse–Bott function with oriented negative normal
bundles.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless
manifold `M`, not necessarily compact, the piece `S j` having index `r j`, let `g j` be smooth fibre
metrics on the normal bundles of the pieces, and suppose that the negative normal bundle of every
piece relative to `g j` is oriented. Let `K` be a commutative noetherian ring with the rank-nullity
property, such as `ℚ` or `ℤ`, and `f⁻¹[s, t]` a critical band of `f` (`TauCeti.IsCriticalBand`).
Then `rank Hₙ({f ≤ t}, {f ≤ s}; K) = ∑ b_{n - r j}(S j; K)`, the sum running over the finitely many
pieces with values in `(s, t]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_isCriticalBand
    {s t : ℝ} (hst : IsCriticalBand I f s t) (n : ℕ) :
    finrank K ((sublevelPair f hst.lt.le).singularHomology (ModuleCat.of K K) n :
        ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc s t) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) :=
  h.finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass_of_isCriticalBand hn K hdim
    (h.exists_isThomClass_of_orientation hn K hdim g hr o) hst n

include hcompact ha hb

/-- **The strong Morse–Bott inequalities for a compact band with oriented negative normal bundles.**
Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold `M`,
not necessarily compact, the piece `S j` having index `r j`, let `g j` be smooth fibre metrics on
the normal bundles of the pieces, and suppose that the negative normal bundle of every piece
relative to `g j` is oriented. Let `K` be a commutative noetherian ring with the rank-nullity
property, such as `ℚ` or `ℤ`, and let `a ≤ b` be regular values of `f` with compact band
`f⁻¹[a, b]`. Write `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and `cₖ = ∑ b_{k - r j}(S j; K)`, the sum
running over the finitely many pieces with values in `(a, b]` and `r j ≤ k`. Then
`bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation
    (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) ≤
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) :=
  h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn K
    hab hcompact ha hb hdim (h.exists_isThomClass_of_orientation hn K hdim g hr o) n

/-- **The weak Morse–Bott inequalities for a compact band with oriented negative normal bundles.**
Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation`,
`rank Hₙ({f ≤ b}, {f ≤ a}; K) ≤ ∑ b_{n - r j}(S j; K)`, the sum running over the pieces with values
in `(a, b]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_le_finsum_of_orientation (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) ≤
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) :=
  h.finrank_singularHomology_sublevelPair_le_finsum_of_isThomClass hn K hab hcompact ha hb hdim
    (h.exists_isThomClass_of_orientation hn K hdim g hr o) n

/-- **Euler's equality for a compact band of a Morse–Bott function with oriented negative normal
bundles.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ (-1)ᵏ bₖ = ∑ₖ₌₀ⁿ (-1)ᵏ cₖ`, where
`bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and `cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in
`(a, b]` and `r j ≤ k`. -/
theorem sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_of_orientation
    {n : ℕ} (hdimn : finrank ℝ E ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K) =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j) : ℕ) : ℤ) :=
  h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_of_isThomClass hn K
    hab hcompact ha hb hdim (h.exists_isThomClass_of_orientation hn K hdim g hr o) hdimn

/-- **The Morse–Bott polynomial identity for a compact band with oriented negative normal
bundles.** Under the hypotheses of
`sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation`, for
every `n` at least the dimension of `M`, `∑ₖ₌₀ⁿ cₖ tᵏ = ∑ₖ₌₀ⁿ bₖ tᵏ + (1 + t) Q(t)` for a
polynomial `Q` with natural number coefficients, where `bₖ = rank Hₖ({f ≤ b}, {f ≤ a}; K)` and
`cₖ = ∑ b_{k - r j}(S j; K)` over the pieces with values in `(a, b]` and `r j ≤ k`. -/
theorem exists_sum_range_monomial_finsum_eq_sublevelPair_add_mul_of_orientation {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∃ Q : ℕ[X], ∑ k ∈ Finset.range (n + 1),
        monomial k (∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          bettiNumber K (S j) (k - r j)) =
      ∑ k ∈ Finset.range (n + 1), monomial k
          (finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K)) +
        (1 + Polynomial.X) * Q :=
  h.exists_sum_range_monomial_finsum_eq_sublevelPair_add_mul_of_isThomClass hn K hab hcompact ha hb
    hdim (h.exists_isThomClass_of_orientation hn K hdim g hr o) hdimn

section Even

variable (heven : ∀ j, (∀ x, f (i j x) ∈ Ioc a b) → Even (r j))
  (hodd : ∀ j, (∀ x, f (i j x) ∈ Ioc a b) → ∀ m, Odd m → bettiNumber K (S j) m = 0)

include heven hodd

/-- **A Morse–Bott function with oriented negative normal bundles and pieces of even index is
perfect on a compact band.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on
a boundaryless manifold `M`, not necessarily compact. Let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and suppose that the negative normal bundle of every piece relative
to `g j` is oriented. Let `K` be a commutative noetherian ring with the rank-nullity property, such
as `ℚ` or `ℤ`, and let `a ≤ b` be regular values of `f` with compact band `f⁻¹[a, b]`. If each piece
with value in `(a, b]` has even index `r j` and vanishing odd Betti numbers over `K`, then
`rank Hₙ({f ≤ b}, {f ≤ a}; K) = ∑ b_{n - r j}(S j; K)`, the sum running over the pieces with values
in `(a, b]` and `r j ≤ n`. -/
theorem finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even (n : ℕ) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n}, bettiNumber K (S j) (n - r j) := by
  refine congrFun (eq_of_forall_sum_range_neg_one_pow_mul_le
    (h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_of_orientation hn
      K hab hcompact ha hb hdim g hr o) fun k ↦ ?_) n
  rcases k.even_or_odd with hk | hk
  · exact .inr (finsum_bettiNumber_eq_zero_of_odd K heven hodd hk.add_one)
  · exact .inl (finsum_bettiNumber_eq_zero_of_odd K heven hodd hk)

/-- **Odd relative Betti numbers of a compact band vanish for oriented negative normal bundles and
pieces of even index.** Under the hypotheses of
`finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even`,
`rank Hₙ({f ≤ b}, {f ≤ a}; K) = 0` for every odd `n`. -/
theorem finrank_singularHomology_sublevelPair_eq_zero_of_odd_of_orientation_of_even {n : ℕ}
    (hn' : Odd n) :
    finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) = 0 := by
  rw [h.finrank_singularHomology_sublevelPair_eq_finsum_of_orientation_of_even hn K hab hcompact ha
    hb hdim g hr o heven hodd n, finsum_bettiNumber_eq_zero_of_odd K heven hodd hn']

end Even

end Orientation

end Untwisted

end TauCeti.IsMorseBottFamily
