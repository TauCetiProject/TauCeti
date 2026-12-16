/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.TwistedBettiNumber
import TauCeti.CategoryTheory.ObjectProperty.Extensions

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

the sum running over the pieces of index `r j ≤ n`, where the summands are the twisted Betti
numbers of `TauCeti.Geometry.Manifold.Morse.Bott.TwistedBettiNumber`. Over a field these ranks are
dimensions; over `ℤ` they are the ranks of finitely generated abelian groups, which do not see
torsion. This file proves the **Morse–Bott inequalities** for `b` and `c`: the weak inequalities
`bₙ ≤ cₙ`, the strong inequalities `bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`, Euler's equality in
degrees at least `dim M`, the polynomial identity `∑ₙ cₙ tⁿ = ∑ₙ bₙ tⁿ + (1 + t) Q(t)` with `Q`
having natural number coefficients, and the lacunary principle: if no two consecutive `cₙ` are both
nonzero, then `bₙ = cₙ` for every `n`. No orientation of the negative normal bundles is assumed: the
contribution of a piece is its homology twisted by the orientation of its negative normal bundle,
which is its ordinary homology when that bundle is orientable. For instance, on the real projective
plane the function `[x : y : z] ↦ (x² + y²) / (x² + y² + z²)` has a minimum at `[0 : 0 : 1]` and a
critical circle of index `1` on which it is maximal, whose negative normal bundle is a Möbius line.
Over `ℚ` the circle contributes nothing, as its homology with coefficients in the orientation
system of the Möbius line vanishes, so `c = (1, 0, 0)` is the sequence of Betti numbers of the
plane over `ℚ`; its untwisted homology would contribute `t + t²`. Over a field of characteristic
two, such as `𝔽₂`, the twist disappears: the twisted Betti numbers are the ordinary ones
(`TauCeti.IsMorseBottFamily.twistedBettiNumber_eq_bettiNumber_of_two_eq_zero`), and the inequalities
are those of `TauCeti.Geometry.Manifold.Morse.Bott.Inequalities`. Likewise with oriented negative
normal bundles `cₙ` is the Morse–Bott count
(`TauCeti.IsMorseBottFamily.sum_twistedBettiNumber_eq_morseBottCount_of_orientation`), and the
inequalities here are those of `TauCeti.Geometry.Manifold.Morse.Bott.Inequalities` for oriented
negative normal bundles; for a Morse function they are the Morse inequalities
(`TauCeti.IsMorseBottFamily.sum_twistedBettiNumber_eq_criticalCount`).

The inequalities for the compact manifold `M` are those of the compact band below for regular values
`a < f < b` outside the range of `f` (`TauCeti.exists_isRegularValue_forall_mem_Ioo`): the band is
all of `M`, its sublevel pair `(M, ∅)` has the homology of `M`, and it contains every piece.

The same inequalities hold for a compact band of a Morse–Bott function on a manifold `M` that need
not be compact, with a family of pieces that may be infinite. Let `a ≤ b` be regular values of `f`
with compact band `f⁻¹[a, b]`, write `bₙ = rank Hₙ({f ≤ b}, {f ≤ a}; K)`, which is finite, and let
`cₙ` be the sum of `rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the finitely many pieces with values in
`(a, b]` and `r j ≤ n`, written as a `finsum`. Then the weak and strong inequalities, Euler's
equality in degrees at least `dim M`, the polynomial identity and the lacunary principle hold for
`b` and `c`. The proof is an induction over the finitely many critical values in the band
(`TauCeti.band_induction_of_finite_image_criticalPoints`). Across a critical band the rank of
the homology is the count (in the namespace `TauCeti.IsMorseBottFamily`,
`finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_isCriticalBand`),
across a band without critical points both vanish, and along a triple of levels the alternating
sums of ranks of homology are subadditive while the counts are additive
(`TauCeti.finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add`).
This is Milnor's induction over the critical values of a band (Morse Theory, §5), in the form
Bott uses for Morse–Bott functions. Above the dimension of `M` the counts vanish: a piece of index
`r j` and dimension `d` has `r j + d ≤ dim M`, and its twisted homology vanishes above `d`
(`TauCeti.IsMorseBottFamily.twistedBettiNumber_eq_zero_of_finrank_lt`).

Over any commutative ring `K`, `ℤ` included, the weak inequalities hold modulo a Serre class `Q`
of `K`-modules: if every twisted group `H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` of a piece of index at most
`n` lies in `Q`, then so does `Hₙ(M; K)`
(`TauCeti.IsMorseBottFamily.prop_singularHomology_of_forall_prop_twistedHomology`). The same holds
for a compact band `f⁻¹[a, b]` between regular values on a manifold that need not be compact: if
every twisted group `H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` of a piece with values in `(a, b]` and of index
at most `n` lies in `Q`, then so does `Hₙ({f ≤ b}, {f ≤ a}; K)`
(`TauCeti.IsMorseBottFamily.prop_singularHomology_sublevelPair_of_forall_prop_twistedHomology`), and
the statement for compact `M` is the case of a band containing all of `M`. The proof is the same
induction over the critical values of the band: a critical band has the homology of the finite
coproduct of these groups over the pieces in it, and a Serre class passes along the long exact
sequence of a triple of levels (`TauCeti.TopTriple.prop_singularHomology_totalPair`). For the zero
modules this is a vanishing criterion for `Hₙ(M; K)`, proved directly in
`TauCeti.Geometry.Manifold.Morse.Bott.Vanishing`
(`TauCeti.IsMorseBottFamily.isZero_singularHomology_of_forall_isZero_twistedHomology`). Over `ℤ`
it sees the torsion of the twisted groups, which the Betti numbers over a field of characteristic
zero miss.

The versions of the band inequalities with the untwisted counts `cₙ = ∑ b_{n - r j}(S j; K)`, when
the negative normal bundles have Thom classes over `K` or are oriented, are in
`TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities.Untwisted`.

## Main results

In the namespace `TauCeti.IsMorseBottFamily`:

* `bettiNumber_le_sum_twistedBettiNumber`,
  `sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber`,
  `sum_range_neg_one_pow_mul_bettiNumber_eq_sum_twistedBettiNumber` and
  `exists_sum_range_monomial_sum_twistedBettiNumber_eq_add_mul`: the weak and strong
  Morse–Bott inequalities, Euler's equality and the Morse–Bott polynomial identity with
  coefficients twisted by the orientation local systems of the negative normal bundles, over every
  commutative noetherian ring with the rank-nullity property, such as a field or `ℤ`.
* `bettiNumber_eq_sum_twistedBettiNumber_of_forall_eq_zero_or_eq_zero`: the lacunary principle
  with twisted coefficients.
* `prop_singularHomology_sublevelPair_of_forall_prop_twistedHomology` and
  `prop_singularHomology_of_forall_prop_twistedHomology`: over any commutative ring, the weak
  Morse–Bott inequalities modulo a Serre class, for a compact band between regular values on a
  manifold that need not be compact, and for a compact manifold.
* `finite_singularHomology_sublevelPair`,
  `finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`,
  `sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber`,
  `sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber`,
  `exists_sum_range_monomial_finsum_twistedBettiNumber_eq_sublevelPair_add_mul` and
  `finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber_of_forall_eq_zero_or_eq_zero`
  : for a compact band between regular values on a manifold that need not be compact, the
  finiteness of its homology, the weak and strong Morse–Bott inequalities, Euler's equality, the
  polynomial identity and the lacunary principle with twisted coefficients.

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

universe u


/-! ### The weak inequalities over any ring, modulo a Serre class -/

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
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {κ : ι → Type u} [∀ j, Fintype (κ j)]
  (hV : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∀ j, HasLocalSubbundleFrames (P j) (κ j)
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric))
  (K : Type u) [CommRing K]

/-- **The weak Morse–Bott inequalities over any ring modulo a Serre class, for a compact band.**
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
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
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

/-- **The weak Morse–Bott inequalities over any ring, modulo a Serre class.** Let the family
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
  -- Take regular values `a < f < b`: the band `f⁻¹[a, b]` is all of `M`, its sublevel pair is
  -- `(M, ∅)`, and every piece has values in `(a, b]`.
  obtain ⟨a, b, hab, hcompact, ha, hb, hf⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) h.contMDiff.continuous
  exact Q.prop_of_iso
    (singularHomologyIsoSublevelPair hab (fun x ↦ (hf x).1) (fun x ↦ (hf x).2.le) _ n).symm
    (h.prop_singularHomology_sublevelPair_of_forall_prop_twistedHomology hn hdim g hV K Q hab
      hcompact ha hb n fun j _ ↦ hQ j)

end TauCeti.IsMorseBottFamily

/-! ### The inequalities for a compact band -/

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
  (K : Type u) [CommRing K] [IsNoetherianRing K] [HasRankNullity.{u} K]

include hV

omit [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless] [IsNoetherianRing K]
  [HasRankNullity.{u} K] in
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

omit [SecondCountableTopology M] [IsNoetherianRing K] in
/-- Above the dimension of `M` the twisted count of a band vanishes: a piece of index `r j` and
dimension `d` has `r j + d ≤ dim M`, and its twisted homology vanishes above `d`. -/
private theorem finsum_twistedBettiNumber_eq_zero {a b : ℝ} {n : ℕ} (hdimn : finrank ℝ E < n) :
    ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ n},
      h.twistedBettiNumber hn hdim g hV K j (n - r j) = 0 := by
  let _ : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
  let _ : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
    fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
  refine finsum_mem_of_eqOn_zero fun j hj ↦ ?_
  -- The index and the dimension of the piece add up to at most the dimension of `M`.
  obtain ⟨x₀⟩ := h.nonempty j
  have hj' := h.isNondegenerateCriticalSubmanifold j
  have h₁ := hj'.manifoldMorseIndex_add_manifoldMorseIndex_neg_add_finrank hn x₀
  have h₂ := hj'.manifoldMorseIndex_eq_of_hasLocalSubbundleFrames hn _ (hV j) x₀
  exact h.twistedBettiNumber_eq_zero_of_finrank_lt hn hdim g hV K j (by have := hj.2; omega)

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
    refine ⟨(finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand hn h hdim g hV K
      hst n).1, le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)⟩
    rw [(finite_and_finrank_singularHomology_sublevelPair_of_isCriticalBand hn h hdim g hV K
      hst k).2]
  · -- Along a triple of levels the alternating sums are subadditive and the counts additive.
    intro s m t hsm hmt hst h₁ h₂ n
    refine (finite_and_sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_add
      (ModuleCat.of K K) hsm hmt h₁ h₂ n).imp_right (·.trans_eq ?_)
    simp only [finsum_twistedBettiNumber_add hn h hdim g hV K hsm hmt hst, Nat.cast_add]

section

variable {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
  (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b)
include hcompact ha hb

/-- **The homology of a compact band of a Morse–Bott function is finitely generated.** Let the
family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold `M`, not
necessarily compact, let `g j` be smooth fibre metrics on the normal bundles of the pieces, and let
the negative normal spaces relative to `g j` have local frames of size `r j`. Let `K` be a
commutative noetherian ring with the rank-nullity property (`HasRankNullity`), such as a field or
`ℤ`, and let `a ≤ b` be regular values of `f` with compact band `f⁻¹[a, b]`. Then
`Hₙ({f ≤ b}, {f ≤ a}; K)` is finitely generated for every `n`. -/
theorem finite_singularHomology_sublevelPair (n : ℕ) :
    Module.Finite K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) n : ModuleCat K) :=
  (h.finite_and_sum_range_le hn hdim g hV K hab hcompact ha hb n).1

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
    (by rw [h.finsum_twistedBettiNumber_eq_zero hn hdim g hV K (by omega)]; omega)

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

end

/-! ### The inequalities for a compact manifold -/

variable [CompactSpace M] [Fintype ι]

open scoped Classical in
omit [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless] [IsNoetherianRing K]
  [HasRankNullity.{u} K] in
/-- On a compact manifold take regular values `a < f < b` outside the range of `f`. The band
`f⁻¹[a, b]` is all of `M`, so its sublevel pair has the homology of `M`, and every piece has values
in `(a, b]`, so the twisted count of the band is that of `M`. -/
private theorem exists_bettiNumber_eq_finrank_sublevelPair :
    ∃ (a b : ℝ) (hab : a ≤ b), IsCompact (f ⁻¹' Icc a b) ∧ IsRegularValue I 𝓘(ℝ) f a ∧
      IsRegularValue I 𝓘(ℝ) f b ∧
      (∀ k, bettiNumber K M k =
        finrank K ((sublevelPair f hab).singularHomology (ModuleCat.of K K) k : ModuleCat K)) ∧
      ∀ k, ∑ᶠ j ∈ {j | (∀ x, f (i j x) ∈ Ioc a b) ∧ r j ≤ k},
          h.twistedBettiNumber hn hdim g hV K j (k - r j) =
        ∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p) := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hf⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) h.contMDiff.continuous
  have hf' (x : M) : f x ∈ Ioc a b := Ioo_subset_Ioc_self (hf x)
  refine ⟨a, b, hab, hcompact, ha, hb, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [bettiNumber_def]
    exact (singularHomologyIsoSublevelPair hab (fun x ↦ (hf' x).1) (fun x ↦ (hf' x).2)
      (ModuleCat.of K K) k).toLinearEquiv.finrank_eq
  · rw [← finsum_mem_coe_finset]
    refine finsum_mem_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [hf']

/-- **The weak Morse–Bott inequalities with twisted coefficients.** Let the family `i j : S j → M`
exhibit `f` as a Morse–Bott function on a compact boundaryless manifold, let `g j` be smooth fibre
metrics on the normal bundles of the pieces, and let the negative normal spaces relative to `g j`
have local frames of size `r j`, so that they form the negative normal bundle `ν⁻ j` of rank `r j`.
Let `K` be a commutative noetherian ring with the rank-nullity property, such as `ℚ` or `ℤ`. Then
`bₙ(M; K) ≤ ∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the pieces with `r j ≤ n`,
where `o(ν⁻ j)` is the orientation local system of `ν⁻ j`. -/
theorem bettiNumber_le_sum_twistedBettiNumber (n : ℕ) :
    bettiNumber K M n ≤ ∑ p with r p ≤ n, h.twistedBettiNumber hn hdim g hV K p (n - r p) := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hbetti, hcount⟩ :=
    h.exists_bettiNumber_eq_finrank_sublevelPair hn hdim g hV K
  rw [hbetti, ← hcount]
  exact h.finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber hn hdim g hV K hab
    hcompact ha hb n

/-- **The strong Morse–Bott inequalities with twisted coefficients.** Under the hypotheses of
`TauCeti.IsMorseBottFamily.bettiNumber_le_sum_twistedBettiNumber`, write `bₖ = bₖ(M; K)` and
`cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with `r j ≤ k`, the coefficient of `tᵏ`
in the twisted Morse–Bott polynomial `∑ⱼ t^{r j} P_{S j; o(ν⁻ j)}(t)`. Then
`bₙ - bₙ₋₁ + ⋯ ± b₀ ≤ cₙ - cₙ₋₁ + ⋯ ± c₀`. -/
theorem sum_range_neg_one_pow_mul_bettiNumber_le_sum_twistedBettiNumber (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * bettiNumber K M k ≤
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) *
        ((∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p) : ℕ) : ℤ) := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hbetti, hcount⟩ :=
    h.exists_bettiNumber_eq_finrank_sublevelPair hn hdim g hV K
  simpa only [hbetti, hcount] using
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_le_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb n

/-- **Euler's equality for a Morse–Bott function with twisted coefficients.** Under the hypotheses
of `TauCeti.IsMorseBottFamily.bettiNumber_le_sum_twistedBettiNumber`, for every `n` at least the
dimension of `M`, `∑ₖ₌₀ⁿ (-1)ᵏ bₖ = ∑ₖ₌₀ⁿ (-1)ᵏ cₖ`, where
`cₖ = ∑ rank H_{k - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with `r j ≤ k`. -/
theorem sum_range_neg_one_pow_mul_bettiNumber_eq_sum_twistedBettiNumber {n : ℕ}
    (hdimn : finrank ℝ E ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * bettiNumber K M k =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k *
        ((∑ p with r p ≤ k, h.twistedBettiNumber hn hdim g hV K p (k - r p) : ℕ) : ℤ) := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hbetti, hcount⟩ :=
    h.exists_bettiNumber_eq_finrank_sublevelPair hn hdim g hV K
  simpa only [hbetti, hcount] using
    h.sum_range_neg_one_pow_mul_finrank_singularHomology_sublevelPair_eq_finsum_twistedBettiNumber
      hn hdim g hV K hab hcompact ha hb hdimn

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
  obtain ⟨a, b, hab, hcompact, ha, hb, hbetti, hcount⟩ :=
    h.exists_bettiNumber_eq_finrank_sublevelPair hn hdim g hV K
  obtain ⟨Q, hQ⟩ := h.exists_sum_range_monomial_finsum_twistedBettiNumber_eq_sublevelPair_add_mul
    hn hdim g hV K hab hcompact ha hb hdimn
  exact ⟨Q, by simpa only [hbetti, hcount] using hQ⟩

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

end TauCeti.IsMorseBottFamily
