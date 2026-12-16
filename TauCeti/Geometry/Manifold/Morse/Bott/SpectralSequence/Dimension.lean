/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Basic
public import TauCeti.Geometry.Manifold.Morse.Bott.SpectralSequence
public import TauCeti.Geometry.Manifold.Morse.Bott.TwistedInequalities
import Mathlib.Order.SuccPred.IntervalSucc
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EulerCharacteristic
import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Finrank
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# Dimensions of the Morse–Bott critical-band spectral sequence

Let a boundaryless manifold carry a Morse–Bott function. A monotone sequence
of sublevel sets gives a filtered space. Over a division ring `K`, the dimension of its first page
at a critical band is the dimension of the relative homology across that band.
We use the cohomological indexing of `filteredSpaceSpectralSequence`, where this page is
numbered `2` and bidegree `(p, q)` has homological degree `-(p + q)`.

On a compact manifold, with coefficients in a field `K` of characteristic two such as `𝔽₂`,
the first page is computed by the critical submanifolds themselves. If the piece `S j` has index
`r j`, the object at `(p, q)`
with `p + q = -n` has dimension `∑ b_{n - r j}(S j; K)` over the pieces in the `q`th band of index
at most `n` (`TauCeti.IsMorseBottFamily.finrank_filteredSpaceSpectralSequence_page_two_X`): each
negative disc bundle contributes the homology of its Thom pair, which over `K` is that of its base
shifted by its rank. So the first page records the Morse–Bott counts `cₙ = ∑ⱼ b_{n - r j}(S j; K)`
band by band. If of any two consecutive counts `cₙ` and `cₙ₊₁` one vanishes, every differential on
every page of the spectral sequence of a critical-band cut vanishes
(`IsMorseBottFamily.filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_eq_zero_or_eq_zero`),
since a differential raises the total degree by one. The first page then survives unchanged to the
homology of `M`: the graded piece `F_{q+1} Hₙ(M) / F_q Hₙ(M)` of the filtration of `Hₙ(M; K)` by
the images of the homology of the sublevels has the dimension of the contribution of the pieces in
the `q`th band
(`TauCeti.IsMorseBottFamily.finrank_cokernel_abutmentFiltrationMap_of_forall_eq_zero_or_eq_zero`).
This refines the lacunary principle
`TauCeti.IsMorseBottFamily.bettiNumber_eq_sum_of_forall_eq_zero_or_eq_zero`, which records only the
total dimensions `bₙ(M; K) = cₙ`. For a Morse function every piece is a point and these are the
corresponding statements `TauCeti.IsMorse.finrank_filteredSpaceSpectralSequence_page_two_X`,
`TauCeti.IsMorse.filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_ne_add_one` and
`TauCeti.IsMorse.nonempty_cokernel_abutmentFiltrationMap_iso_sigma_of_forall_ne_add_one` over
`𝔽₂`.

Over any field `K`, such as `ℚ`, the same holds with the twisted counts
`cₙ = ∑ dim H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` (`TauCeti.IsMorseBottFamily.twistedBettiNumber`) in place
of the shifted Betti numbers, with no orientation of the negative normal bundles `ν⁻ j`. In the
namespace `TauCeti.IsMorseBottFamily`, the object at `(p, q)` has dimension the sum of the twisted
counts of the pieces in the `q`th band
(`finrank_filteredSpaceSpectralSequence_page_two_X_eq_sum_twistedBettiNumber`), and if of any two
consecutive counts one vanishes, the spectral sequence degenerates
(`filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_twistedBettiNumber_eq_zero_or_eq_zero`)
and its graded pieces have these dimensions
(`finrank_cokernel_abutmentFiltrationMap_of_forall_twistedBettiNumber_eq_zero_or_eq_zero`).
These twisted statements, like those of characteristic two, take the manifolds and the field in any
one universe.
Over `ℚ` a piece whose negative normal bundle is not orientable may contribute nothing even though
its ordinary homology does not vanish, as for the critical circle of index one with Möbius negative
normal bundle of the function `[x : y : z] ↦ (x² + y²) / (x² + y² + z²)` on the real projective
plane. The degeneration and the graded pieces are deduced, in all these cases, from the statements
for any cohomological spectral sequence
(`CategoryTheory.SpectralSequence.page_d_eq_zero_of_isZero_or_isZero`) and for any finite
filtration of a space
(`TauCeti.nonempty_cokernel_abutmentFiltrationMap_iso_page_two_X_of_isZero_or_isZero`).

In both the characteristic-two and the twisted case the statements are instances of the
corresponding ones for any division ring `K` and any contributions `d j` of the pieces to the
dimensions of the homology of the critical bands
(`IsMorseBottFamily.finrank_filteredSpaceSpectralSequence_page_two_X_of_finrank_sublevelPair` and
its companions). Properness of `f` suffices for degeneration. For the graded dimensions the cut
starts below and ends above all values, so its finitely many intervening compact bands cover `M`.

Over a commutative noetherian ring `K` with the rank-nullity property (`HasRankNullity`), such as
`ℤ` or a field, the ranks of the homology of `M` can be read off the pieces when, for every `n`,
either `H_{n - r j}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n`, or
`H_{n + 1 - r j}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n + 1`. Under this
hypothesis the graded pieces of `Hₙ(M; K)` are coproducts of twisted homology groups of the pieces,
in the namespace `TauCeti.IsMorseBottFamily`
(`nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero`),
so the graded piece `F_{q+1} Hₙ(M; K) / F_q Hₙ(M; K)` has rank the sum
of the ranks of the groups `H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces in its band of index at
most `n` (`finrank_cokernel_abutmentFiltrationMap_of_forall_isZero_twistedHomology_or_isZero`), and
on a compact manifold, summing over the bands,
`rank Hₙ(M; K) = ∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces of index at most `n`
(`finrank_singularHomology_eq_finsum_finrank_twistedHomology_of_forall_isZero_or_isZero`).

## Main results

In the namespace `TauCeti.IsMorseBottFamily`:

* `finrank_filteredSpaceSpectralSequence_page_two_X_of_finrank_sublevelPair`,
  `filteredSpaceSpectralSequence_page_d_eq_zero_of_finrank_sublevelPair` and
  `finrank_cokernel_abutmentFiltrationMap_of_finrank_sublevelPair`: the first-page dimensions,
  lacunary degeneration and graded pieces over a division ring, given the
  contributions of the pieces to the dimensions of the homology of the critical bands.
* `finrank_filteredSpaceSpectralSequence_page_two_X`: in characteristic two, the dimension of the
  first page at a critical band is the sum of the shifted Betti numbers of the pieces in the band.
* `filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_eq_zero_or_eq_zero`: degeneration when
  no two consecutive Morse–Bott counts in characteristic two are both nonzero.
* `finrank_cokernel_abutmentFiltrationMap_of_forall_eq_zero_or_eq_zero`: in that case, the
  dimensions of the graded pieces of the homology of `M`.
* `finrank_filteredSpaceSpectralSequence_page_two_X_eq_sum_twistedBettiNumber`: over any field,
  the dimension of the first page at a critical band is the sum of the shifted twisted Betti
  numbers of the pieces in the band.
* `filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_twistedBettiNumber_eq_zero_or_eq_zero`
  and `finrank_cokernel_abutmentFiltrationMap_of_forall_twistedBettiNumber_eq_zero_or_eq_zero`:
  degeneration and the graded pieces when no two consecutive twisted counts are both nonzero.
* `finrank_cokernel_abutmentFiltrationMap_of_forall_isZero_twistedHomology_or_isZero` and
  `finrank_singularHomology_eq_finsum_finrank_twistedHomology_of_forall_isZero_or_isZero`: over a
  commutative noetherian ring with the rank-nullity property such as `ℤ`, when in each pair of
  consecutive total degrees the twisted homology of the pieces vanishes in one of them, the ranks of
  the graded pieces and of the homology of a compact `M` are the sums of the ranks of the twisted
  homology groups of the pieces.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorems 15.4 and 15.6.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Limits Set
open scoped ContDiff Manifold

universe u

namespace TauCeti

section Dimension

open _root_.Module (finrank)

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {ι : Type*} [Fintype ι] {E' H' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, (J j).Boundaryless] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  {a : ℤ → ℝ}

namespace IsMorseBottFamily

/-! #### Pieces with given contributions -/

section Contribution

omit [CompactSpace M]

/- In this section the piece `S j` contributes `d j (n - r j)` to the dimension of the homology in
degree `n` of a band with a single critical value, whenever it lies on that level and `r j ≤ n`. The
statements of characteristic two and with twisted coefficients below are the instances in which
`d j k` is the Betti number `bₖ(S j; K)` and the twisted Betti number `dim Hₖ(S j; o(ν⁻ j) ⊗ K)`. -/

variable (h : IsMorseBottFamily i f) {r : ι → ℕ} (K : Type u) [DivisionRing K] {d : ι → ℕ → ℕ}

variable (hband : open scoped Classical in
    ∀ {a b c : ℝ} (hac : a < c) (hcb : c < b),
    (∀ x ∈ criticalPoints I f, f x ∈ Icc a b → f x = c) → ∀ n,
      finrank K ((sublevelPair f (hac.trans hcb).le).singularHomology (ModuleCat.of K K) n :
          ModuleCat K) =
        ∑ j with (∀ s, f (i j s) = c) ∧ r j ≤ n, d j (n - r j))

include h hband

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, (J j).Boundaryless] in
open scoped Classical in
/-- **The first page of the critical-band spectral sequence of a Morse–Bott function from the
dimensions of the bands.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on
a manifold, and let `K` be a division ring. Suppose that the piece `S j` contributes
`d j (n - r j)` to the dimension of the relative homology in degree `n` of a band with a single
critical value, for the pieces on that level with `r j ≤ n`, as it does with `d j` the Betti
numbers of `S j` and `r j` its index when the negative normal bundle of `S j` has a Thom class
over `K`. Let `a : ℤ → ℝ` be monotone and let `f⁻¹[a q, a (q + 1)]` be a critical band of `f`.
On the first page of the spectral sequence of the filtration `q ↦ {f ≤ a q}` with coefficients in
`K`, the object at `(p, q)` with `p + q = -n` has dimension `∑ d j (n - r j)`, the sum running over
the pieces with values in `(a q, a (q + 1)]` with `r j ≤ n`. -/
theorem finrank_filteredSpaceSpectralSequence_page_two_X_of_finrank_sublevelPair
    (ha : Monotone a) {q : ℤ}
    (hcb : IsCriticalBand I f (a q) (a (q + 1))) (pq : ℤ × ℤ) (hq : pq.2 = q) (n : ℕ)
    (hpq : pq.1 + pq.2 = -n) :
    finrank K (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 2).X pq : ModuleCat K) =
      ∑ j with (∀ s, f (i j s) ∈ Ioc (a q) (a (q + 1))) ∧ r j ≤ n, d j (n - r j) := by
  obtain ⟨c, hc, hcrit⟩ := hcb.exists_mem_Ioo_forall_eq
  subst hq
  rw [(filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq).toLinearEquiv.finrank_eq,
    hband hc.1 hc.2 hcrit n]
  simp only [h.forall_mem_Ioc_iff_forall_eq hc hcrit]

variable (hp : IsProperMap f)

include hp

omit [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, (J j).Boundaryless] in
open scoped Classical in
/-- A nonzero object on the first page at `(p, q)` lies in a total degree `p + q = -n` whose
count `cₙ = ∑ d j (n - r j)` is nonzero. -/
private theorem exists_sum_ne_zero_of_not_isZero_page_two_X
    (ha : Monotone a) {pq : ℤ × ℤ}
    (hcb : IsCriticalBand I f (a pq.2) (a (pq.2 + 1)))
    (hne : ¬IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha)).page 2).X pq)) :
    ∃ n : ℕ, pq.1 + pq.2 = -n ∧ ∑ j with r j ≤ n, d j (n - r j) ≠ 0 := by
  by_cases hpos : 0 < pq.1 + pq.2
  · exact absurd (isZero_filteredSpaceSpectralSequence_page_two_X _ _ pq hpos) hne
  obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat (not_lt.1 hpos)
  refine ⟨n, hn, fun hzero ↦ hne ?_⟩
  obtain ⟨c, hc, hcrit⟩ := hcb.exists_mem_Ioo_forall_eq
  -- The first page is the homology of the band, which is finite-dimensional.
  let e := filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hn
  have := finite_singularHomology_sublevelPair_of_criticalValue (ModuleCat.of K K) h.contMDiff
    hp hc.1 hc.2 hcrit n
  have := Module.Finite.equiv e.symm.toLinearEquiv
  -- Its dimension is a part of the vanishing count.
  have hle : finrank K (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha)).page 2).X pq : ModuleCat K) ≤
        ∑ j with r j ≤ n, d j (n - r j) := by
    rw [h.finrank_filteredSpaceSpectralSequence_page_two_X_of_finrank_sublevelPair K hband ha hcb pq
      rfl n hn]
    refine Finset.sum_le_sum_of_subset fun j hj ↦ ?_
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.2⟩
  rw [hzero, Nat.le_zero, Module.finrank_zero_iff] at hle
  exact ModuleCat.isZero_of_subsingleton _

variable (hlac : ∀ n, ∑ j with r j ≤ n, d j (n - r j) = 0 ∨
    ∑ j with r j ≤ n + 1, d j (n + 1 - r j) = 0)

include hlac

omit [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, (J j).Boundaryless] in
open scoped Classical in
/-- If of any two consecutive counts `cₙ = ∑ d j (n - r j)` one vanishes, of two positions of the
first page whose total degrees differ by one, at least one carries the zero object. -/
private theorem isZero_or_isZero_page_two_X
    (ha : IsCriticalBandCut I f a) {pq pq' : ℤ × ℤ}
    (hdeg : pq.1 + pq.2 + 1 = pq'.1 + pq'.2) :
    IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq) ∨
      IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq') := by
  by_contra hne
  rw [not_or] at hne
  obtain ⟨n, hn, hcn⟩ := h.exists_sum_ne_zero_of_not_isZero_page_two_X K hband hp ha.monotone
    (ha.isCriticalBand _) hne.1
  obtain ⟨n', hn', hcn'⟩ := h.exists_sum_ne_zero_of_not_isZero_page_two_X K hband hp ha.monotone
    (ha.isCriticalBand _) hne.2
  obtain rfl : n = n' + 1 := by lia
  exact (hlac n').elim hcn' hcn

omit [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, (J j).Boundaryless] in
open scoped Classical in
/-- **Lacunary degeneration from the dimensions of the bands.** Let the family `i j : S j → M`
exhibit `f` as a proper Morse–Bott function on a boundaryless manifold, let `K` be a division ring,
and suppose the piece `S j` contributes `d j (n - r j)` to the dimension of the relative homology
in degree `n` of a band with a single critical value, for the pieces on that level with `r j ≤ n`.
Let `a : ℤ → ℝ` be a critical-band cut of `f`, and write `cₙ = ∑ d j (n - r j)` over the pieces
with `r j ≤ n`. If of any two consecutive counts `cₙ` and `cₙ₊₁` one vanishes, every differential
on every page of the spectral sequence of the filtration `q ↦ {f ≤ a q}` with coefficients in `K`
vanishes. -/
theorem filteredSpaceSpectralSequence_page_d_eq_zero_of_finrank_sublevelPair
    (ha : IsCriticalBandCut I f a) (r' : ℤ) (hr' : 2 ≤ r')
    (pq pq' : ℤ × ℤ) :
    ((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha.monotone)).page r').d pq pq' = 0 :=
  SpectralSequence.page_d_eq_zero_of_isZero_or_isZero _
    (fun _ _ ↦ h.isZero_or_isZero_page_two_X K hband hp hlac ha) r' hr' pq pq'

omit hp [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, IsManifold (J j) ∞ (S j)] [∀ j, (J j).Boundaryless] in
open scoped Classical in
/-- **The graded homology of a lacunary Morse–Bott function from the dimensions of the bands.** Let
the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold,
let `K` be a division ring, and suppose the piece `S j` contributes `d j (n - r j)` to the dimension
of the relative homology in degree `n` of a band with a single critical value, for the pieces on
that level with `r j ≤ n`. Let `a : ℤ → ℝ` be a critical-band cut of `f` starting below and ending
above all values of `f`, and filter `Hₙ(M; K)` by the images `F_q Hₙ` of the homology of the
sublevels `{f ≤ a q}`. If of any two consecutive counts `cₙ = ∑ d j (n - r j)` one vanishes, the
graded piece `F_{q+1} Hₙ / F_q Hₙ` has dimension `∑ d j (n - r j)` over the pieces with values in
`(a q, a (q + 1)]` with `r j ≤ n`. The graded piece is written as the cokernel of the inclusion
`F_q Hₙ ⟶ F_{q+1} Hₙ` of the filtration of the abutment of the spectral sequence, which is `Hₙ(M)`
in total degree `p + q = -n` (`TauCeti.chainFiltrationAbutmentIso`). -/
theorem finrank_cokernel_abutmentFiltrationMap_of_finrank_sublevelPair
    (ha : IsCriticalBandCut I f a)
    {q₀ q₁ : ℤ} (hq₀ : ∀ x, a q₀ < f x) (hq₁ : ∀ x, f x ≤ a q₁) (pq : ℤ × ℤ) (n : ℕ)
    (hn : pq.1 + pq.2 = -n) :
    finrank K (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :
        ModuleCat K) =
      ∑ j with (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧ r j ≤ n, d j (n - r j) := by
  rw [← h.finrank_filteredSpaceSpectralSequence_page_two_X_of_finrank_sublevelPair K hband
    ha.monotone (ha.isCriticalBand _) pq rfl n hn]
  have := ha.compactSpace_of_bounds hq₀ hq₁
  have hp := h.contMDiff.continuous.isProperMap
  obtain ⟨e⟩ := nonempty_cokernel_abutmentFiltrationMap_iso_page_two_X_of_isZero_or_isZero
    (Y := TopCat.of M) (ModuleCat.of K K) ((sublevel_mono f).comp ha.monotone)
    (eq_empty_of_forall_notMem fun x hx ↦ (hq₀ x).not_ge hx) (eq_univ_of_forall hq₁)
    (fun _ hpq' ↦ hpq'.elim (h.isZero_or_isZero_page_two_X K hband hp hlac ha)
      fun h' ↦ (h.isZero_or_isZero_page_two_X K hband hp hlac ha h').symm)
  exact e.toLinearEquiv.finrank_eq

end Contribution

/-! #### Coefficients twisted by the negative orientation -/

section Twisted

variable {P : ι → Type*} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)]
  [∀ j, FiniteDimensional ℝ (P j)] (h : IsMorseBottFamily i f)
  (hdim : ∀ j, finrank ℝ (P j) = finrank ℝ E - finrank ℝ (E' j))
  (g : ∀ j, let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
  {r : ι → ℕ}
  (hV : ∀ j, let hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    letI := (i j).normalSpaceFiberBundle hn (hdim j)
    letI := (i j).normalSpaceVectorBundle hn (hdim j)
    let metric : ContMDiffRiemannianMetric (J j) ∞ (P j)
        (fun s ↦ (i j).isImmersion.NormalSpace s hn) := g j
    HasLocalSubbundleFrames (P j) (Fin (r j))
      ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn metric.toRiemannianMetric))
  (K : Type u) [Field K]

include hV

open scoped Classical in
/-- **The first page of the critical-band spectral sequence of a Morse–Bott function, in
dimensions, with twisted coefficients.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott
function on a compact boundaryless manifold, let `g j` be smooth fibre metrics on the normal bundles
of the pieces, and let the negative normal spaces relative to `g j` have local frames of size
`r j`, so that they form the negative normal bundle `ν⁻ j` of rank `r j`. Let `K` be any field,
such as `ℚ`, let `a : ℤ → ℝ` be monotone and let `f⁻¹[a q, a (q + 1)]`
be a critical band of `f`. On the first page of the spectral sequence of the filtration
`q ↦ {f ≤ a q}` with coefficients in `K`, the object at `(p, q)` with `p + q = -n` has dimension
`∑ dim H_{n - r j}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the pieces with values in
`(a q, a (q + 1)]` of index at most `n`, where `o(ν⁻ j)` is the orientation local system of
`ν⁻ j`. -/
theorem finrank_filteredSpaceSpectralSequence_page_two_X_eq_sum_twistedBettiNumber
    (ha : Monotone a) {q : ℤ} (hband : IsCriticalBand I f (a q) (a (q + 1))) (pq : ℤ × ℤ)
    (hq : pq.2 = q) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    finrank K (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 2).X pq : ModuleCat K) =
      ∑ j with (∀ s, f (i j s) ∈ Ioc (a q) (a (q + 1))) ∧ r j ≤ n,
        h.twistedBettiNumber (by simp) hdim g hV K j (n - r j) :=
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  h.finrank_filteredSpaceSpectralSequence_page_two_X_of_finrank_sublevelPair K
    (h.finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber (by simp) hdim g hV K)
    ha hband pq hq n hpq

variable (hlac : ∀ n,
  ∑ j with r j ≤ n, h.twistedBettiNumber (by simp) hdim g hV K j (n - r j) = 0 ∨
  ∑ j with r j ≤ n + 1, h.twistedBettiNumber (by simp) hdim g hV K j (n + 1 - r j) = 0)
include hlac

/-- **Lacunary degeneration with twisted coefficients.** Let the family `i j : S j → M` exhibit `f`
as a Morse–Bott function on a compact boundaryless manifold, let `g j` be smooth fibre metrics on
the normal bundles of the pieces, and let the negative normal spaces relative to `g j` have local
frames of size `r j`, so that they form the negative normal bundle `ν⁻ j` of rank `r j`. Let `K` be
any field, such as `ℚ`, and let `a : ℤ → ℝ` be a critical-band cut of
`f`. Write `cₙ = ∑ dim H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces of index at most `n`. If of
any two consecutive counts `cₙ` and `cₙ₊₁` one vanishes, every differential on every page of the
spectral sequence of the filtration `q ↦ {f ≤ a q}` with coefficients in `K` vanishes. -/
theorem filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_twistedBettiNumber_eq_zero_or_eq_zero
    (ha : IsCriticalBandCut I f a) (r' : ℤ) (hr' : 2 ≤ r') (pq pq' : ℤ × ℤ) :
    ((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha.monotone)).page r').d pq pq' = 0 :=
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  h.filteredSpaceSpectralSequence_page_d_eq_zero_of_finrank_sublevelPair K
    (h.finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber (by simp) hdim g hV K)
    h.contMDiff.continuous.isProperMap hlac ha r' hr' pq pq'

omit [CompactSpace M] in
open scoped Classical in
/-- **The graded homology of a lacunary Morse–Bott function with twisted coefficients.** Let the
family `i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold, let
`g j` be smooth fibre metrics on the normal bundles of the pieces, and let the negative normal
spaces relative to `g j` have local frames of size `r j`, so that they form the negative normal
bundle `ν⁻ j` of rank `r j`. Let `K` be any field, such as `ℚ`, and let
`a : ℤ → ℝ` be a critical-band cut of `f` starting below and ending above all values of `f`.
Filter `Hₙ(M; K)` by the images `F_q Hₙ` of the homology of the sublevels `{f ≤ a q}`. If of any
two consecutive counts `cₙ = ∑ dim H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` one vanishes, the graded piece
`F_{q+1} Hₙ / F_q Hₙ` has dimension `∑ dim H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with
values in `(a q, a (q + 1)]` of index at most `n`. The graded piece is written as the cokernel of
the inclusion `F_q Hₙ ⟶ F_{q+1} Hₙ` of the filtration of the abutment of the spectral sequence,
which is `Hₙ(M)` in total degree `p + q = -n` (`TauCeti.chainFiltrationAbutmentIso`). -/
theorem finrank_cokernel_abutmentFiltrationMap_of_forall_twistedBettiNumber_eq_zero_or_eq_zero
    (ha : IsCriticalBandCut I f a) {q₀ q₁ : ℤ} (hq₀ : ∀ x, a q₀ < f x) (hq₁ : ∀ x, f x ≤ a q₁)
    (pq : ℤ × ℤ) (n : ℕ) (hn' : pq.1 + pq.2 = -n) :
    finrank K (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :
        ModuleCat K) =
      ∑ j with (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧ r j ≤ n,
        h.twistedBettiNumber (by simp) hdim g hV K j (n - r j) :=
  have := ha.compactSpace_of_bounds hq₀ hq₁
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  h.finrank_cokernel_abutmentFiltrationMap_of_finrank_sublevelPair K
    (h.finrank_singularHomology_sublevelPair_eq_sum_twistedBettiNumber (by simp) hdim g hV K)
    hlac ha hq₀ hq₁ pq n hn'

end Twisted

end IsMorseBottFamily

end Dimension

/-! ### The dimensions of the first page in characteristic two -/

section TwoEqZero

open _root_.Module (finrank)

variable {E : Type u} {H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {ι : Type*} [Fintype ι] {E' H' : ι → Type*} {S : ι → Type u}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, (J j).Boundaryless] {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M}
  {a : ℤ → ℝ}

namespace IsMorseBottFamily

variable (h : IsMorseBottFamily i f) {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
  (K : Type u) [Field K] (h2 : (2 : K) = 0)

include h hr h2

open scoped Classical in
/-- **The first page of the critical-band spectral sequence of a Morse–Bott function in
characteristic two.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function on a
compact boundaryless manifold, the piece `S j` having index `r j`, and let `K` be a field of
characteristic two, such as `ZMod 2`. Let `a : ℤ → ℝ` be monotone and let
`f⁻¹[a q, a (q + 1)]` be a critical band of `f`. On the first page of the spectral sequence of the
filtration `q ↦ {f ≤ a q}` with coefficients in `K`, the object at `(p, q)` with `p + q = -n` has
dimension `∑ b_{n - r j}(S j; K)`, the sum running over the pieces with values in
`(a q, a (q + 1)]` of index at most `n`. -/
theorem finrank_filteredSpaceSpectralSequence_page_two_X (ha : Monotone a) {q : ℤ}
    (hband : IsCriticalBand I f (a q) (a (q + 1))) (pq : ℤ × ℤ) (hq : pq.2 = q) (n : ℕ)
    (hpq : pq.1 + pq.2 = -n) :
    finrank K (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 2).X pq : ModuleCat K) =
      ∑ j with (∀ s, f (i j s) ∈ Ioc (a q) (a (q + 1))) ∧ r j ≤ n,
        bettiNumber K (S j) (n - r j) :=
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  h.finrank_filteredSpaceSpectralSequence_page_two_X_of_finrank_sublevelPair K
    (h.finrank_singularHomology_sublevelPair_eq_sum K h2 hr) ha hband pq hq n hpq

variable (hlac : ∀ n, ∑ j with r j ≤ n, bettiNumber K (S j) (n - r j) = 0 ∨
  ∑ j with r j ≤ n + 1, bettiNumber K (S j) (n + 1 - r j) = 0)
include hlac

/-- **Lacunary degeneration in characteristic two.** Let the family `i j : S j → M` exhibit `f` as a
Morse–Bott function on a compact boundaryless manifold, the piece `S j` having index `r j`, let
`K` be a field of characteristic two, such as `ZMod 2`, and let `a : ℤ → ℝ` be a critical-band
cut of `f`. Write `cₙ = ∑ b_{n - r j}(S j; K)` over the pieces of index at most `n`. If of any two
consecutive counts `cₙ` and `cₙ₊₁` one vanishes, every differential on every page of the spectral
sequence of the filtration `q ↦ {f ≤ a q}` with coefficients in `K` vanishes. -/
theorem filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_eq_zero_or_eq_zero
    (ha : IsCriticalBandCut I f a) (r' : ℤ) (hr' : 2 ≤ r') (pq pq' : ℤ × ℤ) :
    ((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha.monotone)).page r').d pq pq' = 0 :=
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  h.filteredSpaceSpectralSequence_page_d_eq_zero_of_finrank_sublevelPair K
    (h.finrank_singularHomology_sublevelPair_eq_sum K h2 hr)
    h.contMDiff.continuous.isProperMap hlac ha r' hr' pq pq'

omit [CompactSpace M] in
open scoped Classical in
/-- **The graded homology of a lacunary Morse–Bott function in characteristic two.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a boundaryless manifold, the piece
`S j` having index `r j`, let `K` be a field of characteristic two, such as `ZMod 2`, and let
`a : ℤ → ℝ` be a critical-band cut of `f` starting below and ending above all values of `f`.
Filter `Hₙ(M; K)` by the images `F_q Hₙ` of the homology of the sublevels `{f ≤ a q}`. If of any
two consecutive counts `cₙ = ∑ b_{n - r j}(S j; K)` one vanishes, the graded piece
`F_{q+1} Hₙ / F_q Hₙ` has dimension `∑ b_{n - r j}(S j; K)` over the pieces with values in
`(a q, a (q + 1)]` of index at most `n`. The graded piece is written as the cokernel of the
inclusion `F_q Hₙ ⟶ F_{q+1} Hₙ` of the filtration of the abutment of the spectral sequence, which
is `Hₙ(M)` in total degree `p + q = -n` (`TauCeti.chainFiltrationAbutmentIso`). -/
theorem finrank_cokernel_abutmentFiltrationMap_of_forall_eq_zero_or_eq_zero
    (ha : IsCriticalBandCut I f a) {q₀ q₁ : ℤ} (hq₀ : ∀ x, a q₀ < f x) (hq₁ : ∀ x, f x ≤ a q₁)
    (pq : ℤ × ℤ) (n : ℕ) (hn : pq.1 + pq.2 = -n) :
    finrank K (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :
        ModuleCat K) =
      ∑ j with (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧ r j ≤ n,
        bettiNumber K (S j) (n - r j) :=
  have := ha.compactSpace_of_bounds hq₀ hq₁
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  h.finrank_cokernel_abutmentFiltrationMap_of_finrank_sublevelPair K
    (h.finrank_singularHomology_sublevelPair_eq_sum K h2 hr) hlac ha hq₀ hq₁ pq n hn

end IsMorseBottFamily

end TwoEqZero

/-! ### Ranks of the homology of a lacunary Morse–Bott function over a noetherian ring -/

section Lacunary

open LocalCoefficientSystem _root_.Module VectorBundleOrientationCover

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace IsMorseBottFamily

variable [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
  (h : IsMorseBottFamily i f)
  (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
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
  (K : Type u) [CommRing K] {a : ℤ → ℝ}

include hn h in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [∀ j, FiniteDimensional ℝ (E' j)]
  [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless] in
/-- A sum over the pieces of a Morse–Bott function on a compact manifold splits over the bands of a
monotone `a : ℤ → ℝ` running from below to above all values of `f`: each piece takes a single
value, which lies in exactly one of the bands `(a q, a (q + 1)]`, `q₀ ≤ q < q₁`. -/
private theorem sum_Ico_finsum_mem_Ioc_eq_finsum [CompactSpace M] (ha : Monotone a) {q₀ q₁ : ℤ}
    (hq₀ : ∀ x, a q₀ < f x) (hq₁ : ∀ x, f x ≤ a q₁) (p : ι → Prop) (t : ι → ℕ) :
    ∑ q ∈ Finset.Ico q₀ q₁, ∑ᶠ j ∈ {j | (∀ s, f (i j s) ∈ Ioc (a q) (a (q + 1))) ∧ p j}, t j =
      ∑ᶠ j ∈ {j | p j}, t j := by
  have := h.finite
  have hconst (j : ι) (s s₀ : S j) : f (i j s) = f (i j s₀) :=
    h.subsingleton_image_range hn j (mem_image_of_mem f (mem_range_self s))
      (mem_image_of_mem f (mem_range_self s₀))
  let A (q : ℤ) : Set ι := {j | (∀ s, f (i j s) ∈ Ioc (a q) (a (q + 1))) ∧ p j}
  have hdisj : (Ico q₀ q₁).PairwiseDisjoint A := fun q _ q' _ hqq' ↦
    Set.disjoint_left.2 fun j hj hj' ↦ by
      obtain ⟨s₀⟩ := h.nonempty j
      have hd := ha.pairwise_disjoint_on_Ioc_succ hqq'
      simp only [Function.onFun, Order.succ_eq_add_one] at hd
      exact Set.disjoint_left.1 hd (hj.1 s₀) (hj'.1 s₀)
  have hunion : ⋃ q ∈ Ico q₀ q₁, A q = {j | p j} := by
    ext j
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop, A]
    refine ⟨fun ⟨_, _, hj⟩ ↦ hj.2, fun hj ↦ ?_⟩
    obtain ⟨s₀⟩ := h.nonempty j
    have hmem : f (i j s₀) ∈ Ioc (a q₀) (a q₁) := ⟨hq₀ _, hq₁ _⟩
    rw [← ha.biUnion_Ico_Ioc_map_succ] at hmem
    simp only [mem_iUnion, Order.succ_eq_add_one, exists_prop] at hmem
    obtain ⟨q, hq, hqmem⟩ := hmem
    exact ⟨q, hq, fun s ↦ hconst j s s₀ ▸ hqmem, hj⟩
  rw [← hunion, finsum_mem_biUnion hdisj (finite_Ico _ _) fun _ _ ↦ toFinite _,
    ← Finset.coe_Ico, finsum_mem_coe_finset]

variable (hlac : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    ∀ n : ℕ,
      (∀ j, Fintype.card (κ j) ≤ n → IsZero (twistedHomology (signLocalSystem (κ j → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) K
        ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
        (n - Fintype.card (κ j)))) ∨
      ∀ j, Fintype.card (κ j) ≤ n + 1 → IsZero (twistedHomology (signLocalSystem (κ j → ℝ)
        (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) K
        ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
        (n + 1 - Fintype.card (κ j))))

include hV hlac

variable [IsNoetherianRing K] [HasRankNullity.{u} K]

/-- **The ranks of the graded homology of a lacunary Morse–Bott function.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a Hausdorff second-countable boundaryless
manifold, with pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and let the negative normal spaces relative to `g j` have continuous
local frames indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of
rank `|κ j|`, the index of the piece. Let `K` be a commutative noetherian ring with the rank-nullity
property (`HasRankNullity`), for instance `ℤ` or a field, and let `a : ℤ → ℝ` be a critical-band
cut of `f` starting below and ending above all values of `f`. Filter `Hₙ(M; K)` by the images
`F_q Hₙ` of the homology of the sublevels `{f ≤ a q}`. Suppose that for every `n`, either
`H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n`, or
`H_{n + 1 - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n + 1`. Then the graded
piece `F_{q+1} Hₙ / F_q Hₙ` has rank the sum of the ranks of the twisted homologies
`H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` over the pieces with values in `(a q, a (q + 1)]` of index at most
`n`. The graded piece is written as the cokernel of the inclusion `F_q Hₙ ⟶ F_{q+1} Hₙ` of the
filtration of the abutment of the spectral sequence, which is `Hₙ(M)` in total degree
`p + q = -n` (`TauCeti.chainFiltrationAbutmentIso`). -/
theorem finrank_cokernel_abutmentFiltrationMap_of_forall_isZero_twistedHomology_or_isZero
    (ha : IsCriticalBandCut I f a) {q₀ q₁ : ℤ} (hq₀ : ∀ x, a q₀ < f x) (hq₁ : ∀ x, f x ≤ a q₁)
    (pq : ℤ × ℤ) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    finrank K (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) :
        ModuleCat K) =
      ∑ᶠ j ∈ {j | (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧ Fintype.card (κ j) ≤ n},
        finrank K (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j))) := by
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
      (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric s :=
    fun j ↦ (hV j).fiberBundle
  have : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
      (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric s :=
    fun j ↦ (hV j).vectorBundle
  let p (j : ι) : Prop :=
    (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧ Fintype.card (κ j) ≤ n
  have : Finite {j // p j} := h.finite_subtype_of_forall_mem_Icc
    (ha.isCriticalBand pq.2).isCompact fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
  let _ := Fintype.ofFinite {j // p j}
  let W (j : ι) : ModuleCat K :=
    twistedHomology (signLocalSystem (κ j → ℝ)
      (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
        (g j).toRiemannianMetric s) K
      ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
      (n - Fintype.card (κ j))
  obtain ⟨e⟩ :=
    h.nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero
      hn hdim g hV K hlac ha hq₀ hq₁ pq n hpq
  -- Each summand is finitely generated: it is the twisted homology of a compact piece.
  have (j : {j // p j}) : Module.Finite K (W j) := by
    have : CompactSpace (S j) := h.compactSpace_of_range_subset (ha.isCriticalBand pq.2).isCompact
      (range_subset_iff.2 fun s ↦ Ioc_subset_Icc_self (j.property.1 s))
    have : T2Space (S j) := (i j).isEmbedding.t2Space
    have := FiniteCWType.of_isManifold (I := J j) (M := S j)
    exact finite_twistedHomology_of_finiteCWType (S j) _ _
  have := ModuleCat.finite_coproduct_of_finite_support (fun j : {j // p j} ↦ W j) (Set.toFinite _)
  have := Module.Finite.equiv e.symm.toLinearEquiv
  rw [ModuleCat.finrank_eq_sum_of_iso_sigma e, ← finsum_eq_sum_of_fintype]
  exact finsum_set_coe_eq_finsum_mem (s := {j | p j}) (f := fun j ↦ finrank K (W j))

/-- **The ranks of the homology of a lacunary Morse–Bott function.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a compact Hausdorff second-countable
boundaryless manifold, with pieces modelled on boundaryless models, let `g j` be smooth fibre
metrics on the normal bundles of the pieces, and let the negative normal spaces relative to `g j`
have continuous local frames indexed by a finite type `κ j`, so that they form the negative normal
bundle `ν⁻ j` of rank `|κ j|`, the index of the piece. Let `K` be a commutative noetherian ring with
the rank-nullity property (`HasRankNullity`), for instance `ℤ` or a field. Suppose that for every
`n`, either `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n`, or
`H_{n + 1 - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n + 1`. Then
`rank Hₙ(M; K) = ∑ rank H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)`, the sum running over the pieces of index
at most `n`. No orientation of the bundles `ν⁻ j` is assumed. Over `ℤ` the hypothesis asks for the
vanishing of groups, so it sees their torsion: a piece whose twisted homology is a nonzero torsion
group in some degree counts as present there, although it contributes nothing to the rank. -/
theorem finrank_singularHomology_eq_finsum_finrank_twistedHomology_of_forall_isZero_or_isZero
    [CompactSpace M] (n : ℕ) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (κ j → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    letI : ∀ j, FiberBundle (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).fiberBundle
    haveI : ∀ j, VectorBundle ℝ (κ j → ℝ) fun s ↦
        (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s :=
      fun j ↦ (hV j).vectorBundle
    finrank K (((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj
        (TopCat.of M)) =
      ∑ᶠ j ∈ {j | Fintype.card (κ j) ≤ n},
        finrank K (twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j))) := by
  obtain ⟨a, ha, ⟨q₀, hq₀⟩, ⟨q₁, hq₁⟩⟩ := exists_isCriticalBandCut_of_finite_image_criticalPoints
    (I := I) h.contMDiff.continuous (h.finite_image_criticalPoints hn)
  -- Cut from `q₀` to `max q₀ q₁`, which is above all values of `f` even if `M` is empty.
  have hq₁' (x : M) : f x ≤ a (max q₀ q₁) := (hq₁ x).trans (ha.monotone (le_max_right _ _))
  have hX₀ : {x : M | f x ≤ a q₀} = ∅ := eq_empty_of_forall_notMem fun x hx ↦ (hq₀ x).not_ge hx
  have hX₁ : {x : M | f x ≤ a (max q₀ q₁)} = univ := eq_univ_of_forall hq₁'
  have := FiniteCWType.of_isManifold (I := I) (M := M)
  have := finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) n
  -- `Hₙ(M; K)` has the rank of the objects of total degree `-n` on a late page, each of which is a
  -- graded piece of the filtration of `Hₙ(M; K)`.
  rw [Monotone.finrank_singularHomology_eq_sum_finrank_filteredSpaceSpectralSequence_page_X
    ((sublevel_mono f).comp ha.monotone) (ModuleCat.of K K) (le_max_left q₀ q₁) hX₀ hX₁ n
    (r := max 2 (max q₀ q₁ - q₀ + 1)) (le_max_left _ _) (le_max_right _ _)]
  -- Each graded piece has the rank of the pieces in its band, and every piece lies in one band.
  refine (Finset.sum_congr rfl fun q hq ↦ ?_).trans
    (h.sum_Ico_finsum_mem_Ioc_eq_finsum hn ha.monotone hq₀ hq₁' _ _)
  obtain ⟨hq₀', hq₁''⟩ := Finset.mem_Ico.1 hq
  exact (filteredSpaceSpectralSequencePageXIsoGradedOfFinite _ _ hX₀ hX₁ _ (le_max_left _ _)
    (-n - q, q) (by dsimp only; lia) (by dsimp only; lia)).toLinearEquiv.finrank_eq.trans
    (h.finrank_cokernel_abutmentFiltrationMap_of_forall_isZero_twistedHomology_or_isZero
      hn hdim g hV K hlac ha hq₀ hq₁' (-n - q, q) n (by simp))

end IsMorseBottFamily

end Lacunary

end TauCeti
