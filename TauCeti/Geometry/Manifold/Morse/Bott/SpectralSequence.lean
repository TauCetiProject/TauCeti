/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.FilteredSpace.Homological
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.Class
public import TauCeti.Geometry.Manifold.Morse.Bott.Thom.TwistedHomology
import TauCeti.Algebra.Category.ModuleCat.Colimits
import TauCeti.Algebra.Homology.SpectralObject.Finrank
import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
import TauCeti.AlgebraicTopology.Cellular.LocalCoefficients.EulerCharacteristic
import TauCeti.Geometry.Manifold.Morse.CWModel

/-!
# The first page of the critical-band spectral sequence of a Morse–Bott function

Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function (`TauCeti.IsMorseBottFamily`)
on a compact boundaryless manifold `M`, and let `a : ℤ → ℝ` be monotone. The sublevels
`M_{a q} = {f ≤ a q}` filter `M`, and the spectral sequence of this filtered space
(`TauCeti.filteredSpaceSpectralSequence`) has on its first page (numbered `2` in the cohomological
indexing used there) at `(p, q)` the relative homology `Hₙ(M_{a (q + 1)}, M_{a q})` of the `q`th
band, where `p + q = -n`. Such a function has finitely many critical values
(`TauCeti.IsMorseBottFamily.finite_image_criticalPoints`), so it has a critical-band cut
(`TauCeti.exists_isCriticalBandCut_of_finite_image_criticalPoints`): a sequence `a` whose bands
each contain at most one critical value, starting below and ending above all values of `f`, so
that the filtration is finite and its spectral sequence converges to the singular homology of `M`
(`TauCeti.filteredSpaceSpectralSequencePageXIsoGradedOfFinite`). Over any ring `K`, in the
homological indexing, the objects of every late page are the graded pieces
`F_p Hₙ(M; K) / F_{p-1} Hₙ(M; K)` of the filtration of the homology of `M` by the images of the
homologies of the sublevels `{f ≤ a p}`
(`TauCeti.nonempty_filteredSpaceHomologicalSpectralSequence_page_X_iso_quotient_sublevel`).

This file identifies the first page with the attachments of Bott's theorem. If every critical value
of `f` in `[a q, a (q + 1)]` equals `c`, with `a q < c < a (q + 1)`, then crossing the level `c`
attaches the negative disc bundles `D j ε` of the critical submanifolds on that level, through
Morse–Bott normal forms `Θ j` of `f` on their normal bundles
(`TauCeti.IsMorseBottFamily.exists_sublevel_union_iUnion_negativeDiscBundle_deformation`). So the
object at `(p, q)` is the relative homology
`Hₙ(M_{c - ε} ∪ ⋃ j, Θ j (D j ε), M_{c - ε})` of the lower sublevel with these disc bundles
attached, for all small `ε > 0`
(`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle`, in the
namespace `TauCeti.IsMorseBottFamily`). In the homological indexing
(`TauCeti.filteredSpaceHomologicalSpectralSequence`), where the band `f⁻¹[a (p - 1), a p]` sits at
the position `p`, this reads: the relative homology of the attachment across `c` in degree `n` is
`E¹_{p,q}` with `p + q = n`
(`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`, in
the same namespace). When the band contains no critical value there are no
pieces on the level `c`, nothing is attached, and the object is zero, as for any smooth function
(`TauCeti.isZero_filteredSpaceSpectralSequence_page_two_X_of_forall_notMem`). When every piece is
a point, each disc bundle is a disc of dimension the Morse index, as in Milnor's cell attachment
theorem, through which the first page of a Morse function is free on its critical points
(`TauCeti.IsMorse.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma`).

The attachments split over the critical submanifolds, and each contributes the homology of the Thom
pair of its negative normal bundle. If the pieces `i j` have Morse indices `r j`, so that their
negative normal spaces form vector bundles `ν⁻ j` of rank `r j`, the object at `(p, q)` is the
coproduct of the groups `Hₙ(ν⁻ j, (ν⁻ j)₀)` over the pieces on the level `c`
(`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair`, in the namespace
`TauCeti.IsMorseBottFamily`). This is the form in which the Thom isomorphism computes the first
page from the homology of the critical submanifolds, shifted by their indices. When each `ν⁻ j`
has a Thom class with coefficients in a commutative ring `K`, for instance when it is oriented, the
object at `(p, q)` with coefficients in `K` is `∐ H_{n - r j}(S j; K)` over the pieces on the level
`c` with `r j ≤ n` (`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass`,
in the namespace `TauCeti.IsMorseBottFamily`). An oriented bundle has a Thom class over every `K`
(`TauCeti.VectorBundleOrientation.exists_isThomClass`), so for oriented negative normal bundles
this computes the first page over `ℤ`, as in Cohen, Iga and Norbury, Theorem 15.6. Over every
commutative ring `K`, `ℤ` included, and with no orientation of the negative normal bundles, the
twisted Thom isomorphism does so: the object at `(p, q)` is the coproduct of the groups
`H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces on the level `c` of index `r j ≤ n`, with
coefficients in the orientation local systems `o(ν⁻ j)` of their negative normal bundles
(`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology`, in the namespace
`TauCeti.IsMorseBottFamily`). In the homological indexing
(`TauCeti.filteredSpaceHomologicalSpectralSequence`), when `f⁻¹[a (p - 1), a p]` is a critical
band, the object `E¹_{p,q}` is the coproduct of the groups `H_{p + q - r j}(S j; o(ν⁻ j) ⊗ K)`
over the pieces with values in `(a (p - 1), a p]` of index `r j ≤ p + q`
(`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_sigma_twistedHomology`, in the
namespace `TauCeti.IsMorseBottFamily`): the relative homology of the attachment across the `p`th
critical level is `E¹` at the position `p` of its band, and its total degree is the degree of the
homology.

Over every commutative ring `K` this first page bounds the homology of `M`, with no hypothesis on
the differentials. Filter `Hₙ(M; K)` by the images `F_q Hₙ(M; K)` of the homology of the
sublevels `{f ≤ a q}` of a critical-band cut `a`. Then every graded piece
`F_{q+1} Hₙ(M; K) / F_q Hₙ(M; K)` is a subquotient of the coproduct of the groups
`H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with values in `(a q, a (q + 1)]` of index at most
`n`
(`nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap`, in the
namespace `TauCeti.IsMorseBottFamily`), since each graded piece of the abutment of a spectral
sequence is a subquotient of the first page
(`nonempty_subquotientPresentation_page_two_X_cokernel_abutmentFiltrationMap`, in the namespace
`CategoryTheory.Abelian.SpectralObject`).
When `a` starts below and ends above all values of `f`, so that `M` is compact, this filtration
runs from `0` to `Hₙ(M; K)`.

The identification of one band needs no compact manifold: for a Morse–Bott function it holds at
every compact band `f⁻¹[a q, a (q + 1)]` with a single critical value, and more generally whenever
the critical points of a compact band lie on finitely many disjoint compact nondegenerate critical
submanifolds on a level `c` inside it, with no global Morse–Bott family
(`nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle` and its
homological form
`nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`, in
the namespace `TauCeti.SmoothEmbedding`).

The field-valued dimension formulas for these pages and their graded pieces are in
`TauCeti.Geometry.Manifold.Morse.Bott.SpectralSequence.Dimension`.

Over any commutative ring `K`, `ℤ` included, the lacunary principle holds for the twisted homology
groups themselves, not only for their dimensions. Suppose that for every `n`, either
`H_{n - r j}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n`, or
`H_{n + 1 - r j}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n + 1`. Then, in the
namespace `TauCeti.IsMorseBottFamily`, the spectral sequence of a critical-band cut degenerates
(`filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero`),
and the graded piece `F_{q+1} Hₙ(M; K) / F_q Hₙ(M; K)` is the coproduct of the groups
`H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces with values in `(a q, a (q + 1)]` of index at
most `n`
(`nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero`).
Over `ℤ` the hypothesis asks for the vanishing of groups, so a piece whose twisted homology is a
nonzero torsion group, such as `H₀(S¹; o(ν⁻)) ≅ ℤ/2` for a Möbius negative normal line, counts as
present even though its twisted Betti numbers over `ℚ` vanish. This is the Morse–Bott counterpart
of `TauCeti.IsMorse.nonempty_cokernel_abutmentFiltrationMap_iso_sigma_of_forall_ne_add_one`, in
which every piece is a point.

Under the same hypothesis the ranks of the homology of `M` can be read off the pieces, when `K` is
a commutative noetherian ring with the rank-nullity property (`HasRankNullity`), such as `ℤ` or a
field. In the namespace `TauCeti.IsMorseBottFamily`, the graded piece
`F_{q+1} Hₙ(M; K) / F_q Hₙ(M; K)` has rank the sum of the ranks of the groups
`H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces in its band of index at most `n`
(`finrank_cokernel_abutmentFiltrationMap_of_forall_isZero_twistedHomology_or_isZero`), and on a
compact manifold, summing over the bands,
`rank Hₙ(M; K) = ∑ rank H_{n - r j}(S j; o(ν⁻ j) ⊗ K)` over the pieces of index at most `n`
(`finrank_singularHomology_eq_finsum_finrank_twistedHomology_of_forall_isZero_or_isZero`).

## Main results

In the namespace `TauCeti.SmoothEmbedding`:

* `nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle`: at a compact
  band whose critical points lie on finitely many compact Morse–Bott submanifolds on one level, the
  first page of the spectral sequence of the sublevel filtration is the relative homology of the
  lower sublevel with their negative disc bundles attached.
* `nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`:
  the same in the homological indexing, with this relative homology in degree `p + q` as `E¹_{p,q}`
  for the band at the position `p`.

In the namespace `TauCeti.IsMorseBottFamily`:

* `nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle`: at a compact
  band of a Morse–Bott function with one critical value `c`, the first page of the spectral
  sequence of the sublevel filtration is the relative homology of the lower sublevel with the
  negative disc bundles of the critical submanifolds on the level `c` attached.
* `nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle`:
  the same in the homological indexing, with this relative homology in degree `p + q` as `E¹_{p,q}`
  for the band at the position `p`.
* `nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair`: at such a band, the first
  page is the coproduct over the critical submanifolds on the level `c` of the homologies of the
  Thom pairs of their negative normal bundles.
* `nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass`: when the negative
  normal bundles have Thom classes over a commutative ring `K`, the first page with coefficients in
  `K` is the coproduct of the homologies `H_{n - r j}(S j; K)` of the pieces on the level `c`.
* `nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology`: at such a band,
  with coefficients in any commutative ring, `ℤ` included, the first page is the
  coproduct over the critical submanifolds on the level `c` of index at most `n` of their
  homologies in degree `n - r j` with coefficients in the orientation local systems of their
  negative normal bundles.
* The same for the `q`th band of a critical-band cut, indexed by the pieces with values in
  `(a q, a (q + 1)]`, is
  `nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut`
* `nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap`: with
  coefficients in any commutative ring, each graded piece of the homology of `M` for the sublevels
  of a critical-band cut is a subquotient of the twisted homology of the pieces in that band.
* `filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero` and
  `nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero`:
  over any commutative ring, degeneration and the graded pieces of the homology of `M` as
  coproducts of twisted homology groups, when in each pair of consecutive total degrees the twisted
  homology of the pieces vanishes in one of them.
* `finrank_cokernel_abutmentFiltrationMap_of_forall_isZero_twistedHomology_or_isZero` and
  `finrank_singularHomology_eq_finsum_finrank_twistedHomology_of_forall_isZero_or_isZero`: under
  the same hypothesis, over a commutative noetherian ring with the rank-nullity property such as
  `ℤ`, the ranks of the graded pieces and of the homology of a compact `M` are the sums of the ranks
  of the twisted homology groups of the pieces.

## References

* R. Bott, *Nondegenerate critical manifolds*, Annals of Mathematics 60 (1954), 248–261.
* R. L. Cohen, K. Iga and P. Norbury, *Topics in Morse theory: lecture notes*, 2006,
  Theorems 15.4 and 15.6.
* R. Bott, *Lectures on Morse theory, old and new*, Bulletin of the American Mathematical
  Society 7 (1982), 331–358, Section 1.
-/

public section

noncomputable section

open AlgebraicTopology Bundle CategoryTheory Function Limits Set
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

section Attachment

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' S P : ι → Type*}
  [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)] [∀ j, FiniteDimensional ℝ (E' j)]
  [∀ j, TopologicalSpace (H' j)] {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)}
  [∀ j, TopologicalSpace (S j)] [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

namespace SmoothEmbedding

/-- **The first page of the critical-band spectral sequence at a band of finitely many compact
Morse–Bott submanifolds.** Let `i j : S j → M`, for `j` in a finite index type, be nondegenerate
critical submanifolds of a smooth function `f` on a Hausdorff, second-countable,
finite-dimensional, boundaryless manifold, each modelled on its own boundaryless model, with `S j`
compact and nonempty, pairwise disjoint images and `f = c` along each of them. Let `g j` be a
smooth fibre metric on the normal bundle of `i j`. Let `a : ℤ → ℝ` be monotone, with
`a q < c < a (q + 1)`, such that the band `f⁻¹[a q, a (q + 1)]` is compact and all its critical
points lie on the submanifolds.

Then there are smooth partial diffeomorphisms `Θ j` from the total spaces of the normal bundles to
`M`, each defined on a neighbourhood of the zero section and sending it to `i j`, which put `f` in
the Morse–Bott normal form `f (Θ j v) = c + ½ Hessₛ (v, v)`, and an `ε₀ > 0` with the following
property. For every `0 < ε < ε₀` each negative disc bundle `D j ε` relative to `g j` lies in the
source of `Θ j`, and on the first page of the spectral sequence of the filtration
`q ↦ {f ≤ a q}`, the object at `(p, q)` with `p + q = -n` is the relative singular homology
`Hₙ({f ≤ c - ε} ∪ ⋃ j, Θ j (D j ε), {f ≤ c - ε})`, for every coefficient object. -/
theorem nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ} (hc : ∀ j s, f (i j s) = c)
    (hd : Pairwise (Disjoint on fun j ↦ range (i j))) (hcq : c ∈ Ioo (a q) (a (q + 1)))
    (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (a q) (a (q + 1)) ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ j s, Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j, ∀ x ∈ (Θ j).source, f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (pq : ℤ × ℤ),
          pq.2 = q → ∀ n : ℕ, pq.1 + pq.2 = -n →
            Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 2).X pq ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε)
                ).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn h hfs hc hd hcq.1
      hcq.2 hcompact hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R pq hq n hpq ↦ ?_⟩
  subst hq
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-- **The homological first page at a band of finitely many compact Morse–Bott submanifolds.**
Let `i j : S j → M`, for `j` in a finite index type, be nondegenerate critical submanifolds of a
smooth function `f` on a Hausdorff, second-countable, finite-dimensional, boundaryless manifold,
each modelled on its own boundaryless model, with `S j` compact and nonempty, pairwise disjoint
images and `f = c` along each of them. Let `g j` be a smooth fibre metric on the normal bundle of
`i j`. Let `a : ℤ → ℝ` be monotone, with `a (p - 1) < c < a p`, such that the band
`f⁻¹[a (p - 1), a p]` is compact and all its critical points lie on the submanifolds.

Then there are smooth partial diffeomorphisms `Θ j` from the total spaces of the normal bundles to
`M`, each defined on a neighbourhood of the zero section and sending it to `i j`, which put `f` in
the Morse–Bott normal form `f (Θ j v) = c + ½ Hessₛ (v, v)`, and an `ε₀ > 0` with the following
property. For every `0 < ε < ε₀` each negative disc bundle `D j ε` relative to `g j` lies in the
source of `Θ j`, and in the homological spectral sequence of the filtration `p ↦ {f ≤ a p}`
(`TauCeti.filteredSpaceHomologicalSpectralSequence`), the object `E¹_{p,q}` is the relative
singular homology `H_{p+q}({f ≤ c - ε} ∪ ⋃ j, Θ j (D j ε), {f ≤ c - ε})`, for every coefficient
object. So the relative homology of the attachment across the level `c` is `E¹` at the position
`p` of its band, and its degree is the total degree `p + q`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [Finite ι] [∀ j, (J j).Boundaryless]
    [∀ j, CompactSpace (S j)] [∀ j, Nonempty (S j)]
    (h : ∀ j, (i j).IsNondegenerateCriticalSubmanifold f) (hfs : ContMDiff I 𝓘(ℝ) ∞ f)
    {a : ℤ → ℝ} (ha : Monotone a) {p : ℤ} {c : ℝ} (hc : ∀ j s, f (i j s) = c)
    (hd : Pairwise (Disjoint on fun j ↦ range (i j))) (hcp : c ∈ Ioo (a (p - 1)) (a p))
    (hcompact : IsCompact (f ⁻¹' Icc (a (p - 1)) (a p)))
    (hcrit : criticalPoints I f ∩ f ⁻¹' Icc (a (p - 1)) (a p) ⊆ ⋃ j, range (i j))
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ j s, zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ j s, Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j, ∀ x ∈ (Θ j).source, f (Θ j x) = c + 2⁻¹ * (h j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j, (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (q : ℤ)
          (n : ℕ), p + q = n →
            Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 1).X (p, q) ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h j).negativeDiscBundle hn (P j) (g j).toRiemannianMetric ε)
                ).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn h hfs hc hd hcp.1
      hcp.2 hcompact hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R q n hpq ↦ ?_⟩
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) p q (p - 1) p rfl rfl n hpq ≪≫ e⟩

end SmoothEmbedding

namespace IsMorseBottFamily

/-- **The first page of the critical-band spectral sequence of a Morse–Bott function.** Let the
family `i j : S j → M` exhibit `f` as a Morse–Bott function (`TauCeti.IsMorseBottFamily`) on a
Hausdorff second-countable boundaryless manifold, not necessarily compact, with pieces modelled on
boundaryless models, and let `g j` be a smooth fibre metric on the normal bundle of `i j`. Let
`a : ℤ → ℝ` be monotone, and let `a q < c < a (q + 1)` be such that the band `f⁻¹[a q, a (q + 1)]`
is compact and every critical point of `f` in it lies on the level `c`. Index the pieces on that
level by `{j // ∀ s, f (i j s) = c}`.

Then there are smooth partial diffeomorphisms `Θ j` from the total spaces of the normal bundles of
these pieces to `M`, each defined on a neighbourhood of the zero section and sending it to `i j`,
which put `f` in the Morse–Bott normal form `f (Θ j v) = c + ½ Hessₛ (v, v)`, and an `ε₀ > 0` with
the following property. For every `0 < ε < ε₀` each negative disc bundle `D j ε` relative to `g j`
lies in the source of `Θ j`, and on the first page of the spectral sequence of the filtration
`q ↦ {f ≤ a q}`, the object at `(p, q)` with `p + q = -n` is the relative singular homology
`Hₙ({f ≤ c - ε} ∪ ⋃ j, Θ j (D j ε), {f ≤ c - ε})`, for every coefficient object. -/
theorem nonempty_filteredSpaceSpectralSequence_page_two_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j : {j // ∀ s, f (i j s) = c}, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j : {j // ∀ s, f (i j s) = c}, ∀ x ∈ (Θ j).source, f (Θ j x) =
        c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j : {j // ∀ s, f (i j s) = c},
          (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn (P j)
            (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (pq : ℤ × ℤ),
          pq.2 = q → ∀ n : ℕ, pq.1 + pq.2 = -n →
            Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 2).X pq ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn
                    (P j) (g j).toRiemannianMetric ε)).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    h.nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn hc.1 hc.2 hcompact
      hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R pq hq n hpq ↦ ?_⟩
  subst hq
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-- **The homological first page of the critical-band spectral sequence of a Morse–Bott
function.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott function
(`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless manifold, not
necessarily compact, with pieces modelled on boundaryless models, and let `g j` be a smooth fibre
metric on the normal bundle of `i j`. Let `a : ℤ → ℝ` be monotone, and let `a (p - 1) < c < a p` be
such that the band `f⁻¹[a (p - 1), a p]` is compact and every critical point of `f` in it lies on
the level `c`. Index the pieces on that level by `{j // ∀ s, f (i j s) = c}`.

Then there are smooth partial diffeomorphisms `Θ j` from the total spaces of the normal bundles of
these pieces to `M`, each defined on a neighbourhood of the zero section and sending it to `i j`,
which put `f` in the Morse–Bott normal form `f (Θ j v) = c + ½ Hessₛ (v, v)`, and an `ε₀ > 0` with
the following property. For every `0 < ε < ε₀` each negative disc bundle `D j ε` relative to `g j`
lies in the source of `Θ j`, and in the homological spectral sequence of the filtration
`p ↦ {f ≤ a p}` (`TauCeti.filteredSpaceHomologicalSpectralSequence`), the object `E¹_{p,q}` is the
relative singular homology `H_{p+q}({f ≤ c - ε} ∪ ⋃ j, Θ j (D j ε), {f ≤ c - ε})`, for every
coefficient object. So the relative homology of the attachment across the level `c` is `E¹` at the
position `p` of its band, and its degree is the total degree `p + q`. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_iUnion_negativeDiscBundle
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {p : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a (p - 1)) (a p)) (hcompact : IsCompact (f ⁻¹' Icc (a (p - 1)) (a p)))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a (p - 1)) (a p) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    ∃ Θ : ∀ j : {j // ∀ s, f (i j s) = c}, PartialDiffeomorph ((J j).prod 𝓘(ℝ, P j)) I
        (TotalSpace (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn) M ∞,
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s ∈ (Θ j).source) ∧
      (∀ (j : {j // ∀ s, f (i j s) = c}) s,
        Θ j (zeroSection (P j) (fun s ↦ (i j).isImmersion.NormalSpace s hn) s) = i j s) ∧
      (∀ j : {j // ∀ s, f (i j s) = c}, ∀ x ∈ (Θ j).source, f (Θ j x) =
        c + 2⁻¹ * (h.isNondegenerateCriticalSubmanifold j).normalHessian hn x.proj x.snd x.snd) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        (∀ j : {j // ∀ s, f (i j s) = c},
          (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn (P j)
            (g j).toRiemannianMetric ε ⊆ (Θ j).source) ∧
        ∀ {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (q : ℤ)
          (n : ℕ), p + q = n →
            Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) R
                ((sublevel_mono f).comp ha)).page 1).X (p, q) ≅
              (TopPair.ofInclusion (X := TopCat.of M) (subset_union_left :
                {y | f y ≤ c - ε} ⊆ {y | f y ≤ c - ε} ∪
                  ⋃ j, Θ j '' (h.isNondegenerateCriticalSubmanifold j).negativeDiscBundle hn
                    (P j) (g j).toRiemannianMetric ε)).singularHomology R n) := by
  obtain ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, hmain⟩ :=
    h.nonempty_singularHomology_sublevelPair_iso_iUnion_negativeDiscBundle hn hc.1 hc.2 hcompact
      hcrit hdim g
  refine ⟨Θ, hΘz, hΘi, hΘf, ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨hD, hiso⟩ := hmain ε hε
  refine ⟨hD, fun {A} _ _ _ R q n hpq ↦ ?_⟩
  obtain ⟨e⟩ := hiso R n
  exact ⟨filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) p q (p - 1) p rfl rfl n hpq ≪≫ e⟩

end IsMorseBottFamily

end Attachment

section ThomPair

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- **The first page of the critical-band spectral sequence of a Morse–Bott function is the sum of
the homologies of the Thom pairs of the negative normal bundles.** Let the family `i j : S j → M`
exhibit `f` as a Morse–Bott function (`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable
boundaryless manifold, not necessarily compact, with pieces modelled on boundaryless models and
Morse index `r j` at every point of `i j`, and let `g j` be a smooth fibre metric on the normal
bundle of `i j`. Give the total space of the negative normal spaces relative to `g j` the topology
of a subspace of the normal bundle, so that they form a vector bundle `ν⁻ j` of rank `r j` over
`S j`. Let `a : ℤ → ℝ` be monotone, and let `a q < c < a (q + 1)` be such that the band
`f⁻¹[a q, a (q + 1)]` is compact and every critical point of `f` in it lies on the level `c`.

Then on the first page of the spectral sequence of the filtration `q ↦ {f ≤ a q}`, the object at
`(p, q)` with `p + q = -n` is the coproduct, over the pieces on the level `c`, of the relative
homologies `Hₙ(ν⁻ j, (ν⁻ j)₀)` of their Thom pairs, for every coefficient object. -/
theorem IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_thomPair
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    (g : letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
      letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
        fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
      ∀ j, ContMDiffRiemannianMetric (J j) ∞ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn)
    {r : ι → ℕ} (hr : ∀ j s, manifoldMorseIndex I f (i j s) = r j)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A] (R : A) (pq : ℤ × ℤ)
    (hq : pq.2 = q) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    letI : ∀ j, FiberBundle (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceFiberBundle hn (hdim j)
    letI : ∀ j, VectorBundle ℝ (P j) fun s ↦ (i j).isImmersion.NormalSpace s hn :=
      fun j ↦ (i j).normalSpaceVectorBundle hn (hdim j)
    letI : ∀ j, TopologicalSpace (TotalSpace (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s) :=
      fun j ↦ subbundleTopology (P j)
        ((h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn (g j).toRiemannianMetric)
    -- The pieces on the level `c` are finitely many, so the coproduct exists in `A`.
    haveI := h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ id
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) R
        ((sublevel_mono f).comp ha)).page 2).X pq ≅
      ∐ fun j : {j // ∀ s, f (i j s) = c} ↦ (thomPair (Fin (r j) → ℝ)
        fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
          (g j).toRiemannianMetric s).singularHomology R n) := by
  subst hq
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_thomPair hn hc.1 hc.2 hcompact
    hcrit hdim g hr R n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) R
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

end ThomPair

section ThomClass

variable {E M : Type u} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {ι : Type*} {E' H' P : ι → Type*}
  {S : ι → Type u} [∀ j, NormedAddCommGroup (E' j)] [∀ j, NormedSpace ℝ (E' j)]
  [∀ j, FiniteDimensional ℝ (E' j)] [∀ j, TopologicalSpace (H' j)]
  {J : ∀ j, ModelWithCorners ℝ (E' j) (H' j)} [∀ j, TopologicalSpace (S j)]
  [∀ j, ChartedSpace (H' j) (S j)] [∀ j, IsManifold (J j) ∞ (S j)]
  [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℝ (P j)] [∀ j, FiniteDimensional ℝ (P j)]
  {f : M → ℝ} {i : ∀ j, SmoothEmbedding (J j) I ∞ (S j) M} (hn : (∞ : ℕ∞ω) ≠ 0)

/-- **The first page of the critical-band spectral sequence of a Morse–Bott function from Thom
classes of the negative normal bundles.** Let the family `i j : S j → M` exhibit `f` as a
Morse–Bott function (`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless
manifold, not necessarily compact, with pieces modelled on boundaryless models, and let `K` be a
commutative ring. Suppose that for each piece `S j` the negative normal bundle, relative to some
smooth fibre metric on the normal bundle, has rank `r j` and a Thom class with coefficients in `K`,
as it does over every `K`, for instance `ℤ`, when it is oriented
(`TauCeti.VectorBundleOrientation.exists_isThomClass`). Let `a : ℤ → ℝ` be monotone, and let
`a q < c < a (q + 1)` be such that the band `f⁻¹[a q, a (q + 1)]` is compact and every critical
point of `f` in it lies on the level `c`.

Then on the first page of the spectral sequence of the filtration `q ↦ {f ≤ a q}` with
coefficients in `K`, the object at `(p, q)` with `p + q = -n` is `∐ H_{n - r j}(S j; K)`, the
coproduct running over the pieces on the level `c` with `r j ≤ n`. -/
theorem
    IsMorseBottFamily.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_of_isThomClass
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
    (hdim : ∀ j, Module.finrank ℝ (P j) = Module.finrank ℝ E - Module.finrank ℝ (E' j))
    {r : ι → ℕ} {K : Type u} [CommRing K]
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
    (pq : ℤ × ℤ) (hq : pq.2 = q) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
    -- The pieces on the level `c` are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) = c) ∧ r j ≤ n} :=
      h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ And.left
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 2).X pq ≅
      ∐ fun j : {j // (∀ s, f (i j s) = c) ∧ r j ≤ n} ↦
        ((singularHomologyFunctor (ModuleCat.{u} K) (n - r j)).obj (ModuleCat.of K K)).obj
          (TopCat.of (S j))) := by
  subst hq
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_of_isThomClass hn hdim hK
    hc.1 hc.2 hcompact hcrit n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

end ThomClass

section TwistedHomology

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

/-- **The first page of the critical-band spectral sequence of a Morse–Bott function, with
orientation-twisted coefficients.** Let the family `i j : S j → M` exhibit `f` as a Morse–Bott
function (`TauCeti.IsMorseBottFamily`) on a Hausdorff second-countable boundaryless manifold, not
necessarily compact, with pieces modelled on boundaryless models, and let `g j` be a smooth fibre
metric on the normal bundle of `i j`. Suppose that the negative normal spaces relative to `g j` have
continuous local frames indexed by a finite type `κ j`, so that they form the negative normal bundle
`ν⁻ j` of rank `|κ j|`, the index of the piece. Let `a : ℤ → ℝ` be monotone, let
`a q < c < a (q + 1)` be such that the band `f⁻¹[a q, a (q + 1)]` is compact and every critical
point of `f` in it lies on the level `c`, and let `K` be a commutative ring, for instance `ℤ`. The
manifolds, the frame index types and the ring lie in one universe.

Then on the first page of the spectral sequence of the filtration `q ↦ {f ≤ a q}` with
coefficients in `K`, the object at `(p, q)` with `p + q = -n` is the coproduct, over the pieces on
the level `c` of index `|κ j| ≤ n`, of the homologies `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` with
coefficients in the orientation local systems `o(ν⁻ j)`. No orientation of the bundles `ν⁻ j` is
assumed. -/
theorem nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology
    [T2Space M] [SecondCountableTopology M] [∀ j, (J j).Boundaryless]
    (h : IsMorseBottFamily i f) {a : ℤ → ℝ} (ha : Monotone a) {q : ℤ} {c : ℝ}
    (hc : c ∈ Ioo (a q) (a (q + 1))) (hcompact : IsCompact (f ⁻¹' Icc (a q) (a (q + 1))))
    (hcrit : ∀ x ∈ criticalPoints I f, f x ∈ Icc (a q) (a (q + 1)) → f x = c)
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
    (K : Type u) [CommRing K] (pq : ℤ × ℤ) (hq : pq.2 = q) (n : ℕ)
    (hpq : pq.1 + pq.2 = -n) :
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
    -- The pieces on the level `c` are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_apply_eq hcompact (Ioo_subset_Icc_self hc) fun _ ↦ And.left
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 2).X pq ≅
      ∐ fun j : {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ n} ↦
        twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j))) := by
  subst hq
  obtain ⟨e⟩ := h.nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology hn hc.1 hc.2
    hcompact hcrit hdim g hV K n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-! #### Convergence over any ring -/

section CriticalBandCut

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

/-- **The first page of a critical-band cut over any ring.** Let the family `i j : S j → M` exhibit
`f` as a Morse–Bott function on a Hausdorff second-countable boundaryless manifold, with pieces
modelled on boundaryless models, let `g j` be smooth fibre metrics on the normal bundles of the
pieces, and let the negative normal spaces relative to `g j` have continuous local frames indexed
by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of rank `|κ j|`. Let
`K` be a commutative ring and `a : ℤ → ℝ` a critical-band cut of `f`. Then on the first page of the
spectral sequence of the filtration `q ↦ {f ≤ a q}` with coefficients in `K`, the object at
`(p, q)` with `p + q = -n` is the coproduct of the twisted homologies
`H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` over the pieces with values in `(a q, a (q + 1)]` of index at
most `n`. -/
theorem
    nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut
    (ha : IsCriticalBandCut I f a) (pq : ℤ × ℤ) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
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
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
        Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc (ha.isCriticalBand pq.2).isCompact
        fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq ≅
      (∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
          Fintype.card (κ j) ≤ n} ↦
        twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j)))) := by
  obtain ⟨e⟩ :=
    nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand hn h hdim g
      hV K (ha.isCriticalBand pq.2) n
  exact ⟨filteredSpaceSpectralSequenceFirstPageXIso (Y := TopCat.of M) (ModuleCat.of K K)
    ((sublevel_mono f).comp ha.monotone) pq pq.2 (pq.2 + 1) rfl rfl _ rfl n hpq ≪≫ e⟩

/-- **The homological first page of a critical band over any ring.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a Hausdorff second-countable boundaryless
manifold, with pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and let the negative normal spaces relative to `g j` have continuous
local frames indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of
rank `|κ j|`. Let `K` be a commutative ring, `a : ℤ → ℝ` monotone and `f⁻¹[a (p - 1), a p]` a
critical band of `f`. Then in the homological spectral sequence of the filtration `p ↦ {f ≤ a p}`
with coefficients in `K` (`TauCeti.filteredSpaceHomologicalSpectralSequence`), the object
`E¹_{p,q}` is the coproduct of the twisted homologies `H_{p + q - |κ j|}(S j; o(ν⁻ j) ⊗ K)` over
the pieces with values in `(a (p - 1), a p]` of index at most `p + q`. So the first index `p` is
the position of the band in the filtration, not the index of the pieces. -/
theorem nonempty_filteredSpaceHomologicalSpectralSequence_page_one_X_iso_sigma_twistedHomology
    (ha : Monotone a) {p : ℤ} (hband : IsCriticalBand I f (a (p - 1)) (a p)) (q : ℤ) (n : ℕ)
    (hpq : p + q = n) :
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
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a (p - 1)) (a p)) ∧ Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc hband.isCompact fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (((filteredSpaceHomologicalSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha)).page 1).X (p, q) ≅
      (∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a (p - 1)) (a p)) ∧ Fintype.card (κ j) ≤ n} ↦
        twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j)))) := by
  obtain ⟨e⟩ :=
    nonempty_singularHomology_sublevelPair_iso_sigma_twistedHomology_of_isCriticalBand hn h hdim g
      hV K hband n
  exact ⟨filteredSpaceHomologicalSpectralSequenceFirstPageXIso (Y := TopCat.of M)
    (ModuleCat.of K K) ((sublevel_mono f).comp ha) p q (p - 1) p rfl rfl n hpq ≪≫ e⟩

open Abelian in
/-- **The graded homology of a Morse–Bott function over any ring.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a Hausdorff second-countable boundaryless
manifold, with pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and let the negative normal spaces relative to `g j` have continuous
local frames indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of
rank `|κ j|`, the index of the piece. Let `K` be a commutative ring, for instance `ℤ`, and let
`a : ℤ → ℝ` be a critical-band cut of `f`. Filter `Hₙ(M; K)` by the images `F_q Hₙ` of the
homology of the sublevels `{f ≤ a q}`. Then each graded piece `F_{q+1} Hₙ / F_q Hₙ` is a
subquotient of the coproduct of the twisted homologies `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` over the
pieces with values in `(a q, a (q + 1)]` of index at most `n`. No orientation of the bundles `ν⁻ j`
is assumed. The graded piece is written as the cokernel of the inclusion `F_q Hₙ ⟶ F_{q+1} Hₙ` of
the filtration of the abutment of the spectral sequence, which is `Hₙ(M)` in total degree
`p + q = -n` (`TauCeti.chainFiltrationAbutmentIso`). When `a` starts below and ends above all
values of `f`, the filtration runs from `0` to `Hₙ(M; K)`
(`CochainComplex.isZero_filtrationAbutmentFiltration` and
`CochainComplex.isIso_filtrationAbutmentFiltrationι`). -/
theorem nonempty_subquotientPresentation_sigma_twistedHomology_cokernel_abutmentFiltrationMap
    (ha : IsCriticalBandCut I f a) (pq : ℤ × ℤ) (n : ℕ) (hpq : pq.1 + pq.2 = -n) :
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
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
        Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc (ha.isCriticalBand pq.2).isCompact
        fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (SubquotientPresentation (C := ModuleCat.{u} K)
      (∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
          Fintype.card (κ j) ≤ n} ↦
        twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j)))
      (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)))) := by
  obtain ⟨e₂⟩ :=
    nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut
      hn h hdim g hV K ha pq n hpq
  -- The graded piece is a subquotient of the first page.
  obtain ⟨P⟩ :=
    SpectralObject.nonempty_subquotientPresentation_page_two_X_cokernel_abutmentFiltrationMap
      (filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)) pq
  exact ⟨((SubquotientPresentation.refl _).mapIso e₂.symm).trans P⟩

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

/-! #### Lacunary degeneration over any ring -/

section Lacunary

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

/-- If in each total degree `n` either every piece of index at most `n` or every piece of index at
most `n + 1` has vanishing twisted homology in the complementary degree, then of two positions of
the first page whose total degrees differ by one, at least one carries the zero object. -/
private theorem isZero_or_isZero_page_two_X_twistedHomology (ha : IsCriticalBandCut I f a)
    {pq pq' : ℤ × ℤ} (hdeg : pq.1 + pq.2 + 1 = pq'.1 + pq'.2) :
    IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq) ∨
      IsZero (((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).page 2).X pq') := by
  rcases lt_or_ge 0 (pq'.1 + pq'.2) with hpos | hle
  · exact Or.inr (isZero_filteredSpaceSpectralSequence_page_two_X _ _ pq' hpos)
  obtain ⟨m, hm⟩ := Int.exists_eq_neg_ofNat hle
  obtain ⟨c, hc, hcrit⟩ := (ha.isCriticalBand pq.2).exists_mem_Ioo_forall_eq
  obtain ⟨c', hc', hcrit'⟩ := (ha.isCriticalBand pq'.2).exists_mem_Ioo_forall_eq
  -- The two positions have total degrees `-(m + 1)` and `-m`; each is the coproduct of the
  -- twisted homologies of the pieces on its critical level in the complementary degrees.
  obtain ⟨e⟩ := h.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology hn
    ha.monotone hc (ha.isCriticalBand pq.2).isCompact hcrit hdim g hV K pq rfl (m + 1)
    (by push_cast; lia)
  obtain ⟨e'⟩ := h.nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology hn
    ha.monotone hc' (ha.isCriticalBand pq'.2).isCompact hcrit' hdim g hV K pq' rfl m hm
  have : Finite {j // (∀ s, f (i j s) = c) ∧ Fintype.card (κ j) ≤ m + 1} :=
    h.finite_subtype_of_forall_apply_eq (ha.isCriticalBand pq.2).isCompact (Ioo_subset_Icc_self hc)
      fun _ ↦ And.left
  have : Finite {j // (∀ s, f (i j s) = c') ∧ Fintype.card (κ j) ≤ m} :=
    h.finite_subtype_of_forall_apply_eq (ha.isCriticalBand pq'.2).isCompact
      (Ioo_subset_Icc_self hc') fun _ ↦ And.left
  rcases hlac m with hz | hz
  · refine Or.inr (IsZero.of_iso ?_ e')
    exact (IsZero.iff_id_eq_zero _).2
      (Sigma.hom_ext _ _ fun j ↦ (hz j.val j.property.2).eq_of_src _ _)
  · refine Or.inl (IsZero.of_iso ?_ e)
    exact (IsZero.iff_id_eq_zero _).2
      (Sigma.hom_ext _ _ fun j ↦ (hz j.val j.property.2).eq_of_src _ _)

/-- **Lacunary degeneration over any ring.** Let the family `i j : S j → M` exhibit `f` as a
Morse–Bott function on a Hausdorff second-countable boundaryless manifold, with pieces modelled on
boundaryless models, let `g j` be smooth fibre metrics on the normal bundles of the pieces, and let
the negative normal spaces relative to `g j` have continuous local frames indexed by a finite type
`κ j`, so that they form the negative normal bundle `ν⁻ j` of rank `|κ j|`, the index of the piece.
Let `K` be a commutative ring, for instance `ℤ`, and let `a : ℤ → ℝ` be a critical-band cut of `f`.
Suppose that for every `n`, either `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index
at most `n`, or `H_{n + 1 - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at most `n + 1`.
Then every differential on every page of the spectral sequence of the filtration `q ↦ {f ≤ a q}`
with coefficients in `K` vanishes. -/
theorem filteredSpaceSpectralSequence_page_d_eq_zero_of_forall_isZero_twistedHomology_or_isZero
    (ha : IsCriticalBandCut I f a) (r : ℤ) (hr : 2 ≤ r) (pq pq' : ℤ × ℤ) :
    ((filteredSpaceSpectralSequence (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha.monotone)).page r).d pq pq' = 0 :=
  SpectralSequence.page_d_eq_zero_of_isZero_or_isZero _
    (fun _ _ ↦ h.isZero_or_isZero_page_two_X_twistedHomology hn hdim g hV K hlac ha) r hr pq pq'

/-- **The graded homology of a lacunary Morse–Bott function over any ring.** Let the family
`i j : S j → M` exhibit `f` as a Morse–Bott function on a Hausdorff second-countable boundaryless
manifold, with pieces modelled on boundaryless models, let `g j` be smooth fibre metrics on the
normal bundles of the pieces, and let the negative normal spaces relative to `g j` have continuous
local frames indexed by a finite type `κ j`, so that they form the negative normal bundle `ν⁻ j` of
rank `|κ j|`, the index of the piece. Let `K` be a commutative ring, for instance `ℤ`, and let
`a : ℤ → ℝ` be a critical-band cut of `f` starting below and ending above all values of `f`; then
`M` is compact. Filter `Hₙ(M; K)` by the images `F_q Hₙ` of the homology of the sublevels
`{f ≤ a q}`. Suppose that for every `n`, either `H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every
piece of index at most `n`, or `H_{n + 1 - |κ j|}(S j; o(ν⁻ j) ⊗ K) = 0` for every piece of index at
most `n + 1`. Then the graded piece `F_{q+1} Hₙ / F_q Hₙ` is the coproduct of the twisted homologies
`H_{n - |κ j|}(S j; o(ν⁻ j) ⊗ K)` over the pieces with values in `(a q, a (q + 1)]` of index at most
`n`. No orientation of the bundles `ν⁻ j` is assumed. The graded piece is written as the cokernel of
the inclusion `F_q Hₙ ⟶ F_{q+1} Hₙ` of the filtration of the abutment of the spectral sequence,
which is `Hₙ(M)` in total degree `p + q = -n` (`TauCeti.chainFiltrationAbutmentIso`). -/
theorem nonempty_cokernel_abutmentFiltrationMap_iso_sigma_twistedHomology_of_forall_isZero_or_isZero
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
    -- The pieces in the compact band are finitely many, so the coproduct exists.
    haveI : Finite {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
        Fintype.card (κ j) ≤ n} :=
      h.finite_subtype_of_forall_mem_Icc (ha.isCriticalBand pq.2).isCompact
        fun _ hj s ↦ Ioc_subset_Icc_self (hj.1 s)
    Nonempty (cokernel ((filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
        ((sublevel_mono f).comp ha.monotone)).abutmentFiltrationMap pq.2 (pq.1 + pq.2)) ≅
      ∐ fun j : {j // (∀ s, f (i j s) ∈ Ioc (a pq.2) (a (pq.2 + 1))) ∧
          Fintype.card (κ j) ≤ n} ↦
        twistedHomology (signLocalSystem (κ j → ℝ)
          (fun s ↦ (h.isNondegenerateCriticalSubmanifold j).negativeNormalSpace hn
            (g j).toRiemannianMetric s) K
          ((Fintype.card_fin _).trans (finrank_fintype_fun_eq_card ℝ).symm))
          (n - Fintype.card (κ j))) := by
  obtain ⟨e₂⟩ :=
    nonempty_filteredSpaceSpectralSequence_page_two_X_iso_sigma_twistedHomology_of_isCriticalBandCut
      hn h hdim g hV K ha pq n hpq
  obtain ⟨e⟩ := nonempty_cokernel_abutmentFiltrationMap_iso_page_two_X_of_isZero_or_isZero
    (Y := TopCat.of M) (ModuleCat.of K K) ((sublevel_mono f).comp ha.monotone)
    (eq_empty_of_forall_notMem fun x hx ↦ (hq₀ x).not_ge hx) (eq_univ_of_forall hq₁)
    (fun _ hpq' ↦ hpq'.elim (h.isZero_or_isZero_page_two_X_twistedHomology hn hdim g hV K hlac ha)
      fun h' ↦ (h.isZero_or_isZero_page_two_X_twistedHomology hn hdim g hV K hlac ha h').symm)
  exact ⟨e ≪≫ e₂⟩

/-! #### Ranks over a noetherian ring -/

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
  -- The abutment in degree `-n` is `Hₙ(M; K)`, filtered with `F_{q₀} = 0` and `F_{max q₀ q₁}`
  -- everything.
  let e : (filteredSpaceSpectralObject (Y := TopCat.of M) (ModuleCat.of K K)
      ((sublevel_mono f).comp ha.monotone)).abutment (-n) ≅
      ((singularHomologyFunctor (ModuleCat.{u} K) n).obj (ModuleCat.of K K)).obj (TopCat.of M) :=
    chainFiltrationAbutmentIso
      ((singularChainComplexFunctor (ModuleCat.{u} K)).obj (ModuleCat.of K K))
      ((sublevel_mono f).comp ha.monotone) n
  have := FiniteCWType.of_isManifold (I := I) (M := M)
  have := finite_singularHomology_of_finiteCWType M (ModuleCat.of K K) n
  have := Module.Finite.equiv e.symm.toLinearEquiv
  rw [← e.toLinearEquiv.finrank_eq, (filteredSpaceSpectralObject (Y := TopCat.of M)
    (ModuleCat.of K K) ((sublevel_mono f).comp ha.monotone)).finrank_abutment_eq_sum
    (le_max_left q₀ q₁)
    (CochainComplex.isZero_filtrationAbutmentFiltration _ _
      (singularChainFiltration_eq_bot _ (eq_empty_of_forall_notMem fun x hx ↦
        (hq₀ x).not_ge hx)) _)
    (CochainComplex.isIso_filtrationAbutmentFiltrationι _ _
      (chainFiltration_eq_top _ (eq_univ_of_forall hq₁')) _)]
  -- Each graded piece has the rank of the pieces in its band, and every piece lies in one band.
  refine (Finset.sum_congr rfl fun q _ ↦ ?_).trans
    (h.sum_Ico_finsum_mem_Ioc_eq_finsum hn ha.monotone hq₀ hq₁' _ _)
  rw [← sub_add_cancel (-(n : ℤ)) q]
  exact h.finrank_cokernel_abutmentFiltrationMap_of_forall_isZero_twistedHomology_or_isZero
    hn hdim g hV K hlac ha hq₀ hq₁' (-n - q, q) n (by simp)

end Lacunary

end CriticalBandCut

end IsMorseBottFamily

end TwistedHomology

end TauCeti
