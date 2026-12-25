/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Colimits
public import TauCeti.AlgebraicTopology.Cellular.Dimension
public import TauCeti.AlgebraicTopology.Singular.Triple.Free
public import TauCeti.Geometry.Manifold.Morse.Cell.Band
import TauCeti.Geometry.Manifold.Morse.CriticalPoints.Band

/-!
# Homology in the degree of the largest Morse index, and cohomology above it

Let `f` be a Morse function on a boundaryless finite-dimensional manifold `M`, and let `a ≤ b` be
regular values with compact band `f⁻¹[a, b]`. If every critical point of `f` in the band has index
at most `d`, then the sublevel `M_b = {f ≤ b}` is obtained from `M_a = {f ≤ a}`, up to homotopy, by
attaching cells of dimension at most `d`. The relative singular homology `Hₙ(M_b, M_a)` then
vanishes for `n > d`
(`TauCeti.IsMorse.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le`), and this file
adds that in the top degree `d`:

* `H_d(M_b, M_a; R)` is projective for every projective coefficient object `R` of a hereditary
  abelian category with coproducts
  (`TauCeti.IsMorse.projective_singularHomology_sublevelPair_of_manifoldMorseIndex_le`);
* `H_d(M_b, M_a; V)` is a free `k`-module for every projective module `V` (for instance a free
  module) over a principal ideal ring `k` without zero divisors in any universe; for instance
  `H_d(M_b, M_a; ℤ)` is free abelian
  (`TauCeti.IsMorse.free_singularHomology_sublevelPair_of_manifoldMorseIndex_le`).

The same holds for a compact regular sublevel `M_b` (requiring no compactness of the ambient
manifold `M`, as for Morse or pseudoconvex exhaustions on noncompact manifolds:
`TauCeti.IsMorse.projective_singularHomology_sublevel_of_manifoldMorseIndex_le`,
`TauCeti.IsMorse.free_singularHomology_sublevel_of_manifoldMorseIndex_le`), and on a compact
manifold, which is itself such a band
(`TauCeti.IsMorse.projective_singularHomology_of_compactSpace_of_manifoldMorseIndex_le`,
`TauCeti.IsMorse.free_singularHomology_of_compactSpace_of_manifoldMorseIndex_le`). Freeness also
holds for a proper Morse function bounded below on a possibly noncompact `M`, all of whose critical
points have index at most `d` (`TauCeti.IsMorse.free_singularHomology_of_manifoldMorseIndex_le`).
Then `H_d(M; V)` is the colimit of the homology of a regular sublevel exhaustion
`M_{a₀} ⊆ M_{a₁} ⊆ ⋯`; the vanishing of `H_{d+1}(M_{a_{j+1}}, M_{a_j})` makes the maps
`H_d(M_{a_j}) → H_d(M_{a_{j+1}})` injective, with cokernels embedded in the free modules
`H_d(M_{a_{j+1}}, M_{a_j})`, and such a colimit is free (`ModuleCat.free_of_isColimit`).

Together with the vanishing of homology above `d`, the universal coefficient theorem over a
hereditary commutative ring `k` (in any universe, including `ℤ`) then shows that cohomology vanishes
above degree `d` for every projective `k`-module `V` and every `k`-module `N`: for compact bands,
for compact regular sublevels (without ambient compactness), for compact manifolds, and (over a
principal ideal ring without zero divisors) for manifolds with a proper Morse function bounded below
(`TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_le`,
`TauCeti.IsMorse.isZero_singularCohomology_sublevel_of_manifoldMorseIndex_le`,
`TauCeti.IsMorse.isZero_singularCohomology_of_compactSpace_of_manifoldMorseIndex_le` and
`TauCeti.IsMorse.isZero_singularCohomology_of_manifoldMorseIndex_le`). In degree `d + 1` this uses
projectivity/freeness of `H_d`, which kills the term `Ext¹(H_d, N)`. None of these statements says
that the degree-`d` integral cohomology is torsion-free: it contains `Ext¹(H_{d-1}, ℤ)`, which can
be nonzero. For instance `H^N(ℝℙᴺ; ℤ) ≅ ℤ/2` for even `N ≥ 2`
(`TauCeti.RealProjectiveSpace.not_isAddTorsionFree_singularCohomology_succ_int`).

Projectivity and freeness are proved along Milnor's induction over the critical levels,
`TauCeti.IsMorse.band_induction`, together with the vanishing of `H_{d+1}`. Across one critical
level the pair has the relative homology of a finite CW pair with one `i`-cell for each critical
point of index `i` (`TauCeti.IsMorse.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair`),
which has no `(d + 1)`-cells; there vanishing is
`TauCeti.isZero_singularHomology_complexBasePair_of_isEmpty_cell`, projectivity is
`TauCeti.projective_singularHomology_complexBasePair_of_isEmpty_cell`, and freeness is
`TauCeti.free_singularHomology_complexBasePair_of_isEmpty_cell`. Along a triple of sublevels
`M_a ⊆ M_m ⊆ M_b` the long exact sequence propagates vanishing
(`TauCeti.TopTriple.isZero_singularHomology_totalPair`), projectivity
(`TauCeti.TopTriple.projective_singularHomology_totalPair`), and freeness
(`TauCeti.TopTriple.free_singularHomology_totalPair`).

## Main results

* `TauCeti.IsMorse.projective_singularHomology_sublevelPair_of_manifoldMorseIndex_le`,
  `TauCeti.IsMorse.projective_singularHomology_sublevel_of_manifoldMorseIndex_le` and
  `TauCeti.IsMorse.projective_singularHomology_of_compactSpace_of_manifoldMorseIndex_le`:
  projectivity of homology in the degree of the largest index over a hereditary abelian category.
* `TauCeti.IsMorse.free_singularHomology_sublevelPair_of_manifoldMorseIndex_le`,
  `TauCeti.IsMorse.free_singularHomology_sublevel_of_manifoldMorseIndex_le`,
  `TauCeti.IsMorse.free_singularHomology_of_compactSpace_of_manifoldMorseIndex_le` and
  `TauCeti.IsMorse.free_singularHomology_of_manifoldMorseIndex_le`: freeness of homology in the
  degree of the largest index, for compact bands, compact regular sublevels, compact manifolds and
  manifolds with a proper Morse function bounded below.
* `TauCeti.IsMorse.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_le`,
  `TauCeti.IsMorse.isZero_singularCohomology_sublevel_of_manifoldMorseIndex_le`,
  `TauCeti.IsMorse.isZero_singularCohomology_of_compactSpace_of_manifoldMorseIndex_le` and
  `TauCeti.IsMorse.isZero_singularCohomology_of_manifoldMorseIndex_le`: vanishing of cohomology
  above the largest index.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Theorem 3.5 and Sections 5 and 7.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.2, Lemma 2.34, and Section 3.1, Theorem 3.2.
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory Limits Module Set Topology Topology.RelCWComplex
open scoped ContDiff Manifold

universe u v w

namespace TauCeti

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [FiniteDimensional ℝ E]
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {f : M → ℝ}

/-- **Homology is projective in the degree of the largest index.** Let `f` be a Morse function,
`a ≤ b` regular values with compact band `f⁻¹[a, b]`, and suppose that every critical point in the
band has index at most `d`. Then `H_d({f ≤ b}, {f ≤ a}; R)` is projective for every projective
coefficient object `R` of a hereditary abelian category with coproducts. -/
theorem IsMorse.projective_singularHomology_sublevelPair_of_manifoldMorseIndex_le
    (hf : IsMorse I f) {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) {d : ℕ}
    (hd : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc a b, manifoldMorseIndex I f p ≤ d)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A]
    [∀ V : A, HasProjectiveDimensionLE V 1] (R : A) [Projective R] :
    Projective ((sublevelPair f hab).singularHomology R d) := by
  -- The vanishing of `H_{d+1}` is carried along, since the step along a triple needs it.
  refine (hf.band_induction (P := fun s t hst ↦
      IsZero ((sublevelPair f hst).singularHomology R (d + 1)) ∧
        Projective ((sublevelPair f hst).singularHomology R d))
    hab hcompact ha hb ?_ ?_ ?_).2
  · -- A band without critical points has no relative homology.
    intro s t hst hcompact' hcrit
    have h := isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero hf.contMDiff hst hcompact'
      (fun x hsx hxt hx ↦ hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) ⟨hsx, hxt⟩) R
    exact ⟨h (d + 1), (h d).projective⟩
  · -- One critical level: the finite CW pair has no `(d + 1)`-cells.
    intro p _ hap hpb δ hδ hcompact'
    obtain ⟨ε, hε, hεδ, C, _, _, _, hcell, hiso⟩ :=
      hf.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair.{u, v, w} hδ hcompact'
    refine ⟨ε, hε, hεδ, ?_⟩
    have : ∀ m, HasExactColimitsOfShape (Discrete (cell C m)) A := fun m ↦
      have : _root_.Finite (cell C m) := FiniteType.finite_cell m
      @hasExactColimitsOfShape_discrete_finite A _ _ Abelian.hasFiniteBiproducts _ _
    have : IsEmpty (cell C (d + 1)) := (hcell (d + 1)).some.isEmpty_congr.2
      ⟨fun q ↦ by
        have hq : f q.val.val = f p := q.val.property.2
        have := hd q.val.val ⟨q.val.property.1, by rw [mem_preimage, hq]; exact ⟨hap.le, hpb.le⟩⟩
        have := q.property
        lia⟩
    have hzero := isZero_singularHomology_complexBasePair_of_isEmpty_cell C R (d + 1)
    have hproj := projective_singularHomology_complexBasePair_of_isEmpty_cell C R d
    rw [complexBasePair_eq_ofInclusion] at hzero hproj
    exact ⟨hzero.of_iso (@asIso _ _ _ _ _ (hiso R (d + 1))).symm,
      Projective.of_iso (@asIso _ _ _ _ _ (hiso R d)) hproj⟩
  · -- Along a triple of sublevels, where `H_{d+1}` of the upper pair vanishes.
    intro s m t hsm hmt _ h₁ h₂
    let T := TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f hsm) (sublevel_mono f hmt)
    have : Projective ((TopTriple.innerPair.obj T).singularHomology R d) := h₁.2
    have : Projective ((TopTriple.outerPair.obj T).singularHomology R d) := h₂.2
    exact ⟨T.isZero_singularHomology_totalPair R (d + 1) h₁.1 h₂.1,
      T.projective_singularHomology_totalPair R d (h₂.1.eq_of_src _ 0)⟩

/-- **Homology of a compact regular sublevel is projective in the degree of the largest index.**
Let `f` be a Morse function, let `b` be a regular value of `f` with compact sublevel `{f ≤ b}`, and
suppose every critical point in this sublevel has index at most `d`. Then `H_d({f ≤ b}; R)` is
projective for every projective coefficient object `R` of a hereditary abelian category with
coproducts, without assuming `M` is compact. -/
theorem IsMorse.projective_singularHomology_sublevel_of_manifoldMorseIndex_le
    (hf : IsMorse I f) {b : ℝ} (hcompact : IsCompact {x | f x ≤ b}) (hb : IsRegularValue I 𝓘(ℝ) f b)
    {d : ℕ} (hd : ∀ p ∈ criticalPoints I f, f p ≤ b → manifoldMorseIndex I f p ≤ d)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A]
    [∀ V : A, HasProjectiveDimensionLE V 1] (R : A) [Projective R] :
    Projective (((singularHomologyFunctor A d).obj R).obj (TopCat.of {x | f x ≤ b})) := by
  obtain ⟨a, hab, _, hband, ha⟩ :=
    exists_isEmpty_sublevelPair_of_isCompact_sublevel (I := I) hf.contMDiff.continuous hcompact
  exact Projective.of_iso ((sublevelPair f hab).singularHomologyIsoOfIsEmpty R d).symm
    (hf.projective_singularHomology_sublevelPair_of_manifoldMorseIndex_le hab hband ha hb
      (fun p hp ↦ hd p hp.1 hp.2.2) R)

/-- **Homology of a compact manifold is projective in the degree of the largest index.** If every
critical point of a Morse function on a compact boundaryless manifold `M` has index at most `d`,
then `H_d(M; R)` is projective for every projective coefficient object `R` of a hereditary abelian
category with coproducts. -/
theorem IsMorse.projective_singularHomology_of_compactSpace_of_manifoldMorseIndex_le
    [CompactSpace M] (hf : IsMorse I f) {d : ℕ}
    (hd : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ d)
    {A : Type v} [Category.{w} A] [Abelian A] [HasCoproducts.{u} A]
    [∀ V : A, HasProjectiveDimensionLE V 1] (R : A) [Projective R] :
    Projective (((singularHomologyFunctor A d).obj R).obj (TopCat.of M)) := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hf'⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) hf.contMDiff.continuous
  exact Projective.of_iso
    (singularHomologyIsoSublevelPair hab (fun x ↦ (hf' x).1) (fun x ↦ (hf' x).2.le) R d).symm
    (hf.projective_singularHomology_sublevelPair_of_manifoldMorseIndex_le hab hcompact ha hb
      (fun x hx ↦ hd x hx.1) R)

/-- **Homology is free in the degree of the largest index.** Let `f` be a Morse function, `a ≤ b`
regular values with compact band `f⁻¹[a, b]`, and suppose that every critical point in the band has
index at most `d`. Then `H_d({f ≤ b}, {f ≤ a}; V)` is free for every projective module `V` (for
instance a free module) over a principal ideal ring `k` without zero divisors in any universe. With
integral coefficients it is free abelian. -/
theorem IsMorse.free_singularHomology_sublevelPair_of_manifoldMorseIndex_le (hf : IsMorse I f)
    {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) {d : ℕ}
    (hd : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc a b, manifoldMorseIndex I f p ≤ d)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (V : ModuleCat.{u} k)
    [Module.Projective k V] :
    Module.Free k ((sublevelPair f hab).singularHomology V d : ModuleCat k) := by
  -- The vanishing of `H_{d+1}` is carried along, since the step along a triple needs it.
  refine (hf.band_induction (P := fun s t hst ↦
      IsZero ((sublevelPair f hst).singularHomology V (d + 1)) ∧
        Module.Free k ((sublevelPair f hst).singularHomology V d : ModuleCat k))
    hab hcompact ha hb ?_ ?_ ?_).2
  · -- A band without critical points has no relative homology.
    intro s t hst hcompact' hcrit
    have h := isZero_singularHomology_sublevelPair_of_mfderiv_ne_zero hf.contMDiff hst hcompact'
      (fun x hsx hxt hx ↦ hcrit x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx) ⟨hsx, hxt⟩) V
    have := ModuleCat.isZero_iff_subsingleton.1 (h d)
    exact ⟨h (d + 1), inferInstance⟩
  · -- One critical level: the cell pair has no `(d + 1)`-cells.
    intro p _ hap hpb δ hδ hcompact'
    obtain ⟨ε, hε, hεδ, C, _, _, _, hcell, hiso⟩ :=
      hf.exists_relCWComplex_isIso_singularHomologyMap_sublevelPair hδ hcompact'
    refine ⟨ε, hε, hεδ, ?_⟩
    have : IsEmpty (cell C (d + 1)) := (hcell (d + 1)).some.isEmpty_congr.2
      ⟨fun q ↦ by
        have hq : f q.val.val = f p := q.val.property.2
        have := hd q.val.val ⟨q.val.property.1, by rw [mem_preimage, hq]; exact ⟨hap.le, hpb.le⟩⟩
        have := q.property
        lia⟩
    have hzero := isZero_singularHomology_complexBasePair_of_isEmpty_cell C V (d + 1)
    have hfree := free_singularHomology_complexBasePair_of_isEmpty_cell C V d
    rw [complexBasePair_eq_ofInclusion] at hzero hfree
    exact ⟨hzero.of_iso (@asIso _ _ _ _ _ (hiso V (d + 1))).symm,
      .of_equiv (@asIso _ _ _ _ _ (hiso V d)).toLinearEquiv⟩
  · -- Along a triple of sublevels, where `H_{d+1}` of the upper pair vanishes.
    intro s m t hsm hmt _ h₁ h₂
    let T := TopTriple.ofInclusions (X := TopCat.of M) (sublevel_mono f hsm) (sublevel_mono f hmt)
    have : Module.Free k ((TopTriple.innerPair.obj T).singularHomology V d : ModuleCat k) := h₁.2
    have : Module.Free k ((TopTriple.outerPair.obj T).singularHomology V d : ModuleCat k) := h₂.2
    exact ⟨T.isZero_singularHomology_totalPair V (d + 1) h₁.1 h₂.1,
      T.free_singularHomology_totalPair V d h₂.1⟩

/-- **Homology of a compact regular sublevel is free in the degree of the largest index.** Let `f`
be a Morse function, let `b` be a regular value of `f` with compact sublevel `{f ≤ b}`, and suppose
every critical point in this sublevel has index at most `d`. Then `H_d({f ≤ b}; V)` is free for
every projective module `V` (for instance a free module) over a principal ideal ring `k` without
zero divisors in any universe, with no compactness assumption on `M`. -/
theorem IsMorse.free_singularHomology_sublevel_of_manifoldMorseIndex_le (hf : IsMorse I f)
    {b : ℝ} (hcompact : IsCompact {x | f x ≤ b}) (hb : IsRegularValue I 𝓘(ℝ) f b) {d : ℕ}
    (hd : ∀ p ∈ criticalPoints I f, f p ≤ b → manifoldMorseIndex I f p ≤ d)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (V : ModuleCat.{u} k)
    [Module.Projective k V] :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{u} k) d).obj V).obj
      (TopCat.of {x | f x ≤ b})) := by
  obtain ⟨a, hab, _, hband, ha⟩ :=
    exists_isEmpty_sublevelPair_of_isCompact_sublevel (I := I) hf.contMDiff.continuous hcompact
  have := hf.free_singularHomology_sublevelPair_of_manifoldMorseIndex_le hab hband ha hb
    (fun p hp ↦ hd p hp.1 hp.2.2) V
  -- Relative homology modulo the empty sublevel is the homology of `{f ≤ b}`.
  exact .of_equiv ((sublevelPair f hab).singularHomologyIsoOfIsEmpty V d).toLinearEquiv.symm

/-- **Homology of a compact manifold is free in the degree of the largest index.** If every
critical point of a Morse function on a compact boundaryless manifold `M` has index at most `d`,
then `H_d(M; V)` is free for every projective module `V` (for instance a free module) over a
principal ideal ring `k` without zero divisors in any universe. With integral coefficients it is
free abelian. -/
theorem IsMorse.free_singularHomology_of_compactSpace_of_manifoldMorseIndex_le [CompactSpace M]
    (hf : IsMorse I f) {d : ℕ} (hd : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ d)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (V : ModuleCat.{u} k)
    [Module.Projective k V] :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{u} k) d).obj V).obj
      (TopCat.of M)) := by
  obtain ⟨a, b, hab, hcompact, ha, hb, hf'⟩ :=
    exists_isRegularValue_forall_mem_Ioo (I := I) hf.contMDiff.continuous
  have := hf.free_singularHomology_sublevelPair_of_manifoldMorseIndex_le hab hcompact ha hb
    (fun x hx ↦ hd x hx.1) V
  exact .of_equiv (singularHomologyIsoSublevelPair hab (fun x ↦ (hf' x).1)
    (fun x ↦ (hf' x).2.le) V d).symm.toLinearEquiv

/-- **Homology of a manifold with a proper Morse function is free in the degree of the largest
index.** Let `f` be a proper Morse function, bounded below, all of whose critical points have index
at most `d`. Then `H_d(M; V)` is free for every projective module `V` (for instance a free module)
over a principal ideal ring `k` without zero divisors in any universe. With integral coefficients it
is free abelian. `M` need not be compact, and the homology need not be finitely generated. -/
theorem IsMorse.free_singularHomology_of_manifoldMorseIndex_le (hf : IsMorse I f)
    (hp : IsProperMap f) (hbdd : BddBelow (range f)) {d : ℕ}
    (hd : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ d)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] (V : ModuleCat.{u} k)
    [Module.Projective k V] :
    Module.Free k (((singularHomologyFunctor (ModuleCat.{u} k) d).obj V).obj (TopCat.of M)) := by
  -- `H_d(M)` is the colimit of the homology of the regular sublevels `{f ≤ a j}`.
  obtain ⟨a, ha, hreg, hcompact, hc⟩ :=
    hf.exists_regular_sublevel_isColimit_singularHomology hp hbdd
  have hstep (j : ℕ) := ha (Nat.le_succ j)
  -- Each step `({f ≤ a (j + 1)}, {f ≤ a j})` is a compact band between regular values.
  have hband (j : ℕ) : IsCompact (f ⁻¹' Icc (a j) (a (j + 1))) :=
    (hcompact (j + 1)).of_isClosed_subset (isClosed_Icc.preimage hf.contMDiff.continuous)
      fun x hx ↦ hx.2
  refine ModuleCat.free_of_isColimit _ (hc V d).some
    (hf.free_singularHomology_sublevel_of_manifoldMorseIndex_le (hcompact 0) (hreg 0)
      (fun x hx _ ↦ hd x hx) V) (fun j ↦ ?_) fun j ↦ ?_
  · -- `H_{d+1}` of the band between consecutive sublevels vanishes, so the map
    -- `H_d({f ≤ a j}) ⟶ H_d({f ≤ a (j + 1)})` induced by the embedding is injective.
    have := (sublevelPair f (hstep j)).mono_homologyMap_map_of_isZero V
      (hf.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le (hstep j) (hband j)
        (hreg j) (hreg (j + 1)) (fun x hx ↦ hd x hx.1) V d.lt_succ_self)
    exact (ModuleCat.mono_iff_injective _).1 this
  · -- The cokernel embeds in the free module `H_d` of the band between consecutive sublevels.
    have hex := ((sublevelPair f (hstep j)).singularHomology_exact_space V d).moduleCat_range_eq_ker
    have := hf.free_singularHomology_sublevelPair_of_manifoldMorseIndex_le (hstep j) (hband j)
      (hreg j) (hreg (j + 1)) (fun x hx ↦ hd x hx.1) V
    let e := (Submodule.quotEquivOfEq _ _ hex).trans (LinearMap.quotKerEquivRange _)
    have : Module.Free k (LinearMap.range (ShortComplex.mk _ _
        ((sublevelPair f (hstep j)).homologyMap_comp_singularHomologyπ V d)).g.hom) :=
      Submodule.free_of_isPrincipalIdealRing _
    exact .of_equiv e.symm

/-- **Cohomology of a compact band vanishes above the largest index.** Let `f` be a Morse function,
`a ≤ b` regular values with compact band `f⁻¹[a, b]`, and suppose that every critical point in the
band has index at most `d`. Then `Hⁿ({f ≤ b}, {f ≤ a}; V, N) = 0` for every `n > d`, every
projective module `V` over a hereditary commutative ring `k` (in any universe, including `ℤ` and any
principal ideal domain) and every `k`-module `N`. For instance the integral cohomology of the pair
vanishes above degree `d`. -/
theorem IsMorse.isZero_singularCohomology_sublevelPair_of_manifoldMorseIndex_le (hf : IsMorse I f)
    {a b : ℝ} (hab : a ≤ b) (hcompact : IsCompact (f ⁻¹' Icc a b))
    (ha : IsRegularValue I 𝓘(ℝ) f a) (hb : IsRegularValue I 𝓘(ℝ) f b) {d : ℕ}
    (hd : ∀ p ∈ criticalPoints I f ∩ f ⁻¹' Icc a b, manifoldMorseIndex I f p ≤ d)
    {k : Type*} [CommRing k] [∀ W : ModuleCat.{u} k, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} k) [Module.Projective k V] {n : ℕ} (hn : d < n) :
    IsZero ((sublevelPair f hab).singularCohomology V k N n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hdm : d ≤ m := Nat.le_of_lt_succ hn
  have : Projective ((sublevelPair f hab).singularHomology V m) :=
    hf.projective_singularHomology_sublevelPair_of_manifoldMorseIndex_le hab hcompact ha hb
      (fun p hp ↦ (hd p hp).trans hdm) V
  exact TopPair.isZero_singularCohomology_succ_of_projective_homology _ V N m
    (hf.isZero_singularHomology_sublevelPair_of_manifoldMorseIndex_le hab hcompact ha hb hd V hn)

/-- **Cohomology of a compact regular sublevel vanishes above the largest index.** Let `f` be a
Morse function, let `b` be a regular value of `f` with compact sublevel `{f ≤ b}`, and suppose
every critical point in this sublevel has index at most `d`. Then `Hⁿ({f ≤ b}; V, N) = 0` for every
`n > d`, every projective module `V` over a hereditary commutative ring `k` (in any universe,
including `ℤ`) and every `k`-module `N`, without assuming the ambient manifold `M` is compact. -/
theorem IsMorse.isZero_singularCohomology_sublevel_of_manifoldMorseIndex_le (hf : IsMorse I f)
    {b : ℝ} (hcompact : IsCompact {x | f x ≤ b}) (hb : IsRegularValue I 𝓘(ℝ) f b) {d : ℕ}
    (hd : ∀ p ∈ criticalPoints I f, f p ≤ b → manifoldMorseIndex I f p ≤ d)
    {k : Type*} [CommRing k] [∀ W : ModuleCat.{u} k, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} k) [Module.Projective k V] {n : ℕ} (hn : d < n) :
    IsZero ((TopCat.of {x | f x ≤ b}).singularCohomology V k N n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hdm : d ≤ m := Nat.le_of_lt_succ hn
  have : Projective (((singularHomologyFunctor (ModuleCat.{u} k) m).obj V).obj
      (TopCat.of {x | f x ≤ b})) :=
    hf.projective_singularHomology_sublevel_of_manifoldMorseIndex_le hcompact hb
      (fun p hp hfp ↦ (hd p hp hfp).trans hdm) V
  exact TopCat.isZero_singularCohomology_succ_of_projective_homology _ V N m
    (hf.isZero_singularHomology_sublevel_of_manifoldMorseIndex_le hcompact hb hd V hn)

/-- **Cohomology of a manifold with a proper Morse function vanishes above the largest index.** Let
`f` be a proper Morse function, bounded below, all of whose critical points have index at most `d`.
Then the singular cohomology `Hⁿ(M; V, N)` vanishes for every `n > d`, every projective module `V`
over a principal ideal ring `k` without zero divisors (small relative to `M`, for instance `k = ℤ`
or `k : Type u`) and every `k`-module `N`; for instance `Hⁿ(M; ℤ) = 0` for `n > d`. -/
theorem IsMorse.isZero_singularCohomology_of_manifoldMorseIndex_le (hf : IsMorse I f)
    (hp : IsProperMap f) (hbdd : BddBelow (range f)) {d : ℕ}
    (hd : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ d)
    {k : Type*} [CommRing k] [NoZeroDivisors k] [IsPrincipalIdealRing k] [Small.{u} k]
    (V N : ModuleCat.{u} k) [Module.Projective k V] {n : ℕ} (hn : d < n) :
    IsZero ((TopCat.of M).singularCohomology V k N n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hzero {j : ℕ} (hj : d < j) :=
    hf.isZero_singularHomology_of_manifoldMorseIndex_le hp hbdd hd V hj
  -- `Hₘ` is free for `m = d` and zero for `m > d`, hence projective, and `Hₘ₊₁` is zero.
  have : Projective (((singularHomologyFunctor (ModuleCat.{u} k) m).obj V).obj (TopCat.of M)) := by
    rcases (show d ≤ m by lia).eq_or_lt with rfl | hlt
    · have := hf.free_singularHomology_of_manifoldMorseIndex_le hp hbdd hd V
      infer_instance
    · exact (hzero hlt).projective
  exact TopCat.isZero_singularCohomology_succ_of_projective_homology _ V N m (hzero hn)

/-- **Cohomology of a compact manifold vanishes above the largest index.** If every critical point
of a Morse function on a compact boundaryless manifold `M` has index at most `d`, then
`Hⁿ(M; V, N) = 0` for every `n > d`, every projective module `V` over a hereditary commutative ring
`k` (in any universe, including `ℤ` and any principal ideal domain) and every `k`-module `N`. For
instance the integral cohomology of `M` vanishes above degree `d`. -/
theorem IsMorse.isZero_singularCohomology_of_compactSpace_of_manifoldMorseIndex_le [CompactSpace M]
    (hf : IsMorse I f) {d : ℕ} (hd : ∀ x ∈ criticalPoints I f, manifoldMorseIndex I f x ≤ d)
    {k : Type*} [CommRing k] [∀ W : ModuleCat.{u} k, HasProjectiveDimensionLE W 1]
    (V N : ModuleCat.{u} k) [Module.Projective k V] {n : ℕ} (hn : d < n) :
    IsZero ((TopCat.of M).singularCohomology V k N n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hdm : d ≤ m := Nat.le_of_lt_succ hn
  have : Projective (((singularHomologyFunctor (ModuleCat.{u} k) m).obj V).obj (TopCat.of M)) :=
    hf.projective_singularHomology_of_compactSpace_of_manifoldMorseIndex_le
      (fun x hx ↦ (hd x hx).trans hdm) V
  exact TopCat.isZero_singularCohomology_succ_of_projective_homology _ V N m
    (hf.isZero_singularHomology_of_compactSpace_of_manifoldMorseIndex_le hd V hn)

end TauCeti
