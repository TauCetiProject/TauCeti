/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Fibers.SubsetOpen
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Sets.OpenCover
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Immersion
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.Algebra.DirectSum.Component
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.Topology.KrullDimension.ClosedCover
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-!
# Common affine neighborhoods in projective spectra

A homogeneous ideal not contained in any prime of a finite set contains a positive-degree
homogeneous element avoiding the entire set. Its affine basic open can be chosen inside any
prescribed open. Affine morphisms and locally closed immersions into projective spectra
therefore admit common affine neighbourhoods of finite subsets inside prescribed opens.
Iterating the avoidance on the generic points of irreducible components covers a Noetherian
scheme of dimension below `n` mapping to a projective spectrum by the preimages of `n` such
basic opens.

In homogeneous coordinates, the singleton case gives a form of positive degree that vanishes
on the parameters mapping into a closed set and is nonzero at a chosen parameter outside its
preimage.

No field, finite generation, degree-one generation or nonempty-set hypothesis is required.
The homogeneous prime-avoidance argument raises two sections to a common degree before adding
them, so it applies over finite fields as well.

These neighborhoods supply affine charts around finite divisor supports and the finite
group orbits in projective and quasi-projective quotients.

## Main results

* `ProjectiveSpectrum.exists_homogeneous_mem_notMem_of_finset`: a homogeneous ideal not contained
  in any of finitely many relevant primes contains a positive-degree element avoiding them all.
* `ProjectiveSpectrum.exists_homogeneous_notMem_of_finset`: one positive-degree homogeneous
  section avoiding every point in a finite set.
* `ProjectiveSpectrum.exists_basicOpen_superset_le` and
  `AlgebraicGeometry.Proj.exists_homogeneous_basicOpen_superset_le`: a positive-degree homogeneous
  basic open around a finite set inside a prescribed open. The singleton case gives
  `AlgebraicGeometry.Proj.isBasis_basicOpen_pos` via Mathlib's `Opens.isBasis_iff_nbhd`.
* `IsClosed.exists_homogeneous_mem_notMem`: a positive-degree homogeneous element vanishing on a
  closed set but not at a given point outside it.
* `TauCeti.ProjectiveSpectrum.exists_isHomogeneous_aeval_ne_zero_and_preimage_subset`
  gives a positive-degree homogeneous polynomial vanishing on the preimage of a closed set
  and nonzero at a chosen point outside that preimage.
* `AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isAffineHom_proj` and
  `AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isImmersion_proj`: common affine
  neighbourhoods inside prescribed source opens for affine morphisms and immersions into `Proj`.
* `AlgebraicGeometry.Scheme.Hom.exists_iSup_preimage_basicOpen_eq_top_of_topologicalKrullDim_lt`:
  a Noetherian scheme of dimension below `n` mapping to `Proj` is covered by the preimages of `n`
  positive-degree homogeneous basic opens.
* `AlgebraicGeometry.Scheme.Hom.exists_mem_fiberSubsetOpen_iSup_preimage_basicOpen`: for a
  universally closed morphism, `n` such basic opens contain a Noetherian fibre of dimension below
  `n`, hence all fibres over an open neighbourhood of its point.
* `AlgebraicGeometry.Scheme.Hom.exists_finite_homogeneous_cover_of_finite_fibers`: finitely many
  pullbacks of same-degree homogeneous basic opens whose fibre-containment loci cover the base.

## References

* [The Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY): finite subsets of
  locally closed subschemes of `Proj` have affine neighborhoods. The homogeneous prime-avoidance
  construction here also places the neighborhood inside a prescribed open.
* Adapted from QPainleve (Apache-2.0),
  [`ProjectiveSpectrum/AffineCover/Basic.lean`](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/ProjectiveSpectrum/AffineCover/Basic.lean),
  the induction on dimension in `exists_basicOpen_ι_cover_of_dim_lt`.
-/

public section

variable {A σ : Type*} [CommRing A] [SetLike σ A]

section

variable [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]

namespace ProjectiveSpectrum

/-- A homogeneous ideal missing `x` contains a positive-degree homogeneous element vanishing
at every point of a finite set none of whose primes is contained in the prime of `x`,
while not vanishing at `x`. -/
theorem exists_homogeneous_mem_notMem_of_finset_not_le (x : ProjectiveSpectrum 𝒜)
    (points : Finset (ProjectiveSpectrum 𝒜)) (hsep : ∀ y ∈ points, ¬ y ≤ x)
    {I : HomogeneousIdeal 𝒜} (hI : ¬ I ≤ x.asHomogeneousIdeal) :
    ∃ n > 0, ∃ a ∈ 𝒜 n, a ∈ I ∧
      (∀ y ∈ points, a ∈ y.asHomogeneousIdeal) ∧ a ∉ x.asHomogeneousIdeal := by
  classical
  have hother (y : points) : ∃ n, ∃ a ∈ 𝒜 n,
      a ∈ y.val.asHomogeneousIdeal ∧ a ∉ x.asHomogeneousIdeal :=
    y.val.asHomogeneousIdeal.isHomogeneous.exists_mem_notMem_of_not_subset (by
      simpa only [coe_toIdeal, SetLike.coe_subset_coe,
        ProjectiveSpectrum.as_ideal_le_as_ideal] using hsep y y.property)
  choose d a ha hay hax using hother
  obtain ⟨n, hn, b, hb, hbx⟩ := x.exists_le_mem_notMem 1
  obtain ⟨m, c, hc, hcI, hcx⟩ :=
    I.isHomogeneous.exists_mem_notMem_of_not_subset (q := x.asHomogeneousIdeal.toIdeal)
      (SetLike.coe_subset_coe.not.mpr (toIdeal_le_toIdeal_iff.not.mpr hI))
  let q := b * c * ∏ y ∈ points.attach, a y
  refine ⟨n + m + ∑ y ∈ points.attach, d y, by omega, q, ?_, ?_, ?_, ?_⟩
  · exact SetLike.mul_mem_graded (SetLike.mul_mem_graded hb hc)
      (SetLike.prod_mem_graded _ _ _ (fun y _ ↦ ha y))
  · exact I.toIdeal.mul_mem_right _ (I.toIdeal.mul_mem_left b hcI)
  · intro y hy
    exact Ideal.mul_mem_left _ _ (Ideal.mem_of_dvd _
      (Finset.dvd_prod_of_mem _ (Finset.mem_attach _ ⟨y, hy⟩)) (hay ⟨y, hy⟩))
  · apply x.isPrime.mul_notMem (x.isPrime.mul_notMem hbx hcx)
    rw [Ideal.IsPrime.prod_mem_iff (hp := x.isPrime)]
    push Not
    exact fun y _ ↦ hax y

/-- A homogeneous ideal missing each point in a finite set contains one positive-degree
homogeneous element missing all of them. -/
theorem exists_homogeneous_mem_notMem_of_finset {I : HomogeneousIdeal 𝒜}
    (points : Finset (ProjectiveSpectrum 𝒜))
    (hI : ∀ x ∈ points, ¬ I ≤ x.asHomogeneousIdeal) :
    ∃ n > 0, ∃ a ∈ 𝒜 n, a ∈ I ∧ ∀ x ∈ points, a ∉ x.asHomogeneousIdeal := by
  classical
  induction points using Finset.strongInduction with
  | H points ih =>
    rcases points.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, 0, zero_mem _, I.zero_mem, by simp⟩
    obtain ⟨x, hx⟩ := points.exists_minimal hne
    obtain ⟨n, hn, a, ha, haI, havoid⟩ := ih (points.erase x) (Finset.erase_ssubset hx.prop)
      (fun y hy ↦ hI y (Finset.mem_of_mem_erase hy))
    by_cases hax : a ∉ x.asHomogeneousIdeal
    · refine ⟨n, hn, a, ha, haI, fun y hy ↦ ?_⟩
      by_cases hyx : y = x
      · exact hyx ▸ hax
      · exact havoid y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
    rw [not_not] at hax
    obtain ⟨m, hm, b, hb, hbI, hbothers, hbx⟩ :=
      x.exists_homogeneous_mem_notMem_of_finset_not_le (points.erase x)
        (fun y hy hyx ↦ (Finset.mem_erase.mp hy).1
          (le_antisymm hyx (hx.2 (Finset.mem_erase.mp hy).2 hyx))) (hI x hx.prop)
    refine ⟨n * m, Nat.mul_pos hn hm, a ^ m + b ^ n, add_mem ?_ ?_,
      I.add_mem (I.toIdeal.pow_mem_of_mem haI m hm) (I.toIdeal.pow_mem_of_mem hbI n hn),
      fun y hy ↦ ?_⟩
    · simpa [mul_comm] using SetLike.pow_mem_graded m ha
    · exact SetLike.pow_mem_graded n hb
    · by_cases hyx : y = x
      · subst y
        exact x.isPrime.pow_add_pow_notMem hax hbx hm
      · have hy' := Finset.mem_erase.mpr ⟨hyx, hy⟩
        rw [add_comm]
        exact y.isPrime.pow_add_pow_notMem (hbothers y hy') (havoid y hy') hn

/-- A finite set of relevant homogeneous primes misses a common homogeneous element of
positive degree. -/
theorem exists_homogeneous_notMem_of_finset (points : Finset (ProjectiveSpectrum 𝒜)) :
    ∃ n > 0, ∃ a ∈ 𝒜 n, ∀ x ∈ points, a ∉ x.asHomogeneousIdeal := by
  obtain ⟨n, hn, a, ha, _, havoid⟩ :=
    exists_homogeneous_mem_notMem_of_finset (I := ⊤) points
      (fun x _ h ↦ x.isPrime.ne_top (by
        rw [top_le_iff.mp h, HomogeneousIdeal.toIdeal_top]))
  exact ⟨n, hn, a, ha, havoid⟩

/-- A finite set in a projective spectrum has a positive-degree homogeneous basic-open
neighbourhood inside any prescribed open containing it. -/
theorem exists_basicOpen_superset_le
    {s : Set (ProjectiveSpectrum 𝒜)}
    {W : TopologicalSpace.Opens (ProjectiveSpectrum 𝒜)} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ n > 0, ∃ a ∈ 𝒜 n, s ⊆ basicOpen 𝒜 a ∧ basicOpen 𝒜 a ≤ W := by
  classical
  let I := ProjectiveSpectrum.vanishingIdeal (𝒜 := 𝒜) (W : Set (ProjectiveSpectrum 𝒜))ᶜ
  have hI (x : ProjectiveSpectrum 𝒜) (hx : x ∈ hs.toFinset) :
      ¬ I ≤ x.asHomogeneousIdeal := by
    intro h
    have hxzero := (ProjectiveSpectrum.mem_zeroLocus 𝒜 x (I : Set A)).mpr
      (SetLike.coe_subset_coe.mpr h)
    rw [ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure] at hxzero
    have hxclosure : x ∈ closure ((W : Set (ProjectiveSpectrum 𝒜))ᶜ) := hxzero
    rw [W.isOpen.isClosed_compl.closure_eq] at hxclosure
    exact hxclosure (hsW (hs.mem_toFinset.mp hx))
  obtain ⟨n, hn, a, ha, haI, havoid⟩ :=
    ProjectiveSpectrum.exists_homogeneous_mem_notMem_of_finset hs.toFinset hI
  refine ⟨n, hn, a, ha, ?_, ?_⟩
  · intro x hx
    rw [SetLike.mem_coe, ProjectiveSpectrum.mem_basicOpen]
    exact havoid x (hs.mem_toFinset.mpr hx)
  · intro x hx
    by_contra hxW
    exact (ProjectiveSpectrum.mem_basicOpen 𝒜 a x).mp hx
      ((ProjectiveSpectrum.mem_vanishingIdeal _ _).mp haI x hxW)

end ProjectiveSpectrum

/-- **Homogeneous elements separate points from closed sets.** If `x` does not lie in the closed
subset `Z` of `Proj 𝒜`, some homogeneous element of positive degree vanishes on `Z` but not at
`x`. -/
theorem IsClosed.exists_homogeneous_mem_notMem {Z : Set (ProjectiveSpectrum 𝒜)} (hZ : IsClosed Z)
    {x : ProjectiveSpectrum 𝒜} (hx : x ∉ Z) :
    ∃ n > 0, ∃ s ∈ 𝒜 n, (∀ z ∈ Z, s ∈ z.asHomogeneousIdeal) ∧ s ∉ x.asHomogeneousIdeal := by
  obtain ⟨n, hn, s, hs, hxs, hsZ⟩ := ProjectiveSpectrum.exists_basicOpen_superset_le
    (W := ⟨Zᶜ, hZ.isOpen_compl⟩) (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hx)
  refine ⟨n, hn, s, hs, fun z hz ↦ ?_, (ProjectiveSpectrum.mem_basicOpen 𝒜 s x).mp (hxs rfl)⟩
  by_contra hzs
  exact hsZ ((ProjectiveSpectrum.mem_basicOpen 𝒜 s z).mpr hzs) hz

end

section

open Topology MvPolynomial ProjectiveSpectrum

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R A ι X T : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  [TopologicalSpace X] {Φ : T → X} {j : X → ProjectiveSpectrum (homogeneousSubmodule ι R)}

/-- A positive-degree homogeneous polynomial separates a chosen point from the preimage
of a closed set in the given coordinates. -/
theorem TauCeti.ProjectiveSpectrum.exists_isHomogeneous_aeval_ne_zero_and_preimage_subset
    (hj : IsInducing j) (v : T → ι → A)
    (hv : ∀ t (p : MvPolynomial ι R) (n : ℕ), p.IsHomogeneous n →
      (p ∈ (j (Φ t)).asHomogeneousIdeal ↔ aeval (v t) p = 0))
    {Z : Set X} (hZ : IsClosed Z)
    {t : T} (ht : Φ t ∉ Z) :
    ∃ (n : ℕ) (p : MvPolynomial ι R), 0 < n ∧ p.IsHomogeneous n ∧
      aeval (v t) p ≠ 0 ∧
      Φ ⁻¹' Z ⊆ {u | aeval (v u) p = 0} := by
  obtain ⟨W, hW, rfl⟩ := hj.isClosed_iff.mp hZ
  let U : TopologicalSpace.Opens (ProjectiveSpectrum (homogeneousSubmodule ι R)) :=
    ⟨Wᶜ, hW.isOpen_compl⟩
  have htU : {j (Φ t)} ⊆ (U : Set _) := Set.singleton_subset_iff.mpr ht
  obtain ⟨n, hn, p, hp, hx, hu⟩ :=
    exists_basicOpen_superset_le (Set.finite_singleton _) htU
  refine ⟨n, p, hn, hp, ?_, ?_⟩
  · exact (hv t p n hp).not.mp ((mem_basicOpen _ _ _).mp
      (hx (Set.mem_singleton _)))
  · intro u huZ
    apply (hv u p n hp).mp
    by_contra h
    exact hu ((mem_basicOpen _ _ _).mpr h) huZ

end

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

variable [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- A finite set of `Proj` has a basic-open neighbourhood defined by a homogeneous element
of positive degree inside any prescribed open containing the set. -/
theorem AlgebraicGeometry.Proj.exists_homogeneous_basicOpen_superset_le
    {s : Set (Proj 𝒜)} {W : (Proj 𝒜).Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ n > 0, ∃ a ∈ 𝒜 n, s ⊆ Proj.basicOpen 𝒜 a ∧ Proj.basicOpen 𝒜 a ≤ W :=
  ProjectiveSpectrum.exists_basicOpen_superset_le hs hsW

/-- The standard opens of positive-degree homogeneous elements form a basis for `Proj 𝒜`
([Stacks, Section 10.57](https://stacks.math.columbia.edu/tag/00JM)). -/
theorem AlgebraicGeometry.Proj.isBasis_basicOpen_pos (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    TopologicalSpace.Opens.IsBasis (Set.range fun i : Σ k : ℕ+, 𝒜 k ↦ Proj.basicOpen 𝒜 i.2) := by
  rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
  intro U x hx
  obtain ⟨n, hn, a, ha, hxa, haU⟩ :=
    Proj.exists_homogeneous_basicOpen_superset_le (Set.finite_singleton x)
      (Set.singleton_subset_iff.mpr hx)
  exact ⟨_, ⟨⟨⟨n, hn⟩, ⟨a, ha⟩⟩, rfl⟩, hxa (Set.mem_singleton x), haU⟩

/-- A finite set in the source of an affine morphism to a projective spectrum lies in a
common affine open inside any prescribed open containing it. The graded ring is arbitrary. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isAffineHom_proj
    {X : Scheme} (f : X ⟶ Proj 𝒜) [IsAffineHom f]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨n, hn, a, ha, hsa, _⟩ := Proj.exists_homogeneous_basicOpen_superset_le
    (hs.image f) (W := ⊤) (fun _ _ ↦ TopologicalSpace.Opens.mem_top _)
  exact f.exists_isAffineOpen_superset_of_isAffineHom hs hsW
    ⟨Proj.basicOpen 𝒜 a, Proj.isAffineOpen_basicOpen 𝒜 a ha hn, hsa⟩

/-- A finite set in a locally closed subscheme of a projective spectrum lies in a common
affine open inside any prescribed open. This includes quasi-projective open subschemes. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_isAffineOpen_superset_of_isImmersion_proj
    {X : Scheme} (f : X ⟶ Proj 𝒜) [IsImmersion f]
    {s : Set X} {W : X.Opens} (hs : s.Finite) (hsW : s ⊆ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U ∧ U ≤ W := by
  obtain ⟨n, hn, a, ha, hsa, haV⟩ := Proj.exists_homogeneous_basicOpen_superset_le
    (W := f.coborderRange) (hs.image f) (by
      rintro _ ⟨x, _, rfl⟩
      exact subset_coborder (Set.mem_range_self x))
  exact f.exists_isAffineOpen_superset_of_isImmersion hs hsW
    ⟨Proj.basicOpen 𝒜 a, Proj.isAffineOpen_basicOpen 𝒜 a ha hn, hsa, haV⟩

/-- A Noetherian scheme of dimension below `n` mapping to a projective spectrum is covered by the
preimages of the basic opens of `n` homogeneous elements of positive degree. When the morphism is
affine, these preimages are affine, so for instance a projective scheme of dimension `d` over any
field, finite or not, is covered by `d + 1` affine opens. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_iSup_preimage_basicOpen_eq_top_of_topologicalKrullDim_lt
    {X : Scheme} [TopologicalSpace.NoetherianSpace X] (f : X ⟶ Proj 𝒜) {n : ℕ}
    (hdim : topologicalKrullDim X < n) :
    ∃ a : Fin n → A, (∀ j, ∃ m > 0, a j ∈ 𝒜 m) ∧ ⨆ j, f ⁻¹ᵁ Proj.basicOpen 𝒜 (a j) = ⊤ := by
  induction n generalizing X with
  | zero =>
    -- A space of negative dimension is empty.
    have : IsEmpty X := ⟨fun x ↦ by
      have : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
        ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
      have h0 : (0 : WithBot ℕ∞) ≤ topologicalKrullDim X := Order.krullDim_nonneg
      have := h0.trans_lt hdim
      simp at this⟩
    exact ⟨Fin.elim0, fun j ↦ j.elim0, top_unique fun x _ ↦ isEmptyElim x⟩
  | succ n ih =>
    rcases isEmpty_or_nonempty X with _ | _
    · exact ⟨fun _ ↦ 0, fun _ ↦ ⟨1, one_pos, zero_mem _⟩, top_unique fun x _ ↦ isEmptyElim x⟩
    -- One basic open contains the finitely many generic points, so its preimage `U` is dense.
    obtain ⟨m, hm, a, ha, hsa, -⟩ := Proj.exists_homogeneous_basicOpen_superset_le
      ((genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).image
        f) (W := ⊤) (fun _ _ ↦ TopologicalSpace.Opens.mem_top _)
    let U := f ⁻¹ᵁ Proj.basicOpen 𝒜 a
    have hdense : Dense (U : Set X) :=
      (dense_iff_closure_eq.mpr genericPoints.closure).mono fun x hx ↦ hsa ⟨x, hx, rfl⟩
    -- The reduced complement of `U` has smaller dimension, so the induction hypothesis covers it.
    let I := IdealSheafData.vanishingIdeal (X := X) ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl⟩
    let i := I.subschemeι
    have : TopologicalSpace.NoetherianSpace I.subscheme :=
      i.isClosedEmbedding.isInducing.noetherianSpace
    have hrange : Set.range i = (U : Set X)ᶜ := by
      rw [I.range_subschemeι, IdealSheafData.coe_support_vanishingIdeal,
        TopologicalSpace.Closeds.coe_mk]
    have hn : topologicalKrullDim I.subscheme < n := by
      rw [(i.isClosedEmbedding.isEmbedding.toHomeomorph.trans
        (Homeomorph.setCongr hrange)).isHomeomorph.topologicalKrullDim_eq]
      exact (U.isOpen.topologicalKrullDim_compl_lt hdense (ne_top_of_lt hdim)).trans_le
        (ENat.WithBot.lt_add_one_iff.mp (by simpa using hdim))
    obtain ⟨b, hb, hcover⟩ := ih (i ≫ f) hn
    refine ⟨Fin.cons a b, Fin.forall_fin_succ.mpr ⟨by simpa using ⟨m, hm, ha⟩, by simpa using hb⟩,
      top_unique fun x _ ↦ ?_⟩
    by_cases hx : x ∈ U
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨0, by simpa only [Fin.cons_zero] using hx⟩
    · obtain ⟨z, rfl⟩ : x ∈ Set.range i := hrange.symm ▸ hx
      obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcover.ge (Set.mem_univ z))
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j.succ, by
        simpa only [Fin.cons_succ, Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply] using hj⟩

/-- Let `p : X ⟶ S` be universally closed and `f : X ⟶ Proj 𝒜` any morphism. If the fibre of `p`
over `s` is a Noetherian scheme of dimension below `n`, there are `n` homogeneous elements of
positive degree such that the fibre over `s` lies in the union `U` of the preimages of their basic
opens: `s` lies in the open `p.fiberSubsetOpen U` of points all of whose fibre lies in `U`, so `U`
contains the preimage of an open neighbourhood of `s`. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_mem_fiberSubsetOpen_iSup_preimage_basicOpen
    {X S : Scheme} (p : X ⟶ S) [UniversallyClosed p] (f : X ⟶ Proj 𝒜) (s : S)
    [TopologicalSpace.NoetherianSpace (p.fiber s)] {n : ℕ}
    (hdim : topologicalKrullDim (p.fiber s) < n) :
    ∃ a : Fin n → A, (∀ j, ∃ m > 0, a j ∈ 𝒜 m) ∧
      s ∈ p.fiberSubsetOpen (⨆ j, f ⁻¹ᵁ Proj.basicOpen 𝒜 (a j)) := by
  -- Cover the fibre itself, then transport the cover along the inclusion of the fibre.
  obtain ⟨a, ha, hcov⟩ :=
    (p.fiberι s ≫ f).exists_iSup_preimage_basicOpen_eq_top_of_topologicalKrullDim_lt hdim
  refine ⟨a, ha, (p.mem_fiberSubsetOpen _ s).mpr fun x hx ↦ ?_⟩
  obtain ⟨y, rfl⟩ : x ∈ Set.range (p.fiberι s) := (p.range_fiberι s).symm ▸ hx
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp (hcov.ge (Set.mem_univ y))
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨j, by
    simpa only [Scheme.Hom.mem_preimage, Scheme.Hom.comp_apply] using hj⟩

universe u v

/-- Let `Y ⟶ X` be universally closed with finite fibres and compact target. For an affine morphism
`Y ⟶ Proj 𝒜`, finitely many homogeneous elements of one positive degree give affine
opens of `Y` that contain every fibre in one member. The loci of fibres contained in
these opens form an open cover of `X`. -/
theorem AlgebraicGeometry.Scheme.Hom.exists_finite_homogeneous_cover_of_finite_fibers
    {A : Type u} {σ : Type v} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {X Y : Scheme.{u}} [CompactSpace X] (π : Y ⟶ X) [UniversallyClosed π]
    (hfin : ∀ x : X, (π ⁻¹' {x}).Finite) (f : Y ⟶ Proj 𝒜) [IsAffineHom f] :
    ∃ (I : Type u) (_ : Finite I) (d : ℕ) (_ : 0 < d) (s : I → A),
      (∀ i, s i ∈ 𝒜 d) ∧
      (∀ i, IsAffineOpen (f ⁻¹ᵁ Proj.basicOpen 𝒜 (s i))) ∧
      ⨆ i, π.fiberSubsetOpen (f ⁻¹ᵁ Proj.basicOpen 𝒜 (s i)) = ⊤ := by
  classical
  let W (U : (Proj 𝒜).Opens) : X.Opens :=
    π.fiberSubsetOpen (f ⁻¹ᵁ U)
  have exists_open (x : X) : ∃ n > 0, ∃ a ∈ 𝒜 n, x ∈ W (Proj.basicOpen 𝒜 a) := by
    obtain ⟨n, hn, a, ha, hcontain, _⟩ := Proj.exists_homogeneous_basicOpen_superset_le
      ((hfin x).image f) (W := ⊤) (fun _ _ ↦ TopologicalSpace.Opens.mem_top _)
    refine ⟨n, hn, a, ha, (π.mem_fiberSubsetOpen _ x).mpr (fun y hy ↦ ?_)⟩
    exact hcontain ⟨y, Set.mem_singleton_iff.mpr hy, rfl⟩
  choose deg hdeg a ha hx using exists_open
  have hOpenCover : TopologicalSpace.IsOpenCover (fun x ↦ W (Proj.basicOpen 𝒜 (a x))) :=
    .mk (top_unique fun x _ ↦ TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩)
  obtain ⟨points, hcover⟩ := hOpenCover.exists_finite_of_compactSpace
  let d := ∏ x ∈ points, deg x
  have hd : 0 < d := Finset.prod_pos fun x _ ↦ hdeg x
  have hdvd (x : points) : deg x ∣ d := Finset.dvd_prod_of_mem deg x.property
  let s (x : points) := a x ^ (d / deg x)
  have hs (x : points) : s x ∈ 𝒜 d := by
    simpa only [smul_eq_mul, Nat.div_mul_cancel (hdvd x)] using
      SetLike.pow_mem_graded (d / deg x) (ha x)
  have hW (x : points) : W (Proj.basicOpen 𝒜 (s x)) = W (Proj.basicOpen 𝒜 (a x)) := by
    have hpow := Nat.div_pos (Nat.le_of_dvd hd (hdvd x)) (hdeg x)
    exact congrArg W (Proj.basicOpen_pow 𝒜 (a x) _ hpow)
  refine ⟨points, inferInstance, d, hd, s, hs,
    fun i ↦ (Proj.isAffineOpen_basicOpen 𝒜 (s i) (hs i) hd).preimage f, ?_⟩
  exact (iSup_congr hW).trans hcover.iSup_eq_top
