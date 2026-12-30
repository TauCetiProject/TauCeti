/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.Correspondence
public import TauCeti.AlgebraicGeometry.Compactification.VectorBundle
import TauCeti.AlgebraicGeometry.Blowup.Product
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Power
import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation

/-!
# Dynamical compactifications

A dynamical compactification of a correspondence `(p₁, p₂)` on `X` is a compactification of the
correspondence together with two closed subschemes `D⁺ = V(I⁺)` and `D⁻ = V(I⁻)` of `Xbar`, which
may meet and together cover the boundary: `X = Xbar ∖ (D⁺ ∪ D⁻)`. The positive boundary is expanded
and the negative boundary is contracted by the correspondence: `p₂*D⁺ ⊆ p₁*D⁺` and
`p₁*D⁻ ⊆ p₂*D⁻` on underlying sets. Then `C = Cbar ∖ (p₁*D⁺ ∪ p₂*D⁻)`.

Strict dynamics strengthens the two inclusions to ideal-power inequalities: `p₂*D⁺ ≤ s p₁*D⁺` and
`p₁*D⁻ ≤ s p₂*D⁻` for one rational `0 < s < 1`, where `V(I) ≤ s V(I')` means that there exist
positive integers `a` and `b` with `s = a/b` and `I' ^ a ≤ I ^ b`. Compact dynamics instead asks
that `p₂*D⁺` lie in the interior of `p₁*D⁺`, and `p₁*D⁻` in the interior of `p₂*D⁻`, interiors
taken in the underlying topological space of `Cbar`.

Pulling back both boundaries along a refinement that is strict on `Xbar` gives a dynamical
compactification of the same kind. Every dynamical compactification whose total boundary
`V(I⁺ * I⁻)` is locally of finite presentation, for instance every one over a locally noetherian
base, has such a refinement on which `D⁺`, `D⁻` and their four inverse images on `Cbar` are
effective Cartier divisors. Over a quasi-compact quasi-separated base, the refinement can be chosen
such that moreover a given finite locally free sheaf on `X` extends to a finite locally free sheaf
on its space. Transposition exchanges the two projections and the two boundaries, is involutive, and
preserves strict and compact dynamics and Cartier boundaries.

A map of dynamical compactifications is a map of the compactified correspondences along which
the inverse images of the boundaries lie in the boundaries of the source, `ξ*D± ⊆ D′±` on
underlying sets; it need not be strict. Two dynamical compactifications are refined by the common
refinement of the compactified correspondences, carrying the unions of the pulled-back boundaries,
and maps out of it are unique. Hence the dynamical, the strict dynamical and the compact dynamical
compactifications of a correspondence each form a cofiltered category, possibly empty.

## Main definitions

* `TauCeti.DynamicalCompactification`: the dynamical compactifications of a correspondence.
* `TauCeti.DynamicalCompactification.IsStrictDynamical`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical`: strict and compact dynamics.
* `TauCeti.DynamicalCompactification.refine`: the boundaries pulled back along a refinement that
  is strict on the space.
* `TauCeti.DynamicalCompactification.transpose`: the transposed dynamical compactification.
* `TauCeti.DynamicalCompactification.HasCartierBoundary`: both boundaries and their four inverse
  images are effective Cartier divisors.
* `TauCeti.DynamicalCompactification.Hom`: the maps of dynamical compactifications.
* `TauCeti.DynamicalCompactification.refine₂`: the unions of the boundaries of two dynamical
  compactifications, pulled back along two refinements that are strict on the space.
* `TauCeti.DynamicalCompactification.commonRefinement`: the common refinement of two dynamical
  compactifications.

## Main results

* `TauCeti.DynamicalCompactification.source_boundary`: the interior of `Cbar` is the complement of
  `p₁*D⁺ ∪ p₂*D⁻`.
* `TauCeti.DynamicalCompactification.IsStrictDynamical.refine`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical.refine`: strict refinements preserve
  strict and compact dynamics.
* `TauCeti.DynamicalCompactification.exists_cartierRefinement`,
  `TauCeti.DynamicalCompactification.exists_cartierRefinement_of_isLocallyNoetherian`: strict
  refinements with effective Cartier boundaries.
* `TauCeti.DynamicalCompactification.exists_cartierRefinement_vectorBundleExtension` and its
  variant over a noetherian base: strict refinements with effective Cartier boundaries to which a
  vector bundle extends.
* `TauCeti.DynamicalCompactification.transpose_transpose`,
  `TauCeti.DynamicalCompactification.isStrictDynamical_transpose_iff`,
  `TauCeti.DynamicalCompactification.isCompactDynamical_transpose_iff`,
  `TauCeti.DynamicalCompactification.hasCartierBoundary_transpose_iff`: transposition is
  involutive and preserves strict and compact dynamics and Cartier boundaries.
* `TauCeti.DynamicalCompactification.IsStrictDynamical.refine₂`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical.refine₂`: pulling back the unions of the
  boundaries preserves strict and compact dynamics.
* The instances `IsCofilteredOrEmpty (TauCeti.DynamicalCompactification p₁ p₂ hp)`, and the same
  for its full subcategories of strict and of compact dynamical compactifications: each of the
  three categories is cofiltered or empty.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*,
  Definitions 2.1.15, 2.1.19, 2.1.24–2.1.26 and 2.1.28, and Lemmas 2.1.29–2.1.32. The extension of
  a vector bundle to a strict refinement is part of the proof of Theorem 2.7.4.
* The formalization in
  [TauCetiProject/TauCeti#55709](https://github.com/TauCetiProject/TauCeti/pull/55709)
  (commit `4c5550e`), which this file adapts.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti

/-- Inverse image of ideal sheaves preserves inclusions between supports. -/
private theorem support_comap_mono {X Y : Scheme.{u}} {I J : Y.IdealSheafData}
    (h : I.support ≤ J.support) (f : X ⟶ Y) : (I.comap f).support ≤ (J.comap f).support := by
  rw [support_comap, support_comap]
  exact fun _ hx ↦ h hx

/-- A dynamical compactification of the correspondence `(p₁, p₂)`: a compactification of the
correspondence with ideal sheaves on the compactified space defining the positive and the
negative boundary. Their supports may meet and together form the complement of the space. The
positive boundary is expanded, its inverse image under the second projection lying in its inverse
image under the first; the negative boundary is contracted, with the projections exchanged. -/
@[ext (flat := false)]
structure DynamicalCompactification {C X S : Scheme.{u}} {f : X ⟶ S}
    (p₁ p₂ : C ⟶ X) (hp : p₁ ≫ f = p₂ ≫ f) extends CorrespondenceCompactification p₁ p₂ hp where
  /-- The ideal sheaf of the positive boundary. -/
  positive : space.Xbar.IdealSheafData
  /-- The ideal sheaf of the negative boundary. -/
  negative : space.Xbar.IdealSheafData
  /-- The two boundaries together form the complement of the space. -/
  boundary : (positive * negative).support.compl = space.j.opensRange
  /-- The positive boundary is expanded: `p₂*D⁺ ⊆ p₁*D⁺` on underlying sets. -/
  expanded : (positive.comap toCorrespondenceCompactification.snd).support ≤
    (positive.comap toCorrespondenceCompactification.fst).support
  /-- The negative boundary is contracted: `p₁*D⁻ ⊆ p₂*D⁻` on underlying sets. -/
  contracted : (negative.comap toCorrespondenceCompactification.fst).support ≤
    (negative.comap toCorrespondenceCompactification.snd).support

namespace DynamicalCompactification

variable {C X S : Scheme.{u}} {f : X ⟶ S} {p₁ p₂ : C ⟶ X} {hp : p₁ ≫ f = p₂ ≫ f}

/-- The interior of the compactified correspondence is the complement of the inverse images of the
positive boundary under the first projection and of the negative boundary under the second. -/
theorem source_boundary (A : DynamicalCompactification p₁ p₂ hp) :
    (A.positive.comap A.fst * A.negative.comap A.snd).support.compl = A.j.opensRange := by
  rw [A.toCorrespondenceCompactification.opensRange_j, ← A.boundary,
    ← compl_support_comap, ← compl_support_comap, comap_mul, comap_mul]
  ext x
  have hpos : x ∈ (A.positive.comap A.snd).support → x ∈ (A.positive.comap A.fst).support :=
    fun hx ↦ A.expanded hx
  have hneg : x ∈ (A.negative.comap A.fst).support → x ∈ (A.negative.comap A.snd).support :=
    fun hx ↦ A.contracted hx
  simp only [support_mul, TopologicalSpace.Closeds.compl, TopologicalSpace.Opens.mem_inf,
    TopologicalSpace.Opens.mem_mk, TopologicalSpace.Closeds.coe_sup, Set.mem_compl_iff,
    Set.mem_union, SetLike.mem_coe]
  tauto

section Dynamics

variable (A : DynamicalCompactification p₁ p₂ hp)

/-- Strict dynamics: for some positive integers `a < b`, the inverse images of the boundary ideals
satisfy `(p₁*I⁺) ^ a ≤ (p₂*I⁺) ^ b` and `(p₂*I⁻) ^ a ≤ (p₁*I⁻) ^ b`, that is
`p₂*D⁺ ≤ s p₁*D⁺` and `p₁*D⁻ ≤ s p₂*D⁻` for the ratio `s = a/b < 1`. -/
def IsStrictDynamical : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧
    A.positive.comap A.fst ^ a ≤ A.positive.comap A.snd ^ b ∧
    A.negative.comap A.snd ^ a ≤ A.negative.comap A.fst ^ b

theorem isStrictDynamical_iff :
    A.IsStrictDynamical ↔ ∃ a b : ℕ, 0 < a ∧ a < b ∧
      A.positive.comap A.fst ^ a ≤ A.positive.comap A.snd ^ b ∧
      A.negative.comap A.snd ^ a ≤ A.negative.comap A.fst ^ b :=
  Iff.rfl

/-- Compact dynamics: `p₂*D⁺` lies in the interior of `p₁*D⁺` and `p₁*D⁻` lies in the interior of
`p₂*D⁻`, interiors taken in the underlying topological space of the ambient scheme. -/
def IsCompactDynamical : Prop :=
  ((A.positive.comap A.snd).support : Set A.ambient) ⊆
    interior ((A.positive.comap A.fst).support : Set A.ambient) ∧
  ((A.negative.comap A.fst).support : Set A.ambient) ⊆
    interior ((A.negative.comap A.snd).support : Set A.ambient)

theorem isCompactDynamical_iff :
    A.IsCompactDynamical ↔
      ((A.positive.comap A.snd).support : Set A.ambient) ⊆
        interior ((A.positive.comap A.fst).support : Set A.ambient) ∧
      ((A.negative.comap A.fst).support : Set A.ambient) ⊆
        interior ((A.negative.comap A.snd).support : Set A.ambient) :=
  Iff.rfl

end Dynamics

section Transpose

variable (A : DynamicalCompactification p₁ p₂ hp)

/-- The transpose of a dynamical compactification: the transposed compactified correspondence,
with the positive and the negative boundary exchanged. -/
-- The boundary ideals must be ideals on the space of the transposed correspondence.
@[expose, implicit_reducible]
noncomputable def transpose : DynamicalCompactification p₂ p₁ hp.symm where
  toCorrespondenceCompactification := A.toCorrespondenceCompactification.transpose
  positive := A.negative
  negative := A.positive
  boundary := by
    rw [mul_comm]
    -- The transposed correspondence has the space of `A` (`transpose_space`).
    exact A.boundary
  expanded := by
    simpa only [CorrespondenceCompactification.transpose_fst,
      CorrespondenceCompactification.transpose_snd] using A.contracted
  contracted := by
    simpa only [CorrespondenceCompactification.transpose_fst,
      CorrespondenceCompactification.transpose_snd] using A.expanded

@[simp]
theorem transpose_toCorrespondenceCompactification :
    A.transpose.toCorrespondenceCompactification = A.toCorrespondenceCompactification.transpose :=
  (rfl)

@[simp]
theorem transpose_positive : A.transpose.positive = A.negative :=
  (rfl)

@[simp]
theorem transpose_negative : A.transpose.negative = A.positive :=
  (rfl)

@[simp]
theorem transpose_fst : A.transpose.fst = A.snd :=
  A.toCorrespondenceCompactification.transpose_fst

@[simp]
theorem transpose_snd : A.transpose.snd = A.fst :=
  A.toCorrespondenceCompactification.transpose_snd

/-- Transposing twice gives back the dynamical compactification. -/
@[simp]
theorem transpose_transpose : A.transpose.transpose = A :=
  DynamicalCompactification.ext A.toCorrespondenceCompactification.transpose_transpose HEq.rfl
    HEq.rfl

/-- Transposition preserves strict dynamics. -/
@[simp]
theorem isStrictDynamical_transpose_iff :
    A.transpose.IsStrictDynamical ↔ A.IsStrictDynamical := by
  simp only [isStrictDynamical_iff, transpose_positive, transpose_negative, transpose_fst,
    transpose_snd]
  exact exists₂_congr fun _ _ ↦ and_congr_right' (and_congr_right' and_comm)

/-- Transposition preserves compact dynamics. -/
@[simp]
theorem isCompactDynamical_transpose_iff :
    A.transpose.IsCompactDynamical ↔ A.IsCompactDynamical := by
  simp only [isCompactDynamical_iff, transpose_positive, transpose_negative, transpose_fst,
    transpose_snd]
  exact and_comm

end Transpose

section Refine

variable (A : DynamicalCompactification p₁ p₂ hp) {B : CorrespondenceCompactification p₁ p₂ hp}
  (g : B ⟶ A.toCorrespondenceCompactification) (hg : Compactification.strict f g.space)

include hg in
/-- Along a refinement `g : B ⟶ A` that is strict on the space, the pulled-back boundary ideals of
`A` cut out the boundary of the space of `B`: the complement of the support of their product is the
interior of that space. -/
theorem refine_boundary :
    (A.positive.comap g.space.hom.h * A.negative.comap g.space.hom.h).support.compl =
      B.space.j.opensRange := by
  rw [← comap_mul, compl_support_comap, A.boundary]
  exact (Compactification.strict_iff _).mp hg

/-- The dynamical compactification on `B` whose boundaries are those of `A` pulled back along a
refinement `g : B ⟶ A` that is strict on the space. -/
-- The underlying compactified correspondence must compute to `B` in the types of the boundaries.
@[expose, implicit_reducible]
noncomputable def refine : DynamicalCompactification p₁ p₂ hp where
  toCorrespondenceCompactification := B
  positive := A.positive.comap g.space.hom.h
  negative := A.negative.comap g.space.hom.h
  boundary := A.refine_boundary g hg
  expanded := by
    rw [g.comap_snd, g.comap_fst]
    exact support_comap_mono A.expanded _
  contracted := by
    rw [g.comap_fst, g.comap_snd]
    exact support_comap_mono A.contracted _

@[simp]
theorem refine_toCorrespondenceCompactification :
    (A.refine g hg).toCorrespondenceCompactification = B :=
  (rfl)

@[simp]
theorem refine_positive : (A.refine g hg).positive = A.positive.comap g.space.hom.h :=
  (rfl)

@[simp]
theorem refine_negative : (A.refine g hg).negative = A.negative.comap g.space.hom.h :=
  (rfl)

@[simp]
theorem refine_fst : (A.refine g hg).fst = B.fst :=
  (rfl)

@[simp]
theorem refine_snd : (A.refine g hg).snd = B.snd :=
  (rfl)

/-- Pulling back the boundaries along the identity refinement gives back the dynamical
compactification. -/
@[simp]
theorem refine_id (hg : Compactification.strict f
      (CorrespondenceCompactification.Hom.space (𝟙 A.toCorrespondenceCompactification))) :
    A.refine (𝟙 _) hg = A :=
  DynamicalCompactification.ext rfl (heq_of_eq (by simp)) (heq_of_eq (by simp))

/-- Pulling back the boundaries along two successive strict refinements is pulling them back along
the composite refinement. -/
theorem refine_refine {D : CorrespondenceCompactification p₁ p₂ hp}
    (k : D ⟶ (A.refine g hg).toCorrespondenceCompactification)
    (hk : Compactification.strict f k.space) :
    (A.refine g hg).refine k hk =
      A.refine (k ≫ g) (CorrespondenceCompactification.strict_comp_space hk hg) :=
  DynamicalCompactification.ext rfl (heq_of_eq (by simp)) (heq_of_eq (by simp))

end Refine

/-- Strict refinements preserve strict dynamics. -/
theorem IsStrictDynamical.refine {A : DynamicalCompactification p₁ p₂ hp}
    (hA : A.IsStrictDynamical) {B : CorrespondenceCompactification p₁ p₂ hp}
    (g : B ⟶ A.toCorrespondenceCompactification) (hg : Compactification.strict f g.space) :
    (A.refine g hg).IsStrictDynamical := by
  obtain ⟨a, b, ha, hab, hpos, hneg⟩ := hA
  refine ⟨a, b, ha, hab, ?_, ?_⟩ <;>
    simp only [refine_positive, refine_negative, refine_fst, refine_snd, g.comap_fst, g.comap_snd]
  · simpa only [comap_pow] using comap_mono g.source.hom.h hpos
  · simpa only [comap_pow] using comap_mono g.source.hom.h hneg

/-- Strict refinements preserve compact dynamics. -/
theorem IsCompactDynamical.refine {A : DynamicalCompactification p₁ p₂ hp}
    (hA : A.IsCompactDynamical) {B : CorrespondenceCompactification p₁ p₂ hp}
    (g : B ⟶ A.toCorrespondenceCompactification) (hg : Compactification.strict f g.space) :
    (A.refine g hg).IsCompactDynamical := by
  have h (s : Set A.ambient) : g.source.hom.h ⁻¹' interior s ⊆ interior (g.source.hom.h ⁻¹' s) :=
    preimage_interior_subset_interior_preimage g.source.hom.h.continuous
  rw [isCompactDynamical_iff] at hA ⊢
  simp only [refine_positive, refine_negative, refine_fst, refine_snd, g.comap_fst, g.comap_snd,
    support_comap, TopologicalSpace.Closeds.coe_preimage] at hA ⊢
  exact ⟨(Set.preimage_mono hA.1).trans (h _), (Set.preimage_mono hA.2).trans (h _)⟩

section Cartier

/-- Both boundary ideals of the space, and their inverse images under both projections, are
effective Cartier divisors. -/
def HasCartierBoundary (A : DynamicalCompactification p₁ p₂ hp) : Prop :=
  A.positive.IsEffectiveCartier ∧ A.negative.IsEffectiveCartier ∧
    (A.positive.comap A.fst).IsEffectiveCartier ∧ (A.positive.comap A.snd).IsEffectiveCartier ∧
    (A.negative.comap A.fst).IsEffectiveCartier ∧ (A.negative.comap A.snd).IsEffectiveCartier

theorem hasCartierBoundary_iff (A : DynamicalCompactification p₁ p₂ hp) :
    A.HasCartierBoundary ↔ A.positive.IsEffectiveCartier ∧ A.negative.IsEffectiveCartier ∧
      (A.positive.comap A.fst).IsEffectiveCartier ∧ (A.positive.comap A.snd).IsEffectiveCartier ∧
      (A.negative.comap A.fst).IsEffectiveCartier ∧ (A.negative.comap A.snd).IsEffectiveCartier :=
  Iff.rfl

/-- Transposition preserves Cartier boundaries. -/
@[simp]
theorem hasCartierBoundary_transpose_iff (A : DynamicalCompactification p₁ p₂ hp) :
    A.transpose.HasCartierBoundary ↔ A.HasCartierBoundary := by
  simp only [hasCartierBoundary_iff, transpose_positive, transpose_negative, transpose_fst,
    transpose_snd]
  tauto

/-- If the total boundary `V(I⁺ * I⁻)` is locally of finite presentation, some refinement that is
strict on the space pulls both boundary ideals back to effective Cartier divisors. -/
private theorem exists_refine_cartierSpace (A : DynamicalCompactification p₁ p₂ hp)
    [LocallyOfFinitePresentation (A.positive * A.negative).subschemeι] :
    ∃ (B : CorrespondenceCompactification p₁ p₂ hp) (g : B ⟶ A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space),
      (A.refine g hg).positive.IsEffectiveCartier ∧
        (A.refine g hg).negative.IsEffectiveCartier := by
  -- Blow up the space along the union of the two boundaries.
  let I := A.positive * A.negative
  let e := A.space.blowupHom I
    (I.isEffectiveCartier_comap_of_range_subset A.space.j A.boundary.ge) I.fg_ideal
  refine ⟨_, A.refineSpaceHom e, by simpa using A.space.strict_blowupHom .., ?_⟩
  simpa [e] using And.intro (A.positive.isEffectiveCartier_comap_blowupToBase_mul_left A.negative)
    (A.positive.isEffectiveCartier_comap_blowupToBase_mul_right A.negative)

/-- If both boundary ideals of the space are effective Cartier, some refinement that is strict on
the space has Cartier boundary. -/
private theorem exists_refine_cartierSource (A : DynamicalCompactification p₁ p₂ hp)
    (hpos : A.positive.IsEffectiveCartier) (hneg : A.negative.IsEffectiveCartier) :
    ∃ (B : CorrespondenceCompactification p₁ p₂ hp) (g : B ⟶ A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary := by
  have := locallyOfFinitePresentation_subschemeι_of_isEffectiveCartier hpos
  have := locallyOfFinitePresentation_subschemeι_of_isEffectiveCartier hneg
  -- Blow up the ambient scheme along the product of the four inverse images; its support is
  -- that of the first factor, the boundary of the source, by expansion and contraction.
  let J := (A.positive.comap A.fst * A.negative.comap A.snd) *
    (A.positive.comap A.snd * A.negative.comap A.fst)
  have hJ : J.support.compl = A.source.j.opensRange := by
    simp only [CorrespondenceCompactification.source_j, ← A.source_boundary, J, support_mul]
    congr 1
    exact sup_eq_left.mpr (sup_le (A.expanded.trans le_sup_left) (A.contracted.trans le_sup_right))
  let e := A.source.blowupHom J (J.isEffectiveCartier_comap_of_range_subset A.source.j hJ.ge)
    J.fg_ideal
  refine ⟨_, A.refineSourceHom e (A.source.strict_blowupHom ..),
    by simpa using (Compactification.strict f).id_mem A.space, ?_⟩
  have h := J.isEffectiveCartier_comap_blowupToBase
  simp only [J, comap_mul, isEffectiveCartier_mul_iff] at h
  obtain ⟨⟨hpos₁, hneg₂⟩, hpos₂, hneg₁⟩ := h
  simp only [hasCartierBoundary_iff, refine_positive, refine_negative, refine_fst, refine_snd,
    CorrespondenceCompactification.refineSourceHom_space,
    CorrespondenceCompactification.refineSource_space,
    CorrespondenceCompactification.refineSource_fst,
    CorrespondenceCompactification.refineSource_snd, ObjectProperty.FullSubcategory.id_hom,
    Factorisation.id_h, comap_id, comap_comp, e, Compactification.blowupHom_hom_h]
  exact ⟨hpos, hneg, hpos₁, hpos₂, hneg₁, hneg₂⟩

/-- Every dynamical compactification whose total boundary `V(I⁺ * I⁻)` is locally of finite
presentation has a strict refinement on which both boundary ideals of the space, and their
inverse images under both projections, are effective Cartier divisors. -/
theorem exists_cartierRefinement (A : DynamicalCompactification p₁ p₂ hp)
    [LocallyOfFinitePresentation (A.positive * A.negative).subschemeι] :
    ∃ (B : CorrespondenceCompactification p₁ p₂ hp) (g : B ⟶ A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary := by
  obtain ⟨B, g, hg, hpos, hneg⟩ := A.exists_refine_cartierSpace
  obtain ⟨D, k, hk, hD⟩ := (A.refine g hg).exists_refine_cartierSource hpos hneg
  refine ⟨D, k ≫ g, CorrespondenceCompactification.strict_comp_space hk hg, ?_⟩
  rw [← A.refine_refine g hg k hk]
  exact hD

/-- Over a locally noetherian base, every dynamical compactification has a strict refinement on
which both boundary ideals of the space, and their inverse images under both projections, are
effective Cartier divisors. -/
theorem exists_cartierRefinement_of_isLocallyNoetherian [IsLocallyNoetherian S]
    (A : DynamicalCompactification p₁ p₂ hp) :
    ∃ (B : CorrespondenceCompactification p₁ p₂ hp) (g : B ⟶ A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary := by
  have : IsLocallyNoetherian A.space.Xbar := LocallyOfFiniteType.isLocallyNoetherian A.space.p
  exact A.exists_cartierRefinement

/-- **Vector bundles extend to a strict refinement with Cartier boundary.** Let `E` be a finite
locally free sheaf on `X`, whose rank may vary. Over a quasi-compact quasi-separated base, every
dynamical compactification whose total boundary `V(I⁺ * I⁻)` is locally of finite presentation has
a strict refinement with Cartier boundary to which `E` extends as a finite locally free sheaf. The
refinement is strict dynamical or compact dynamical if the given compactification is
(`IsStrictDynamical.refine`, `IsCompactDynamical.refine`). -/
theorem exists_cartierRefinement_vectorBundleExtension [CompactSpace S] [QuasiSeparatedSpace S]
    (E : AlgebraicGeometry.FiniteLocallyFreeSheaf X) (A : DynamicalCompactification p₁ p₂ hp)
    [LocallyOfFinitePresentation (A.positive * A.negative).subschemeι] :
    ∃ (B : CorrespondenceCompactification p₁ p₂ hp) (g : B ⟶ A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary ∧
        Compactification.vectorBundleExtensionProperty f E B.space := by
  have := QuasiCompact.compactSpace_of_compactSpace A.space.p
  have := quasiSeparatedSpace_of_quasiSeparated A.space.p
  -- Refine the space so that `E` extends, lift to the correspondence, and refine again to make
  -- the boundary Cartier; the extension of `E` pulls back to the second refinement.
  obtain ⟨D, e, he, hD⟩ := Compactification.exists_strict_vectorBundleExtension E A.space
  have hg : Compactification.strict f (A.refineSpaceHom e).space := by simpa using he
  have : LocallyOfFinitePresentation ((A.refine (A.refineSpaceHom e) hg).positive *
      (A.refine (A.refineSpaceHom e) hg).negative).subschemeι := by
    rw [refine_positive, refine_negative, ← comap_mul]
    infer_instance
  obtain ⟨B, k, hk, hB⟩ := (A.refine (A.refineSpaceHom e) hg).exists_cartierRefinement
  refine ⟨B, k ≫ A.refineSpaceHom e, CorrespondenceCompactification.strict_comp_space hk hg, ?_,
    Compactification.vectorBundleExtensionProperty_of_hom E k.space hD⟩
  rw [← A.refine_refine _ hg k hk]
  exact hB

/-- Let `E` be a finite locally free sheaf on `X`, whose rank may vary. Over a noetherian base,
every dynamical compactification has a strict refinement with Cartier boundary to which `E` extends
as a finite locally free sheaf. -/
theorem exists_cartierRefinement_vectorBundleExtension_of_isNoetherian [IsNoetherian S]
    (E : AlgebraicGeometry.FiniteLocallyFreeSheaf X) (A : DynamicalCompactification p₁ p₂ hp) :
    ∃ (B : CorrespondenceCompactification p₁ p₂ hp) (g : B ⟶ A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary ∧
        Compactification.vectorBundleExtensionProperty f E B.space := by
  have : IsLocallyNoetherian A.space.Xbar := LocallyOfFiniteType.isLocallyNoetherian A.space.p
  exact A.exists_cartierRefinement_vectorBundleExtension E

end Cartier

section Hom

/-- A map of dynamical compactifications: a map of the compactified correspondences along which
the inverse images of the boundaries of the target lie in the boundaries of the source,
`ξ*D± ⊆ D′±` on underlying sets. The map need not be strict.

This is Boxer–Pilloni, *Higher Hida theory for Siegel modular forms*, Definition 2.1.28: a map `ξ`
of compactifications with the property that `D′⁺ ⊇ ξ⋆D⁺` and `D′⁻ ⊇ ξ⋆D⁻`. By their Definition
2.1.15(1), `D ⊆ D′` for closed subschemes `D = V(I)` and `D′ = V(I′)` means that `D` is a subset
of `D′`, in other words `I′ ⊆ √I`. So the ideal sheaves themselves need not be contained in one
another, and two boundaries with the same support admit the same maps. -/
@[ext]
structure Hom (A B : DynamicalCompactification p₁ p₂ hp) where
  /-- The map of compactified correspondences. -/
  hom : A.toCorrespondenceCompactification ⟶ B.toCorrespondenceCompactification
  /-- The positive boundary of `A` contains the inverse image of that of `B`, as sets. -/
  support_comap_positive_le : (B.positive.comap hom.space.hom.h).support ≤ A.positive.support
  /-- The negative boundary of `A` contains the inverse image of that of `B`, as sets. -/
  support_comap_negative_le : (B.negative.comap hom.space.hom.h).support ≤ A.negative.support

noncomputable instance : Category (DynamicalCompactification p₁ p₂ hp) where
  Hom := Hom
  id A :=
    { hom := 𝟙 A.toCorrespondenceCompactification
      support_comap_positive_le := by
        rw [CorrespondenceCompactification.id_space, ObjectProperty.FullSubcategory.id_hom,
          Factorisation.id_h, comap_id]
      support_comap_negative_le := by
        rw [CorrespondenceCompactification.id_space, ObjectProperty.FullSubcategory.id_hom,
          Factorisation.id_h, comap_id] }
  comp g k :=
    { hom := g.hom ≫ k.hom
      support_comap_positive_le := by
        rw [CorrespondenceCompactification.comp_space, ObjectProperty.FullSubcategory.comp_hom,
          Factorisation.comp_h, comap_comp]
        exact (support_comap_mono k.support_comap_positive_le _).trans g.support_comap_positive_le
      support_comap_negative_le := by
        rw [CorrespondenceCompactification.comp_space, ObjectProperty.FullSubcategory.comp_hom,
          Factorisation.comp_h, comap_comp]
        exact (support_comap_mono k.support_comap_negative_le _).trans g.support_comap_negative_le }

variable {A B D : DynamicalCompactification p₁ p₂ hp}

@[ext]
theorem hom_ext {g k : A ⟶ B} (h : g.hom = k.hom) : g = k :=
  Hom.ext h

@[simp]
theorem id_hom (A : DynamicalCompactification p₁ p₂ hp) :
    Hom.hom (𝟙 A) = 𝟙 A.toCorrespondenceCompactification :=
  rfl

@[simp]
theorem comp_hom (g : A ⟶ B) (k : B ⟶ D) : (g ≫ k).hom = g.hom ≫ k.hom :=
  rfl

/-- Maps out of a dynamical compactification are unique when the interiors of its space and of its
ambient scheme are scheme-theoretically dense. -/
theorem hom_unique [IsSchemeTheoreticallyDominant A.space.j] [IsSchemeTheoreticallyDominant A.j]
    (g k : A ⟶ B) : g = k :=
  hom_ext (CorrespondenceCompactification.hom_unique _ _)

instance [IsSchemeTheoreticallyDominant A.space.j] [IsSchemeTheoreticallyDominant A.j] :
    Subsingleton (A ⟶ B) :=
  ⟨hom_unique⟩

end Hom

section Refine₂

variable (A₁ A₂ : DynamicalCompactification p₁ p₂ hp) {B : CorrespondenceCompactification p₁ p₂ hp}
  (g₁ : B ⟶ A₁.toCorrespondenceCompactification) (g₂ : B ⟶ A₂.toCorrespondenceCompactification)
  (hg₁ : Compactification.strict f g₁.space) (hg₂ : Compactification.strict f g₂.space)

/-- The dynamical compactification on `B` whose boundaries are the unions of those of `A₁` and of
`A₂`, pulled back along two refinements `g₁ : B ⟶ A₁` and `g₂ : B ⟶ A₂` that are strict on the
space: the boundary ideals are the products of the pulled-back boundary ideals. -/
-- The underlying compactified correspondence must compute to `B` in the types of the boundaries.
@[expose, implicit_reducible]
noncomputable def refine₂ : DynamicalCompactification p₁ p₂ hp where
  toCorrespondenceCompactification := B
  positive := A₁.positive.comap g₁.space.hom.h * A₂.positive.comap g₂.space.hom.h
  negative := A₁.negative.comap g₁.space.hom.h * A₂.negative.comap g₂.space.hom.h
  boundary := by
    rw [mul_mul_mul_comm, compl_support_mul, A₁.refine_boundary g₁ hg₁, A₂.refine_boundary g₂ hg₂,
      inf_idem]
  expanded := by
    rw [comap_mul, comap_mul, support_mul, support_mul]
    exact sup_le_sup (A₁.refine g₁ hg₁).expanded (A₂.refine g₂ hg₂).expanded
  contracted := by
    rw [comap_mul, comap_mul, support_mul, support_mul]
    exact sup_le_sup (A₁.refine g₁ hg₁).contracted (A₂.refine g₂ hg₂).contracted

@[simp]
theorem refine₂_toCorrespondenceCompactification :
    (A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂).toCorrespondenceCompactification = B :=
  (rfl)

@[simp]
theorem refine₂_positive : (A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂).positive =
    A₁.positive.comap g₁.space.hom.h * A₂.positive.comap g₂.space.hom.h :=
  (rfl)

@[simp]
theorem refine₂_negative : (A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂).negative =
    A₁.negative.comap g₁.space.hom.h * A₂.negative.comap g₂.space.hom.h :=
  (rfl)

@[simp]
theorem refine₂_fst : (A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂).fst = B.fst :=
  (rfl)

@[simp]
theorem refine₂_snd : (A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂).snd = B.snd :=
  (rfl)

/-- The map from the refinement along `g₁` and `g₂` to `A₁`, given by `g₁`. -/
noncomputable def refine₂Fst : A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂ ⟶ A₁ where
  hom := g₁
  support_comap_positive_le := le_sup_left.trans (support_mul _ _).ge
  support_comap_negative_le := le_sup_left.trans (support_mul _ _).ge

/-- The map from the refinement along `g₁` and `g₂` to `A₂`, given by `g₂`. -/
noncomputable def refine₂Snd : A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂ ⟶ A₂ where
  hom := g₂
  support_comap_positive_le := le_sup_right.trans (support_mul _ _).ge
  support_comap_negative_le := le_sup_right.trans (support_mul _ _).ge

@[simp]
theorem refine₂Fst_hom : (A₁.refine₂Fst A₂ g₁ g₂ hg₁ hg₂).hom = g₁ :=
  (rfl)

@[simp]
theorem refine₂Snd_hom : (A₁.refine₂Snd A₂ g₁ g₂ hg₁ hg₂).hom = g₂ :=
  (rfl)

end Refine₂

/-- The refinement along two strict refinements of strict dynamical compactifications is strict
dynamical. -/
theorem IsStrictDynamical.refine₂ {A₁ A₂ : DynamicalCompactification p₁ p₂ hp}
    (h₁ : A₁.IsStrictDynamical) (h₂ : A₂.IsStrictDynamical)
    {B : CorrespondenceCompactification p₁ p₂ hp} (g₁ : B ⟶ A₁.toCorrespondenceCompactification)
    (g₂ : B ⟶ A₂.toCorrespondenceCompactification) (hg₁ : Compactification.strict f g₁.space)
    (hg₂ : Compactification.strict f g₂.space) :
    (A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂).IsStrictDynamical := by
  obtain ⟨a₁, b₁, ha₁, hab₁, hpos₁, hneg₁⟩ := h₁.refine g₁ hg₁
  obtain ⟨a₂, b₂, ha₂, hab₂, hpos₂, hneg₂⟩ := h₂.refine g₂ hg₂
  simp only [refine_positive, refine_negative, refine_fst, refine_snd] at hpos₁ hneg₁ hpos₂ hneg₂
  -- The exponents `a₁ * a₂ < a₁ * a₂ + 1` work for both factors of both boundaries: raise
  -- `x ^ a ≤ y ^ b` to the power `c` with `a * c = a₁ * a₂`, then use that powers of `y` decrease.
  have key {x y : B.ambient.IdealSheafData} {a b : ℕ} (hab : a < b) (h : x ^ a ≤ y ^ b)
      (hn : a ∣ a₁ * a₂) : x ^ (a₁ * a₂) ≤ y ^ (a₁ * a₂ + 1) := by
    obtain ⟨c, hc⟩ := hn
    have hc₀ : 0 < c :=
      Nat.pos_of_ne_zero (by rintro rfl; exact (Nat.mul_pos ha₁ ha₂).ne' (hc.trans (mul_zero a)))
    rw [hc, pow_mul]
    refine (pow_le_pow_left h c).trans ?_
    rw [← pow_mul]
    exact Scheme.IdealSheafData.pow_le_pow_right _ (by nlinarith)
  refine ⟨a₁ * a₂, a₁ * a₂ + 1, Nat.mul_pos ha₁ ha₂, Nat.lt_succ_self _, ?_, ?_⟩ <;>
    simp only [refine₂_positive, refine₂_negative, refine₂_fst, refine₂_snd, comap_mul, mul_pow]
  · exact mul_le_mul' (key hab₁ hpos₁ (dvd_mul_right _ _)) (key hab₂ hpos₂ (dvd_mul_left _ _))
  · exact mul_le_mul' (key hab₁ hneg₁ (dvd_mul_right _ _)) (key hab₂ hneg₂ (dvd_mul_left _ _))

/-- The refinement along two strict refinements of compact dynamical compactifications is compact
dynamical. -/
theorem IsCompactDynamical.refine₂ {A₁ A₂ : DynamicalCompactification p₁ p₂ hp}
    (h₁ : A₁.IsCompactDynamical) (h₂ : A₂.IsCompactDynamical)
    {B : CorrespondenceCompactification p₁ p₂ hp} (g₁ : B ⟶ A₁.toCorrespondenceCompactification)
    (g₂ : B ⟶ A₂.toCorrespondenceCompactification) (hg₁ : Compactification.strict f g₁.space)
    (hg₂ : Compactification.strict f g₂.space) :
    (A₁.refine₂ A₂ g₁ g₂ hg₁ hg₂).IsCompactDynamical := by
  have h₁' := h₁.refine g₁ hg₁
  have h₂' := h₂.refine g₂ hg₂
  rw [isCompactDynamical_iff] at h₁' h₂' ⊢
  simp only [refine_positive, refine_negative, refine_fst, refine_snd, refine₂_positive,
    refine₂_negative, refine₂_fst, refine₂_snd, comap_mul, support_mul,
    TopologicalSpace.Closeds.coe_sup] at h₁' h₂' ⊢
  exact ⟨(Set.union_subset_union h₁'.1 h₂'.1).trans subset_interior_union,
    (Set.union_subset_union h₁'.2 h₂'.2).trans subset_interior_union⟩

section CommonRefinement

variable (A₁ A₂ : DynamicalCompactification p₁ p₂ hp)

/-- The common refinement of two dynamical compactifications: the common refinement of the
compactified correspondences, carrying the unions of the boundaries of `A₁` and of `A₂` pulled
back to it. -/
-- The underlying compactified correspondence must compute in the types of the boundaries.
@[expose, implicit_reducible]
noncomputable def commonRefinement : DynamicalCompactification p₁ p₂ hp :=
  A₁.refine₂ A₂
    (A₁.toCorrespondenceCompactification.commonRefinementFst A₂.toCorrespondenceCompactification)
    (A₁.toCorrespondenceCompactification.commonRefinementSnd A₂.toCorrespondenceCompactification)
    (CorrespondenceCompactification.strict_commonRefinementFst_space _ _)
    (CorrespondenceCompactification.strict_commonRefinementSnd_space _ _)

@[simp]
theorem commonRefinement_toCorrespondenceCompactification :
    (A₁.commonRefinement A₂).toCorrespondenceCompactification =
      A₁.toCorrespondenceCompactification.commonRefinement A₂.toCorrespondenceCompactification :=
  (rfl)

@[simp]
theorem commonRefinement_positive : (A₁.commonRefinement A₂).positive =
    A₁.positive.comap (Compactification.commonRefinementFst A₁.space A₂.space).hom.h *
      A₂.positive.comap (Compactification.commonRefinementSnd A₁.space A₂.space).hom.h := by
  simp only [commonRefinement, refine₂_positive,
    CorrespondenceCompactification.commonRefinementFst_space,
    CorrespondenceCompactification.commonRefinementSnd_space]

@[simp]
theorem commonRefinement_negative : (A₁.commonRefinement A₂).negative =
    A₁.negative.comap (Compactification.commonRefinementFst A₁.space A₂.space).hom.h *
      A₂.negative.comap (Compactification.commonRefinementSnd A₁.space A₂.space).hom.h := by
  simp only [commonRefinement, refine₂_negative,
    CorrespondenceCompactification.commonRefinementFst_space,
    CorrespondenceCompactification.commonRefinementSnd_space]

@[simp]
theorem commonRefinement_fst : (A₁.commonRefinement A₂).fst =
    (Compactification.commonRefinementFst
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).hom.h ≫
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).fst :=
  CorrespondenceCompactification.commonRefinement_fst _ _

@[simp]
theorem commonRefinement_snd : (A₁.commonRefinement A₂).snd =
    (Compactification.commonRefinementFst
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).source
      (A₂.refineSpace (Compactification.commonRefinementSnd A₁.space A₂.space)).source).hom.h ≫
      (A₁.refineSpace (Compactification.commonRefinementFst A₁.space A₂.space)).snd :=
  CorrespondenceCompactification.commonRefinement_snd _ _

instance : IsSchemeTheoreticallyDominant (A₁.commonRefinement A₂).space.j := by
  rw [commonRefinement_toCorrespondenceCompactification]
  infer_instance

instance : IsSchemeTheoreticallyDominant (A₁.commonRefinement A₂).j := by
  rw [commonRefinement_toCorrespondenceCompactification]
  infer_instance

/-- The map from the common refinement to the first dynamical compactification. -/
noncomputable def commonRefinementFst : A₁.commonRefinement A₂ ⟶ A₁ :=
  A₁.refine₂Fst A₂ _ _ _ _

/-- The map from the common refinement to the second dynamical compactification. -/
noncomputable def commonRefinementSnd : A₁.commonRefinement A₂ ⟶ A₂ :=
  A₁.refine₂Snd A₂ _ _ _ _

@[simp]
theorem commonRefinementFst_hom : (A₁.commonRefinementFst A₂).hom =
    A₁.toCorrespondenceCompactification.commonRefinementFst A₂.toCorrespondenceCompactification :=
  (rfl)

@[simp]
theorem commonRefinementSnd_hom : (A₁.commonRefinementSnd A₂).hom =
    A₁.toCorrespondenceCompactification.commonRefinementSnd A₂.toCorrespondenceCompactification :=
  (rfl)

variable {A₁ A₂}

/-- The common refinement of two strict dynamical compactifications is strict dynamical. -/
theorem IsStrictDynamical.commonRefinement (h₁ : A₁.IsStrictDynamical)
    (h₂ : A₂.IsStrictDynamical) : (A₁.commonRefinement A₂).IsStrictDynamical :=
  h₁.refine₂ h₂ _ _ _ _

/-- The common refinement of two compact dynamical compactifications is compact dynamical. -/
theorem IsCompactDynamical.commonRefinement (h₁ : A₁.IsCompactDynamical)
    (h₂ : A₂.IsCompactDynamical) : (A₁.commonRefinement A₂).IsCompactDynamical :=
  h₁.refine₂ h₂ _ _ _ _

end CommonRefinement

/-- The dynamical compactifications of a correspondence form a cofiltered category, possibly
empty. -/
instance : IsCofilteredOrEmpty (DynamicalCompactification p₁ p₂ hp) where
  cone_objs A₁ A₂ := ⟨_, A₁.commonRefinementFst A₂, A₁.commonRefinementSnd A₂, trivial⟩
  cone_maps A _ _ _ := ⟨_, A.commonRefinementFst A, hom_unique _ _⟩

instance [Nonempty (DynamicalCompactification p₁ p₂ hp)] :
    IsCofiltered (DynamicalCompactification p₁ p₂ hp) where

/-- A property of dynamical compactifications that passes to the common refinement of any two
compactifications having it cuts out a full subcategory that is cofiltered or empty. -/
theorem isCofilteredOrEmpty_fullSubcategory
    (P : ObjectProperty (DynamicalCompactification p₁ p₂ hp))
    (hP : ∀ A₁ A₂ : DynamicalCompactification p₁ p₂ hp, P A₁ → P A₂ →
      P (A₁.commonRefinement A₂)) :
    IsCofilteredOrEmpty P.FullSubcategory where
  cone_objs A₁ A₂ := ⟨⟨_, hP _ _ A₁.property A₂.property⟩,
    ObjectProperty.homMk (A₁.obj.commonRefinementFst A₂.obj),
    ObjectProperty.homMk (A₁.obj.commonRefinementSnd A₂.obj), trivial⟩
  cone_maps A _ _ _ := ⟨⟨_, hP _ _ A.property A.property⟩,
    ObjectProperty.homMk (A.obj.commonRefinementFst A.obj),
    ObjectProperty.hom_ext _ (hom_unique _ _)⟩

/-- The strict dynamical compactifications of a correspondence form a cofiltered category,
possibly empty. -/
instance : IsCofilteredOrEmpty
    (ObjectProperty.FullSubcategory (IsStrictDynamical (p₁ := p₁) (p₂ := p₂) (hp := hp))) :=
  isCofilteredOrEmpty_fullSubcategory _ fun _ _ ↦ IsStrictDynamical.commonRefinement

instance [Nonempty
      (ObjectProperty.FullSubcategory (IsStrictDynamical (p₁ := p₁) (p₂ := p₂) (hp := hp)))] :
    IsCofiltered
      (ObjectProperty.FullSubcategory (IsStrictDynamical (p₁ := p₁) (p₂ := p₂) (hp := hp))) where

/-- The compact dynamical compactifications of a correspondence form a cofiltered category,
possibly empty. -/
instance : IsCofilteredOrEmpty
    (ObjectProperty.FullSubcategory (IsCompactDynamical (p₁ := p₁) (p₂ := p₂) (hp := hp))) :=
  isCofilteredOrEmpty_fullSubcategory _ fun _ _ ↦ IsCompactDynamical.commonRefinement

instance [Nonempty
      (ObjectProperty.FullSubcategory (IsCompactDynamical (p₁ := p₁) (p₂ := p₂) (hp := hp)))] :
    IsCofiltered
      (ObjectProperty.FullSubcategory (IsCompactDynamical (p₁ := p₁) (p₂ := p₂) (hp := hp))) where

end DynamicalCompactification

end TauCeti
