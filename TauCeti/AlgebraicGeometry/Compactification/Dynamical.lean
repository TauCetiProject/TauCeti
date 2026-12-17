/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.Correspondence
public import TauCeti.AlgebraicGeometry.Compactification.CartierBoundary
import TauCeti.AlgebraicGeometry.Blowup.Product
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation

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
effective Cartier divisors. Transposition exchanges the two projections and the two
boundaries, is involutive, and preserves strict and compact dynamics and Cartier boundaries.

## Main definitions

* `TauCeti.DynamicalCompactification`: the dynamical compactifications of a correspondence.
* `TauCeti.DynamicalCompactification.IsStrictDynamical`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical`: strict and compact dynamics.
* `TauCeti.DynamicalCompactification.refine`: the boundaries pulled back along a refinement that
  is strict on the space.
* `TauCeti.DynamicalCompactification.transpose`: the transposed dynamical compactification.
* `TauCeti.DynamicalCompactification.HasCartierBoundary`: both boundaries and their four inverse
  images are effective Cartier divisors.

## Main results

* `TauCeti.DynamicalCompactification.source_boundary`: the interior of `Cbar` is the complement of
  `p₁*D⁺ ∪ p₂*D⁻`.
* `TauCeti.DynamicalCompactification.IsStrictDynamical.refine`,
  `TauCeti.DynamicalCompactification.IsCompactDynamical.refine`: strict refinements preserve
  strict and compact dynamics.
* `TauCeti.DynamicalCompactification.exists_cartierRefinement`,
  `TauCeti.DynamicalCompactification.exists_cartierRefinement_of_isLocallyNoetherian`: strict
  refinements with effective Cartier boundaries.
* `TauCeti.DynamicalCompactification.transpose_transpose`,
  `TauCeti.DynamicalCompactification.isStrictDynamical_transpose_iff`,
  `TauCeti.DynamicalCompactification.isCompactDynamical_transpose_iff`,
  `TauCeti.DynamicalCompactification.hasCartierBoundary_transpose_iff`: transposition is
  involutive and preserves strict and compact dynamics and Cartier boundaries.

## References

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*,
  Definitions 2.1.15, 2.1.19 and 2.1.24–2.1.26, and Lemmas 2.1.29–2.1.30.
* The formalization in
  [TauCetiProject/TauCeti#55709](https://github.com/TauCetiProject/TauCeti/pull/55709)
  (commit `4c5550e`), which this file adapts.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti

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

/-- The dynamical compactification on `B` whose boundaries are those of `A` pulled back along a
refinement `g : B ⟶ A` that is strict on the space. -/
-- The underlying compactified correspondence must compute to `B` in the types of the boundaries.
@[expose, implicit_reducible]
noncomputable def refine : DynamicalCompactification p₁ p₂ hp where
  toCorrespondenceCompactification := B
  positive := A.positive.comap g.space.hom.h
  negative := A.negative.comap g.space.hom.h
  boundary := by
    rw [← comap_mul, compl_support_comap, A.boundary]
    exact (Compactification.strict_iff _).mp hg
  expanded := by
    rw [g.comap_snd, g.comap_fst, support_comap _ g.source.hom.h, support_comap _ g.source.hom.h]
    exact fun _ hx ↦ A.expanded hx
  contracted := by
    rw [g.comap_fst, g.comap_snd, support_comap _ g.source.hom.h, support_comap _ g.source.hom.h]
    exact fun _ hx ↦ A.contracted hx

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

end Cartier

end DynamicalCompactification

end TauCeti
