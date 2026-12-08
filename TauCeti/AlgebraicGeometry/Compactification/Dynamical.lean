/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Compactification.Correspondence
public import TauCeti.AlgebraicGeometry.Compactification.CartierBoundary
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.FinitePresentation

/-!
# Dynamical compactifications

Two closed subschemes cover the boundary of a dynamical compactification. The positive boundary
is expanded by the correspondence, and the negative boundary is contracted. Strict dynamics
strengthens the two inclusions to ideal-power inequalities. Compact dynamics instead asks for
containments in the interiors of the corresponding closed subsets.

Strict refinement maps transport both conditions by pulling back the boundary ideals.
Two blowups then give a refinement in which both boundary ideals and all four of their inverse
images on the correspondence define effective Cartier divisors. Transposition exchanges the
two boundaries together with the two projections.

## Reference

* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*,
  Definitions 2.1.15, 2.1.19 and 2.1.24–2.1.26, and Lemmas 2.1.29–2.1.30.
-/

public section

open AlgebraicGeometry CategoryTheory Limits
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti

/-- A compactified correspondence with two labelled boundary ideals, whose supports may meet.
The positive boundary expands from the second inverse image to the first, and the negative
boundary contracts in the reverse direction. -/
@[ext]
structure DynamicalCompactification {C X S : Scheme.{u}} {f : X ⟶ S}
    (p : C ⟶ pullback f f) extends CorrespondenceCompactification p where
  /-- The ideal defining the positive boundary. -/
  positive : space.Xbar.IdealSheafData
  /-- The ideal defining the negative boundary. -/
  negative : space.Xbar.IdealSheafData
  boundary : (positive * negative).support.compl = space.j.opensRange
  expanded : (positive.comap toCorrespondenceCompactification.snd).support ≤
    (positive.comap toCorrespondenceCompactification.fst).support
  contracted : (negative.comap toCorrespondenceCompactification.fst).support ≤
    (negative.comap toCorrespondenceCompactification.snd).support

namespace DynamicalCompactification

variable {C X S : Scheme.{u}} {f : X ⟶ S} {p : C ⟶ pullback f f}

/-- The complement of the first positive and second negative inverse images is the interior
of the source of the correspondence. -/
theorem source_boundary (A : DynamicalCompactification p) :
    ((A.positive.comap A.fst) * (A.negative.comap A.snd)).support.compl = A.j.opensRange := by
  rw [A.toCorrespondenceCompactification.opensRange_j, ← A.boundary,
    ← compl_support_comap, ← compl_support_comap, comap_mul, comap_mul]
  ext x
  have hp : x ∈ (A.positive.comap A.snd).support →
      x ∈ (A.positive.comap A.fst).support := fun hx ↦ A.expanded hx
  have hn : x ∈ (A.negative.comap A.fst).support →
      x ∈ (A.negative.comap A.snd).support := fun hx ↦ A.contracted hx
  simp only [support_mul, TopologicalSpace.Closeds.compl, TopologicalSpace.Opens.mem_inf,
    TopologicalSpace.Opens.mem_mk, TopologicalSpace.Closeds.coe_sup, Set.mem_compl_iff,
    Set.mem_union, SetLike.mem_coe]
  tauto

/-- Strict dynamics requires the two ideal-power inclusions with a common ratio `a / b < 1`,
where `a` and `b` are positive integers. The ideal on the larger support is raised to `a`. -/
def IsStrict (A : DynamicalCompactification p) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ a < b ∧
    A.positive.comap A.fst ^ a ≤ A.positive.comap A.snd ^ b ∧
    A.negative.comap A.snd ^ a ≤ A.negative.comap A.fst ^ b

theorem isStrict_iff (A : DynamicalCompactification p) :
    A.IsStrict ↔ ∃ a b : ℕ, 0 < a ∧ a < b ∧
      A.positive.comap A.fst ^ a ≤ A.positive.comap A.snd ^ b ∧
      A.negative.comap A.snd ^ a ≤ A.negative.comap A.fst ^ b :=
  Iff.rfl

/-- Compact dynamics requires the smaller inverse image of each boundary to lie in the
topological interior of the larger inverse image. -/
def IsCompact (A : DynamicalCompactification p) : Prop :=
  ((A.positive.comap A.snd).support : Set A.ambient) ⊆
    interior ((A.positive.comap A.fst).support : Set A.ambient) ∧
  ((A.negative.comap A.fst).support : Set A.ambient) ⊆
    interior ((A.negative.comap A.snd).support : Set A.ambient)

theorem isCompact_iff (A : DynamicalCompactification p) :
    A.IsCompact ↔
      ((A.positive.comap A.snd).support : Set A.ambient) ⊆
        interior ((A.positive.comap A.fst).support : Set A.ambient) ∧
      ((A.negative.comap A.fst).support : Set A.ambient) ⊆
        interior ((A.negative.comap A.snd).support : Set A.ambient) :=
  Iff.rfl

/-- Transpose both the compactified pair map and the two boundary labels. -/
-- Boundary ideals and projections after transposition still have the original ambient types.
@[expose, implicit_reducible]
noncomputable def transpose (A : DynamicalCompactification p) :
    DynamicalCompactification (p ≫ (pullbackSymmetry f f).hom) where
  toCorrespondenceCompactification := A.toCorrespondenceCompactification.transpose
  positive := A.negative
  negative := A.positive
  boundary := by
    -- The boundary is an open of the original space after swapping the pair maps.
    change (A.negative * A.positive).support.compl = A.space.j.opensRange
    rw [mul_comm, A.boundary]
  expanded := by simpa only [CorrespondenceCompactification.transpose_fst,
    CorrespondenceCompactification.transpose_snd] using A.contracted
  contracted := by simpa only [CorrespondenceCompactification.transpose_fst,
    CorrespondenceCompactification.transpose_snd] using A.expanded

@[simp]
theorem transpose_positive (A : DynamicalCompactification p) : A.transpose.positive = A.negative :=
  (rfl)

@[simp]
theorem transpose_negative (A : DynamicalCompactification p) : A.transpose.negative = A.positive :=
  (rfl)

/-- Transposition interchanges the two strict bounds with the same exponents. -/
@[simp]
theorem isStrict_transpose_iff (A : DynamicalCompactification p) :
    A.transpose.IsStrict ↔ A.IsStrict := by
  simp only [isStrict_iff, transpose,
    CorrespondenceCompactification.transpose_fst, CorrespondenceCompactification.transpose_snd]
  tauto

/-- Transposition interchanges the two interior containments. -/
@[simp]
theorem isCompact_transpose_iff (A : DynamicalCompactification p) :
    A.transpose.IsCompact ↔ A.IsCompact := by
  simp only [isCompact_iff, transpose,
    CorrespondenceCompactification.transpose_fst, CorrespondenceCompactification.transpose_snd]
  exact and_comm

/-- Transposing twice gives the original dynamical compactification. The pair map indexing
its type also transposes twice, so the equality allows transport along that identification. -/
theorem transpose_transpose (A : DynamicalCompactification p) : HEq A.transpose.transpose A := by
  have hindex : (p ≫ (pullbackSymmetry f f).hom) ≫ (pullbackSymmetry f f).hom = p := by
    apply pullback.hom_ext <;> simp [Category.assoc]
  have compare {q : C ⟶ pullback f f} (B : DynamicalCompactification q) (hq : q = p)
      (hB : HEq B.toCorrespondenceCompactification A.toCorrespondenceCompactification)
      (hp : HEq B.positive A.positive) (hn : HEq B.negative A.negative) : HEq B A := by
    subst q
    rcases B with ⟨modelB, posB, negB, _, _, _⟩
    rcases A with ⟨modelA, posA, negA, _, _, _⟩
    cases eq_of_heq hB
    cases eq_of_heq hp
    cases eq_of_heq hn
    rfl
  exact compare A.transpose.transpose hindex A.toCorrespondenceCompactification.transpose_transpose
    HEq.rfl HEq.rfl

section Refine

variable (A : DynamicalCompactification p) {B : CorrespondenceCompactification p}
  (g : B.Hom A.toCorrespondenceCompactification)

variable (hg : Compactification.strict f g.space)

/-- A strict refinement of the underlying correspondence inherits the two boundary ideals
by pullback along its map of spaces. -/
-- Its underlying compactified correspondence must compute in the types of the boundary ideals.
@[expose, implicit_reducible]
noncomputable def refine : DynamicalCompactification p where
  toCorrespondenceCompactification := B
  positive := A.positive.comap g.space.hom.h
  negative := A.negative.comap g.space.hom.h
  boundary := by
    rw [← comap_mul, compl_support_comap, A.boundary]
    exact (Compactification.strict_iff _).mp hg
  expanded := by
    rw [g.comap_snd, g.comap_fst]
    apply SetLike.coe_subset_coe.mp
    simpa only [support_comap, TopologicalSpace.Closeds.coe_preimage] using
      Set.preimage_mono (f := g.source.hom.h) (SetLike.coe_subset_coe.mpr A.expanded)
  contracted := by
    rw [g.comap_fst, g.comap_snd]
    apply SetLike.coe_subset_coe.mp
    simpa only [support_comap, TopologicalSpace.Closeds.coe_preimage] using
      Set.preimage_mono (f := g.source.hom.h) (SetLike.coe_subset_coe.mpr A.contracted)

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

/-- Strict refinements preserve the strict ideal-power bounds with the same exponents. -/
theorem IsStrict.refine {A : DynamicalCompactification p} (hA : A.IsStrict)
    {B : CorrespondenceCompactification p}
    (g : B.Hom A.toCorrespondenceCompactification) (hg : Compactification.strict f g.space) :
    (A.refine g hg).IsStrict := by
  obtain ⟨a, b, ha, hab, hp, hn⟩ := hA
  -- The pullback lemmas match the projections of `B`, which the goal presents through `refine`.
  refine ⟨a, b, ha, hab, ?_, ?_⟩
  · change (A.positive.comap g.space.hom.h).comap B.fst ^ a ≤
      (A.positive.comap g.space.hom.h).comap B.snd ^ b
    rw [g.comap_fst, g.comap_snd]
    simpa only [comap_pow] using comap_mono g.source.hom.h hp
  · change (A.negative.comap g.space.hom.h).comap B.snd ^ a ≤
      (A.negative.comap g.space.hom.h).comap B.fst ^ b
    rw [g.comap_snd, g.comap_fst]
    simpa only [comap_pow] using comap_mono g.source.hom.h hn

/-- Strict refinements preserve compact dynamics by continuity of their maps on sources. -/
theorem IsCompact.refine {A : DynamicalCompactification p} (hA : A.IsCompact)
    {B : CorrespondenceCompactification p}
    (g : B.Hom A.toCorrespondenceCompactification) (hg : Compactification.strict f g.space) :
    (A.refine g hg).IsCompact := by
  obtain ⟨hp, hn⟩ := hA
  -- Expose the projections of the underlying correspondence to the pullback formulas.
  change (((A.positive.comap g.space.hom.h).comap B.snd).support : Set B.ambient) ⊆
      interior (((A.positive.comap g.space.hom.h).comap B.fst).support : Set B.ambient) ∧
    (((A.negative.comap g.space.hom.h).comap B.fst).support : Set B.ambient) ⊆
      interior (((A.negative.comap g.space.hom.h).comap B.snd).support : Set B.ambient)
  rw [g.comap_fst, g.comap_snd, g.comap_fst, g.comap_snd]
  have h (T : Set A.ambient) :=
    preimage_interior_subset_interior_preimage (t := T) g.source.hom.h.continuous
  simpa only [support_comap, TopologicalSpace.Closeds.coe_preimage] using
    And.intro ((Set.preimage_mono hp).trans (h _)) ((Set.preimage_mono hn).trans (h _))

/-- Pulling back the two boundary ideals along successive strict refinements agrees with
pulling back along their composite. -/
theorem refine_refine {D : CorrespondenceCompactification p}
    (k : D.Hom (A.refine g hg).toCorrespondenceCompactification)
    (hk : Compactification.strict f k.space) :
    (A.refine g hg).refine k hk = A.refine (k.comp g) (by
      simpa only [CorrespondenceCompactification.Hom.comp_space] using
        (Compactification.strict f).comp_mem _ _ hk hg) := by
  apply DynamicalCompactification.ext <;> try rfl
  all_goals
    apply heq_of_eq
    simp only [refine_positive, refine_negative, CorrespondenceCompactification.Hom.comp_space,
      ObjectProperty.FullSubcategory.comp_hom, Factorisation.comp_h, comap_comp]

end Refine

section Cartier

/-- Both boundary ideals on the space and all four inverse images on the correspondence
are effective Cartier divisors. -/
def HasCartierBoundary (A : DynamicalCompactification p) : Prop :=
  A.positive.IsEffectiveCartier ∧ A.negative.IsEffectiveCartier ∧
    (A.positive.comap A.fst).IsEffectiveCartier ∧ (A.positive.comap A.snd).IsEffectiveCartier ∧
    (A.negative.comap A.fst).IsEffectiveCartier ∧ (A.negative.comap A.snd).IsEffectiveCartier

theorem hasCartierBoundary_iff (A : DynamicalCompactification p) :
    A.HasCartierBoundary ↔ A.positive.IsEffectiveCartier ∧ A.negative.IsEffectiveCartier ∧
      (A.positive.comap A.fst).IsEffectiveCartier ∧ (A.positive.comap A.snd).IsEffectiveCartier ∧
      (A.negative.comap A.fst).IsEffectiveCartier ∧ (A.negative.comap A.snd).IsEffectiveCartier :=
  Iff.rfl

private theorem exists_refine_cartierSpace (A : DynamicalCompactification p)
    [LocallyOfFinitePresentation A.positive.subschemeι]
    [LocallyOfFinitePresentation A.negative.subschemeι] :
    ∃ (B : CorrespondenceCompactification p) (g : B.Hom A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space),
      (A.refine g hg).positive.IsEffectiveCartier ∧
        (A.refine g hg).negative.IsEffectiveCartier := by
  let I := A.positive * A.negative
  have hI : (I.comap A.space.j).IsEffectiveCartier := by
    rw [(comap_eq_top_iff _ _).mpr (by rw [A.boundary, Scheme.Hom.preimage_opensRange])]
    exact isEffectiveCartier_top X
  have hfg (U : A.space.Xbar.affineOpens) : (I.ideal U).FG := by
    simpa only [I, ideal_mul, Pi.mul_apply] using
      (A.positive.fg_ideal U).mul (A.negative.fg_ideal U)
  let e := A.space.blowupHom I hI hfg
  let g := A.toCorrespondenceCompactification.refineSpaceHom e
  have hg : Compactification.strict f g.space := by
    simpa only [g, CorrespondenceCompactification.refineSpaceHom_space] using
      Compactification.strict_blowupHom A.space I hI hfg
  refine ⟨_, g, hg, ?_⟩
  have h := I.isEffectiveCartier_comap_blowupToBase
  rw [comap_mul] at h
  simpa only [refine_positive, refine_negative, g,
    CorrespondenceCompactification.refineSpaceHom_space, e, Compactification.blowupHom_hom_h]
    using And.intro h.of_mul_left h.of_mul_right

private theorem exists_refine_cartierSource (A : DynamicalCompactification p)
    (hp : A.positive.IsEffectiveCartier) (hn : A.negative.IsEffectiveCartier) :
    ∃ (D : CorrespondenceCompactification p) (g : D.Hom A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary := by
  have := locallyOfFinitePresentation_subschemeι_of_isEffectiveCartier hp
  have := locallyOfFinitePresentation_subschemeι_of_isEffectiveCartier hn
  let P := A.positive.comap A.fst * A.negative.comap A.snd
  let Q := A.positive.comap A.snd * A.negative.comap A.fst
  let J := P * Q
  have hJ : J.support = P.support := by
    simp only [J, P, Q, support_mul]
    exact sup_eq_left.mpr (sup_le (A.expanded.trans le_sup_left) (A.contracted.trans le_sup_right))
  have hJj : (J.comap A.j).IsEffectiveCartier := by
    rw [(comap_eq_top_iff _ _).mpr (by rw [hJ, A.source_boundary, Scheme.Hom.preimage_opensRange])]
    exact isEffectiveCartier_top C
  have hfg (U : A.ambient.affineOpens) : (J.ideal U).FG := by
    have hP : (P.ideal U).FG := by
      simpa only [P, ideal_mul, Pi.mul_apply] using
        ((A.positive.comap A.fst).fg_ideal U).mul ((A.negative.comap A.snd).fg_ideal U)
    have hQ : (Q.ideal U).FG := by
      simpa only [Q, ideal_mul, Pi.mul_apply] using
        ((A.positive.comap A.snd).fg_ideal U).mul ((A.negative.comap A.fst).fg_ideal U)
    simpa only [J, ideal_mul, Pi.mul_apply] using hP.mul hQ
  let e := A.source.blowupHom J hJj hfg
  let g := A.toCorrespondenceCompactification.refineSourceHom e
    (Compactification.strict_blowupHom ..)
  have he : g.space = 𝟙 A.space := CorrespondenceCompactification.refineSourceHom_space ..
  have hg : Compactification.strict f g.space :=
    he.symm ▸ (Compactification.strict f).id_mem A.space
  refine ⟨_, g, hg, ?_⟩
  have h := J.isEffectiveCartier_comap_blowupToBase
  rw [hasCartierBoundary_iff]
  dsimp only [refine]
  rw [g.comap_fst, g.comap_snd, g.comap_fst, g.comap_snd, he]
  simp only [ObjectProperty.FullSubcategory.id_hom, Factorisation.id_h]
  simp only [J, P, Q, comap_mul] at h
  refine ⟨(congrArg IsEffectiveCartier (comap_id A.positive)).mpr hp,
    (congrArg IsEffectiveCartier (comap_id A.negative)).mpr hn, ?_⟩
  simpa only [g, CorrespondenceCompactification.refineSourceHom_source_h, e,
    Compactification.blowupHom_hom_h] using And.intro h.of_mul_left.of_mul_left
      (And.intro h.of_mul_right.of_mul_left
        (And.intro h.of_mul_right.of_mul_right h.of_mul_left.of_mul_right))

/-- Two boundary blowups give a strict refinement with Cartier boundary ideals on the space
and Cartier inverse images under both projections. Each boundary need only have locally
finitely presented closed inclusion. -/
theorem exists_cartierRefinement (A : DynamicalCompactification p)
    [LocallyOfFinitePresentation A.positive.subschemeι]
    [LocallyOfFinitePresentation A.negative.subschemeι] :
    ∃ (B : CorrespondenceCompactification p) (g : B.Hom A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary := by
  obtain ⟨B, g, hg, hp, hn⟩ := A.exists_refine_cartierSpace
  obtain ⟨D, k, hk, hD⟩ := (A.refine g hg).exists_refine_cartierSource hp hn
  have hkg : Compactification.strict f (k.comp g).space := by
    simpa only [CorrespondenceCompactification.Hom.comp_space] using
      (Compactification.strict f).comp_mem _ _ hk hg
  refine ⟨D, k.comp g, hkg, ?_⟩
  rw [← A.refine_refine g hg k hk]
  exact hD

/-- Over a locally noetherian base, every dynamical compactification has a strict Cartier
refinement. -/
theorem exists_cartierRefinement_of_isLocallyNoetherian
    [IsLocallyNoetherian S] (A : DynamicalCompactification p) :
    ∃ (B : CorrespondenceCompactification p) (g : B.Hom A.toCorrespondenceCompactification)
      (hg : Compactification.strict f g.space), (A.refine g hg).HasCartierBoundary := by
  have : IsLocallyNoetherian A.space.Xbar := LocallyOfFiniteType.isLocallyNoetherian A.space.p
  exact A.exists_cartierRefinement

end Cartier

end DynamicalCompactification

end TauCeti
