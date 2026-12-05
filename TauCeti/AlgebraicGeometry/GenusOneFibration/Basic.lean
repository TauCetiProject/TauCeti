/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.MarkedModel.BaseChange
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.AlgebraicGeometry.Curves.Smooth
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Localization
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular

/-!
# Genus-one fibrations

Let `k` be a field and `B` a smooth proper geometrically integral curve over `k`, with function
field `K = K(B)`. A genus-one fibration over `B` (`TauCeti.GenusOneFibration k B C`) is a proper
flat morphism `f : S ⟶ B` from a smooth proper geometrically integral surface over `k`, whose
generic fibre is identified with a given scheme `C` over `K`, such that `C` is a regular,
geometrically integral curve with `H⁰(C, 𝒪_C) = K` and `dim_K H¹(C, 𝒪_C) = 1`. The generic-fibre
conditions are stated with sheaf cohomology of the structure sheaf; regularity of `C` is not
smoothness, since `K` is an imperfect field in positive characteristic.

A genus-one fibration extends a marked model (`TauCeti.MarkedModel`) of `C` over `B`, so the
marking is part of the data. Its derived structure:

* `TauCeti.GenusOneFibration.isCurveOver_base`: the base is a curve over `k`;
* `TauCeti.GenusOneFibration.surjective_toBase`: the fibration is surjective;
* `TauCeti.GenusOneFibration.isProper_generic`: the generic curve is proper over `K`;
* `TauCeti.GenusOneFibration.isDiscreteValuationRing_stalk`: the local ring of the base at any
  point other than the generic point, in particular at every closed point, is a discrete valuation
  ring;
* `TauCeti.GenusOneFibration.isProper_localizeToModel`: the localization `F.localizeToModel b` at
  such a point `b` (`TauCeti.MarkedModel.localizeToModel`) is a proper `TauCeti.Model` of `C` over
  `𝒪_{B,b}`, with the given generic-fibre identification;
* `TauCeti.GenusOneFibration.genus_eq_one`, `TauCeti.GenusOneFibration.eulerCharBelow_eq_zero`:
  the generic curve has genus one and `χ(𝒪_C) = 0`.

The fibration is elliptic (`TauCeti.GenusOneFibration.IsElliptic`) when the generic fibre of `f`
is smooth over `K`, equivalently when `C` is (`TauCeti.GenusOneFibration.isElliptic_iff`), and
quasielliptic (`TauCeti.GenusOneFibration.IsQuasielliptic`) otherwise. It is relatively minimal
(`TauCeti.GenusOneFibration.IsRelativelyMinimal`) when no exceptional curve of the first kind on
`S` lies in a fibre of `f`. No such curve lies in the generic fibre
(`TauCeti.GenusOneFibration.ne_genericPoint_of_isExceptionalCurveOfFirstKind`), so relative
minimality follows from the absence of exceptional curves of the first kind in the closed fibres of
the localizations at the points of `B` other than its generic point
(`TauCeti.GenusOneFibration.isRelativelyMinimal_of_forall_ne_genericPoint`).

## References

* S. Schröer, *There is no Enriques surface over the integers*, Ann. of Math. 197 (2023), §3;
  [arXiv:2004.07025v3](https://arxiv.org/abs/2004.07025v3), p. 9.
* E. Bombieri, D. Mumford, *Enriques' classification of surfaces in char. p, II*, in *Complex
  Analysis and Algebraic Geometry*, Cambridge University Press, 1977, §1.
-/

public section

noncomputable section

open CategoryTheory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti

universe u

/-- A **genus-one fibration** over a smooth proper geometrically integral curve `B` over a field
`k`, with generic fibre identified with a scheme `C` over the function field `K = K(B)`.

It is a marked model `f : S ⟶ B` of `C` (so `f` is flat and of finite presentation and `C` is
its generic fibre) such that
* `f` is proper;
* `S` is smooth of relative dimension two, and geometrically integral, over `k`;
* `B` is smooth of relative dimension one, proper and geometrically integral over `k`;
* the generic curve `C` is regular and geometrically integral over `K`, its global functions are
  exactly `K`, and `H¹(C, 𝒪_C)` is one-dimensional over `K`.

The total space `S` is then proper over `k` (`TauCeti.GenusOneFibration.isProper_total`). -/
structure GenusOneFibration (k : Type u) [Field k] (B : Scheme.{u}) [B.Over (Spec (.of k))]
    [IsIntegral B] (C : Scheme.{u}) [C.Over (Spec (.of B.functionField))]
    extends MarkedModel B C (C ↘ Spec (.of B.functionField)) where
  /-- The structure morphism is proper. -/
  isProper_toBase : IsProper toBase
  /-- The total space is smooth of relative dimension two over `k`. -/
  smoothOfRelativeDimension_total : SmoothOfRelativeDimension 2 (toBase ≫ (B ↘ Spec (.of k)))
  /-- The total space is geometrically integral over `k`. -/
  geometricallyIntegral_total : GeometricallyIntegral (toBase ≫ (B ↘ Spec (.of k)))
  /-- The base is smooth of relative dimension one over `k`. -/
  smoothOfRelativeDimension_base : SmoothOfRelativeDimension 1 (B ↘ Spec (.of k))
  /-- The base is proper over `k`. -/
  isProper_base : IsProper (B ↘ Spec (.of k))
  /-- The base is geometrically integral over `k`. -/
  geometricallyIntegral_base : GeometricallyIntegral (B ↘ Spec (.of k))
  /-- The generic curve is regular. -/
  isRegular_generic : IsRegular C
  /-- The generic curve is geometrically integral over the function field of the base. -/
  geometricallyIntegral_generic : GeometricallyIntegral (C ↘ Spec (.of B.functionField))
  /-- The global functions on the generic curve are exactly the constants `K`. -/
  bijective_baseRingToGlobalSections :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections B.functionField C)
  /-- The first cohomology of the structure sheaf of the generic curve is one-dimensional over
  `K`. -/
  finrank_cohomology_one :
    Module.finrank B.functionField
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) = 1

namespace GenusOneFibration

variable {k : Type u} [Field k] {B : Scheme.{u}} [B.Over (Spec (.of k))] [IsIntegral B]
  {C : Scheme.{u}} [C.Over (Spec (.of B.functionField))]

attribute [instance] isProper_toBase

variable (F : GenusOneFibration k B C)

/-! ### The total space and the base -/

/-- The total space of a genus-one fibration is proper over `k`. -/
instance isProper_total : IsProper (F.toBase ≫ (B ↘ Spec (.of k))) :=
  have := F.isProper_base
  inferInstance

/-- The total space of a genus-one fibration is integral. -/
theorem isIntegral_total : IsIntegral F.total :=
  have := F.geometricallyIntegral_total
  GeometricallyIntegral.isIntegral_of_subsingleton (F.toBase ≫ (B ↘ Spec (.of k)))

include F in
/-- The base of a genus-one fibration is a curve over `k`. -/
theorem isCurveOver_base : B.IsCurveOver k :=
  have := F.smoothOfRelativeDimension_base
  have := F.isProper_base
  Scheme.IsCurveOver.of_smooth k B

include F in
/-- The local ring of the base of a genus-one fibration at a point other than the generic point
(for instance at a closed point) is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk {b : B} (hb : b ≠ genericPoint B) :
    IsDiscreteValuationRing (B.presheaf.stalk b) :=
  have := F.isCurveOver_base
  have := F.smoothOfRelativeDimension_base
  have := SmoothOfRelativeDimension.smooth 1 (B ↘ Spec (.of k))
  isDiscreteValuationRing_stalk_of_smooth k ⟨b, (Scheme.coheight_eq_one_iff_ne_genericPoint
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := B) k).le).mpr hb⟩

/-! ### The generic curve -/

include F in
/-- The generic curve of a genus-one fibration is integral. -/
theorem isIntegral_generic : IsIntegral C :=
  have := F.geometricallyIntegral_generic
  GeometricallyIntegral.isIntegral_of_subsingleton (C ↘ Spec (.of B.functionField))

include F in
/-- The generic curve of a genus-one fibration is proper over the function field of the base. -/
theorem isProper_generic : IsProper (C ↘ Spec (.of B.functionField)) :=
  MorphismProperty.of_isPullback (P := @IsProper) F.isPullback F.isProper_toBase

/-- The structure morphism of a genus-one fibration is surjective. -/
instance surjective_toBase : Surjective F.toBase := by
  -- The range contains the generic point of the base, since the generic curve is nonempty, and
  -- it is closed, since the fibration is proper.
  have := F.isIntegral_generic
  obtain ⟨c⟩ : Nonempty C := inferInstance
  have hη : F.toBase (F.genericι c) = genericPoint B := by
    rw [← Scheme.Hom.comp_apply, F.genericι_toBase, Scheme.Hom.comp_apply,
      Subsingleton.elim ((C ↘ Spec (.of B.functionField)) c) (IsLocalRing.closedPoint _),
      Scheme.fromSpecStalk_closedPoint]
  have : IsDominant F.toBase := ⟨Dense.mono (Set.singleton_subset_iff.mpr ⟨_, hη⟩)
    (dense_iff_closure_eq.mpr (genericPoint_spec B).def)⟩
  exact surjective_of_isDominant_of_isClosed_range _ F.toBase.isClosedMap.isClosed_range

/-! ### Localization at a point of the base -/

/-- The localization `F.localizeToModel b` of a genus-one fibration at a point `b` of the base
whose local ring is a discrete valuation ring (by `isDiscreteValuationRing_stalk`, any point
other than the generic point) is a proper model of the generic curve over `𝒪_{B,b}`. -/
instance isProper_localizeToModel (b : B) [IsDiscreteValuationRing (B.presheaf.stalk b)] :
    (F.localizeToModel b).IsProper :=
  (F.isProper_localizeToModel_iff b).mpr ((F.isProper_localize_iff b).mpr inferInstance)

/-! ### Cohomology of the generic curve -/

include F in
/-- The first cohomology of the structure sheaf of the generic curve is finite-dimensional. -/
theorem finiteDimensional_cohomology_one :
    FiniteDimensional B.functionField
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C).obj 1) :=
  .of_finrank_pos (by rw [F.finrank_cohomology_one]; exact Nat.one_pos)

include F in
/-- The generic curve of a genus-one fibration has genus one. -/
theorem genus_eq_one :
    have := F.finiteDimensional_cohomology_one
    C.genus B.functionField = 1 := by
  intro _
  rw [Scheme.genus_def]
  exact F.finrank_cohomology_one

include F in
/-- The generic curve of a genus-one fibration has `χ(𝒪_C) = 0`. -/
theorem eulerCharBelow_eq_zero :
    Scheme.Modules.eulerCharBelow B.functionField C (InvertibleSheaf.trivial C).obj 2 = 0 := by
  have := F.finiteDimensional_cohomology_one
  have := F.isIntegral_generic
  rw [eulerCharBelow_trivial_eq_one_sub_genus_of_surjective _
    F.bijective_baseRingToGlobalSections.surjective, F.genus_eq_one]
  norm_num

/-! ### Elliptic and quasielliptic fibrations -/

/-- A genus-one fibration is **elliptic** when the generic fibre of its structure morphism is
smooth over the function field of the base. -/
def IsElliptic : Prop :=
  Smooth (pullback.snd F.toBase (B.fromSpecStalk (genericPoint B)))

/-- A genus-one fibration is elliptic exactly when its generic curve is smooth over the function
field of the base. -/
theorem isElliptic_iff : F.IsElliptic ↔ Smooth (C ↘ Spec (.of B.functionField)) := by
  rw [IsElliptic, ← F.genericFiberIso_hom_toK]
  constructor
  · intro h
    rw [← Iso.inv_hom_id_assoc F.genericFiberIso (C ↘ Spec (.of B.functionField))]
    infer_instance
  · intro h
    infer_instance

/-- A genus-one fibration is **quasielliptic** when it is not elliptic, that is, when its generic
curve is regular but not smooth. -/
def IsQuasielliptic : Prop :=
  ¬ F.IsElliptic

/-- A genus-one fibration is quasielliptic exactly when its generic curve is not smooth over the
function field of the base. -/
theorem isQuasielliptic_iff :
    F.IsQuasielliptic ↔ ¬ Smooth (C ↘ Spec (.of B.functionField)) :=
  F.isElliptic_iff.not

/-! ### Relative minimality -/

/-- A genus-one fibration is **relatively minimal** when no exceptional curve of the first kind on
its total space is vertical, that is, contained in a fibre of the structure morphism. -/
def IsRelativelyMinimal : Prop :=
  ∀ E : F.total.IdealSheafData, E.IsExceptionalCurveOfFirstKind →
    ∀ b : B, ¬ (E.support : Set F.total) ⊆ F.toBase ⁻¹' {b}

/-- An exceptional curve of the first kind on the total space of a genus-one fibration does not lie
in the generic fibre: if it lies in the fibre over `b`, then `b` is not the generic point of the
base. -/
theorem ne_genericPoint_of_isExceptionalCurveOfFirstKind {E : F.total.IdealSheafData}
    (hE : E.IsExceptionalCurveOfFirstKind) {b : B}
    (hb : (E.support : Set F.total) ⊆ F.toBase ⁻¹' {b}) : b ≠ genericPoint B := by
  rintro rfl
  obtain ⟨κ, _, e, -⟩ := hE.exists_iso
  obtain ⟨p⟩ : Nonempty (projectiveLine κ) := inferInstance
  have hx : E.subschemeι (e.hom p) ∈ (E.support : Set F.total) := by
    rw [← E.range_subschemeι]
    exact ⟨_, rfl⟩
  have himage : F.toBase '' (E.support : Set F.total) = {genericPoint B} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, hx, hb hx⟩, fun _ ⟨_, hy, hyb⟩ ↦ hyb ▸ hb hy⟩
  have hclosed : IsClosed ({genericPoint B} : Set B) :=
    himage ▸ F.toBase.isClosedMap _ E.support.isClosed
  have := F.isCurveOver_base
  obtain ⟨b₁, b₂, hb₁₂⟩ := (Scheme.IsCurveOver.nontrivial (X := B) k).exists_pair_ne
  have hall (b' : B) : b' = genericPoint B := (genericPoint_specializes b').mem_closed hclosed rfl
  exact hb₁₂ ((hall b₁).trans (hall b₂).symm)

/-- **Relative minimality is detected after localization.** If, for every point `b` of the base
other than the generic point, no exceptional curve of the first kind on the localized total space
`S ×_B Spec 𝒪_{B,b}` lies in its closed fibre, then the genus-one fibration is relatively
minimal. -/
theorem isRelativelyMinimal_of_forall_ne_genericPoint
    (h : ∀ b : B, b ≠ genericPoint B →
      ∀ E : (pullback F.toBase (B.fromSpecStalk b)).IdealSheafData,
        E.IsExceptionalCurveOfFirstKind →
          ¬ (E.support : Set _) ⊆
            pullback.snd F.toBase (B.fromSpecStalk b) ⁻¹' {IsLocalRing.closedPoint _}) :
    F.IsRelativelyMinimal := by
  intro E hE b hb
  refine h b (F.ne_genericPoint_of_isExceptionalCurveOfFirstKind hE hb) _
    (hE.comap_pullback_fst_fromSpecStalk F.toBase fun x hx ↦ (hb hx) ▸ specializes_rfl) ?_
  intro y hy
  rw [Scheme.IdealSheafData.support_comap] at hy
  have hfy : F.toBase (pullback.fst F.toBase (B.fromSpecStalk b) y) = b := hb hy
  refine (B.fromSpecStalk b).isEmbedding.injective ?_
  rw [Scheme.fromSpecStalk_closedPoint, ← Scheme.Hom.comp_apply, ← pullback.condition,
    Scheme.Hom.comp_apply]
  exact hfy

end GenusOneFibration

end TauCeti
