/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Blowup
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.RegularLocus
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Normalized blowups of models of curves

Let `R` be a discrete valuation ring with fraction field `K`, and let `M` be a model over `R` of a
smooth curve `C` over `K`, with total space `X`. For a point `x` of the special fibre, typically a
closed point, the **normalized blowup** of `M` in `x` blows up `X` along the closure of `x`, with
its reduced structure, and then normalizes the result in the generic fibre. It is again a model of
`C`, proper when `M` is, its total space is normal with finitely many singular points, and when `X`
is normal the normalized blowup changes nothing away from the closure of `x`.

These are the steps of Lipman's resolution of the singularities of a normal model: starting from a
normal proper model, repeatedly take normalized blowups in its finitely many singular points until
the total space is regular. Over an arbitrary, possibly non-excellent, discrete valuation ring each
step is a model because the generic fibre is smooth
(`TauCeti.Model.isFinite_fromNormalization_genericι`).

Normalizing does nothing over a normal open of `X`
(`TauCeti.Model.le_isoLocus_fromNormalization_genericι`), so when `X` is normal the normalized
blowup is the blowup away from the closure of `x`.

## Main definitions

* `TauCeti.Model.normalizedBlowup M x hx`: the normalized blowup of `M` in a point `x` of the
  special fibre, as a model of `C`.
* `TauCeti.Model.normalizedBlowupHom M x hx`: the normalized blowup morphism, as a morphism of
  models.
* `TauCeti.Model.IsNormalizedBlowupSequence f`: the morphism of models `f` is a composite of
  finitely many normalized blowups in closed points of special fibres.

## Main results

* `TauCeti.Model.isProper_normalizedBlowup`, `TauCeti.Model.isNormalScheme_normalizedBlowup` and
  `TauCeti.Model.finite_compl_regularLocus_normalizedBlowup`: a normalized blowup of a proper model
  is a proper normal model with finitely many singular points.
* `TauCeti.Model.centre_normalizedBlowupHom_subset`: a normalized blowup of a normal model in `x`
  is an isomorphism away from the closure of `x`.
* `TauCeti.Model.IsNormalizedBlowupSequence.trans`,
  `TauCeti.Model.IsNormalizedBlowupSequence.isProper` and
  `TauCeti.Model.IsNormalizedBlowupSequence.isNormalScheme_total`: sequences of normalized
  blowups compose, and lead from a proper, respectively normal, model to proper, respectively
  normal, models.

## References

* The Stacks Project, Section 54.14 (resolution of two-dimensional schemes by normalized
  blowups, Theorem 0BGP) and Lemma 55.8.3 (0C2U).
* J. Lipman, *Desingularization of two-dimensional schemes*, Ann. of Math. (2) 107 (1978),
  151–207.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, Section 8.3
  (desingularization of arithmetic surfaces).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry IsLocalRing

namespace TauCeti

universe u

namespace Model

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable {C : Scheme.{u}} {toK : C ⟶ Spec (.of K)}
variable (M : Model R K C toK)

section NormalizedBlowup

variable {x : M.total}

/-- The closure of a point of the special fibre of a model does not meet the generic fibre: it is
the support of the ideal sheaf of the centre of the normalized blowup in that point. -/
lemma disjoint_range_genericι_support_vanishingIdeal (hx : M.toBase x = closedPoint R) :
    Disjoint (Set.range M.genericι)
      ((Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).support :
        Set M.total) := by
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
    M.range_genericι_eq_setOf_base_ne_closedPoint]
  -- The special fibre is closed and contains `x`, hence the closure of `x`.
  have hcl : closure {x} ⊆ M.toBase ⁻¹' {closedPoint R} :=
    closure_minimal (Set.singleton_subset_iff.mpr hx)
      ((isClosed_singleton_closedPoint R).preimage M.toBase.continuous)
  exact Set.disjoint_left.mpr fun y hy hyx ↦ hy (hcl hyx)

variable [SmoothOfRelativeDimension 1 toK]

/-- **The normalized blowup of a model in a point of its special fibre.** For a point `x` of the
special fibre of a model `M` of a smooth curve, blow up the total space along the closure of `x`,
with its reduced structure, and normalize the result in the generic fibre. -/
abbrev normalizedBlowup (x : M.total) (hx : M.toBase x = closedPoint R) : Model R K C toK :=
  (M.blowup (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩)
    (M.disjoint_range_genericι_support_vanishingIdeal hx)).normalization

/-- **The normalized blowup morphism.** The normalization morphism followed by the blowup
morphism, as a morphism of models from the normalized blowup of `M` to `M`. -/
def normalizedBlowupHom (x : M.total) (hx : M.toBase x = closedPoint R) :
    M.normalizedBlowup x hx ⟶ M :=
  normalizationHom _ ≫ blowupHom _ _ _

/-- The normalized blowup morphism of models is the normalization morphism followed by the
blowup morphism of total spaces. -/
@[simp]
lemma normalizedBlowupHom_hom (hx : M.toBase x = closedPoint R) :
    (M.normalizedBlowupHom x hx).hom =
      (M.blowup (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩)
        (M.disjoint_range_genericι_support_vanishingIdeal hx)).genericι.fromNormalization ≫
        (Scheme.IdealSheafData.vanishingIdeal ⟨closure {x}, isClosed_closure⟩).blowupToBase := by
  simp [normalizedBlowupHom]

/-- The normalized blowup of a proper model is a proper model. -/
instance isProper_normalizedBlowup [M.IsProper] (hx : M.toBase x = closedPoint R) :
    (M.normalizedBlowup x hx).IsProper :=
  isProper_normalization _

/-- The total space of a normalized blowup is normal. -/
instance isNormalScheme_normalizedBlowup (hx : M.toBase x = closedPoint R) :
    IsNormalScheme (M.normalizedBlowup x hx).total := by
  have := SmoothOfRelativeDimension.smooth 1 toK
  exact isNormalScheme_normalization_of_smooth _

/-- The total space of a normalized blowup has only finitely many non-regular points. -/
theorem finite_compl_regularLocus_normalizedBlowup (hx : M.toBase x = closedPoint R) :
    (M.normalizedBlowup x hx).total.regularLocusᶜ.Finite :=
  finite_compl_regularLocus_normalization _

/-- **A normalized blowup of a normal model changes nothing away from its centre.** If the total
space of `M` is normal, the normalized blowup of `M` in a point `x` of the special fibre is an
isomorphism over the complement of the closure of `x`; for a closed point `x`, over the complement
of `x`. -/
theorem centre_normalizedBlowupHom_subset [IsNormalScheme M.total]
    (hx : M.toBase x = closedPoint R) :
    (M.normalizedBlowupHom x hx).hom.centre ⊆ closure {x} := by
  set I := Scheme.IdealSheafData.vanishingIdeal (X := M.total) ⟨closure {x}, isClosed_closure⟩
  set N := M.blowup I (M.disjoint_range_genericι_support_vanishingIdeal hx)
  -- Over the complement `W` of the centre the blowup is an isomorphism, so its preimage in the
  -- blowup is normal and the normalization changes nothing over it.
  let W := I.support.compl
  have : IsNormalScheme (I.blowupToBase ⁻¹ᵁ W) := .of_isOpenImmersion (I.blowupToBase ∣_ W)
  have h := (Scheme.Hom.le_isoLocus_iff _).mp
    (N.le_isoLocus_fromNormalization_genericι (I.blowupToBase ⁻¹ᵁ W))
  have hW : IsIso ((M.normalizedBlowupHom x hx).hom ∣_ W) := by
    rw [normalizedBlowupHom_hom, morphismRestrict_comp]
    exact IsIso.comp_isIso' h I.isIso_blowupToBase_restrict_compl_support
  have h := (Scheme.Hom.disjoint_centre_iff _).mpr hW
  rwa [TopologicalSpace.Closeds.coe_compl, Scheme.IdealSheafData.coe_support_vanishingIdeal,
    TopologicalSpace.Closeds.coe_mk, Set.disjoint_compl_left_iff_subset] at h

end NormalizedBlowup

section Sequence

variable [SmoothOfRelativeDimension 1 toK] {M}

/-- **Sequences of normalized blowups.** A morphism of models `f : N ⟶ M` is a sequence of
normalized blowups if it is a composite of finitely many normalized blowups, each in a closed point
of the special fibre of the model reached so far: either `f` is the identity of `M`, or it is the
normalized blowup of `N` in such a point followed by a sequence of normalized blowups `N ⟶ M`.
These are the sequences along which Lipman resolves the singularities of a normal model. -/
inductive IsNormalizedBlowupSequence : {N : Model R K C toK} → (N ⟶ M) → Prop
  /-- The identity of `M` is the empty sequence of normalized blowups. -/
  | id : IsNormalizedBlowupSequence (𝟙 M)
  /-- The normalized blowup of `N` in a closed point `x` of its special fibre, followed by a
  sequence of normalized blowups `f : N ⟶ M`. -/
  | comp {N : Model R K C toK} {f : N ⟶ M} (hf : IsNormalizedBlowupSequence f) (x : N.total)
      (hx : N.toBase x = closedPoint R) (hxc : IsClosed {x}) :
      IsNormalizedBlowupSequence (N.normalizedBlowupHom x hx ≫ f)

/-- A single normalized blowup in a closed point of the special fibre is a sequence of normalized
blowups. -/
theorem isNormalizedBlowupSequence_normalizedBlowupHom {x : M.total}
    (hx : M.toBase x = closedPoint R) (hxc : IsClosed {x}) :
    IsNormalizedBlowupSequence (M.normalizedBlowupHom x hx) := by
  simpa using IsNormalizedBlowupSequence.id.comp x hx hxc

namespace IsNormalizedBlowupSequence

/-- **Sequences of normalized blowups compose.** A sequence of normalized blowups `g : P ⟶ N`
followed by a sequence of normalized blowups `f : N ⟶ M` is a sequence of normalized blowups. -/
theorem trans {N P : Model R K C toK} {f : N ⟶ M} (hf : IsNormalizedBlowupSequence f) {g : P ⟶ N}
    (hg : IsNormalizedBlowupSequence g) : IsNormalizedBlowupSequence (g ≫ f) := by
  induction hg with
  | id => simpa using hf
  | comp _ x hx hxc ih => simpa using ih.comp x hx hxc

/-- A sequence of normalized blowups of a proper model leads to a proper model. -/
theorem isProper [M.IsProper] {N : Model R K C toK} {f : N ⟶ M}
    (hf : IsNormalizedBlowupSequence f) : N.IsProper := by
  induction hf with
  | id => infer_instance
  | comp _ x hx _ ih => exact isProper_normalizedBlowup _ hx

/-- A sequence of normalized blowups of a model with normal total space leads to a model with
normal total space. -/
theorem isNormalScheme_total [IsNormalScheme M.total] {N : Model R K C toK} {f : N ⟶ M}
    (hf : IsNormalizedBlowupSequence f) : IsNormalScheme N.total := by
  induction hf with
  | id => infer_instance
  | comp _ x hx _ _ => exact isNormalScheme_normalizedBlowup _ hx

end IsNormalizedBlowupSequence

end Sequence

end Model

end TauCeti
