/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Ideal sheaves of residue-field points

The scheme-theoretic image of a residue-field point is its reduced closure. For a closed point
this gives the ideal of a reduced point, and its pullback along a closed subscheme containing
the point is the corresponding residue-field ideal on that subscheme. At a closed point, the
order of an ideal sheaf is at least `n` exactly when the ideal lies in the `n`th power of the
point ideal.

Adapted from [QPainleve, IdealSheaf/ResidueField](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/ResidueField.lean)
and [QPainleve, IdealSheaf/PointOrder](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/PointOrder.lean)
(Apache-2.0).
-/

public section

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.Scheme

universe u

variable {X Y : Scheme.{u}}

/-- The residue-field morphism cuts out the reduced closure of its point. -/
theorem ker_fromSpecResidueField_eq_vanishingIdeal (p : X) :
    (X.fromSpecResidueField p).ker =
      IdealSheafData.vanishingIdeal ⟨closure {p}, isClosed_closure⟩ := by
  rw [Hom.ker_eq_vanishingIdeal_closure_range, range_fromSpecResidueField]
  exact congrArg _ (Closeds.ext (by rw [Closeds.coe_closure, Closeds.coe_mk]))

/-- The support of the residue-field ideal of a closed point is its singleton. -/
theorem support_ker_fromSpecResidueField_of_isClosed {p : X} (hp : IsClosed ({p} : Set X)) :
    ((X.fromSpecResidueField p).ker.support : Set X) = {p} := by
  rw [ker_fromSpecResidueField_eq_vanishingIdeal, IdealSheafData.coe_support_vanishingIdeal,
    Closeds.coe_mk, hp.closure_eq]

/-- Pulling a point ideal back along a morphism missing the closed point gives the unit ideal,
and conversely. -/
theorem Hom.comap_ker_fromSpecResidueField_eq_top_iff (i : Y ⟶ X) {p : X}
    (hp : IsClosed ({p} : Set X)) :
    (X.fromSpecResidueField p).ker.comap i = ⊤ ↔ p ∉ Set.range i := by
  rw [← IdealSheafData.support_eq_bot_iff, ← Closeds.coe_eq_empty,
    IdealSheafData.support_comap, Closeds.coe_preimage,
    support_ker_fromSpecResidueField_of_isClosed hp, Set.preimage_singleton_eq_empty]

/-- Pullback along a closed immersion containing a point recovers its residue-field ideal on the
source. The point may be nonclosed. -/
@[simp]
theorem Hom.comap_ker_fromSpecResidueField_apply (i : Y ⟶ X) [IsClosedImmersion i] (p : Y) :
    (X.fromSpecResidueField (i p)).ker.comap i = (Y.fromSpecResidueField p).ker := by
  rw [← Hom.ker_comp_of_isIso (Spec.map (i.residueFieldMap p)),
    i.SpecMap_residueFieldMap_fromSpecResidueField, Hom.comap_ker_comp_of_isClosedImmersion]

/-- At a point, the stalk of the ideal of its reduced closure is the maximal ideal. -/
theorem stalkIdeal_ker_fromSpecResidueField (p : X) :
    (X.fromSpecResidueField p).ker.stalkIdeal p = IsLocalRing.maximalIdeal _ := by
  obtain ⟨U, hU, hp, _⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top p)
  rw [ker_fromSpecResidueField_eq_vanishingIdeal, IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ p hp,
    IdealSheafData.map_ideal_vanishingIdeal_closure_singleton_of_specializes hp specializes_rfl,
    TopCat.Presheaf.stalkSpecializes_refl, CommRingCat.hom_id, Ideal.comap_id]

/-- At a closed point `p`, an ideal sheaf has order at least `n` exactly when it is contained in
the `n`th power of the ideal of the reduced point. -/
theorem IdealSheafData.natCast_le_stalkOrder_iff_le_pow_ker_fromSpecResidueField
    (J : X.IdealSheafData) {p : X} (hp : IsClosed ({p} : Set X)) (n : ℕ) :
    (n : ℕ∞) ≤ J.stalkOrder p ↔ J ≤ (X.fromSpecResidueField p).ker ^ n := by
  rw [IdealSheafData.natCast_le_stalkOrder_iff, IdealSheafData.le_iff_forall_stalkIdeal_le]
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · rw [IdealSheafData.stalkIdeal_pow]
    by_cases hx : x = p
    · subst hx
      rwa [stalkIdeal_ker_fromSpecResidueField]
    · rw [(X.fromSpecResidueField p).ker.stalkIdeal_eq_top_of_notMem_support (by
        rwa [← SetLike.mem_coe, support_ker_fromSpecResidueField_of_isClosed hp]), Ideal.top_pow]
      exact le_top
  · simpa only [IdealSheafData.stalkIdeal_pow, stalkIdeal_ker_fromSpecResidueField] using h p

end AlgebraicGeometry.Scheme
