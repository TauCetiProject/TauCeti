/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Structure
public import Mathlib.AlgebraicGeometry.Properties

/-!
# Lifts of opposite translations of a theta structure

For a theta structure (`TauCeti.AlgebraicGeometry.IsThetaStructure`) on a reduced group scheme over
`R`, let `Φ` and `Φ'` be lifts of the translations by `z s` and by `z (-s)` that act on the
coordinates as in the theta law. Then `Φ ∘ Φ'` is multiplication by the unit `c s (-s)` of `R`, so
`c s s • Φ (Φ' σ) = σ` for every section `σ`. This is the hypothesis on lifts of opposite
translations in Schur orthogonality over a valuation ring
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`).

The composite lifts the identity, so it is multiplication by a unit global function `w`
(`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_units_eq_smul`); on each coordinate it is
multiplication by `c s (-s)`, by the symmetry `c (-s) t = c s (-t)` of the characters. Hence
`w - c s (-s)` vanishes on the nonvanishing loci of the coordinates, which cover the group scheme,
and it is zero because the group scheme is reduced.

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_neg_left`: `c (-s) t = c s (-t)`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_smul_apply_apply_eq`: lifts of opposite
  translations are inverse up to a scalar.

## Provenance

Written for AbelianSchemesWithThetaStructures 6.4 in the ShortGRH roadmap, to apply main's Schur
orthogonality over a valuation ring to the lifts of translations by the dual lattice given by the
theta law. The theta law follows `New.Variety.IsThetaStructure` in `src/Lib/Shimura/ThetaGroup.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean); this statement has no counterpart there.
-/

public section

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.AlgebraicGeometry.IsThetaStructure

open _root_.AlgebraicGeometry

variable {R : Type u} [CommRing R] {G : Over (Spec (.of R))} [GrpObj G] {H : Type*}
  [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
  {z : Multiplicative H →* (𝟙_ (Over (Spec (.of R))) ⟶ G)} {L : InvertibleSheaf G.left}
  {X : H → Γ(L.obj, ⊤)} {c : H → AddChar H R}

/-- The characters of a theta structure satisfy `c (-s) t = c s (-t)`. -/
theorem apply_neg_left (h : IsThetaStructure Lg z L X c) (s t : H) : c (-s) t = c s (-t) := by
  calc c (-s) t = c (-s) (-(-t)) := by rw [neg_neg]
    _ = c (-t) (-s) := h.apply_neg_eq_swap _ _
    _ = c s (-t) := h.apply_neg_eq_swap _ _

/-- **Lifts of opposite translations are inverse up to a scalar.** On a reduced group scheme, let
`Φ` and `Φ'` be lifts of the translations by `z s` and `z (-s)` that act on the coordinates of a
theta structure as in its theta law. Then `u • Φ (Φ' σ) = σ` for one `u : R` and all sections
`σ`. -/
theorem exists_smul_apply_apply_eq [IsReduced G.left] (h : IsThetaStructure Lg z L X c) {s : H}
    {Φ Φ' : Γ(L.obj, ⊤) →ₗ[R] Γ(L.obj, ⊤)}
    (hΦ : (leftTranslation (z (.ofAdd s))).hom.left.IsSectionLift L.obj L.obj Φ)
    (hΦX : ∀ t, Φ (X t) = c s t • X (s + t))
    (hΦ' : (leftTranslation (z (.ofAdd (-s)))).hom.left.IsSectionLift L.obj L.obj Φ')
    (hΦ'X : ∀ t, Φ' (X t) = c (-s) t • X (-s + t)) :
    ∃ u : R, ∀ σ, u • Φ (Φ' σ) = σ := by
  -- `Φ ∘ Φ'` lifts the identity, so it is multiplication by a unit `w`; on the coordinates it is
  -- multiplication by `κ = c s (-s)`, so `w = κ` on the nonvanishing loci, which cover `G`.
  have hid : Scheme.Hom.IsSectionLift (𝟙 G.left) L.obj L.obj (Φ ∘ Φ') := by
    have := hΦ'.comp hΦ
    rwa [← Over.comp_left, leftTranslation_hom_comp_leftTranslation_hom, ← map_mul,
      ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, leftTranslation_one_hom,
      Over.id_left] at this
  obtain ⟨w, hw⟩ := (Scheme.Hom.isSectionLift_id L.obj).exists_units_eq_smul hid
  set κ := c s (-s)
  have hX (t : H) : Φ (Φ' (X t)) = κ • X t := by
    rw [hΦ'X, map_smul, hΦX, smul_smul, h.apply_neg_left, add_neg_cancel_left,
      AddChar.map_add_eq_mul, show c s (-t) * (c s (-s) * c s t) = κ * (c s (-t) * c s t) by ring,
      ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]
  have hwκ : (w : Γ(G.left, ⊤)) = Scheme.Modules.baseRingToGlobalSections R G.left κ := by
    rw [← sub_eq_zero, ← basicOpen_eq_bot_iff, eq_bot_iff]
    set f : Γ(G.left, ⊤) := (w : Γ(G.left, ⊤)) - Scheme.Modules.baseRingToGlobalSections R G.left κ
    have hcover : G.left.basicOpen f = ⨆ t, G.left.basicOpen f ⊓ L.obj.nonvanishingLocus (X t) := by
      rw [← inf_iSup_eq, h.iSup_nonvanishingLocus_eq_top, inf_top_eq]
    rw [hcover]
    refine iSup_le fun t ↦ ?_
    have h0 : f • X t = 0 := by
      rw [sub_smul, ← Scheme.Modules.base_smul_globalSections, ← hX t]
      exact sub_eq_zero.2 (hw (X t)).symm
    rw [← Scheme.Modules.nonvanishingLocus_smul, h0, Scheme.Modules.nonvanishingLocus_zero]
  refine ⟨c s s, fun σ ↦ ?_⟩
  have h1 : Φ (Φ' σ) = κ • σ := by
    rw [Scheme.Modules.base_smul_globalSections, ← hwκ]
    exact hw σ
  rw [h1, smul_smul, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_smul]

end TauCeti.AlgebraicGeometry.IsThetaStructure
