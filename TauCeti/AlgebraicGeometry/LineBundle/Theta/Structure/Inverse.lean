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
multiplication by `c s (-s)`, by the symmetry `c (-s) t = c s (-t)` of the characters
(`TauCeti.AlgebraicGeometry.IsThetaStructure.apply_neg_left_eq_apply_neg_right`). Hence
`w - c s (-s)` vanishes on the nonvanishing loci of the coordinates, which cover the group scheme,
and it is zero because the group scheme is reduced.

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_apply_eq_smul`: `Φ (Φ' σ) = c s (-s) • σ`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_smul_apply_apply_eq`: lifts of opposite
  translations are inverse up to a scalar, `c s s • Φ (Φ' σ) = σ`.

## Provenance

The theta law follows `New.Variety.IsThetaStructure` in `src/Lib/Shimura/ThetaGroup.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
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

/-- **Lifts of opposite translations compose to a scalar.** On a reduced group scheme, let `Φ`
and `Φ'` be lifts of the translations by `z s` and `z (-s)` that act on the coordinates of a theta
structure as in its theta law. Then `Φ (Φ' σ) = c s (-s) • σ` for all sections `σ`. -/
theorem apply_apply_eq_smul [IsReduced G.left] (h : IsThetaStructure Lg z L X c) {s : H}
    {Φ Φ' : Γ(L.obj, ⊤) →ₗ[R] Γ(L.obj, ⊤)}
    (hΦ : (leftTranslation (z (.ofAdd s))).hom.left.IsSectionLift L.obj L.obj Φ)
    (hΦX : ∀ t, Φ (X t) = c s t • X (s + t))
    (hΦ' : (leftTranslation (z (.ofAdd (-s)))).hom.left.IsSectionLift L.obj L.obj Φ')
    (hΦ'X : ∀ t, Φ' (X t) = c (-s) t • X (-s + t)) (σ : Γ(L.obj, ⊤)) :
    Φ (Φ' σ) = c s (-s) • σ := by
  -- `Φ ∘ Φ'` lifts the identity, so it is multiplication by a unit `w`; on the coordinates it is
  -- multiplication by `κ = c s (-s)`, so `w = κ` on the nonvanishing loci, which cover `G`.
  -- The translations by `z s` and `z (-s)` compose to the translation by `z 0 = 1`.
  have hcomp : (leftTranslation (z (.ofAdd s))).hom.left ≫
      (leftTranslation (z (.ofAdd (-s)))).hom.left = 𝟙 G.left := by
    rw [← Over.comp_left, leftTranslation_hom_comp_leftTranslation_hom, ← map_mul, ← ofAdd_add,
      neg_add_cancel, ofAdd_zero, map_one, leftTranslation_one_hom, Over.id_left]
  have hid : Scheme.Hom.IsSectionLift (𝟙 G.left) L.obj L.obj (Φ ∘ Φ') := hcomp ▸ hΦ'.comp hΦ
  obtain ⟨w, hw⟩ := (Scheme.Hom.isSectionLift_id L.obj).exists_units_eq_smul hid
  set κ := c s (-s)
  -- the scalar of `Φ ∘ Φ'` on `X t` is `c (-s) t * c s (-s + t) = c s (-t) * κ * c s t = κ`
  have hκ (t : H) : c (-s) t * c s (-s + t) = κ := by
    rw [h.apply_neg_left_eq_apply_neg_right, AddChar.map_add_eq_mul, mul_left_comm,
      ← AddChar.map_add_eq_mul (c s) (-t) t, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]
  have hX (t : H) : Φ (Φ' (X t)) = κ • X t := by
    rw [hΦ'X, map_smul, hΦX, smul_smul, add_neg_cancel_left, hκ]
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
  rw [Scheme.Modules.base_smul_globalSections, ← hwκ]
  exact hw σ

/-- **Lifts of opposite translations are inverse up to a scalar.** In the setting of
`apply_apply_eq_smul`, `c s s • Φ (Φ' σ) = σ` for all sections `σ`. This is the hypothesis on lifts
of opposite translations in
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`.
-/
theorem exists_smul_apply_apply_eq [IsReduced G.left] (h : IsThetaStructure Lg z L X c) {s : H}
    {Φ Φ' : Γ(L.obj, ⊤) →ₗ[R] Γ(L.obj, ⊤)}
    (hΦ : (leftTranslation (z (.ofAdd s))).hom.left.IsSectionLift L.obj L.obj Φ)
    (hΦX : ∀ t, Φ (X t) = c s t • X (s + t))
    (hΦ' : (leftTranslation (z (.ofAdd (-s)))).hom.left.IsSectionLift L.obj L.obj Φ')
    (hΦ'X : ∀ t, Φ' (X t) = c (-s) t • X (-s + t)) :
    ∃ u : R, ∀ σ, u • Φ (Φ' σ) = σ :=
  ⟨c s s, fun σ ↦ by
    rw [h.apply_apply_eq_smul hΦ hΦX hΦ' hΦ'X, smul_smul, ← AddChar.map_add_eq_mul,
      add_neg_cancel, AddChar.map_zero_eq_one, one_smul]⟩

end TauCeti.AlgebraicGeometry.IsThetaStructure
