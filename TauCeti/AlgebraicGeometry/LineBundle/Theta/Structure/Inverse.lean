/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Theta.Structure
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Basic
import TauCeti.AlgebraicGeometry.LineBundle.TranslationLift

/-!
# Lifts of opposite translations of a theta structure

For a theta structure (`TauCeti.AlgebraicGeometry.IsThetaStructure`) on a group scheme over `R`,
let `Φ` and `Φ'` be lifts of the translations by `z s` and by `z (-s)` that act on the coordinates
as in the theta law. Then `Φ ∘ Φ'` is multiplication by the unit `c s (-s)` of `R`, so some
`u : R` satisfies `u • Φ (Φ' σ) = σ` for every section `σ`. This is the hypothesis on lifts of
opposite translations in Schur orthogonality over a valuation ring
(`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`).

The composite lifts the identity, so it is multiplication by a unit global function `w`
(`AlgebraicGeometry.Scheme.Hom.IsSectionLift.exists_units_eq_smul`); on each coordinate it is
multiplication by `c s (-s)`, by the symmetry `c (-s) t = c s (-t)` of the characters
(`TauCeti.AlgebraicGeometry.IsThetaStructure.apply_neg_left_eq_apply_neg_right`). Hence
multiplication by `w` and by `c s (-s)` are endomorphisms of the line bundle that agree on the
coordinates. The nonvanishing loci of the coordinates cover the group scheme, so the two
endomorphisms are equal
(`TauCeti.AlgebraicGeometry.hom_ext_of_iSup_nonvanishingLocus_eq_top`).

## Main results

* `TauCeti.AlgebraicGeometry.IsThetaStructure.apply_apply_eq_smul`: `Φ (Φ' σ) = c s (-s) • σ`.
* `TauCeti.AlgebraicGeometry.IsThetaStructure.exists_smul_apply_apply_eq`: lifts of opposite
  translations are inverse up to a scalar: there is `u : R` with `u • Φ (Φ' σ) = σ` for all `σ`.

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

/-- **Lifts of opposite translations compose to a scalar.** Let `Φ` and `Φ'` be lifts of the
translations by `z s` and `z (-s)` that act on the coordinates of a theta structure as in its theta
law. Then `Φ (Φ' σ) = c s (-s) • σ` for all sections `σ`. -/
theorem apply_apply_eq_smul (h : IsThetaStructure Lg z L X c) {s : H}
    {Φ Φ' : Γ(L.obj, ⊤) →ₗ[R] Γ(L.obj, ⊤)}
    (hΦ : (leftTranslation (z (.ofAdd s))).hom.left.IsSectionLift L.obj L.obj Φ)
    (hΦX : ∀ t, Φ (X t) = c s t • X (s + t))
    (hΦ' : (leftTranslation (z (.ofAdd (-s)))).hom.left.IsSectionLift L.obj L.obj Φ')
    (hΦ'X : ∀ t, Φ' (X t) = c (-s) t • X (-s + t)) (σ : Γ(L.obj, ⊤)) :
    Φ (Φ' σ) = c s (-s) • σ := by
  -- `Φ ∘ Φ'` lifts the identity, so it is multiplication by a unit `w`; on the coordinates it is
  -- multiplication by `κ = c s (-s)`, and the coordinates determine endomorphisms of `L`.
  have hid : (leftTranslation (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G)).hom.left.IsSectionLift
      L.obj L.obj (Φ ∘ Φ') := by
    have h1 := hΦ'.leftTranslation_mul hΦ
    rwa [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one] at h1
  obtain ⟨w, hw⟩ := Scheme.Hom.IsSectionLift.leftTranslation_one.exists_units_eq_smul hid
  set κ := c s (-s)
  -- the scalar of `Φ ∘ Φ'` on `X t` is `c (-s) t * c s (-s + t) = c s (-t) * κ * c s t = κ`
  have hκ (t : H) : c (-s) t * c s (-s + t) = κ := by
    rw [h.apply_neg_left_eq_apply_neg_right, AddChar.map_add_eq_mul, mul_left_comm,
      ← AddChar.map_add_eq_mul (c s) (-t) t, neg_add_cancel, AddChar.map_zero_eq_one, mul_one]
  have hX (t : H) : Φ (Φ' (X t)) = κ • X t := by
    rw [hΦ'X, map_smul, hΦX, smul_smul, add_neg_cancel_left, hκ]
  have hwκ : L.obj.globalSectionsSmul (w : Γ(G.left, ⊤)) =
      L.obj.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections R G.left κ) :=
    hom_ext_of_iSup_nonvanishingLocus_eq_top h.iSup_nonvanishingLocus_eq_top _ _ fun t ↦ by
      rw [Scheme.Modules.globalSectionsSmul_app_top_apply,
        Scheme.Modules.globalSectionsSmul_app_top_apply, ← Scheme.Modules.base_smul_globalSections,
        ← hX t]
      exact (hw (X t)).symm
  rw [Scheme.Modules.base_smul_globalSections, ← Scheme.Modules.globalSectionsSmul_app_top_apply,
    ← hwκ, Scheme.Modules.globalSectionsSmul_app_top_apply]
  exact hw σ

/-- **Lifts of opposite translations are inverse up to a scalar.** In the setting of
`apply_apply_eq_smul`, there is `u : R` with `u • Φ (Φ' σ) = σ` for all sections `σ`; the proof
takes `u = c s s`. This is the hypothesis on lifts of opposite translations in
`TauCeti.AlgebraicGeometry.HasThetaCoordinates.exists_ne_zero_forall_exists_mem_thetaEval_eq_iff`.
-/
theorem exists_smul_apply_apply_eq (h : IsThetaStructure Lg z L X c) {s : H}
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
