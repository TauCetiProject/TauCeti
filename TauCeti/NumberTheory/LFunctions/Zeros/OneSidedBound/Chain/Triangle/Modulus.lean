/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Grid
public import TauCeti.NumberTheory.ModularForms.ThetaLift.LastLevel.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CompletedIdeal
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Nonempty
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# The modulus of the triangles of the theta chain

The triangle `z` of the theta chain is twisted by the ideal `triangleModulus z ξ`: the twist
modulus `𝔪_c(ξ')` with `(ξ', c) = (ξ, 1)` for `z = false` and `(1, b)` for `z = true`
(`triangleModulus_eq_twistModulus`). It is nonzero, so it is the finite part of a ray class modulus
with empty infinite part (`triangleRayModulus`), whose places are the auxiliary prime places and
the places of `ξ'`. No two of these places are conjugate, so this modulus is conjugation-free
(`isConjFree_triangleRayModulus`). Both facts hold for every twist modulus
(`mem_support_ofIdeal_twistModulus_iff`, `isConjFree_ofIdeal_twistModulus`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.triangleRayModulus`: the ray class modulus of the triangle.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.mem_support_triangleRayModulus_iff`: its places.
* `TauCeti.OneSidedBound.AdmissibleData.isConjFree_triangleRayModulus`: it is conjugation-free.
* `TauCeti.OneSidedBound.AdmissibleData.natCard_matrix_quotient_triangleRayModulus_false`: the
  number of `Y_1 × Y_0` matrices modulo `D.triangleRayModulus false ξ` as a product over the
  auxiliary and twist places.
-/

public section

noncomputable section

open IsDedekindDomain NumberField Ideal TauCeti.GlobalNumberFields
open scoped NNReal Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "E" => P.hostField (22 * D.e)

variable [IsCMField (P.hostField (22 * D.e))]

/-- The triangle modulus is the twist modulus `𝔪_c(ξ')`, with `(ξ', c) = (ξ, 1)` in the grid `false`
and `(1, b)` in the grid `true`. -/
theorem triangleModulus_eq_twistModulus {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.triangleModulus z ξ = D.twistModulus (bif z then 1 else ξ) (bif z then D.b else 1) := by
  cases z <;> simp

/-- The triangle modulus is nonzero (`twistModulus_ne_bot`). -/
theorem triangleModulus_ne_bot {m : ℕ} (z : Bool) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    D.triangleModulus z ξ ≠ ⊥ := by
  rw [triangleModulus_eq_twistModulus]
  exact D.twistModulus_ne_bot _ _

/-- The triangle modulus as a ray class modulus: finite part `triangleModulus z ξ` and empty
infinite part. -/
def triangleRayModulus {m : ℕ} (z : Bool) (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Modulus E :=
  Modulus.ofIdeal (D.triangleModulus z ξ) (D.triangleModulus_ne_bot z ξ)

/-- The finite part of the triangle ray modulus is `triangleModulus z ξ`. -/
@[simp]
theorem triangleRayModulus_finitePart {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    (D.triangleRayModulus z ξ).finitePart = D.triangleModulus z ξ :=
  (rfl)

/-- The triangle ray modulus has no infinite places. -/
theorem triangleRayModulus_infinitePart {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : (D.triangleRayModulus z ξ).infinitePart = ∅ :=
  Modulus.ofIdeal_infinitePart _ _

/-- The places of the triangle ray modulus are the auxiliary prime places and the places of the
twist `ξ'`, with `ξ' = ξ` in the grid `false` and `ξ' = 1` in the grid `true`
(`mem_support_ofIdeal_twistModulus_iff`). -/
theorem mem_support_triangleRayModulus_iff {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) (w : HeightOneSpectrum (𝓞 E)) :
    w ∈ (D.triangleRayModulus z ξ).support ↔
      w ∈ D.auxiliaryPrimePlaces ∨ w ∈ (bif z then 1 else ξ).modulus := by
  classical
  have hc : (bif z then D.b else 1) ≠ 0 := by cases z <;> simp [D.b_pos.ne']
  rw [← Finset.mem_union, ← D.mem_support_ofIdeal_twistModulus_iff _ hc, Modulus.mem_support_iff,
    Modulus.mem_support_iff, triangleRayModulus_finitePart, Modulus.ofIdeal_finitePart,
    triangleModulus_eq_twistModulus]

/-- The triangle ray modulus has a place: every auxiliary prime place divides it. -/
theorem support_triangleRayModulus_nonempty {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : (D.triangleRayModulus z ξ).support.Nonempty := by
  obtain ⟨w, hw⟩ := D.auxiliaryPrimePlaces_nonempty
  exact ⟨w, (D.mem_support_triangleRayModulus_iff z ξ w).mpr (.inl hw)⟩

/-- The triangle ray modulus is conjugation-free (`isConjFree_ofIdeal_twistModulus`). -/
theorem isConjFree_triangleRayModulus {m : ℕ} (z : Bool)
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) : (D.triangleRayModulus z ξ).IsConjFree :=
  (D.isConjFree_ofIdeal_twistModulus _ _).of_finitePart_le (by
    rw [triangleRayModulus_finitePart, Modulus.ofIdeal_finitePart, triangleModulus_eq_twistModulus])

/-- The number of `Y_1 × Y_0` matrices modulo `D.triangleRayModulus false ξ` is the product of the
corresponding matrix counts over the auxiliary places and the twist places `ξ.modulus`. -/
theorem natCard_matrix_quotient_triangleRayModulus_false {m : ℕ}
    (ξ : MFoldTwist E (D.p₀ * D.p₁ * D.N) m) :
    Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0)
        (FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸
          FiniteAdeleRing.completedIdeal E (D.triangleRayModulus false ξ).finitePart)) =
      ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
        Nat.card (Matrix (D.GridIndex false 0 1) (D.GridIndex false 0 0)
          (IsLocalRing.ResidueField
            ((ThetaLift.columnFixingPlaces
              D.auxiliaryPrimePlaces ξ.modulus i).adicCompletionIntegers E))) := by
  classical
  have hmod : (D.triangleRayModulus false ξ).finitePart =
      ∏ w ∈ D.auxiliaryPrimePlaces ∪ ξ.modulus, w.asIdeal := by
    rw [triangleRayModulus_finitePart, triangleModulus_eq_twistModulus]
    exact D.twistModulus_one_eq_prod ξ
  have hcard : Nat.card (FiniteAdeleRing.integralAdeles (𝓞 E) E ⧸
        FiniteAdeleRing.completedIdeal E (D.triangleRayModulus false ξ).finitePart) =
      ∏ i : D.auxiliaryPrimePlaces ⊕ ξ.modulus,
        Nat.card (IsLocalRing.ResidueField
          ((ThetaLift.columnFixingPlaces D.auxiliaryPrimePlaces ξ.modulus i).adicCompletionIntegers
            E)) := by
    rw [FiniteAdeleRing.natCard_quotient_completedIdeal E
        (D.triangleRayModulus false ξ).finitePart_ne_bot,
      hmod, map_prod, Finset.prod_union (D.disjoint_auxiliaryPrimePlaces_modulus ξ),
      Fintype.prod_sum_type,
      ← Finset.prod_coe_sort D.auxiliaryPrimePlaces (fun w ↦ Ideal.absNorm w.asIdeal),
      ← Finset.prod_coe_sort ξ.modulus (fun w ↦ Ideal.absNorm w.asIdeal)]
    simp only [HeightOneSpectrum.natCard_residueField_adicCompletionIntegers_eq_absNorm,
      ThetaLift.columnFixingPlaces_inl, ThetaLift.columnFixingPlaces_inr]
  simp only [Matrix, Nat.card_fun, hcard, Finset.prod_pow]

end TauCeti.OneSidedBound.AdmissibleData
