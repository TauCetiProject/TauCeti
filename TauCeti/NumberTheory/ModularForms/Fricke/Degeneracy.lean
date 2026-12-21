/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Degeneracy.ConjScale
public import TauCeti.NumberTheory.ModularForms.Fricke.OrbitSpace
import TauCeti.NumberTheory.ModularForms.Fricke.Operator

/-!
# Fricke and the two degeneracy maps on Γ₁ orbit spaces

At levels `N * M` and `N`, conjugating the forgetful map by the two Fricke involutions gives
the map induced by `z ↦ M z`. This constructs the second degeneracy map without choosing orbit
representatives. The two inversions of the diamond index cancel, so both maps intertwine
the same change of level on units.
-/

public section

open MulAction UpperHalfPlane CongruenceSubgroup

namespace TauCeti

variable (N M : ℕ) [NeZero N] [NeZero M]

/-- The second degeneracy map from level `N * M` to level `N`, obtained from the first
by applying Fricke at both levels. -/
noncomputable def gamma1QuotientScale (q : orbitRel.Quotient (Gamma1 (N * M)) ℍ) :
    orbitRel.Quotient (Gamma1 N) ℍ :=
  gamma1QuotientFricke N (Setoid.map_of_le
    (MulAction.orbitRel_le_of_subgroup_le (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N M)))
    (gamma1QuotientFricke (N * M) q))

/-- Scaling is the forgetful map conjugated by the two Fricke involutions. -/
theorem gamma1QuotientScale_def (q : orbitRel.Quotient (Gamma1 (N * M)) ℍ) :
    gamma1QuotientScale N M q =
      gamma1QuotientFricke N (Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N M)))
        (gamma1QuotientFricke (N * M) q)) := (rfl)

/-- The second degeneracy map sends the class of `z` to the class of `M z`. -/
@[simp]
theorem gamma1QuotientScale_mk (z : ℍ) :
    gamma1QuotientScale N M ⟦z⟧ = ⟦scaleGL M • z⟧ := by
  have h : frickeGL ℝ (N * M) • z = frickeGL ℝ N • (scaleGL M • z) := by
    apply UpperHalfPlane.ext
    rw [coe_frickeGL_smul, coe_frickeGL_smul, coe_scaleGL_smul, Nat.cast_mul, mul_assoc]
  rw [gamma1QuotientScale, gamma1QuotientFricke_mk, Setoid.map_of_le_mk,
    gamma1QuotientFricke_mk, h, frickeGL_smul_frickeGL_smul]

/-- Fricke at the higher level followed by scaling is forgetting followed by Fricke. -/
@[simp]
theorem gamma1QuotientScale_gamma1QuotientFricke (q : orbitRel.Quotient (Gamma1 (N * M)) ℍ) :
    gamma1QuotientScale N M (gamma1QuotientFricke (N * M) q) =
      gamma1QuotientFricke N (Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N M)))
        q) := by
  rw [gamma1QuotientScale, gamma1QuotientFricke_gamma1QuotientFricke]

/-- Scaling followed by Fricke at the lower level is Fricke followed by forgetting. -/
@[simp]
theorem gamma1QuotientFricke_gamma1QuotientScale (q : orbitRel.Quotient (Gamma1 (N * M)) ℍ) :
    gamma1QuotientFricke N (gamma1QuotientScale N M q) =
      Setoid.map_of_le
        (MulAction.orbitRel_le_of_subgroup_le (Gamma1_le_Gamma1_of_dvd (dvd_mul_right N M)))
        (gamma1QuotientFricke (N * M) q) := by
  rw [gamma1QuotientScale_def, gamma1QuotientFricke_gamma1QuotientFricke]

/-- Scaling intertwines the diamonds via reduction of the index modulo `N`. -/
@[simp↓]
theorem gamma1QuotientScale_smul (d : (ZMod (N * M))ˣ)
    (q : orbitRel.Quotient (Gamma1 (N * M)) ℍ) :
    gamma1QuotientScale N M (d • q) =
      ZMod.unitsMap (dvd_mul_right N M) d • gamma1QuotientScale N M q := by
  rw [gamma1QuotientScale, gamma1QuotientFricke_smul, gamma1Quotient_map_of_le_units_smul,
    gamma1QuotientFricke_smul, map_inv, inv_inv, gamma1QuotientScale]

end TauCeti
