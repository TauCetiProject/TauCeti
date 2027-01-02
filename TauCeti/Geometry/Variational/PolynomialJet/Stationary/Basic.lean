/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Variational.PolynomialJet.Euler
public import TauCeti.Geometry.Variational.PolynomialJet.FieldEvaluation

/-!
# Stationary fields for polynomial jet densities

A field is stationary for a density when all Euler expressions vanish along the field.
At a fixed field, stationary densities are closed under linear combinations.
Adding a total divergence to the density preserves and reflects stationarity.
-/

public section

namespace TauCeti.PolynomialJet

variable {R ι α B : Type*} [CommRing R] [Fintype ι] [CommSemiring B] [Algebra R B]
  (δ : ι → Derivation R B B) (hδ : ∀ i j, Commute (δ i : Module.End R B) (δ j))
  (x : ι → B) (f : α → B)

/-- The Euler equations for the density `L` hold at `f` in the differential algebra `B`.
The coordinates `x` and derivations `δ` determine the jet evaluation. -/
def IsStationary (L : PolynomialJet R ι α) : Prop :=
  ∀ a, fieldEval δ hδ x f (euler a L) = 0

theorem isStationary_iff (L : PolynomialJet R ι α) :
    IsStationary δ hδ x f L ↔ ∀ a, fieldEval δ hδ x f (euler a L) = 0 :=
  Iff.rfl

@[simp]
theorem isStationary_zero : IsStationary δ hδ x f 0 := by
  simp [isStationary_iff]

variable {δ hδ x f} {L M : PolynomialJet R ι α}

theorem IsStationary.add (hL : IsStationary δ hδ x f L) (hM : IsStationary δ hδ x f M) :
    IsStationary δ hδ x f (L + M) := by
  intro a
  rw [map_add, map_add, hL a, hM a, add_zero]

theorem IsStationary.smul (c : R) (hL : IsStationary δ hδ x f L) :
    IsStationary δ hδ x f (c • L) := by
  intro a
  rw [map_smul, map_smul, hL a, smul_zero]

/-- Adding a total divergence leaves the stationarity condition unchanged. -/
@[simp]
theorem isStationary_add_totalDivergence_iff (Θ : ι →₀ PolynomialJet R ι α) :
    IsStationary δ hδ x f (L + totalDivergence R ι α Θ) ↔ IsStationary δ hδ x f L := by
  rw [isStationary_iff, isStationary_iff]
  exact forall_congr' fun a ↦ by rw [map_add, euler_totalDivergence, add_zero]

end TauCeti.PolynomialJet
