/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Genus
public import TauCeti.Analysis.Complex.RiemannSurface.BelyiPair.Iso
public import TauCeti.Geometry.Manifold.Complex.FiniteCWType

/-!
# Euler characteristic and genus of analytic Belyi pairs

Invariance and `isoSetoid` descent for `eulerChar` and `genus`.
-/

public noncomputable section

namespace TauCeti.AnalyticBelyiPair

open RiemannSurface

universe u v

variable {P : AnalyticBelyiPair.{u}} {Q : AnalyticBelyiPair.{v}}

/-- Isomorphic analytic Belyi pairs have the same Euler characteristic. -/
theorem Iso.eulerChar_eq (e : P.Iso Q) :
    eulerChar P.X = eulerChar Q.X := by
  let h : ULift.{v} P.X ≃ₜ ULift.{u} Q.X :=
    Homeomorph.ulift.trans (e.toHomeomorph.trans Homeomorph.ulift.symm)
  simpa only [eulerChar_ulift] using h.eulerChar_eq

/-- Isomorphic analytic Belyi pairs have the same topological genus. -/
theorem Iso.genus_eq (e : P.Iso Q) : genus P.X = genus Q.X := by
  rw [genus_def, genus_def, e.eulerChar_eq]

/-- The Euler characteristic of an isomorphism class of degree-`n` analytic Belyi pairs. -/
def isoClassEulerChar (n : ℕ) : Quotient (isoSetoid.{u} n) → ℤ :=
  Quotient.lift (fun P ↦ eulerChar P.val.X) fun _ _ h ↦ (isoSetoid_r.1 h).elim Iso.eulerChar_eq

/-- On the class of a pair, `isoClassEulerChar` evaluates to `eulerChar P.val.X`. -/
@[simp] theorem isoClassEulerChar_mk {n : ℕ} (P : {P : AnalyticBelyiPair.{u} // degree P.β = n}) :
    isoClassEulerChar n ⟦P⟧ = eulerChar P.val.X := (rfl)

/-- The topological genus of an isomorphism class of degree-`n` analytic Belyi pairs. -/
def isoClassGenus (n : ℕ) : Quotient (isoSetoid.{u} n) → ℕ :=
  Quotient.lift (fun P ↦ genus P.val.X) fun _ _ h ↦ (isoSetoid_r.1 h).elim Iso.genus_eq

/-- On the class of a pair, `isoClassGenus` evaluates to `genus P.val.X`. -/
@[simp] theorem isoClassGenus_mk {n : ℕ} (P : {P : AnalyticBelyiPair.{u} // degree P.β = n}) :
    isoClassGenus n ⟦P⟧ = genus P.val.X := (rfl)

/-- The total space of `P.toTopBranchedCover h` has finite CW type. -/
instance instFiniteCWTypeToTopBranchedCover (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (h : degree P.β = n) : FiniteCWType (P.toTopBranchedCover h).Z :=
  inferInstanceAs (FiniteCWType P.X)

/-- Forgetting the complex structure preserves the Euler characteristic. -/
@[simp] theorem eulerChar_toTopBranchedCover (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (h : degree P.β = n) :
    eulerChar (P.toTopBranchedCover h).Z = eulerChar P.X :=
  (Homeomorph.refl P.X : (P.toTopBranchedCover h).Z ≃ₜ P.X).eulerChar_eq

/-- Forgetting the complex structure preserves the topological genus. -/
@[simp] theorem genus_toTopBranchedCover (P : AnalyticBelyiPair.{u}) {n : ℕ}
    (h : degree P.β = n) :
    genus (P.toTopBranchedCover h).Z = genus P.X :=
  (Homeomorph.refl P.X : (P.toTopBranchedCover h).Z ≃ₜ P.X).toHomotopyEquiv.genus_eq

end TauCeti.AnalyticBelyiPair
