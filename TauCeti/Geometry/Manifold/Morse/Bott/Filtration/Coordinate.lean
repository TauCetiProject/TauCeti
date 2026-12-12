/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Restrict

/-!
# Bott complexes of sets of components graded by coordinates

For Bott data whose chains on a component `C` are `Fin (d C + 1) → R`, graded by coordinates
(`TauCeti.coordinateGrading`), this file specializes two results of
`TauCeti.Geometry.Manifold.Morse.Bott.Filtration.Restrict` on the Bott complex of a set of
components.

## Main declarations

* `TauCeti.BottChainData.isZero_chainComplexOn_X_coordinateGrading`: the Bott complex of a set of
  components vanishes off the coordinates (`TauCeti.BottChainData.isZero_chainComplexOn_X`).
* `TauCeti.BottChainData.restrictTotalDegreeCoordinateEquiv`: the chains of a single component in a
  given total degree are the multiples of one coordinate
  (`TauCeti.BottChainData.restrictTotalDegreeEquiv`).
-/

public section

open CategoryTheory Limits

namespace TauCeti

namespace BottChainData

variable {R : Type*} [Ring R] {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]

/-- **The Bott complex of `p` graded by coordinates vanishes off the coordinates.** It is zero in
total degree `k` when no coordinate `i` on any component `C` of `p` has chain degree `k - λ_C`. -/
theorem isZero_chainComplexOn_X_coordinateGrading {d : ι → ℕ}
    {B : BottChainData R ι fun C ↦ Fin (d C + 1) → R}
    {hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0}
    {hboundary : ∀ C j, ∀ x ∈ coordinateGrading R (d C) j,
      B.boundary C x ∈ coordinateGrading R (d C) (j - 1)}
    {hpushforward : ∀ C D j, ∀ x ∈ coordinateGrading R (d C) j,
      B.pushforward C D x ∈ coordinateGrading R (d D) (j + bottDegreeShift B.rank C D)} {k : ℤ}
    (h : ∀ C, p C → ∀ i : Fin (d C + 1), (i : ℤ) ≠ k - B.rank C) :
    IsZero ((B.chainComplexOn p hp hboundary hpushforward).X k) :=
  B.isZero_chainComplexOn_X p hp hboundary hpushforward fun C hC ↦
    eq_bot_iff.2 fun _ hy ↦ funext fun i ↦ mem_coordinateGrading_iff.1 hy i (h C hC i)

section SingleComponent

variable [DecidableEq ι]

/-- **The chains of a single component graded by coordinates.** If `p` holds exactly at the
component `C`, whose chains are `Fin (d C + 1) → R` graded by coordinates, the chains of total
degree `n = i + λ_C` on the components of `p` are the multiples of the coordinate `i` on `C`: the
coefficient of that coordinate is a linear isomorphism onto `R`. It is the evaluation at `C`
(`TauCeti.BottChainData.restrictTotalDegreeEquiv`) followed by the coefficient of the coordinate
`i` (`TauCeti.coordinateGradingEquiv`). -/
noncomputable def restrictTotalDegreeCoordinateEquiv {d : ι → ℕ}
    (B : BottChainData R ι fun C ↦ Fin (d C + 1) → R)
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {C : ι}
    (hC : ∀ D, p D ↔ D = C) (i : Fin (d C + 1)) {n : ℤ} (hn : n = i + B.rank C) :
    (B.restrict p hp).totalDegree (restrictGrading p fun C ↦ coordinateGrading R (d C)) n ≃ₗ[R]
      R :=
  B.restrictTotalDegreeEquiv p hp hC (j := i) (by omega) ≪≫ₗ coordinateGradingEquiv i rfl

@[simp]
theorem restrictTotalDegreeCoordinateEquiv_apply {d : ι → ℕ}
    (B : BottChainData R ι fun C ↦ Fin (d C + 1) → R)
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {C : ι}
    (hC : ∀ D, p D ↔ D = C) (i : Fin (d C + 1)) {n : ℤ} (hn : n = i + B.rank C)
    (x : (B.restrict p hp).totalDegree (restrictGrading p fun C ↦ coordinateGrading R (d C)) n) :
    B.restrictTotalDegreeCoordinateEquiv p hp hC i hn x = x.val C i := by
  simp [restrictTotalDegreeCoordinateEquiv]

@[simp]
theorem restrictTotalDegreeCoordinateEquiv_symm_apply_coe {d : ι → ℕ}
    (B : BottChainData R ι fun C ↦ Fin (d C + 1) → R)
    (hp : ∀ C E D, p C → p D → ¬p E → B.pushforward E D ∘ₗ B.pushforward C E = 0) {C : ι}
    (hC : ∀ D, p D ↔ D = C) (i : Fin (d C + 1)) {n : ℤ} (hn : n = i + B.rank C) (r : R) :
    ((B.restrictTotalDegreeCoordinateEquiv p hp hC i hn).symm r).val =
      Pi.single C (Pi.single i r) := by
  simp [restrictTotalDegreeCoordinateEquiv]

end SingleComponent

end BottChainData

end TauCeti
