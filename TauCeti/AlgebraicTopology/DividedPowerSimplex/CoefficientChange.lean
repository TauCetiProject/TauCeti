/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DividedPowerSimplex.Pullback

/-!
# Change of coefficients for relative divided-power forms

Let `S` be an algebra over the commutative ring `R`. Applying the structure map `R → S` to the
values of functions gives a linear map `R^σ → S^σ` which preserves the constant vector
`(1, …, 1)`. It therefore induces a map of the relative divided-power forms
(`TauCeti.DividedPowerSimplex.Forms`) on the simplex with vertex set `σ`,

`Ω(σ, R) → Ω(σ, S)`,

which sends `γᵣ(xᵢ)` to `γᵣ(xᵢ)`, `dxᵢ` to `dxᵢ` and `γᵣ(t)` to `γᵣ(t)`. It is an `R`-algebra map
which commutes with the differentials, preserves the exterior degree, and commutes with the
pullbacks along maps of vertex sets. No finiteness of `σ` is assumed.

## Main definitions

* `TauCeti.DividedPowerSimplex.coeffMap R S σ`: the change of coefficients `Ω(σ, R) → Ω(σ, S)`.

## Main results

* `TauCeti.DividedPowerSimplex.coeffMap_dpCoord`, `TauCeti.DividedPowerSimplex.coeffMap_coord`,
  `TauCeti.DividedPowerSimplex.coeffMap_dcoord`, `TauCeti.DividedPowerSimplex.coeffMap_dpCoordSum`:
  the values on the generators and on the divided powers of `t`.
* `TauCeti.DividedPowerSimplex.differential_coeffMap`: the change of coefficients commutes with the
  differentials.
* `TauCeti.DividedPowerSimplex.coeffMap_self`, `TauCeti.DividedPowerSimplex.coeffMap_coeffMap`:
  the identity law and the composition law along a tower `R → S → T`.
* `TauCeti.DividedPowerSimplex.coeffMap_pullback`: the change of coefficients commutes with the
  pullback along a map of vertex sets.

## References

* [P. Deligne, *La conjecture de Weil. II*, Publ. Math. IHÉS 52 (1980), (5.1.6.4)]
-/

public section

noncomputable section

open TensorProduct DividedPowerAlgebra

namespace TauCeti.DividedPowerSimplex

variable (R S T : Type*) [CommRing R] [CommRing S] [Algebra R S] (σ : Type*) {τ : Type*}

/-- **The change of coefficients of relative divided-power forms**: the `R`-algebra map
`Ω(σ, R) → Ω(σ, S)` induced by the structure map of an `R`-algebra `S`. It sends `γᵣ(xᵢ)` to
`γᵣ(xᵢ)` and `dxᵢ` to `dxᵢ`. -/
def coeffMap : Forms R σ →ₐ[R] Forms S σ :=
  DividedPowerForms.map S ((Algebra.linearMap R S).compLeft σ) (QuotientByConstants.coeffMap R S σ)

/-- The change of coefficients is the map `DividedPowerForms.map` of divided-power forms induced by
the structure map of `S` on `R^σ` and on its quotient by the constants. -/
theorem coeffMap_apply (x : Forms R σ) :
    coeffMap R S σ x = DividedPowerForms.map S ((Algebra.linearMap R S).compLeft σ)
      (QuotientByConstants.coeffMap R S σ) x :=
  (rfl)

/-- In degree zero the change of coefficients is the map of divided power algebras induced by
`R^σ → S^σ`. -/
@[simp]
theorem coeffMap_algebraMap (a : DividedPowerAlgebra R (σ → R)) :
    coeffMap R S σ (algebraMap _ (Forms R σ) a) =
      algebraMap _ (Forms S σ)
        (DividedPowerAlgebra.map S ((Algebra.linearMap R S).compLeft σ) a) :=
  DividedPowerForms.map_algebraMap S _ _ a

/-- The change of coefficients sends the one-form `ι (1 ⊗ₜ [v])` to
`ι (1 ⊗ₜ [algebraMap R S ∘ v])`. -/
@[simp]
theorem coeffMap_ι_one_tmul_mk (v : σ → R) :
    coeffMap R S σ (ExteriorAlgebra.ι _
      (1 ⊗ₜ[R] Submodule.Quotient.mk (p := R ∙ (1 : σ → R)) v)) =
      ExteriorAlgebra.ι _
        (1 ⊗ₜ[S] Submodule.Quotient.mk (p := S ∙ (1 : σ → S)) (algebraMap R S ∘ v)) := by
  rw [coeffMap_apply, DividedPowerForms.map_ι_tmul, map_one, QuotientByConstants.coeffMap_mk]

/-- The change of coefficients commutes with the grade involution. -/
@[simp]
theorem coeffMap_involute (x : Forms R σ) :
    coeffMap R S σ (CliffordAlgebra.involute (Q := (0 : QuadraticForm _ _)) x) =
      CliffordAlgebra.involute (Q := (0 : QuadraticForm _ _)) (coeffMap R S σ x) :=
  DividedPowerForms.map_involute S _ _ x

variable {R σ} in
/-- The change of coefficients preserves the exterior degree. -/
theorem coeffMap_mem_restrictScalarsIntegerGrading {p : ℤ} {x : Forms R σ}
    (hx : x ∈ ExteriorAlgebra.restrictScalarsIntegerGrading R (DividedPowerAlgebra R (σ → R))
      (DividedPowerAlgebra R (σ → R) ⊗[R] QuotientByConstants R σ) p) :
    coeffMap R S σ x ∈
      ExteriorAlgebra.restrictScalarsIntegerGrading S (DividedPowerAlgebra S (σ → S))
        (DividedPowerAlgebra S (σ → S) ⊗[S] QuotientByConstants S σ) p :=
  DividedPowerForms.map_mem_restrictScalarsIntegerGrading S _ _ hx

/-- **The change of coefficients commutes with the differentials.** -/
@[simp]
theorem differential_coeffMap (x : Forms R σ) :
    differential S σ (coeffMap R S σ x) = coeffMap R S σ (differential R σ x) := by
  rw [differential_eq_liftExterior, differential_eq_liftExterior]
  exact DividedPowerForms.liftExterior_derivation_map
    (h := QuotientByConstants.coeffMap R S σ) _ S (QuotientByConstants.coeffMap_mk R S σ) x

/-- The change of coefficients preserves the divided powers `γᵣ(t)` of the coordinate sum. -/
@[simp]
theorem coeffMap_dpCoordSum (r : ℕ) :
    coeffMap R S σ (dpCoordSum R σ r) = dpCoordSum S σ r := by
  have h : (Algebra.linearMap R S).compLeft σ 1 = 1 := by ext; simp
  rw [dpCoordSum_def, coeffMap_algebraMap, map_apply_dp, h, dpCoordSum_def]

/-- The change of coefficients preserves the coordinate sum `t`. -/
@[simp]
theorem coeffMap_coordSum : coeffMap R S σ (coordSum R σ) = coordSum S σ := by
  rw [← dpCoordSum_one, coeffMap_dpCoordSum, dpCoordSum_one]

/-! ### Functoriality -/

/-- Unchanged coefficients induce the identity. -/
@[simp]
theorem coeffMap_self : coeffMap R R σ = AlgHom.id R (Forms R σ) := by
  have h : (Algebra.linearMap R R).compLeft σ = LinearMap.id := by
    ext v i
    simp
  rw [coeffMap, h, QuotientByConstants.coeffMap_self, DividedPowerForms.map_id]

variable {R σ}

/-- The changes of coefficients compose along a tower `R → S → T`. -/
@[simp]
theorem coeffMap_coeffMap [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    (x : Forms R σ) : coeffMap S T σ (coeffMap R S σ x) = coeffMap R T σ x := by
  rw [coeffMap_apply, coeffMap_apply, coeffMap_apply, DividedPowerForms.map_map]
  congr 2
  · ext v i
    simp [← IsScalarTower.algebraMap_apply]
  · refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      QuotientByConstants.coeffMap_coeffMap]

/-- **The change of coefficients commutes with the pullback** along a map of vertex sets. -/
theorem coeffMap_pullback (φ : τ → σ) (x : Forms R σ) :
    coeffMap R S τ (pullback R φ x) = pullback S φ (coeffMap R S σ x) := by
  -- The two squares of linear maps, on functions and on functions modulo constants.
  have h₀ : ((Algebra.linearMap R S).compLeft τ).restrictScalars R ∘ₗ LinearMap.funLeft R R φ =
      (LinearMap.funLeft S S φ).restrictScalars R ∘ₗ (Algebra.linearMap R S).compLeft σ := by
    ext v i
    simp
  have h₁ : (QuotientByConstants.coeffMap R S τ).restrictScalars R ∘ₗ
      QuotientByConstants.funLeft R φ =
      (QuotientByConstants.funLeft S φ).restrictScalars R ∘ₗ
        QuotientByConstants.coeffMap R S σ := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      QuotientByConstants.coeffMap_funLeft]
  rw [pullback_apply, pullback_apply, coeffMap_apply, coeffMap_apply, DividedPowerForms.map_map,
    DividedPowerForms.map_map, h₀, h₁]

/-! ### Values on the coordinates -/

variable [DecidableEq σ]

/-- The change of coefficients sends `γᵣ(xᵢ)` to `γᵣ(xᵢ)`. -/
@[simp]
theorem coeffMap_dpCoord (r : ℕ) (i : σ) :
    coeffMap R S σ (dpCoord R σ r i) = dpCoord S σ r i := by
  have h : (Algebra.linearMap R S).compLeft σ (Pi.single i 1) = Pi.single i 1 := by
    ext j
    simp [Pi.single_apply, apply_ite (algebraMap R S)]
  rw [dpCoord_def, coeffMap_algebraMap, map_apply_dp, h, dpCoord_def]

/-- The change of coefficients sends `xᵢ` to `xᵢ`. -/
@[simp]
theorem coeffMap_coord (i : σ) : coeffMap R S σ (coord R σ i) = coord S σ i := by
  rw [← dpCoord_one, coeffMap_dpCoord, dpCoord_one]

/-- The change of coefficients sends `dxᵢ` to `dxᵢ`. -/
@[simp]
theorem coeffMap_dcoord (i : σ) : coeffMap R S σ (dcoord R σ i) = dcoord S σ i := by
  rw [← differential_coord, ← differential_coeffMap, coeffMap_coord, differential_coord]

end TauCeti.DividedPowerSimplex
