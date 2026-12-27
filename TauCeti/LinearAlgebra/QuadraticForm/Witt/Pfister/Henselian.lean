/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.LinearAlgebra.QuadraticForm.Witt.Pfister.Quadratic
import TauCeti.LinearAlgebra.QuadraticForm.Henselian
import TauCeti.RingTheory.Henselian.SquareClasses

/-!
# Unit reduction and the principal-unit criterion for quadratic Pfister forms

Let `R` be a henselian valuation ring, of arbitrary rank, with fraction field `K` and residue
field `κ`. A *unit Pfister form* is a quadratic Pfister form `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` over `K`
whose slots `εᵢ` are units of `R` and whose terminal entry `a₀` lies in `R` with `1 - 4 a₀` a unit.
Its reduction `⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` over `κ`, with `r : R → κ` the residue map, is
then nonsingular, and the form is isotropic over `K` exactly when its reduction is isotropic over
`κ`. This holds in every characteristic,
including the dyadic case of residue characteristic two.

The diagonal weights of a Pfister form with slots in `R` are units of `R`, compatibly with every
ring homomorphism to a field, so the unit Pfister form and its reduction are the coordinate scalar
extensions to `K` and to `κ` of one quadratic form over `R`. The statement is then
`QuadraticForm.anisotropic_extendScalars_iff_residueField`.

The hypothesis that `1 - 4 a₀` is a unit cannot be dropped: over `ℚ₃`, with `a₀ = -1 / 2` and
`1 - 4 a₀ = 3`, the form `[1, -1 / 2] ≅ ⟨1, -3⟩` is anisotropic, while its reduction
`[1, 1] = (x - y)²` over `𝔽₃` is isotropic.

Only the reduction step uses the valuation ring: over any henselian local ring, an isotropic
nonsingular reduction makes the form isotropic over every field over `R`.

If some slot `εᵢ` is a principal unit, the form is isotropic, with no condition on `a₀`. When `2`
is a unit of `R`, Hensel's lemma makes `εᵢ` a square, and a Pfister form with a square slot is
isotropic. When `2` is not a unit, `1 - 4 a₀` is automatically a unit, the reduced slot
`r εᵢ = 1` is a square, and the residual zero lifts.

## Main results

* `TauCeti.not_anisotropic_quadraticPfister_of_not_anisotropic_residue`: over a henselian local
  ring, a zero of the nonsingular reduction lifts to a zero of the quadratic Pfister form.
* `TauCeti.anisotropic_quadraticPfister_iff_residue`: **unit reduction**, a unit Pfister form over
  the fraction field of a henselian valuation ring is anisotropic exactly when its reduction to the
  residue field is.
* `TauCeti.not_anisotropic_quadraticPfister_of_residue_eq_one`: **the principal-unit criterion**,
  over a henselian local ring, a quadratic Pfister form with unit slots one of which is a principal
  unit is isotropic.

## References

* P. Dittmann and F. Pop, *Characterizing finitely generated fields by a single field axiom*,
  §3, Proposition 3.2(1) and its proof, assertion (∗).
* R. Elman, N. Karpenko, and A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic
  Forms*, American Mathematical Society Colloquium Publications 56 (2008), §9.B, for quadratic
  Pfister forms in every characteristic.
-/

public section

open IsLocalRing QuadraticMap

namespace TauCeti

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The diagonal weights of a Pfister form whose slots come from units of `R` are themselves units
of `R`, compatibly with two ring homomorphisms to fields. -/
private theorem exists_pfisterForm_map_eq {K L : Type*} [Field K] [Field L] (f : R →+* K)
    (g : R →+* L) (ε : Fin m → Rˣ) :
    ∃ c : Fin (2 ^ m) → Rˣ, ∀ k,
      pfisterForm (fun i ↦ Units.map (f : R →* K) (ε i)) k = Units.map (f : R →* K) (c k) ∧
        pfisterForm (fun i ↦ Units.map (g : R →* L) (ε i)) k = Units.map (g : R →* L) (c k) := by
  induction m with
  | zero => exact ⟨fun _ ↦ 1, fun k ↦ by simp⟩
  | succ m ih =>
    obtain ⟨c, hc⟩ := ih (Fin.tail ε)
    refine ⟨fun k ↦ c ((finProdFinTwoEquiv m).symm k).1 *
      ![1, -(ε 0)] ((finProdFinTwoEquiv m).symm k).2, fun k ↦ ?_⟩
    obtain ⟨⟨k, j⟩, rfl⟩ := (finProdFinTwoEquiv m).surjective k
    simp only [pfisterForm_finProdFinTwoEquiv, Equiv.symm_apply_apply, map_mul]
    -- `Fin.tail` of the mapped slots is the mapped `Fin.tail`, by definition of `Fin.tail`
    exact ⟨congrArg₂ (· * ·) (hc k).1 (by fin_cases j <;> simp),
      congrArg₂ (· * ·) (hc k).2 (by fin_cases j <;> simp)⟩

/-- A quadratic Pfister form with slots and terminal entry in a local ring `R`, and its reduction
to the residue field, are the coordinate scalar extensions of one quadratic form over `R`. -/
private theorem exists_extendScalars_eq_quadraticPfister [IsLocalRing R] {K : Type*} [Field K]
    [Algebra R K] (ε : Fin m → Rˣ) (a₀ : R) :
    ∃ Q : QuadraticForm R (Fin (2 ^ m) × Fin 2 → R),
      QuadraticForm.extendScalars K Q =
          quadraticPfister (fun i ↦ Units.map (algebraMap R K : R →* K) (ε i)) (algebraMap R K a₀) ∧
        QuadraticForm.extendScalars (ResidueField R) Q =
          quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
            (residue R a₀) := by
  obtain ⟨c, hc⟩ := exists_pfisterForm_map_eq (algebraMap R K) (residue R) ε
  refine ⟨(QuadraticMap.pi fun k ↦ (c k : R) • binaryQuadraticForm R 1 a₀).comp
    (LinearEquiv.curry R R (Fin (2 ^ m)) (Fin 2)).toLinearMap, ?_, ?_⟩ <;>
    refine ((QuadraticForm.eq_extendScalars_iff _).mpr fun v ↦ ?_).symm
  · simp [fun k ↦ (hc k).1, pi_apply, map_sum]
  · simp [fun k ↦ (hc k).2, pi_apply, map_sum, ResidueField.algebraMap_eq]

/-- If `1 - 4 a₀` is a unit, the reduction of the quadratic Pfister form is nonsingular. -/
private theorem nondegenerate_polarBilin_quadraticPfister_residue [IsLocalRing R]
    (ε : Fin m → Rˣ) {a₀ : R} (ha₀ : IsUnit (1 - 4 * a₀)) :
    (quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
      (residue R a₀)).polarBilin.Nondegenerate := by
  rw [nondegenerate_polarBilin_quadraticPfister_iff]
  have h := (residue_ne_zero_iff_isUnit _).mpr ha₀
  rwa [map_sub, map_one, map_mul, map_ofNat] at h

/-- **Lifting a residual zero of a quadratic Pfister form.** Let `R` be a henselian local ring, `K`
a field over `R`, `ε₁, …, εₘ` units of `R` and `a₀ ∈ R` with `1 - 4 a₀` a unit. If the reduction
`⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` is isotropic over the residue field, `r` being the residue map,
then `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` is isotropic over `K`. -/
theorem not_anisotropic_quadraticPfister_of_not_anisotropic_residue [HenselianLocalRing R]
    {K : Type*} [Field K] [Algebra R K] (ε : Fin m → Rˣ) {a₀ : R} (ha₀ : IsUnit (1 - 4 * a₀))
    (h : ¬(quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
      (residue R a₀)).Anisotropic) :
    ¬(quadraticPfister (fun i ↦ Units.map (algebraMap R K : R →* K) (ε i))
      (algebraMap R K a₀)).Anisotropic := by
  obtain ⟨Q, hK, hκ⟩ := exists_extendScalars_eq_quadraticPfister (K := K) ε a₀
  rw [← hκ] at h
  rw [← hK]
  refine QuadraticForm.not_anisotropic_extendScalars_of_not_anisotropic_residueField Q ?_ h
  rw [hκ]
  exact nondegenerate_polarBilin_quadraticPfister_residue ε ha₀

/-- **Unit reduction** (Dittmann--Pop, proof of Proposition 3.2, assertion (∗)). Let `R` be a
henselian valuation ring, of arbitrary rank, with fraction field `K`. For units `ε₁, …, εₘ` of `R`
and `a₀ ∈ R` with `1 - 4 a₀` a unit, the quadratic Pfister form `⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` over
`K` is anisotropic exactly when its reduction `⟨⟨r ε₁, …, r εₘ⟩⟩_b ⊗ [1, r a₀]` over the residue
field is anisotropic, `r` being the residue map. This holds in every characteristic, including
residue characteristic two. -/
theorem anisotropic_quadraticPfister_iff_residue [IsDomain R] [ValuationRing R]
    [HenselianLocalRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (ε : Fin m → Rˣ) {a₀ : R} (ha₀ : IsUnit (1 - 4 * a₀)) :
    (quadraticPfister (fun i ↦ Units.map (algebraMap R K : R →* K) (ε i))
        (algebraMap R K a₀)).Anisotropic ↔
      (quadraticPfister (fun i ↦ Units.map (residue R : R →* ResidueField R) (ε i))
        (residue R a₀)).Anisotropic := by
  obtain ⟨Q, hK, hκ⟩ := exists_extendScalars_eq_quadraticPfister (K := K) ε a₀
  rw [← hK, ← hκ]
  refine QuadraticForm.anisotropic_extendScalars_iff_residueField Q ?_
  rw [hκ]
  exact nondegenerate_polarBilin_quadraticPfister_residue ε ha₀

/-- **The principal-unit criterion** (Dittmann--Pop, Proposition 3.2(1)). Let `R` be a henselian
local ring, `K` a field over `R`, `ε₁, …, εₘ` units of `R` and `a₀ ∈ R`. If some slot `εᵢ` is a
principal unit, that is reduces to `1` in the residue field, then the quadratic Pfister form
`⟨⟨ε₁, …, εₘ⟩⟩_b ⊗ [1, a₀]` is isotropic over `K`. No condition is imposed on `1 - 4 a₀`. A
principal unit as terminal entry alone gives nothing: over `𝔽₂((t))` the form `[1, 1 + t]` is
anisotropic, its reduction `[1, 1]` being anisotropic over `𝔽₂`. -/
theorem not_anisotropic_quadraticPfister_of_residue_eq_one [HenselianLocalRing R] {K : Type*}
    [Field K] [Algebra R K] (ε : Fin m → Rˣ) (a₀ : R) {i : Fin m} (hi : residue R (ε i) = 1) :
    ¬(quadraticPfister (fun j ↦ Units.map (algebraMap R K : R →* K) (ε j))
      (algebraMap R K a₀)).Anisotropic := by
  have hres : IsSquare (residue R (ε i)) := ⟨1, by rw [hi, mul_one]⟩
  by_cases h2 : IsUnit (2 : R)
  · -- If `2` is a unit, `εᵢ` is a square by Hensel's lemma, since its residue `1` is.
    have hsq := ((HenselianLocalRing.isSquare_iff_residue_isSquare h2 (ε i).isUnit).mpr hres).map
      (algebraMap R K)
    exact not_anisotropic_quadraticPfister_of_isSquare _ _ (i := i) (by simpa using hsq)
  · -- Otherwise `2` lies in the maximal ideal, so `1 - 4 a₀` is a unit, and the reduction, whose
    -- slot `r εᵢ = 1` is a square, is isotropic.
    have h4 : 4 * a₀ ∈ maximalIdeal R := by
      rw [show (4 : R) * a₀ = 2 * (2 * a₀) by ring]
      exact Ideal.mul_mem_right _ _ ((mem_maximalIdeal _).mpr h2)
    have ha₀ : IsUnit (1 - 4 * a₀) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, map_one, (residue_eq_zero_iff _).mpr h4, sub_zero]
      exact one_ne_zero
    exact not_anisotropic_quadraticPfister_of_not_anisotropic_residue ε ha₀
      (not_anisotropic_quadraticPfister_of_isSquare _ _ (i := i) (by simpa using hres))

end TauCeti
