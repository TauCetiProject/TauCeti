/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.LinearAlgebra.Finsupp.CoordinateInclusion
public import Mathlib.LinearAlgebra.Pi

/-!
# Finite coordinates after rowwise integer shifts

An integer increment `s j` of the exponent moves the coefficient at principal degree `r` to
old Laurent degree `s j - r`. Thus the new degrees from zero through `N j` read the inclusive
old window `[s j - N j, s j]`. This file identifies those row windows with finite coordinates,
for arbitrary component types, and applies the identification to the actual principal part.
The weak-form carrier, principal-part map and shifted kernel are provided by `Basic`.

## References

* Terry Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §2.2, equation (12), and §3.2, equation (23).
-/

public noncomputable section

open UpperHalfPlane

namespace TauCeti.PrincipalPartsOfVectorValuedModularForms

/-- Translate new principal-part degrees to the inclusive old Laurent window. -/
def rowWindowIndex (N : ℕ) (s : ℤ) : Fin (N + 1) ≃ Set.Icc (s - (N : ℤ)) s where
  toFun r := ⟨s - r.val, by
    have hr := r.isLt
    constructor <;> omega⟩
  invFun n := ⟨(s - n.val).toNat, by
    obtain ⟨hl, hu⟩ := n.property
    omega⟩
  left_inv r := by
    apply Fin.ext
    simp
  right_inv n := by
    apply Subtype.ext
    have hu := n.property.2
    -- Subtype extensionality leaves the composite of the two index formulas on values.
    change s - (↑(s - n.val).toNat : ℤ) = n.val
    omega

/-- The forward index map subtracts the recorded degree from the branch increment. -/
@[simp]
theorem rowWindowIndex_apply (N : ℕ) (s : ℤ) (r : Fin (N + 1)) :
    (rowWindowIndex N s r).val = s - r.val := by
  unfold rowWindowIndex
  rfl

/-- The inverse index map subtracts the old Laurent index from the branch increment. -/
@[simp]
theorem rowWindowIndex_symm_apply (N : ℕ) (s : ℤ) (n : Set.Icc (s - (N : ℤ)) s) :
    ((rowWindowIndex N s).symm n).val = (s - n.val).toNat := by
  unfold rowWindowIndex
  rfl

/-- Independent row windows are linearly equivalent to the new finite principal coordinates. -/
def rowWindowCoordinates {ι : Type*} (N : ι → ℕ) (s : ι → ℤ) :
    ((j : ι) → Set.Icc (s j - (N j : ℤ)) (s j) → ℂ) ≃ₗ[ℂ]
      (∀ j : ι, Fin (N j + 1) → ℂ) :=
  LinearEquiv.piCongrRight fun j ↦ LinearEquiv.funCongrLeft ℂ ℂ (rowWindowIndex (N j) (s j))

/-- Read each old coefficient at its translated index. -/
@[simp]
theorem rowWindowCoordinates_apply {ι : Type*} {N : ι → ℕ} (s : ι → ℤ)
    (c : (j : ι) → Set.Icc (s j - (N j : ℤ)) (s j) → ℂ)
    (j : ι) (r : Fin (N j + 1)) :
    rowWindowCoordinates N s c j r = c j (rowWindowIndex (N j) (s j) r) := by
  unfold rowWindowCoordinates
  rfl

/-- Read each new coordinate at its original index. -/
@[simp]
theorem rowWindowCoordinates_symm_apply {ι : Type*} {N : ι → ℕ} (s : ι → ℤ)
    (v : ∀ j : ι, Fin (N j + 1) → ℂ) (j : ι) (n : Set.Icc (s j - (N j : ℤ)) (s j)) :
    (rowWindowCoordinates N s).symm v j n = v j ((rowWindowIndex (N j) (s j)).symm n) := by
  unfold rowWindowCoordinates
  rfl

/-- Componentwise restriction agrees with the canonical coordinates on supported parts. -/
@[simp]
theorem piMap_coordinateRestriction_coe_cutoffParts {ι : Type*} {N : ι → ℕ} (p : cutoffParts N) :
    LinearMap.piMap (fun j ↦ Finsupp.coordinateRestriction (R := ℂ) (N j + 1))
      (p : ι → ℕ →₀ ℂ) = cutoffCoordinates N p := by
  funext j r
  simp only [LinearMap.coe_piMap, Pi.map_apply, Finsupp.coordinateRestriction_apply,
    cutoffCoordinates_apply]

/-- The shifted principal part vanishes beyond a translated lower bound of the old row. -/
theorem gaugePrincipalPart_add_intCast_eq_zero_of_lt {ι : Type*} (η : ι → ℂ) (s : ι → ℤ)
    (F : ℍ → ι → ℂ) (j : ι)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0)
    {b : ℤ} (hb : ∀ n < b, gaugeCoeff η F j n = 0) {r : ℕ}
    (hr : s j - b < (r : ℤ)) : gaugePrincipalPart (η + fun i ↦ (s i : ℂ)) F j r = 0 := by
  rw [gaugePrincipalPart_apply, gaugeCoeff_add_intCast hm]
  exact hb _ (by omega)

/-- Shifted principal coordinates through degree `N j` read the old Laurent coefficients
in the inclusive window `[s j - N j, s j]`, for each cusp-meromorphic row. -/
theorem piMap_coordinateRestriction_gaugePrincipalPart_add_intCast {ι : Type*} {N : ι → ℕ}
    (η : ι → ℂ) (s : ι → ℤ) (F : ℍ → ι → ℂ)
    (hm : ∀ j, MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0) :
    LinearMap.piMap (fun j ↦ Finsupp.coordinateRestriction (R := ℂ) (N j + 1))
        (gaugePrincipalPart (η + fun i ↦ (s i : ℂ)) F) =
      rowWindowCoordinates N s (fun j n ↦ gaugeCoeff η F j n.val) := by
  funext j r
  rw [LinearMap.coe_piMap, Pi.map_apply, Finsupp.coordinateRestriction_apply,
    rowWindowCoordinates_apply, rowWindowIndex_apply, gaugePrincipalPart_apply,
    gaugeCoeff_add_intCast (hm j)]
  congr 1
  omega

end TauCeti.PrincipalPartsOfVectorValuedModularForms
