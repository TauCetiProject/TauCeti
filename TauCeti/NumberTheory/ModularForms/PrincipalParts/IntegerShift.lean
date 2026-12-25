/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.PrincipalParts.Basic
public import TauCeti.LinearAlgebra.Finsupp.CoordinateInclusion

/-!
# Finite coordinates after rowwise integer shifts

An integer increment `s j` of the exponent moves the coefficient at principal degree `r` to
old Laurent degree `s j - r`. Thus the new degrees from zero through `N` read the inclusive
old window `[s j - N, s j]`. This file identifies those row windows with finite coordinates,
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
def rowWindowCoordinates {ι : Type*} (N : ℕ) (s : ι → ℤ) :
    ((j : ι) → Set.Icc (s j - (N : ℤ)) (s j) → ℂ) ≃ₗ[ℂ]
      (ι → Fin (N + 1) → ℂ) :=
  LinearEquiv.piCongrRight fun j ↦ LinearEquiv.piCongrLeft' ℂ (fun _ ↦ ℂ)
    (rowWindowIndex N (s j)).symm

/-- Read each old coefficient at its translated index. -/
@[simp]
theorem rowWindowCoordinates_apply {ι : Type*} {N : ℕ} (s : ι → ℤ)
    (c : (j : ι) → Set.Icc (s j - (N : ℤ)) (s j) → ℂ)
    (j : ι) (r : Fin (N + 1)) :
    rowWindowCoordinates N s c j r = c j (rowWindowIndex N (s j) r) := by
  unfold rowWindowCoordinates
  rfl

/-- Read each new coordinate at its original index. -/
@[simp]
theorem rowWindowCoordinates_symm_apply {ι : Type*} {N : ℕ} (s : ι → ℤ)
    (v : ι → Fin (N + 1) → ℂ) (j : ι) (n : Set.Icc (s j - (N : ℤ)) (s j)) :
    (rowWindowCoordinates N s).symm v j n = v j ((rowWindowIndex N (s j)).symm n) := by
  suffices h : (rowWindowCoordinates N s).symm v =
      fun j n ↦ v j ((rowWindowIndex N (s j)).symm n) from congrFun (congrFun h j) n
  rw [LinearEquiv.symm_apply_eq]
  funext j r
  rw [rowWindowCoordinates_apply, Equiv.symm_apply_apply]

/-- Restrict arbitrary componentwise principal parts to degrees from zero through `N`. -/
def principalPartCoordinates (ι : Type*) (N : ℕ) :
    (ι → ℕ →₀ ℂ) →ₗ[ℂ] (ι → Fin (N + 1) → ℂ) :=
  LinearMap.pi fun j ↦
    Finsupp.coordinateRestriction (R := ℂ) (N + 1) ∘ₗ LinearMap.proj j

/-- Each finite coordinate is the coefficient at the designated principal degree. -/
@[simp]
theorem principalPartCoordinates_apply {ι : Type*} {N : ℕ} (p : ι → ℕ →₀ ℂ)
    (j : ι) (r : Fin (N + 1)) :
    principalPartCoordinates ι N p j r = p j r := by
  simp [principalPartCoordinates]

/-- The shifted principal part vanishes beyond a translated lower bound of the old row. -/
theorem gaugePrincipalPart_add_intCast_eq_zero_of_lt {ι : Type*} (η : ι → ℂ) (s : ι → ℤ)
    (F : ℍ → ι → ℂ) (j : ι)
    (hm : MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0)
    {b : ℤ} (hb : ∀ n < b, gaugeCoeff η F j n = 0) {r : ℕ}
    (hr : s j - b < (r : ℤ)) : gaugePrincipalPart (η + fun i ↦ (s i : ℂ)) F j r = 0 := by
  rw [gaugePrincipalPart_apply, gaugeCoeff_add_intCast hm]
  exact hb _ (by omega)

/-- Shifted degrees from zero through `N` read the old Laurent coefficients in the inclusive
windows `[s j - N, s j]`. Only cusp meromorphy of the original rows is required. -/
theorem principalPartCoordinates_add_intCast {ι : Type*} {N : ℕ}
    (η : ι → ℂ) (s : ι → ℤ) (F : ℍ → ι → ℂ)
    (hm : ∀ j, MeromorphicAt (cuspFunction 1 (gaugeComponent η F j)) 0) :
    principalPartCoordinates ι N (gaugePrincipalPart (η + fun i ↦ (s i : ℂ)) F) =
      rowWindowCoordinates N s (fun j n ↦ gaugeCoeff η F j n.val) := by
  funext j r
  rw [principalPartCoordinates_apply, rowWindowCoordinates_apply, rowWindowIndex_apply,
    gaugePrincipalPart_apply, gaugeCoeff_add_intCast (hm j)]
  congr 1
  omega

end TauCeti.PrincipalPartsOfVectorValuedModularForms
