/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.BaseAdapted
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Basic
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec

/-!
# Integral boxes along the line of a base-adapted splitting

Let `X` split `T′` over `T` along one line, base-adapted. Its finite frame `k_X` is integral, with
the integral left inverse `kCoord_X = l_X^*`, and its row `lCoord_X = k_X^*` is integral with the
integral right inverse `l_X`. So a vector along the line, `κ⁻¹ k_X t` or `κ⁻¹ t lCoord_X`, is
integral at a set `Q` of places exactly when the scalar `κ⁻¹ t` is
(`Matrix.mulVec_mem_integralBox_iff_of_mul_eq_one`).

## Main results

* `TauCeti.IsotropicSplitting.IsBaseAdapted.smul_vec_k_mul_scalar_mem_integralBox_iff`,
  `TauCeti.IsotropicSplitting.IsBaseAdapted.smul_vec_scalar_mul_lCoord_mem_integralBox_iff`: the
  integrality of `κ⁻¹ k_X t` and of `κ⁻¹ t lCoord_X`.

## References

Adapted from the integrality steps of `New.Exchange.exists_lineValue_eq` in
`src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open Matrix NumberField NumberField.IsCMField
open scoped NumberField.AdeleRing

namespace TauCeti.IsotropicSplitting

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {S : FramedHermitianSpace E s} {S' : FramedHermitianSpace E s'}
  {D : IsotropicSplitting S'.gram S.gram Unit} (hD : IsBaseAdapted S' S D)

include hD in
/-- For a base-adapted splitting `D` along a line, `κ⁻¹ k_D t` is integral at the places of `Q`
exactly when `κ⁻¹ t` is: the frame `k_D` is integral, with integral left inverse
`kCoord_D = l_D^*`. -/
theorem IsBaseAdapted.smul_vec_k_mul_scalar_mem_integralBox_iff (u : (𝔸ᶠ[E])ˣ) (t₀ : 𝔸ᶠ[E])
    (Q : Set (HeightOneSpectrum (𝓞 E))) :
    u⁻¹ • vec (D.finiteSplitting.k * scalar Unit t₀)ᵀ ∈ integralBox (K := E) Q ↔
      ∀ w ∈ Q, (↑u⁻¹ * t₀ : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E := by
  have hk : ∀ i j, D.finiteSplitting.k i j ∈ integralAdeles (𝓞 E) E :=
    fun i ↦ (hD.finiteSplitting_mem_integralAdeles i).1
  have hkc : ∀ i j, D.finiteSplitting.kCoord i j ∈ integralAdeles (𝓞 E) E := fun i j ↦ by
    simp only [kCoord_def, Matrix.mul_one, conjTranspose_apply]
    exact star_mem_integralAdeles_iff.2 ((hD.finiteSplitting_mem_integralAdeles j).2.2 i)
  -- the vector is `k_D` applied to the constant `κ⁻¹ t`, indexed by `n' × Unit`
  have hz : u⁻¹ • vec (D.finiteSplitting.k * scalar Unit t₀)ᵀ =
      fun q ↦ (D.finiteSplitting.k *ᵥ fun _ ↦ (↑u⁻¹ * t₀ : 𝔸ᶠ[E])) q.1 := by
    ext ⟨i, ⟨⟩⟩
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    simp only [vec, transpose_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.univ_unique,
      Finset.sum_singleton, scalar_apply, diagonal_apply_eq]
    exact mul_left_comm _ _ _
  rw [hz]
  calc _ ↔ (D.finiteSplitting.k *ᵥ fun _ ↦ (↑u⁻¹ * t₀ : 𝔸ᶠ[E])) ∈ integralBox (K := E) Q := by
        simp only [mem_integralBox_iff_forall_mem, Prod.forall]
        exact ⟨fun h i ↦ h i (), fun h i _ ↦ h i⟩
    _ ↔ (fun _ : Unit ↦ (↑u⁻¹ * t₀ : 𝔸ᶠ[E])) ∈ integralBox (K := E) Q :=
        mulVec_mem_integralBox_iff_of_mul_eq_one hk hkc D.finiteSplitting.kCoord_mul_k
    _ ↔ _ := by
        rw [mem_integralBox_iff_forall_mem]
        exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

include hD in
/-- For a base-adapted splitting `D` along a line, `κ⁻¹ t lCoord_D` is integral at the places of
`Q` exactly when `κ⁻¹ t` is: the row `lCoord_D = k_D^*` is integral, with integral right inverse
`l_D`. -/
theorem IsBaseAdapted.smul_vec_scalar_mul_lCoord_mem_integralBox_iff (u : (𝔸ᶠ[E])ˣ)
    (t₀ : 𝔸ᶠ[E]) (Q : Set (HeightOneSpectrum (𝓞 E))) :
    u⁻¹ • vec (scalar Unit t₀ * D.finiteSplitting.lCoord)ᵀ ∈ integralBox (K := E) Q ↔
      ∀ w ∈ Q, (↑u⁻¹ * t₀ : 𝔸ᶠ[E]) w ∈ w.adicCompletionIntegers E := by
  have hl : ∀ i j, D.finiteSplitting.lᵀ i j ∈ integralAdeles (𝓞 E) E :=
    fun i j ↦ (hD.finiteSplitting_mem_integralAdeles j).2.2 i
  have hlc : ∀ i j, D.finiteSplitting.lCoordᵀ i j ∈ integralAdeles (𝓞 E) E := fun i j ↦ by
    simp only [transpose_apply, lCoord_def, Matrix.mul_one, conjTranspose_apply]
    exact star_mem_integralAdeles_iff.2 ((hD.finiteSplitting_mem_integralAdeles i).1 j)
  have hll : D.finiteSplitting.lᵀ * D.finiteSplitting.lCoordᵀ = 1 := by
    rw [← transpose_mul, D.finiteSplitting.lCoord_mul_l, transpose_one]
  -- the vector is `lCoord_Dᵀ` applied to the constant `κ⁻¹ t`, indexed by `Unit × n'`
  have hz : u⁻¹ • vec (scalar Unit t₀ * D.finiteSplitting.lCoord)ᵀ =
      fun q ↦ (D.finiteSplitting.lCoordᵀ *ᵥ fun _ ↦ (↑u⁻¹ * t₀ : 𝔸ᶠ[E])) q.2 := by
    ext ⟨⟨⟩, j⟩
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul]
    simp only [vec, transpose_apply, Matrix.mul_apply, mulVec, dotProduct, Finset.univ_unique,
      Finset.sum_singleton, scalar_apply, diagonal_apply_eq]
    rw [mul_comm (D.finiteSplitting.lCoord () j), mul_assoc]
  rw [hz]
  calc _ ↔ (D.finiteSplitting.lCoordᵀ *ᵥ fun _ ↦ (↑u⁻¹ * t₀ : 𝔸ᶠ[E])) ∈ integralBox (K := E) Q := by
        simp only [mem_integralBox_iff_forall_mem, Prod.forall]
        exact ⟨fun h j ↦ h () j, fun h _ j ↦ h j⟩
    _ ↔ (fun _ : Unit ↦ (↑u⁻¹ * t₀ : 𝔸ᶠ[E])) ∈ integralBox (K := E) Q :=
        mulVec_mem_integralBox_iff_of_mul_eq_one hlc hl hll
    _ ↔ _ := by
        rw [mem_integralBox_iff_forall_mem]
        exact ⟨fun h ↦ h (), fun h _ ↦ h⟩

end TauCeti.IsotropicSplitting
