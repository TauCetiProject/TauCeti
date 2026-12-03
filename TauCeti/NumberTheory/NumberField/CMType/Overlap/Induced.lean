/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Overlap.Descent
import Mathlib.Algebra.BigOperators.Ring.Nat
import TauCeti.Algebra.Ring.Aut
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.FieldTheory.IsAlgClosed.Automorphism
import TauCeti.NumberTheory.NumberField.ComplexEmbedding.Extension

/-!
# Overlap characters of induced CM types

Inducing a CM type `Φ` on `E₀` along `f : E₀ →+* E` (`TauCeti.CMType.induced`) multiplies its
overlap character by the number of extensions of each complex embedding along `f`. For a finite
extension of fields `K / F` every complex embedding of `F` has `[K : F]` extensions, so the
character of the induced type `Φ_K` is `[K : F]` times that of `Φ`:
`a⁰_{Φ_K} = [K : F] · a⁰_Φ`. Together with product additivity
(`TauCeti.CMType.galoisAverageOverlap_prod`), this computes the overlap character of a product of
CM types induced from subfields in terms of the characters of the original types.

## Main results

* `TauCeti.CMType.overlap_induced`, `TauCeti.CMType.averageOverlap_induced`: if every complex
  embedding of `E₀` has exactly `n` extensions along `f`, then `a_{Φ_E} = n · a_Φ` and
  `a⁰_{Φ_E} = n · a⁰_Φ`.
* `TauCeti.CMType.overlap_induced_algebraMap`, `TauCeti.CMType.averageOverlap_induced_algebraMap`:
  for a finite field extension `K / F`, the same with `n = [K : F]`.
* `TauCeti.CMType.galoisAverageOverlap_induced`,
  `TauCeti.CMType.galoisAverageOverlap_induced_algebraMap`: the corresponding identities of CM
  class functions on the absolute Galois group of `ℚ`.

## References

* F. Andreatta, E. Z. Goren, B. Howard, K. Madapusi Pera, *Faltings heights of abelian varieties
  with complex multiplication*, Ann. of Math. 187 (2018), §9.
* P. Colmez, *Périodes des variétés abéliennes à multiplication complexe*, Ann. of Math. 138
  (1993), §0.
-/

public section

open Module _root_.NumberField Finset

namespace TauCeti.CMType

variable {E₀ E : Type*} [CommRing E₀] [CommRing E] [StarCompCommute E₀] [StarCompCommute E]

omit [StarCompCommute E₀] [StarCompCommute E] in
/-- If `E` has finitely many complex embeddings and each complex embedding of `E₀` has exactly
`n` extensions along `f`, then either `n = 0` and `E` has no complex embeddings, or `E₀` has
finitely many complex embeddings. -/
private theorem isEmpty_or_finite_of_natCard_eq [Finite (E →+* ℂ)] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) :
    (n = 0 ∧ IsEmpty (E →+* ℂ)) ∨ Finite (E₀ →+* ℂ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .inl ⟨rfl, ⟨fun ψ ↦ (Finite.card_eq_zero_iff.mp (hf (ψ.comp f))).false ⟨ψ, rfl⟩⟩⟩
  · exact .inr <| Finite.of_surjective (fun ψ : E →+* ℂ ↦ ψ.comp f) fun φ ↦
      have ⟨ψ, hψ⟩ := (Nat.card_pos_iff.mp ((hf φ).symm ▸ hn)).1.some
      ⟨ψ, hψ⟩

omit [StarCompCommute E₀] in
/-- Every overlap on a ring without complex embeddings vanishes. -/
private theorem overlap_eq_zero_of_isEmpty [IsEmpty (E →+* ℂ)] (Ψ : CMType E) (σ : RingAut ℂ) :
    Ψ.overlap σ = 0 := by
  rw [overlap_def, Set.eq_empty_of_isEmpty (_ ∩ _), Set.ncard_empty]

/-- **Overlaps of induced types.** If every complex embedding of `E₀` has exactly `n` extensions
along `f : E₀ →+* E`, then inducing along `f` multiplies the overlap by `n`:
`a_{Φ_E}(σ) = n · a_Φ(σ)`. -/
theorem overlap_induced [Finite (E →+* ℂ)] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) (Φ : CMType E₀)
    (σ : RingAut ℂ) : (Φ.induced f).overlap σ = n * Φ.overlap σ := by
  classical
  obtain ⟨rfl, _⟩ | _ := isEmpty_or_finite_of_natCard_eq hf
  · rw [overlap_eq_zero_of_isEmpty, zero_mul]
  have := Fintype.ofFinite (E₀ →+* ℂ)
  -- The embeddings counted on the left are those whose restriction along `f` is counted on the
  -- right; count them fibrewise over their restrictions.
  have h : {ψ : E →+* ℂ | ψ ∈ Φ.induced f ∧ (σ : ℂ →+* ℂ).comp ψ ∈ Φ.induced f} =
      (·.comp f) ⁻¹' {φ | φ ∈ Φ ∧ (σ : ℂ →+* ℂ).comp φ ∈ Φ}.toFinset := by
    ext ψ
    simp [RingHom.comp_assoc]
  rw [overlap_eq_ncard, overlap_eq_ncard, h, ← Nat.card_coe_set_eq,
    Finset.card_preimage_eq_sum_card_image_eq fun _ _ ↦ Set.toFinite _,
    Finset.sum_congr rfl fun φ _ ↦ hf φ, Finset.sum_const, smul_eq_mul, mul_comm,
    Set.ncard_eq_toFinset_card']

/-- **Averaged overlaps of induced types.** If every complex embedding of `E₀` has exactly `n`
extensions along `f : E₀ →+* E`, then inducing along `f` multiplies the conjugacy-averaged
overlap by `n`: `a⁰_{Φ_E}(σ) = n · a⁰_Φ(σ)`. -/
theorem averageOverlap_induced [Finite (E →+* ℂ)] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) (Φ : CMType E₀)
    (σ : RingAut ℂ) : (Φ.induced f).averageOverlap σ = n * Φ.averageOverlap σ := by
  classical
  obtain ⟨rfl, _⟩ | _ := isEmpty_or_finite_of_natCard_eq hf
  · simp [averageOverlap_def, overlap_eq_zero_of_isEmpty]
  -- Average both sides over one finite quotient through which `Aut(ℂ)` acts on the embeddings
  -- of both `E₀` and `E`.
  let ρ := (RingAut.toPermRingHom E₀ ℂ).prod (RingAut.toPermRingHom E ℂ)
  let π := ρ.rangeRestrict
  let := Fintype.ofFinite ρ.range
  obtain ⟨s, hs⟩ := ρ.rangeRestrict_surjective.hasRightInverse
  have hker (τ : RingAut ℂ) (hτ : π τ = 1) :
      RingAut.toPermRingHom E₀ ℂ τ = 1 ∧ RingAut.toPermRingHom E ℂ τ = 1 :=
    Prod.ext_iff.mp (congrArg Subtype.val hτ)
  have h₀ (τ : RingAut ℂ) (hτ : π τ = 1) (φ : E₀ →+* ℂ) : (τ : ℂ →+* ℂ).comp φ = φ := by
    simpa only [RingAut.toPermRingHom_apply, RingEquiv.toRingHom_eq_coe, Equiv.Perm.one_apply]
      using congrArg (fun p : Equiv.Perm (E₀ →+* ℂ) ↦ p φ) (hker τ hτ).1
  have h₁ (τ : RingAut ℂ) (hτ : π τ = 1) (ψ : E →+* ℂ) : (τ : ℂ →+* ℂ).comp ψ = ψ := by
    simpa only [RingAut.toPermRingHom_apply, RingEquiv.toRingHom_eq_coe, Equiv.Perm.one_apply]
      using congrArg (fun p : Equiv.Perm (E →+* ℂ) ↦ p ψ) (hker τ hτ).2
  rw [averageOverlap_eq_inv_card_mul_sum π h₁ hs, averageOverlap_eq_inv_card_mul_sum π h₀ hs]
  simp only [overlap_induced hf, Nat.cast_mul, ← Finset.mul_sum]
  ring

/-! ### Induction along a finite field extension -/

section Field

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K]

/-- A finite extension `K / F` has exactly `[K : F]` complex embeddings restricting to each
complex embedding of `F`. -/
private theorem natCard_comp_algebraMap (φ : F →+* ℂ) :
    Nat.card {ψ : K →+* ℂ // ψ.comp (algebraMap F K) = φ} = finrank F K :=
  (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ ComplexEmbedding.liesOver_iff)).symm.trans
    (ComplexEmbedding.natCard_extension K φ)

variable [StarCompCommute F] [StarCompCommute K] [Finite (K →+* ℂ)]

/-- Inducing a CM type along a finite field extension `K / F` multiplies its overlap by the
degree: `a_{Φ_K}(σ) = [K : F] · a_Φ(σ)`. -/
@[simp]
theorem overlap_induced_algebraMap (Φ : CMType F) (σ : RingAut ℂ) :
    (Φ.induced (algebraMap F K)).overlap σ = finrank F K * Φ.overlap σ :=
  overlap_induced natCard_comp_algebraMap Φ σ

/-- Inducing a CM type along a finite field extension `K / F` multiplies its conjugacy-averaged
overlap by the degree: `a⁰_{Φ_K}(σ) = [K : F] · a⁰_Φ(σ)`. -/
@[simp]
theorem averageOverlap_induced_algebraMap (Φ : CMType F) (σ : RingAut ℂ) :
    (Φ.induced (algebraMap F K)).averageOverlap σ = finrank F K * Φ.averageOverlap σ :=
  averageOverlap_induced natCard_comp_algebraMap Φ σ

end Field

/-! ### The induced CM class function on the absolute Galois group -/

variable (Ω : Type*) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] [Algebra Ω ℂ]

/-- If every complex embedding of `E₀` has exactly `n` extensions along `f : E₀ →+* E`, the
overlap character of the induced type on the absolute Galois group of `ℚ` is `n` times that
of `Φ`. -/
theorem galoisAverageOverlap_induced [Algebra ℚ E₀] [FiniteDimensional ℚ E₀] [Algebra ℚ E]
    [FiniteDimensional ℚ E] {f : E₀ →+* E} {n : ℕ}
    (hf : ∀ φ : E₀ →+* ℂ, Nat.card {ψ : E →+* ℂ // ψ.comp f = φ} = n) (Φ : CMType E₀) :
    galoisAverageOverlap Ω (Φ.induced f) = n • galoisAverageOverlap Ω Φ := by
  have : Finite (E →+* ℂ) := (RingHom.equivRatAlgHom E ℂ).finite_iff.mpr inferInstance
  ext g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective_of_isAlgClosed (Ω := ℂ) g
  simp only [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, Submodule.coe_smul_of_tower,
    Pi.smul_apply, galoisAverageOverlap_restrictNormal, averageOverlap_induced hf, nsmul_eq_mul]

/-- For number fields `F ⊆ K`, the overlap character of the type induced from `Φ` on the
absolute Galois group of `ℚ` is `[K : F]` times that of `Φ`. -/
@[simp]
theorem galoisAverageOverlap_induced_algebraMap {F K : Type*} [Field F] [Field K]
    [NumberField F] [NumberField K] [Algebra F K] [StarCompCommute F] [StarCompCommute K]
    (Φ : CMType F) :
    galoisAverageOverlap Ω (Φ.induced (algebraMap F K)) =
      finrank F K • galoisAverageOverlap Ω Φ :=
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  galoisAverageOverlap_induced Ω natCard_comp_algebraMap Φ

end TauCeti.CMType
