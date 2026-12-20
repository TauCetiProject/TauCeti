/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Parallel weights on units

For a totally real number field, a monomial in its embeddings into a characteristic-zero
coefficient field containing all embeddings has finite image on units exactly for constant
weights.
We use Dirichlet's unit theorem in the complex embedding criterion.
-/

public section
noncomputable section

open NumberField

namespace TauCeti.NumberField

open GlobalNumberFields.AlgebraicInfinityType

variable {F K : Type*} [Field F] [Field K]

/-- The character of integer units with the prescribed weights at the embeddings into `K`. -/
def unitWeightCharacter [Fintype (F →+* K)] (m : (F →+* K) → ℤ) : (𝓞 F)ˣ →* Kˣ :=
  ∏ σ : F →+* K,
    ((Units.map σ.toMonoidHom).comp
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom)) ^ m σ

/-- The underlying value of the unit weight character is the product of the embedding powers. -/
@[simp]
theorem coe_unitWeightCharacter [Fintype (F →+* K)] (m : (F →+* K) → ℤ) (u : (𝓞 F)ˣ) :
    (unitWeightCharacter m u : K) = ∏ σ : F →+* K, σ (((u : 𝓞 F) : F)) ^ m σ := by
  classical
  simp [unitWeightCharacter]

variable [NumberField F] [CharZero K] [Fintype (F →+* K)]

private def liftEmbedding (σ : F →+* K) : F →+* algebraicClosure ℚ K where
  toFun x := ⟨σ x, mem_algebraicClosure_iff'.2
    ((IsIntegral.of_finite ℚ x).map σ.toRatAlgHom)⟩
  map_one' := Subtype.ext (map_one σ)
  map_mul' x y := Subtype.ext (map_mul σ x y)
  map_zero' := Subtype.ext (map_zero σ)
  map_add' x y := Subtype.ext (map_add σ x y)

/-- The kernel of a unit character is unchanged when we transport the embeddings through
the relative algebraic closure of `ℚ` in the coefficient field to `ℂ`. -/
theorem exists_equiv_unitWeightCharacter_ker
    (hK : Fintype.card (F →+* K) = Module.finrank ℚ F) (m : (F →+* K) → ℤ) :
    ∃ e : (F →+* K) ≃ (F →+* ℂ),
      (unitWeightCharacter m).ker =
        ((embeddingCharacter (m ∘ e.symm)).comp
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom)).ker := by
  classical
  let D := algebraicClosure ℚ K
  let ι : D →+* ℂ := (IsAlgClosed.lift : D →ₐ[ℚ] ℂ).toRingHom
  let l : (F →+* K) → (F →+* D) := liftEmbedding
  let b : (F →+* K) → (F →+* ℂ) := fun σ ↦ ι.comp (l σ)
  have hl (σ : F →+* K) (x : F) : (l σ x : K) = σ x := rfl
  have hb : Function.Bijective b := by
    apply (Fintype.bijective_iff_injective_and_card b).2
    refine ⟨?_, ?_⟩
    · intro σ τ h
      ext x
      have hx : l σ x = l τ x := ι.injective (DFunLike.congr_fun h x)
      exact (hl σ x).symm.trans ((congrArg (fun z : D ↦ (z : K)) hx).trans (hl τ x))
    · rw [hK, NumberField.Embeddings.card]
  let e := Equiv.ofBijective b hb
  let μ : GlobalNumberFields.AlgebraicInfinityType F := m ∘ e.symm
  let χ := μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 F) F).toMonoidHom)
  have hval (u : (𝓞 F)ˣ) :
      (χ u : ℂ) = ι (∏ σ : F →+* K, l σ (((u : 𝓞 F) : F)) ^ m σ) := by
    -- Unfold the composite only at this unit to expose the embedding product.
    rw [show (χ u : ℂ) = ∏ τ : F →+* ℂ, τ (((u : 𝓞 F) : F)) ^ μ τ from
      coe_embeddingCharacter_apply μ _]
    rw [map_prod]
    refine (Fintype.prod_equiv e _ _ fun σ ↦ ?_).symm
    simp [e, b, μ, map_zpow₀]
  refine ⟨e, ?_⟩
  ext u
  let j : D →+* K := algebraMap D K
  let z : D := ∏ σ : F →+* K, l σ (((u : 𝓞 F) : F)) ^ m σ
  have h : (unitWeightCharacter m u : K) = j z := by
    rw [coe_unitWeightCharacter]
    unfold z
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ ↦ (map_zpow₀ j (l σ (((u : 𝓞 F) : F))) (m σ)).symm
  change unitWeightCharacter m u = 1 ↔ χ u = 1
  rw [← Units.val_eq_one, ← Units.val_eq_one, h, hval, map_eq_one_iff j j.injective,
    map_eq_one_iff ι ι.injective]

/-- A unit monomial on a totally real field has finite-index kernel exactly when its weights
are constant. The cardinality hypothesis requires all embeddings into the coefficient field. -/
theorem finiteIndex_unitWeightCharacter_ker_iff [IsTotallyReal F]
    (hK : Fintype.card (F →+* K) = Module.finrank ℚ F) (m : (F →+* K) → ℤ) :
    (unitWeightCharacter m).ker.FiniteIndex ↔ ∃ w : ℤ, ∀ σ, m σ = w := by
  classical
  obtain ⟨e, hker⟩ := exists_equiv_unitWeightCharacter_ker hK m
  let μ : GlobalNumberFields.AlgebraicInfinityType F := m ∘ e.symm
  have hc (τ : F →+* ℂ) : ComplexEmbedding.conjugate τ = τ :=
    ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal τ)
  rw [hker]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (forall_norm_embeddingCharacter_units_eq_one_iff μ).mp
      (norm_embeddingCharacter_units_eq_one_of_finiteIndex μ h)
    refine ⟨w / 2, fun σ ↦ ?_⟩
    have hs (τ : F →+* ℂ) : μ τ + μ τ = w := by simpa [hc] using hw τ
    have h1 := hs (e σ)
    have h2 : μ (e σ) = m σ := by simp [μ]
    rw [h2] at h1
    omega
  · rintro ⟨w, hw⟩
    have hμ : ∀ τ, μ τ = w := fun τ ↦ hw (e.symm τ)
    have hbc : baseChange F μ = μ := by
      ext τ
      simp only [baseChange_apply]
      exact (hμ _).trans (hμ _).symm
    have hsum : ∃ z : ℤ, ∀ τ, μ τ + μ (ComplexEmbedding.conjugate τ) = z :=
      ⟨w + w, fun τ ↦ by rw [hμ, hμ]⟩
    simpa only [hbc] using
      (finiteIndex_embeddingCharacter_units_ker_baseChange
        (K := F) (Or.inl inferInstance) μ hsum)

end TauCeti.NumberField
