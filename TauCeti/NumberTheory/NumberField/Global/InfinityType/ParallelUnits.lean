/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units
public import TauCeti.NumberTheory.NumberField.Embeddings
public import TauCeti.RingTheory.AlgebraicCharacter

/-!
# Parallel weights on units

For a number field without CM subfields, a monomial in its embeddings into a characteristic-zero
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
  let e := RingHom.equivIntAlgHom F K
  letI := Fintype.ofEquiv _ e
  (algebraicCharacter ℤ F K (m ∘ e.symm)).comp
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom)

/-- The underlying value of the unit weight character is the product of the embedding powers. -/
@[simp]
theorem coe_unitWeightCharacter [Fintype (F →+* K)] (m : (F →+* K) → ℤ) (u : (𝓞 F)ˣ) :
    (unitWeightCharacter m u : K) = ∏ σ : F →+* K, σ (((u : 𝓞 F) : F)) ^ m σ := by
  let := Fintype.ofEquiv _ (RingHom.equivIntAlgHom F K)
  rw [unitWeightCharacter, MonoidHom.comp_apply, coe_algebraicCharacter_apply]
  exact Fintype.prod_equiv (RingHom.equivIntAlgHom F K).symm _ _ fun _ ↦ rfl

variable [Fintype (F →+* K)]

/-- The zero weight gives the trivial character. -/
@[simp]
theorem unitWeightCharacter_zero :
    unitWeightCharacter (0 : (F →+* K) → ℤ) = 1 := by
  ext u
  simp

/-- Adding weights multiplies the characters. -/
@[simp]
theorem unitWeightCharacter_add (m n : (F →+* K) → ℤ) :
    unitWeightCharacter (m + n) = unitWeightCharacter m * unitWeightCharacter n := by
  simp only [unitWeightCharacter, Pi.add_comp, algebraicCharacter_add]
  rfl

/-- Negating a weight inverts its character. -/
@[simp]
theorem unitWeightCharacter_neg (m : (F →+* K) → ℤ) :
    unitWeightCharacter (-m) = (unitWeightCharacter m)⁻¹ := by
  simp only [unitWeightCharacter, Pi.neg_comp, algebraicCharacter_neg]
  rfl

variable [NumberField F] [CharZero K]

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
  let l : (F →+* K) → (F →+* D) := RingHom.codRestrictAlgebraicClosure
  let b : (F →+* K) → (F →+* ℂ) := fun σ ↦ ι.comp (l σ)
  have hl (σ : F →+* K) (x : F) : (l σ x : K) = σ x :=
    σ.coe_codRestrictAlgebraicClosure_apply x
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
    simp only [j, map_zpow₀, IntermediateField.algebraMap_apply, hl]
  simp only [MonoidHom.mem_ker]
  rw [show (embeddingCharacter (m ∘ e.symm)).comp
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom) = χ from rfl]
  rw [← Units.val_eq_one, ← Units.val_eq_one, h, hval, map_eq_one_iff j j.injective,
    map_eq_one_iff ι ι.injective]

/-- Without CM subfields a unit monomial has finite-index kernel precisely for constant
weights, provided the coefficient field contains all embeddings. -/
theorem finiteIndex_unitWeightCharacter_ker_iff_of_forall_not_isCMField
    (hF : ∀ E : Subfield F, ¬ IsCMField E)
    (hK : Fintype.card (F →+* K) = Module.finrank ℚ F) (m : (F →+* K) → ℤ) :
    (unitWeightCharacter m).ker.FiniteIndex ↔ ∃ w : ℤ, ∀ σ, m σ = w := by
  obtain ⟨e, hker⟩ := exists_equiv_unitWeightCharacter_ker hK m
  rw [hker, finiteIndex_embeddingCharacter_units_ker_iff_of_forall_not_isCMField hF]
  refine exists_congr fun w ↦ ⟨fun h σ ↦ ?_, fun h ↦ funext fun τ ↦ h (e.symm τ)⟩
  simpa using congrFun h (e σ)

/-- On a totally real field a unit monomial has finite-index kernel exactly for parallel
weights, provided the coefficient field contains all embeddings. -/
theorem finiteIndex_unitWeightCharacter_ker_iff [IsTotallyReal F]
    (hK : Fintype.card (F →+* K) = Module.finrank ℚ F) (m : (F →+* K) → ℤ) :
    (unitWeightCharacter m).ker.FiniteIndex ↔ ∃ w : ℤ, ∀ σ, m σ = w :=
  finiteIndex_unitWeightCharacter_ker_iff_of_forall_not_isCMField
    (fun E _ ↦ IsTotallyComplex.not_isTotallyReal (K := E) inferInstance) hK m

end TauCeti.NumberField
