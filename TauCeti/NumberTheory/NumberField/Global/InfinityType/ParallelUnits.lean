/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units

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

variable {F K : Type*} [Field F]

section

variable [CommRing K]

/-- The character of integer units with the prescribed weights at the embeddings into `K`. -/
def unitWeightCharacter [Fintype (F →+* K)] (m : (F →+* K) → ℤ) : (𝓞 F)ˣ →* Kˣ :=
  let e := RingHom.equivIntAlgHom F K
  letI := Fintype.ofEquiv _ e
  (algebraicCharacter ℤ F K (m ∘ e.symm)).comp
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom)

variable [Fintype (F →+* K)]

/-- The character evaluated as a product in the group of units of the coefficient ring. -/
theorem unitWeightCharacter_apply (m : (F →+* K) → ℤ) (u : (𝓞 F)ˣ) :
    unitWeightCharacter m u =
      ∏ σ : F →+* K, Units.map σ.toMonoidHom
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) ^ m σ := by
  let := Fintype.ofEquiv _ (RingHom.equivIntAlgHom F K)
  rw [unitWeightCharacter, MonoidHom.comp_apply, algebraicCharacter_apply]
  exact Fintype.prod_equiv (RingHom.equivIntAlgHom F K).symm _ _ fun _ ↦ rfl

/-- The zero weight gives the trivial character. -/
@[simp]
theorem unitWeightCharacter_zero :
    unitWeightCharacter (0 : (F →+* K) → ℤ) = 1 := by
  simp only [unitWeightCharacter, Pi.zero_comp, algebraicCharacter_zero, MonoidHom.one_comp]

/-- Adding weights multiplies the characters. -/
@[simp]
theorem unitWeightCharacter_add (m n : (F →+* K) → ℤ) :
    unitWeightCharacter (m + n) = unitWeightCharacter m * unitWeightCharacter n := by
  simp only [unitWeightCharacter, Pi.add_comp, algebraicCharacter_add, MonoidHom.mul_comp]

/-- Negating a weight inverts its character. -/
@[simp]
theorem unitWeightCharacter_neg (m : (F →+* K) → ℤ) :
    unitWeightCharacter (-m) = (unitWeightCharacter m)⁻¹ := by
  simp only [unitWeightCharacter, Pi.neg_comp, algebraicCharacter_neg, MonoidHom.inv_comp]

end

variable [Field K] [Fintype (F →+* K)]

/-- The underlying value of the unit weight character is the product of the embedding powers. -/
@[simp]
theorem coe_unitWeightCharacter_apply (m : (F →+* K) → ℤ) (u : (𝓞 F)ˣ) :
    (unitWeightCharacter m u : K) = ∏ σ : F →+* K, σ (((u : 𝓞 F) : F)) ^ m σ := by
  let := Fintype.ofEquiv _ (RingHom.equivIntAlgHom F K)
  rw [unitWeightCharacter, MonoidHom.comp_apply, coe_algebraicCharacter_apply]
  exact Fintype.prod_equiv (RingHom.equivIntAlgHom F K).symm _ _ fun _ ↦ rfl

variable [NumberField F] [CharZero K]

/-- The kernel of a unit character is unchanged when we transport the embeddings through
the normal closure of `F` in the coefficient field to `ℂ`. -/
private theorem exists_equiv_unitWeightCharacter_ker
    (hK : Fintype.card (F →+* K) = Module.finrank ℚ F) (m : (F →+* K) → ℤ) :
    ∃ e : (F →+* K) ≃ (F →+* ℂ),
      (unitWeightCharacter m).ker =
        ((embeddingCharacter (m ∘ e.symm)).comp
          (Units.map (algebraMap (𝓞 F) F).toMonoidHom)).ker := by
  classical
  let D := IntermediateField.normalClosure ℚ F K
  let ι : D →+* ℂ := (IsAlgClosed.lift : D →ₐ[ℚ] ℂ).toRingHom
  let l : (F →+* K) ≃ (F →+* D) :=
    ((RingHom.equivRatAlgHom F K).trans (normalClosure.algHomEquiv ℚ F K).symm).trans
      (RingHom.equivRatAlgHom F D).symm
  let b : (F →+* K) → (F →+* ℂ) := fun σ ↦ ι.comp (l σ)
  have hl (σ : F →+* K) (x : F) : (l σ x : K) = σ x := rfl
  have hb : Function.Bijective b := by
    apply (Fintype.bijective_iff_injective_and_card b).2
    refine ⟨?_, ?_⟩
    · intro σ τ h
      exact l.injective ((RingHom.cancel_left ι.injective).mp h)
    · rw [hK, NumberField.Embeddings.card]
  let e := Equiv.ofBijective b hb
  let μ : GlobalNumberFields.AlgebraicInfinityType F := m ∘ e.symm
  let χ := μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 F) F).toMonoidHom)
  have hval (u : (𝓞 F)ˣ) :
      (χ u : ℂ) = ι (∏ σ : F →+* K, l σ (((u : 𝓞 F) : F)) ^ m σ) :=
    ι.coe_embeddingCharacter_comp_symm_of_equiv l e (fun _ ↦ rfl) m
      (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
  refine ⟨e, ?_⟩
  ext u
  let j : D →+* K := algebraMap D K
  let z : D := ∏ σ : F →+* K, l σ (((u : 𝓞 F) : F)) ^ m σ
  have h : (unitWeightCharacter m u : K) = j z := by
    rw [coe_unitWeightCharacter_apply]
    unfold z
    rw [map_prod]
    simp only [j, map_zpow₀, IntermediateField.algebraMap_apply, hl]
  simp only [MonoidHom.mem_ker]
  unfold χ μ at hval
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
