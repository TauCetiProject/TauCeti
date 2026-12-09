/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Critical
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units

/-!
# Critical infinity types trivial on a subgroup of units

An algebraic infinity type is admissible for a subgroup of integer units when its embedding
monomial is trivial on that subgroup. Its criticality may be tested for a specified CM type,
or by asking that its negative support be a CM type. For a finite-index subgroup, Weil's
classification implies that a critical admissible type and its negative support both descend
to the maximal CM subfield. This allows the coefficient indices to come from the CM subfield
even when the ambient field itself is not CM.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, arXiv:1912.03657v4, §1.1, Definition 1.2 and Notation 1.3.
-/

public section

open NumberField ComplexEmbedding TauCeti.NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

variable {K : Type*} [Field K] [NumberField K]
variable {Γ : Subgroup (𝓞 K)ˣ} {μ : AlgebraicInfinityType K} {Φ : CMType K}

/-- The set of infinity types whose embedding monomial is trivial on the unit subgroup `Γ`
(the set `HCI_K(Γ)` when `Γ` has finite index). -/
def heckeTypes (Γ : Subgroup (𝓞 K)ˣ) : Set (AlgebraicInfinityType K) :=
  {μ | ∀ u ∈ Γ, μ.embeddingCharacter
    (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1}

/-- Membership in the set of admissible infinity types means triviality on every unit in `Γ`. -/
@[simp]
theorem mem_heckeTypes :
    μ ∈ heckeTypes Γ ↔ ∀ u ∈ Γ, μ.embeddingCharacter
      (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1 :=
  Iff.rfl

/-- The admissible infinity types whose negative support is a CM type. -/
def criticalTypes (Γ : Subgroup (𝓞 K)ˣ) : Set (AlgebraicInfinityType K) :=
  {μ ∈ heckeTypes Γ | μ.IsCritical}

/-- The admissible infinity types with negative support equal to `Φ`. -/
def criticalTypesFor (Γ : Subgroup (𝓞 K)ˣ) (Φ : CMType K) : Set (AlgebraicInfinityType K) :=
  {μ ∈ heckeTypes Γ | μ.IsCriticalFor Φ}

/-- A critical admissible type is trivial on `Γ` and has CM negative support. -/
@[simp]
theorem mem_criticalTypes :
    μ ∈ criticalTypes Γ ↔ μ ∈ heckeTypes Γ ∧ μ.IsCritical :=
  Iff.rfl

/-- Criticality for the specified CM type is the sign condition added to admissibility. -/
@[simp]
theorem mem_criticalTypesFor :
    μ ∈ criticalTypesFor Γ Φ ↔ μ ∈ heckeTypes Γ ∧ μ.IsCriticalFor Φ :=
  Iff.rfl

/-- For a critical type, imposing a CM type amounts to specifying its negative support. -/
theorem mem_criticalTypesFor_iff_eq_criticalCMType (hμ : μ.IsCritical) :
    μ ∈ criticalTypesFor Γ Φ ↔ μ ∈ criticalTypes Γ ∧ Φ = μ.criticalCMType hμ := by
  rw [mem_criticalTypesFor, mem_criticalTypes, isCriticalFor_iff_eq_criticalCMType hμ]
  simp [hμ]

/-- Passing to a smaller subgroup of units relaxes admissibility. -/
theorem heckeTypes_antitone : Antitone (heckeTypes (K := K)) :=
  fun _ _ h _ hμ ↦ mem_heckeTypes.mpr fun u hu ↦ mem_heckeTypes.mp hμ u (h hu)

/-- Passing to a smaller subgroup of units preserves admissible critical types. -/
theorem criticalTypes_antitone : Antitone (criticalTypes (K := K)) :=
  fun _ _ h _ hμ ↦ mem_criticalTypes.mpr
    ⟨heckeTypes_antitone h (mem_criticalTypes.mp hμ).1, (mem_criticalTypes.mp hμ).2⟩

/-- Passing to a smaller subgroup of units preserves admissible types for the same CM type. -/
theorem criticalTypesFor_antitone (Φ : CMType K) : Antitone (fun Γ ↦ criticalTypesFor Γ Φ) :=
  fun _ _ h _ hμ ↦ mem_criticalTypesFor.mpr
    ⟨heckeTypes_antitone h (mem_criticalTypesFor.mp hμ).1, (mem_criticalTypesFor.mp hμ).2⟩

/-- An infinity type admissible for a finite-index unit subgroup is a norm pullback from the
largest totally real or CM subfield, with constant sum on conjugate pairs there. -/
theorem exists_baseChange_eq_of_mem_heckeTypes [Γ.FiniteIndex] (hμ : μ ∈ heckeTypes Γ) :
    ∃ μ₀ : AlgebraicInfinityType (maximalRealOrCMSubfield K),
      (∃ w : ℤ, ∀ σ, μ₀ σ + μ₀ (conjugate σ) = w) ∧ baseChange K μ₀ = μ := by
  exact (finiteIndex_embeddingCharacter_units_ker_iff μ).mp
    (Subgroup.finiteIndex_of_le fun u hu ↦ MonoidHom.mem_ker.mpr (mem_heckeTypes.mp hμ u hu))

/-- The negative support and the infinity type itself descend together for a critical type
admissible for a finite-index unit subgroup. The largest totally real or CM subfield is then CM,
and the descended infinity type has constant sum on conjugate pairs. -/
theorem exists_baseChange_eq_of_mem_criticalTypesFor [Γ.FiniteIndex]
    (hμ : μ ∈ criticalTypesFor Γ Φ) :
    IsCMField (maximalRealOrCMSubfield K) ∧
      ∃ (Φ₀ : CMType (maximalRealOrCMSubfield K))
        (μ₀ : AlgebraicInfinityType (maximalRealOrCMSubfield K)),
        μ₀.IsCriticalFor Φ₀ ∧ (∃ w : ℤ, ∀ σ, μ₀ σ + μ₀ (conjugate σ) = w) ∧
          baseChange K μ₀ = μ ∧ Φ₀.induced (algebraMap _ K) = Φ := by
  obtain ⟨hunit, hcrit⟩ := mem_criticalTypesFor.mp hμ
  obtain ⟨μ₀, hw, hbase⟩ := exists_baseChange_eq_of_mem_heckeTypes hunit
  have h₀ : μ₀.IsCritical := isCritical_baseChange_iff.mp (hbase.symm ▸ hcrit.isCritical)
  have h₀crit := isCriticalFor_criticalCMType h₀
  refine ⟨?_, μ₀.criticalCMType h₀, μ₀, h₀crit, hw, hbase, ?_⟩
  · refine (isTotallyReal_or_isCMField_maximalRealOrCMSubfield K).resolve_left fun hreal ↦ ?_
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace (maximalRealOrCMSubfield K)))
    exact h₀crit.apply_star_ne v.embedding (congrArg μ₀
      (InfinitePlace.conjugate_embedding_eq_of_isReal (hreal.isReal v)))
  · have hlift := h₀crit.baseChange (L := K)
    rw [hbase] at hlift
    exact hlift.unique hcrit

/-- Without a CM subfield a finite-index unit subgroup admits no critical infinity types. -/
theorem criticalTypes_eq_empty_of_forall_not_isCMField [Γ.FiniteIndex]
    (hK : ∀ F : Subfield K, ¬ IsCMField F) :
    criticalTypes Γ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun μ hμ ↦ ?_
  obtain ⟨hunit, hcrit⟩ := mem_criticalTypes.mp hμ
  exact hK _ (exists_baseChange_eq_of_mem_criticalTypesFor
    (mem_criticalTypesFor.mpr ⟨hunit, isCriticalFor_criticalCMType hcrit⟩)).1

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
