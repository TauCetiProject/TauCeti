/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Critical
public import TauCeti.NumberTheory.NumberField.Global.InfinityType.Units

import TauCeti.NumberTheory.NumberField.Embeddings
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Critical infinity types trivial on a group of units

A weight can be used on unit orbits precisely when its embedding monomial is trivial on
the acting group `Γ`. We define the additive group `admissibleTypes Γ` (HCI), its subset
`criticalTypes Γ` (Crit), and the fibre `criticalTypesFor Γ Φ` (CI) with negative support
the specified CM type `Φ`. The indices belong to the weight itself, so restriction to a
smaller group of units leaves them unchanged.

For finite-index `Γ`, Weil's classification forces both the weight and its negative support
to descend to the largest totally real or CM subfield. Conversely every CM type induced
from there occurs, even for the full unit group. In particular `criticalTypes Γ` is nonempty
exactly when the field contains a CM subfield. This applies also to totally imaginary
fields which are not themselves CM.

## References

* G. Kings and J. Sprang, *Eisenstein–Kronecker classes, integrality of critical values of
  Hecke L-functions and p-adic interpolation*, arXiv:1912.03657v4, §1.1, Definition 1.2,
  Notation 1.3 and Proposition 1.5.
-/

public section

open NumberField TauCeti.NumberField
open scoped NumberField

namespace TauCeti.GlobalNumberFields.AlgebraicInfinityType

variable {K : Type*} [Field K] [NumberField K]

/-- The group HCI of infinity types whose monomials are trivial on `Γ`. For finite-index
`Γ` these are automatically Hecke types by Weil's classification. -/
def admissibleTypes (Γ : Subgroup (𝓞 K)ˣ) : AddSubgroup (AlgebraicInfinityType K) where
  carrier := {μ | ∀ u ∈ Γ, μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1}
  zero_mem' := by simp
  add_mem' := by
    intro μ ν hμ hν u hu
    rw [embeddingCharacter_add, MonoidHom.mul_apply, hμ u hu, hν u hu, one_mul]
  neg_mem' := by
    intro μ hμ u hu
    rw [embeddingCharacter_neg, MonoidHom.inv_apply, hμ u hu, inv_one]

/-- The set Crit of admissible types whose negative support is a CM type. -/
def criticalTypes (Γ : Subgroup (𝓞 K)ˣ) : Set (AlgebraicInfinityType K) :=
  {μ | μ ∈ admissibleTypes Γ ∧ μ.IsCritical}

/-- The set CI of admissible types critical for the chosen CM type `Φ`. -/
def criticalTypesFor (Γ : Subgroup (𝓞 K)ˣ) (Φ : CMType K) : Set (AlgebraicInfinityType K) :=
  {μ | μ ∈ admissibleTypes Γ ∧ μ.IsCriticalFor Φ}

variable {Γ : Subgroup (𝓞 K)ˣ} {μ : AlgebraicInfinityType K} {Φ : CMType K}

theorem mem_admissibleTypes_iff :
    μ ∈ admissibleTypes Γ ↔
      ∀ u ∈ Γ, μ.embeddingCharacter (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1 :=
  Iff.rfl

/-- Admissibility is containment in the kernel of the monomial on integer units. -/
theorem mem_admissibleTypes_iff_le_ker :
    μ ∈ admissibleTypes Γ ↔
      Γ ≤ (μ.embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)).ker :=
  ⟨fun h _ hu ↦ MonoidHom.mem_ker.mpr (mem_admissibleTypes_iff.mp h _ hu),
    fun h ↦ mem_admissibleTypes_iff.mpr fun _ hu ↦ MonoidHom.mem_ker.mp (h hu)⟩

@[simp]
theorem mem_criticalTypes_iff :
    μ ∈ criticalTypes Γ ↔ μ ∈ admissibleTypes Γ ∧ μ.IsCritical :=
  Iff.rfl

@[simp]
theorem mem_criticalTypesFor_iff :
    μ ∈ criticalTypesFor Γ Φ ↔ μ ∈ admissibleTypes Γ ∧ μ.IsCriticalFor Φ :=
  Iff.rfl

/-- The fibre over `Φ` consists exactly of the admissible critical types with CM type `Φ`. -/
theorem mem_criticalTypesFor_iff_exists_criticalCMType_eq :
    μ ∈ criticalTypesFor Γ Φ ↔ ∃ h : μ ∈ criticalTypes Γ,
      μ.criticalCMType (mem_criticalTypes_iff.mp h).2 = Φ := by
  constructor
  · intro h
    obtain ⟨ha, hc⟩ := mem_criticalTypesFor_iff.mp h
    exact ⟨mem_criticalTypes_iff.mpr ⟨ha, hc.isCritical⟩,
      (isCriticalFor_iff_eq_criticalCMType hc.isCritical |>.mp hc).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨ha, hc⟩ := mem_criticalTypes_iff.mp h
    exact mem_criticalTypesFor_iff.mpr ⟨ha, isCriticalFor_criticalCMType hc⟩

/-- Restricting the unit group preserves admissibility. -/
theorem antitone_admissibleTypes : Antitone (admissibleTypes (K := K)) :=
  fun _ _ h _ hμ ↦ mem_admissibleTypes_iff_le_ker.mpr
    (h.trans (mem_admissibleTypes_iff_le_ker.mp hμ))

/-- Critical admissible weights remain critical on smaller unit groups. -/
theorem antitone_criticalTypes : Antitone (criticalTypes (K := K)) := by
  intro Γ Γ' h μ hμ
  rw [mem_criticalTypes_iff] at hμ ⊢
  exact ⟨antitone_admissibleTypes h hμ.1, hμ.2⟩

/-- Restriction of the group preserves the fibre for each specified CM type. -/
theorem antitone_criticalTypesFor (Φ : CMType K) :
    Antitone fun Γ ↦ criticalTypesFor Γ Φ := by
  intro Γ Γ' h μ hμ
  rw [mem_criticalTypesFor_iff] at hμ ⊢
  exact ⟨antitone_admissibleTypes h hμ.1, hμ.2⟩

/-- Constant exponents are admissible on every unit subgroup of a totally imaginary field. -/
@[simp]
theorem const_mem_admissibleTypes [IsTotallyComplex K] (n : ℤ) :
    (fun _ ↦ n) ∈ admissibleTypes Γ := by
  refine mem_admissibleTypes_iff.mpr fun u _ ↦ Units.ext ?_
  rw [coe_embeddingCharacter_apply, Finset.prod_zpow, ← algebraMap_norm_eq_prod_embeddings,
    Units.coe_map, RingHom.coe_toMonoidHom, ← Algebra.coe_norm_int,
    u.norm_eq_one_of_isTotallyPositive (by simp)]
  simp

/-! ## Descent and existence -/

variable [Γ.FiniteIndex]

/-- Without a CM subfield, the admissible types of a totally imaginary field are exactly
the constant ones. -/
theorem mem_admissibleTypes_iff_of_forall_not_isCMField [IsTotallyComplex K]
    (hK : ∀ F : Subfield K, ¬ IsCMField F) :
    μ ∈ admissibleTypes Γ ↔ ∃ n : ℤ, μ = fun _ ↦ n := by
  refine ⟨fun h ↦ (finiteIndex_embeddingCharacter_units_ker_iff_of_forall_not_isCMField hK μ).mp
    (Subgroup.finiteIndex_of_le (mem_admissibleTypes_iff_le_ker.mp h)), ?_⟩
  rintro ⟨n, rfl⟩
  exact const_mem_admissibleTypes n

/-- An admissible critical weight descends with its CM type and parallel conjugate sum.
The CM type downstairs rules out the totally real case of Weil's classification. -/
theorem exists_baseChange_of_mem_criticalTypesFor (h : μ ∈ criticalTypesFor Γ Φ) :
    ∃ (μ₀ : AlgebraicInfinityType (maximalRealOrCMSubfield K))
      (Φ₀ : CMType (maximalRealOrCMSubfield K)),
      μ₀.IsCriticalFor Φ₀ ∧ (∃ w : ℤ, ∀ σ, μ₀ σ + μ₀ (star σ) = w) ∧
      baseChange K μ₀ = μ ∧ Φ₀.induced (algebraMap _ K) = Φ := by
  obtain ⟨ha, hc⟩ := mem_criticalTypesFor_iff.mp h
  obtain ⟨μ₀, hw, rfl⟩ := (finiteIndex_embeddingCharacter_units_ker_iff μ).mp
    (Subgroup.finiteIndex_of_le (mem_admissibleTypes_iff_le_ker.mp ha))
  have h₀ := isCritical_baseChange_iff.mp hc.isCritical
  have hΦ := isCriticalFor_criticalCMType h₀
  exact ⟨μ₀, _, hΦ, hw, rfl, hΦ.baseChange.unique hc⟩

omit [Γ.FiniteIndex] in
/-- Every CM type induced from a CM field supports an admissible critical type even
for the full unit group. A positive multiple of the weight with `α = 1`, `β = 0`
annihilates the finite image on units without changing its negative support. -/
theorem criticalTypesFor_induced_nonempty {F : Type*} [Field F] [CharZero F] [IsCMField F]
    [Algebra F K] (Φ₀ : CMType F) :
    (criticalTypesFor Γ (Φ₀.induced (algebraMap F K))).Nonempty := by
  have : NumberField F := NumberField.of_tower ℚ K F
  let ν := ofIndices Φ₀ 0 0
  have hν := isCriticalFor_ofIndices Φ₀ 0 0
  have hw (σ : F →+* ℂ) : ν σ + ν (star σ) = -1 := by
    suffices ∀ τ ∈ Φ₀, ν τ + ν (star τ) = -1 by
      by_cases hσ : σ ∈ Φ₀
      · exact this σ hσ
      · simpa only [star_star, add_comm] using this (star σ) ((Φ₀.star_mem_iff σ).mpr hσ)
    intro τ hτ
    dsimp only [ν]
    rw [ofIndices_apply_of_mem _ _ _ ⟨τ, hτ⟩,
      ofIndices_apply_of_mem_star _ _ _ ⟨star τ, by simp [hτ]⟩]
    simp
  let χ := (baseChange K ν).embeddingCharacter.comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
  have : χ.ker.FiniteIndex := finiteIndex_embeddingCharacter_units_ker_baseChange
    (.inr inferInstance) ν ⟨-1, hw⟩
  refine ⟨χ.ker.index • baseChange K ν, mem_criticalTypesFor_iff.mpr ⟨?_, ?_⟩⟩
  · refine mem_admissibleTypes_iff.mpr fun u _ ↦ ?_
    have hpow (n : ℕ) (x : Kˣ) : (n • baseChange K ν).embeddingCharacter x =
        (baseChange K ν).embeddingCharacter x ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, embeddingCharacter_add, MonoidHom.mul_apply, ih, pow_succ]
    rw [hpow]
    simpa only [map_pow, χ, MonoidHom.comp_apply] using
      MonoidHom.mem_ker.mp (χ.ker.pow_index_mem u)
  · rw [isCriticalFor_def]
    intro σ
    rw [Pi.smul_apply, smul_neg_iff_of_pos_left χ.ker.index_pos]
    exact isCriticalFor_def.mp hν.baseChange σ

/-- Exactly the CM types induced from the maximal CM subfield occur as negative supports. -/
theorem criticalTypesFor_nonempty_iff :
    (criticalTypesFor Γ Φ).Nonempty ↔
      ∃ Φ₀ : CMType (maximalRealOrCMSubfield K), Φ₀.induced (algebraMap _ K) = Φ := by
  constructor
  · rintro ⟨μ, hμ⟩
    obtain ⟨_, Φ₀, _, _, _, hΦ₀⟩ := exists_baseChange_of_mem_criticalTypesFor hμ
    exact ⟨Φ₀, hΦ₀⟩
  · rintro ⟨Φ₀, rfl⟩
    have : IsTotallyComplex (maximalRealOrCMSubfield K) :=
      CMType.nonempty_iff_isTotallyComplex.mp ⟨Φ₀⟩
    have : IsCMField (maximalRealOrCMSubfield K) :=
      (isTotallyReal_or_isCMField_maximalRealOrCMSubfield K).resolve_left
        IsTotallyComplex.not_isTotallyReal
    exact criticalTypesFor_induced_nonempty Φ₀

/-- Critical admissible types exist exactly over fields containing a CM subfield. -/
theorem criticalTypes_nonempty_iff :
    (criticalTypes Γ).Nonempty ↔ ∃ F : Subfield K, IsCMField F := by
  constructor
  · rintro ⟨μ, hμ⟩
    by_contra! hK
    obtain ⟨ha, hc⟩ := mem_criticalTypes_iff.mp hμ
    have : IsTotallyComplex K := CMType.nonempty_iff_isTotallyComplex.mp ⟨μ.criticalCMType hc⟩
    obtain ⟨_, rfl⟩ := (mem_admissibleTypes_iff_of_forall_not_isCMField hK).mp ha
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact not_isCritical_of_apply_star_eq v.embedding rfl hc
  · rintro ⟨F, hF⟩
    obtain ⟨Φ₀⟩ := (inferInstance : Nonempty (CMType F))
    obtain ⟨μ, hμ⟩ := criticalTypesFor_induced_nonempty (K := K) (Γ := Γ) Φ₀
    obtain ⟨ha, hc⟩ := mem_criticalTypesFor_iff.mp hμ
    exact ⟨μ, mem_criticalTypes_iff.mpr ⟨ha, hc.isCritical⟩⟩

end TauCeti.GlobalNumberFields.AlgebraicInfinityType
