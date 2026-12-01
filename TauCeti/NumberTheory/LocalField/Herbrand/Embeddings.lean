/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.NumberTheory.LocalField.Herbrand.Quotient
public import TauCeti.NumberTheory.LocalField.RealAddValuation
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Lower ramification orbits of field embeddings

In a tower `K ⊆ L ⊆ M` of local fields with `M/K` Galois, the lower ramification group
of `M/K` at `t` acts on the `K`-embeddings of `L` in `M`. The orbit of the inclusion is cut
out by a valuation bound on the displacement of an integral generator of `L/K`. The bound
uses the Herbrand function of `M/L` and applies also when `L/K` is nonnormal.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1, Proposition 3, and §3, Lemma 5.
* P. Deligne, *Les corps locaux de caractéristique p, limites de corps locaux de caractéristique 0*,
  in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, Appendix, §A.6.
-/

public section

noncomputable section

open ValuativeRel TauCeti.IsLocalRing

namespace TauCeti.LocalFieldsRamification

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K L] [ValuativeExtension K M] [ValuativeExtension L M]
  [Module.Finite K M] [Module.Finite L M]

private theorem realAddValuation_displacement_eq_of_maximal_lowerIndex [IsGalois L M]
    {y : 𝒪[L]} (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (σ : M ≃ₐ[K] M) {j : ℕ}
    (hj : lowerIndex 𝒪[M] σ = j)
    (hmax : ∀ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) ≤ lowerIndex 𝒪[M] σ) :
    realAddValuation M (σ (algebraMap L M (y : L)) - algebraMap L M (y : L)) =
      (((ramificationIndex L M : ℝ) * ((herbrand L M ⟨(j : ℝ) - 1, by simp⟩ : ℝ) + 1) : ℝ) :
        WithTop ℝ) := by
  have hsum := addVal_smul_sub_eq_sum_lowerIndex hy σ
  simp_rw [lowerIndex_mul_restrictScalars_of_forall_le σ hmax, hj] at hsum
  rw [sum_min_lowerIndex_natCast] at hsum
  let n := ∑ k ∈ Finset.range j, Nat.card (ramificationGroup (M ≃ₐ[L] M) 𝒪[M] k)
  have hn : IsDiscreteValuationRing.addVal 𝒪[M]
      (σ • algebraMap 𝒪[L] 𝒪[M] y - algebraMap 𝒪[L] 𝒪[M] y) = (n : ℕ∞) := by
    simpa only [n, Nat.cast_sum] using hsum
  have hcoe : (↑(σ • algebraMap 𝒪[L] 𝒪[M] y - algebraMap 𝒪[L] 𝒪[M] y) : M) =
      σ (algebraMap L M (y : L)) - algebraMap L M (y : L) := by
    simp only [AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing,
      Valuation.HasExtension.val_algebraMap]
  have he : (ramificationIndex L M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ramificationIndex_pos.ne'
  rw [← hcoe, realAddValuation_coe_integer, hn, ENat.recTopCoe_natCast, WithTop.coe_eq_coe,
    coe_herbrand_eq_herbrandFun, herbrandFun_natCast_sub_one, ← lowerRamificationGroup_def,
    natCard_lowerRamificationGroup_zero, sub_add_cancel, ← Nat.cast_sum,
    mul_div_cancel₀ _ he]

/-- An embedding is in the orbit of the inclusion under the lower ramification group at `t`
exactly when its displacement of an integral generator has valuation at least
`e(M/L) (φ_{M/L}(t) + 1)`. The inclusion itself has displacement zero and infinite valuation. -/
theorem mem_orbit_lowerRamificationGroupReal_iff [IsGalois K M] [IsGalois L M]
    {y : 𝒪[L]} (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (t : RamificationIndexDomain)
    (f : L →ₐ[K] M) :
    f ∈ MulAction.orbit (lowerRamificationGroupReal K M t) (IsScalarTower.toAlgHom K L M) ↔
      (((ramificationIndex L M : ℝ) * ((herbrand L M t : ℝ) + 1) : ℝ) : WithTop ℝ) ≤
        realAddValuation M (f (y : L) - algebraMap L M (y : L)) := by
  let incl := IsScalarTower.toAlgHom K L M
  by_cases hf : f = incl
  · subst f
    simp [incl, MulAction.mem_orbit_self]
  obtain ⟨σ₀, hσ₀⟩ := MulAction.exists_smul_eq (M ≃ₐ[K] M) incl f
  obtain ⟨τ₀, hmax⟩ := exists_forall_lowerIndex_mul_restrictScalars_le (L := L) σ₀
  let σ := σ₀ * τ₀.restrictScalars K
  have hfix (τ : M ≃ₐ[L] M) : τ.restrictScalars K • incl = incl :=
    AlgEquiv.smul_algHom_eq_self_iff.mpr τ.commutes
  have hσ : σ • incl = f := by simp only [σ, mul_smul, hfix, hσ₀]
  have hne : lowerIndex 𝒪[M] σ ≠ ⊤ := by
    rw [ne_eq, lowerIndex_eq_top_iff]
    intro h
    exact hf (by simpa [h] using hσ.symm)
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hne
  have horbit : f ∈ MulAction.orbit (lowerRamificationGroupReal K M t) incl ↔
      σ ∈ lowerRamificationGroupReal K M t := by
    rw [MulAction.mem_orbit_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ⟨⟨σ, h⟩, hσ⟩⟩
    have hmem : σ⁻¹ * (g : M ≃ₐ[K] M) ∈ embeddingSubgroup K L M := by
      rw [embeddingSubgroup_def, ← FieldTheory.stabilizer_algHom_eq_fixingSubgroup,
        MulAction.mem_stabilizer_iff, mul_smul]
      exact (inv_smul_eq_iff.mpr (hg.trans hσ.symm))
    rw [← range_restrictScalarsHom_eq_embeddingSubgroup] at hmem
    obtain ⟨τ, hτ⟩ := hmem
    have heq : σ * τ.restrictScalars K = (g : M ≃ₐ[K] M) := by
      rw [← AlgEquiv.restrictScalarsHom_apply, hτ, mul_inv_cancel_left]
    rw [mem_lowerRamificationGroupReal_iff, mem_lowerRamificationGroup_iff_le_lowerIndex]
    exact ((mem_lowerRamificationGroup_iff_le_lowerIndex K M).mp
      (mem_lowerRamificationGroupReal_iff.mp g.property)).trans (heq ▸ hmax τ)
  rw [horbit, mem_lowerRamificationGroupReal_iff_of_lowerIndex_eq hj.symm, ← hσ]
  simp only [AlgEquiv.smul_algHom_apply, incl, IsScalarTower.coe_toAlgHom']
  rw [realAddValuation_displacement_eq_of_maximal_lowerIndex hy σ hj.symm hmax,
    WithTop.coe_le_coe, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr ramificationIndex_pos),
    add_le_add_iff_right]
  let u : RamificationIndexDomain := ⟨(j : ℝ) - 1, by simp⟩
  exact ((herbrand_strictMono L M).le_iff_le (a := t) (b := u)).symm

end TauCeti.LocalFieldsRamification
