/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.AlgHom
public import TauCeti.NumberTheory.LocalField.Herbrand.Basic
public import TauCeti.NumberTheory.LocalField.LowerIndex
import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Lower ramification orbits of field embeddings

In a tower `K ⊆ L ⊆ M` of local fields with `M/K` normal and `M/L` Galois, the lower ramification
group of `M/K` at `t` acts on the `K`-embeddings of `L` in `M`. The orbit of the inclusion is cut
out by a bound on the additive valuation in `M` of the displacement of a generator of `𝒪[L]` as
an `𝒪[K]`-algebra. The valuation gives a uniformizer value one. The bound uses the Herbrand
function of `M/L` and applies also when `L/K` is nonnormal. It extends the normal-case calculations
`ramificationIndex_mul_lowerIndex_restrictNormal_eq_sum_card` and `coe_herbrand_lowerIndex_sub_one`
from `Herbrand/Quotient.lean`.

## Main results

* `realAddValuation_displacement_eq_of_maximal_lowerIndex`: the exact valuation of a generator
  displacement for a representative that maximizes the lower index in its coset.
* `mem_orbit_lowerRamificationGroupReal_iff`: the valuation threshold for orbit membership.
* `TauCeti.one_add_card_filter_conjugateBreaks_eq_relIndex`: the orbit size as a count
  of conjugate breaks with multiplicity, plus one for the inclusion.

## References

* [J.-P. Serre, *Corps Locaux*][serre1968], Chapter IV, §1, Proposition 3, and §3, Lemma 5.
* P. Deligne, *Les corps locaux de caractéristique p, limites de corps locaux de caractéristique 0*,
  in *Représentations des groupes réductifs sur un corps local*, Hermann, 1984, Appendix, §A.6.
-/

public section

noncomputable section

open ValuativeRel TauCeti.IsLocalRing
open scoped IntermediateField

namespace TauCeti.LocalFieldsRamification

variable {K L M : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Field M] [ValuativeRel M] [TopologicalSpace M]
  [IsNonarchimedeanLocalField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
  [ValuativeExtension K L] [ValuativeExtension K M] [ValuativeExtension L M]
  [Module.Finite K M] [IsGalois L M]

/-- For a generator `y` of `𝒪[L]` as an `𝒪[K]`-algebra and a representative `σ` of largest
lower index `j` in `σ Gal(M/L)`, the normalized additive valuation of its displacement is
`e(M/L) (φ_{M/L}(j - 1) + 1)`. -/
theorem realAddValuation_displacement_eq_of_maximal_lowerIndex
    {y : 𝒪[L]} (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (σ : M ≃ₐ[K] M) {j : ℕ}
    (hj : lowerIndex 𝒪[M] σ = j)
    (hmax : ∀ τ : M ≃ₐ[L] M, lowerIndex 𝒪[M] (σ * τ.restrictScalars K) ≤ lowerIndex 𝒪[M] σ) :
    letI : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
    realAddValuation M (σ (algebraMap L M (y : L)) - algebraMap L M (y : L)) =
      (((ramificationIndex L M : ℝ) * ((herbrand L M ⟨(j : ℝ) - 1, by simp⟩ : ℝ) + 1) : ℝ) :
        WithTop ℝ) := by
  let _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  have hsum := (addVal_smul_sub_eq_sum_lowerIndex hy σ).trans
    (sum_lowerIndex_mul_restrictScalars_eq_sum_card σ hj hmax)
  let n := ∑ k ∈ Finset.range j, Nat.card (lowerRamificationGroup L M k)
  have hn : IsDiscreteValuationRing.addVal 𝒪[M]
      (σ • algebraMap 𝒪[L] 𝒪[M] y - algebraMap 𝒪[L] 𝒪[M] y) = (n : ℕ∞) := by
    simpa only [n, Nat.cast_sum] using hsum
  have hcoe : (↑(σ • algebraMap 𝒪[L] 𝒪[M] y - algebraMap 𝒪[L] 𝒪[M] y) : M) =
      σ (algebraMap L M (y : L)) - algebraMap L M (y : L) := by
    simp only [AddSubgroupClass.coe_sub, AlgEquiv.coe_smul_integerRing,
      Valuation.HasExtension.val_algebraMap]
  have hvaluation :
      realAddValuation M (σ (algebraMap L M (y : L)) - algebraMap L M (y : L)) =
        ((n : ℝ) : WithTop ℝ) := by
    rw [← hcoe, realAddValuation_coe_integer, hn, ENat.recTopCoe_natCast]
  have he : (ramificationIndex L M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ramificationIndex_pos.ne'
  have hherbrand :
      (ramificationIndex L M : ℝ) * ((herbrand L M ⟨(j : ℝ) - 1, by simp⟩ : ℝ) + 1) = n := by
    rw [coe_herbrand_eq_herbrandFun, herbrandFun_natCast_sub_one, sub_add_cancel]
    simp_rw [← lowerRamificationGroup_def L M]
    rw [natCard_lowerRamificationGroup_zero, mul_div_cancel₀ _ he]
    simp only [n, Nat.cast_sum]
  rw [hvaluation, hherbrand]

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [ValuativeExtension K L] [ValuativeExtension K M] [ValuativeExtension L M]
  [Module.Finite K M] [IsGalois L M] in
private theorem stabilizer_inclusion :
    MulAction.stabilizer (M ≃ₐ[K] M) (IsScalarTower.toAlgHom K L M) = embeddingSubgroup K L M := by
  rw [FieldTheory.stabilizer_algHom_eq_fixingSubgroup, embeddingSubgroup_def]

/-- An embedding is in the orbit of the inclusion under the lower ramification group at `t`
exactly when its displacement of a generator of `𝒪[L]` as an `𝒪[K]`-algebra has normalized
additive valuation in `M` at least `e(M/L) (φ_{M/L}(t) + 1)`. The valuation gives a uniformizer
value one. The inclusion itself has displacement zero and infinite valuation. -/
theorem mem_orbit_lowerRamificationGroupReal_iff [Normal K M]
    {y : 𝒪[L]} (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (t : RamificationIndexDomain)
    (f : L →ₐ[K] M) :
    letI : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
    f ∈ MulAction.orbit (lowerRamificationGroupReal K M t) (IsScalarTower.toAlgHom K L M) ↔
      (((ramificationIndex L M : ℝ) * ((herbrand L M t : ℝ) + 1) : ℝ) : WithTop ℝ) ≤
        realAddValuation M (f (y : L) - algebraMap L M (y : L)) := by
  let _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  let incl := IsScalarTower.toAlgHom K L M
  by_cases hf : f = incl
  · subst f
    simp [incl, MulAction.mem_orbit_self]
  obtain ⟨σ₀, hσ₀⟩ := MulAction.exists_smul_eq (M ≃ₐ[K] M) incl f
  obtain ⟨τ₀, hmax⟩ := exists_forall_lowerIndex_mul_restrictScalars_le (L := L) σ₀
  let σ := σ₀ * τ₀.restrictScalars K
  have hfix (τ : M ≃ₐ[L] M) : τ.restrictScalars K • incl = incl := by
    apply AlgEquiv.smul_algHom_eq_self_iff.mpr
    simpa only [incl, IsScalarTower.coe_toAlgHom', AlgEquiv.restrictScalars_apply] using τ.commutes
  have hσ : σ • incl = f := by simp only [σ, mul_smul, hfix, hσ₀]
  have hne : lowerIndex 𝒪[M] σ ≠ ⊤ := by
    rw [ne_eq, lowerIndex_eq_top_iff]
    intro h
    exact hf (by simpa [h] using hσ.symm)
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp hne
  have horbit : f ∈ MulAction.orbit (lowerRamificationGroupReal K M t) incl ↔
      σ ∈ lowerRamificationGroupReal K M t := by
    rw [MulAction.mem_orbit_iff]
    refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun h ↦ ⟨⟨σ, h⟩, by simpa only [Subgroup.smul_def] using hσ⟩⟩
    have hg' : (g : M ≃ₐ[K] M) • incl = f := by
      simpa only [Subgroup.smul_def] using hg
    have hmem : σ⁻¹ * (g : M ≃ₐ[K] M) ∈ embeddingSubgroup K L M := by
      rw [← stabilizer_inclusion]
      exact (TauCeti.smul_eq_smul_iff_inv_mul_mem_stabilizer incl σ _).mp (hσ.trans hg'.symm)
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
  change (t : ℝ) ≤ (u : ℝ) ↔ (herbrand L M t : ℝ) ≤ (herbrand L M u : ℝ)
  rw [Subtype.coe_le_coe, Subtype.coe_le_coe, (herbrand_strictMono L M).le_iff_le]

open scoped Classical in
/-- For a generator `y` of `𝒪[L]` as an `𝒪[K]`-algebra, one plus the number of conjugate breaks
at least `φ_{M/L}(t)`, counted with multiplicity, is the size of the orbit of the inclusion under
the lower ramification group of `M/K` at `t`. -/
theorem _root_.TauCeti.one_add_card_filter_conjugateBreaks_eq_relIndex [Normal K M] {y : 𝒪[L]}
    (hy : Algebra.adjoin 𝒪[K] {y} = ⊤) (t : RamificationIndexDomain) :
    letI : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
    letI : Module.Finite K L := finite_of_valuativeExtension K L
    1 + ((conjugateBreaks K L M (y : L)).filter fun q : ℚ ↦ (herbrand L M t : ℝ) ≤ (q : ℝ)).card =
      (embeddingSubgroup K L M).relIndex (lowerRamificationGroupReal K M t) := by
  let _ : Module.Finite L M := Module.Finite.of_restrictScalars_finite K L M
  let _ : Module.Finite K L := finite_of_valuativeExtension K L
  let incl := IsScalarTower.toAlgHom K L M
  let G := lowerRamificationGroupReal K M t
  let orbit := (MulAction.orbit G incl).toFinset
  have hcard : orbit.card = (embeddingSubgroup K L M).relIndex G := by
    change (MulAction.orbit G incl).toFinset.card = _
    rw [← Nat.card_eq_card_toFinset, Nat.card_coe_set_eq, ← MulAction.index_stabilizer,
      ← MulAction.stabilizer_subgroupOf, stabilizer_inclusion, Subgroup.relIndex]
  have hgen : K⟮(y : L)⟯ = ⊤ := by
    simpa only [Algebra.algebraMap_ofSubsemiring_apply] using
      IntermediateField.adjoin_eq_top_of_algebra_adjoin_eq_top (K := K) (L := L) hy
  have he : 0 < (ramificationIndex L M : ℝ) := Nat.cast_pos.mpr ramificationIndex_pos
  have hmem (f : L →ₐ[K] M) (hf : f ≠ incl) :
      (herbrand L M t : ℝ) ≤ (conjugateBreak (y : L) f : ℝ) ↔ f ∈ MulAction.orbit G incl := by
    have hne : f (y : L) - algebraMap L M (y : L) ≠ 0 := sub_ne_zero.mpr fun h ↦
      hf (IntermediateField.algHom_ext_of_adjoin_eq_top hgen fun x hx ↦ by
        simpa [incl, Set.mem_singleton_iff.mp hx] using h)
    rw [mem_orbit_lowerRamificationGroupReal_iff hy, realAddValuation_of_ne_zero hne,
      WithTop.coe_le_coe]
    simp only [conjugateBreak_def, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
      Rat.cast_one]
    rw [le_sub_iff_add_le, le_div_iff₀ he, mul_comm]
  have hfilter : ((Finset.univ.filter (· ≠ incl)).filter fun f : L →ₐ[K] M ↦
      (herbrand L M t : ℝ) ≤ (conjugateBreak (y : L) f : ℝ)) = orbit.erase incl := by
    rw [Finset.filter_ne']
    calc
      _ = (Finset.univ.erase incl).filter (· ∈ MulAction.orbit G incl) :=
        Finset.filter_congr fun f hf ↦ hmem f (Finset.ne_of_mem_erase hf)
      _ = orbit.erase incl := by
        rw [Finset.filter_erase, Set.filter_mem_univ_eq_toFinset]
  have hi : incl ∈ orbit := Set.mem_toFinset.2 (MulAction.mem_orbit_self incl)
  rw [conjugateBreaks_def, Multiset.filter_map, Multiset.card_map]
  simp only [← Finset.filter_val, Function.comp_apply]
  rw [hfilter, ← Finset.card, ← hcard, Nat.add_comm]
  exact Finset.card_erase_add_one hi

end TauCeti.LocalFieldsRamification
