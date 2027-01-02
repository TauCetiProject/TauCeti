/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import TauCeti.Analysis.VonNeumannAlgebra.Group.FourierMultiplier
public import TauCeti.Analysis.VonNeumannAlgebra.Group.Subgroup.Basic
import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.MultiplicativeDomain

/-!
# The conditional expectation of a group von Neumann algebra onto that of a subgroup

For a subgroup `H` of `Γ`, truncating the Fourier coefficients of `x ∈ L(Γ)` to `H` defines the
canonical conditional expectation `E : L(Γ) → L(H)`. It is the Fourier multiplier of the indicator
function of `H`, which is positive definite. It is the unique conditional expectation that preserves
the canonical trace, and it is faithful and normal. The construction and the results below assume
that multiplication in `Γ` is measurable (`[MeasurableMul Γ]`) and that singletons are measurable
(`[MeasurableSingletonClass Γ]`). Both hold when `Γ` is discrete.

The **Pimsner–Popa constant** of `E` is the largest `c ≥ 0` with `E(x) ≥ c x` for all `x ≥ 0`. We
bound it above: if some subgroup of `Γ` of order `n` meets `H` trivially, then `c ≤ n⁻¹`. In
particular the constant is zero as soon as there are such subgroups of arbitrarily large order.
For an inclusion of II₁ factors this is the criterion of Pimsner and Popa for infinite Jones index.

## Main declarations

* `Subgroup.vonNeumannExpectation`: the conditional expectation `E : L(Γ) → L(H)`.
* `Subgroup.vonNeumannInclusion_vonNeumannExpectation`: it is a Fourier multiplier.
* `Subgroup.groupVonNeumannCoeff_vonNeumannExpectation`: it truncates Fourier coefficients to `H`.
* `Subgroup.groupVonNeumannTrace_vonNeumannExpectation`,
  `Subgroup.vonNeumannExpectation_star_mul_self_eq_zero_iff` and
  `Subgroup.isNormalFunctional_comp_vonNeumannExpectation`: it is trace-preserving, faithful and
  normal.
* `Subgroup.eq_vonNeumannExpectation_iff`: it is the only trace-preserving conditional expectation
  `L(Γ) → L(H)`.
* `Subgroup.mul_natCard_le_one_of_forall_smul_le_vonNeumannExpectation`: the bound on the
  Pimsner–Popa constant.

## References

* C. Anantharaman and S. Popa, *An Introduction to II₁ Factors*, §9.1.
* M. Pimsner and S. Popa, *Entropy and index for subfactors*, Ann. Sci. École Norm. Sup. (4) **19**
  (1986), 57–106, Theorem 2.2.
-/

public section

noncomputable section

open MeasureTheory VonNeumannAlgebra TauCeti Filter Topology
open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace

namespace Subgroup

variable {Γ : Type*} [Group Γ] (H : Subgroup Γ)

variable [MeasurableSpace Γ] [MeasurableMul Γ] [MeasurableSingletonClass Γ]

open scoped Classical in
/-- The Fourier multiplier of the indicator function of `H`. -/
private abbrev multiplier :
    (groupVonNeumannAlgebra Γ).toStarSubalgebra →CP (groupVonNeumannAlgebra Γ).toStarSubalgebra :=
  groupVonNeumannFourierMultiplier (φ := fun g ↦ if g ∈ H then 1 else 0) H.posSemidef_ite_mem

/-- The Fourier multiplier of the indicator function of `H` takes values in `L(H)`. -/
private theorem multiplier_mem_range (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    H.multiplier x ∈ Set.range H.vonNeumannInclusion :=
  ⟨⟨H.multiplier x, mem_vonNeumannSubalgebra_iff.2 ⟨Subtype.property _, fun g hg ↦ by simp [hg]⟩⟩,
    Subtype.ext (H.coe_vonNeumannInclusion _)⟩

/-- The Fourier multiplier of the indicator function of `H` fixes `L(H)`. -/
private theorem multiplier_eq_self :
    ∀ y ∈ H.vonNeumannInclusion.range, H.multiplier y = y := by
  rintro _ ⟨y, rfl⟩
  refine ((eq_groupVonNeumannFourierMultiplier_iff _).2 fun g ↦ ?_).symm
  by_cases hg : g ∈ H
  · simp [hg]
  · simp [hg, groupVonNeumannCoeff_eq_zero_of_mem_vonNeumannSubalgebra y.property hg]

/-- The truncation of Fourier coefficients to `H`, as a positive map `L(Γ) → L(H)`. -/
private def truncation :
    (groupVonNeumannAlgebra Γ).toStarSubalgebra →ₚ[ℂ] H.vonNeumannSubalgebra.toStarSubalgebra :=
  (H.multiplier.codRestrictOfInjective H.vonNeumannInclusion.toNonUnitalStarAlgHom
    H.vonNeumannInclusion_injective H.multiplier_mem_range).toPositiveLinearMap

private theorem inclusion_truncation (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra) :
    H.vonNeumannInclusion (H.truncation x) = H.multiplier x := by
  rw [truncation, CompletelyPositiveMap.coe_toPositiveLinearMap]
  exact H.multiplier.codRestrictOfInjective_comp_apply H.vonNeumannInclusion.toNonUnitalStarAlgHom
    H.vonNeumannInclusion_injective H.multiplier_mem_range x

/-- The **canonical conditional expectation** `E : L(Γ) → L(H)` of a group von Neumann algebra onto
the von Neumann subalgebra of a subgroup, truncating Fourier coefficients to `H`. -/
def vonNeumannExpectation : CStarConditionalExpectation H.vonNeumannInclusion where
  toPositiveLinearMap := H.truncation
  map_one' := H.vonNeumannInclusion_injective <| by
    rw [inclusion_truncation, H.multiplier_eq_self 1 (one_mem _), map_one]
  map_mul_left' b a := H.vonNeumannInclusion_injective <| by
    rw [map_mul H.vonNeumannInclusion, inclusion_truncation, inclusion_truncation]
    exact (H.multiplier.isNPositive 2).map_mul_left_of_forall_map_eq H.multiplier_eq_self
      ⟨b, rfl⟩ a
  map_mul_right' a b := H.vonNeumannInclusion_injective <| by
    rw [map_mul H.vonNeumannInclusion, inclusion_truncation, inclusion_truncation]
    exact (H.multiplier.isNPositive 2).map_mul_right_of_forall_map_eq H.multiplier_eq_self
      ⟨b, rfl⟩ a

variable (x : (groupVonNeumannAlgebra Γ).toStarSubalgebra)

/-- The conditional expectation onto `L(H)`, viewed in `L(Γ)`, is the Fourier multiplier of the
indicator function of `H`. -/
theorem vonNeumannInclusion_vonNeumannExpectation [DecidablePred (· ∈ H)] :
    H.vonNeumannInclusion (H.vonNeumannExpectation x) =
      groupVonNeumannFourierMultiplier (φ := fun g ↦ if g ∈ H then 1 else 0)
        H.posSemidef_ite_mem x := by
  have h : H.vonNeumannInclusion (H.vonNeumannExpectation x) = H.multiplier x := by
    rw [← CStarConditionalExpectation.toPositiveLinearMap_apply, vonNeumannExpectation,
      inclusion_truncation]
  -- `H.multiplier` uses the classical decidability instance.
  convert h

/-- The conditional expectation onto `L(H)` truncates Fourier coefficients to `H`. -/
@[simp]
theorem groupVonNeumannCoeff_vonNeumannExpectation [DecidablePred (· ∈ H)] (g : Γ) :
    groupVonNeumannCoeff (H.vonNeumannExpectation x :
        Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g =
      if g ∈ H then groupVonNeumannCoeff
        (x : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g
      else 0 := by
  rw [← coe_vonNeumannInclusion, vonNeumannInclusion_vonNeumannExpectation,
    groupVonNeumannCoeff_groupVonNeumannFourierMultiplier, ite_mul, one_mul, zero_mul]

/-- The conditional expectation onto `L(H)` fixes the left regular unitary `u_g` for `g ∈ H`, and
sends it to zero for `g ∉ H`. -/
@[simp]
theorem vonNeumannInclusion_vonNeumannExpectation_leftRegular [DecidablePred (· ∈ H)] (g : Γ) :
    H.vonNeumannInclusion
        (H.vonNeumannExpectation ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩) =
      if g ∈ H then ⟨_, leftRegular_mem_groupVonNeumannAlgebra g⟩ else 0 := by
  rw [vonNeumannInclusion_vonNeumannExpectation, groupVonNeumannFourierMultiplier_leftRegular,
    ite_smul, one_smul, zero_smul]

/-- The conditional expectation onto `L(H)` preserves the canonical trace. -/
@[simp]
theorem groupVonNeumannTrace_vonNeumannExpectation :
    groupVonNeumannTrace Γ (H.vonNeumannInclusion (H.vonNeumannExpectation x)) =
      groupVonNeumannTrace Γ x := by
  classical
  rw [vonNeumannInclusion_vonNeumannExpectation,
    groupVonNeumannTrace_groupVonNeumannFourierMultiplier, ite_eq_left H.one_mem, one_mul]

variable {H} in
/-- **Uniqueness of the trace-preserving conditional expectation.** A conditional expectation
`L(Γ) → L(H)` is the canonical one if and only if it preserves the canonical trace. -/
theorem eq_vonNeumannExpectation_iff {E : CStarConditionalExpectation H.vonNeumannInclusion} :
    E = H.vonNeumannExpectation ↔
      ∀ x, groupVonNeumannTrace Γ (H.vonNeumannInclusion (E x)) = groupVonNeumannTrace Γ x := by
  refine ⟨fun h x ↦ by rw [h, groupVonNeumannTrace_vonNeumannExpectation], fun h ↦ ?_⟩
  let τ := (groupVonNeumannTrace Γ ∘ₗ H.vonNeumannInclusion.toLinearMap).toAddMonoidHom
  have hτ (b) : τ b = groupVonNeumannTrace Γ (H.vonNeumannInclusion b) := by simp [τ]
  refine CStarConditionalExpectation.eq_of_forall_map_apply_eq τ
    (fun b hb ↦ H.vonNeumannInclusion_injective ?_) fun x ↦ by
      rw [hτ, hτ, h, groupVonNeumannTrace_vonNeumannExpectation]
  rwa [map_zero, ← groupVonNeumannTrace_star_mul_self_eq_zero_iff, ← map_star, ← map_mul, ← hτ]

/-- The conditional expectation onto `L(H)` is faithful. -/
@[simp]
theorem vonNeumannExpectation_star_mul_self_eq_zero_iff :
    H.vonNeumannExpectation (star x * x) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ (groupVonNeumannTrace_star_mul_self_eq_zero_iff x).1 ?_, fun h ↦ by simp [h]⟩
  rw [← H.groupVonNeumannTrace_vonNeumannExpectation, h, map_zero, map_zero]

/-- The conditional expectation onto `L(H)` is normal: composing it with a normal functional on
`L(H)` gives a normal functional on `L(Γ)`. -/
theorem isNormalFunctional_comp_vonNeumannExpectation
    {ω : H.vonNeumannSubalgebra.toStarSubalgebra →ₗ[ℂ] ℂ}
    (hω : H.vonNeumannSubalgebra.IsNormalFunctional ω) :
    (groupVonNeumannAlgebra Γ).IsNormalFunctional (ω ∘ₗ H.vonNeumannExpectation.toLinearMap) := by
  classical
  rw [isNormalFunctional_def]
  intro ι _ _ _ x y hmono hlim
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto] at hlim
  refine hω.tendsto (x := fun i ↦ H.vonNeumannExpectation (x i))
    (y := H.vonNeumannExpectation y) (fun i j hij ↦ ?_) ?_
  · exact Subtype.coe_le_coe.2 (OrderHomClass.mono H.vonNeumannExpectation
      (Subtype.coe_le_coe.1 (hmono hij)))
  rw [PointwiseConvergenceCLM.tendsto_iff_forall_tendsto]
  simp_rw [← coe_vonNeumannInclusion, vonNeumannInclusion_vonNeumannExpectation]
  exact tendsto_groupVonNeumannFourierMultiplier_of_monotone H.posSemidef_ite_mem hmono hlim

/-- **An upper bound for the Pimsner–Popa constant.** If the conditional expectation
`E : L(Γ) → L(H)` satisfies `c x ≤ E(x)` for all `x ≥ 0`, and the subgroup `K` meets `H` trivially,
then `c |K| ≤ 1`. The statement is about finite `K`; for infinite `K` it is the trivial `0 ≤ 1`,
since then `Nat.card K = 0`. -/
theorem mul_natCard_le_one_of_forall_smul_le_vonNeumannExpectation {c : ℝ}
    (hc : ∀ x : (groupVonNeumannAlgebra Γ).toStarSubalgebra, 0 ≤ x →
      (c : ℂ) • x ≤ H.vonNeumannInclusion (H.vonNeumannExpectation x))
    {K : Subgroup Γ} (hK : Disjoint H K) : c * Nat.card K ≤ 1 := by
  classical
  cases finite_or_infinite K with
  | inr _ => simp
  | inl _ =>
    have := Fintype.ofFinite K
    have hn : (0 : ℝ) < Nat.card K := by exact_mod_cast Nat.card_pos
    -- `a = ∑ k ∈ K, u_k` satisfies `a* = a`, `a² = |K| a` and `E(a) = 1`.
    let a := groupAlgebraToVonNeumannAlgebra Γ (subgroupCharSum 1 K)
    have hcoeff (g : Γ) : groupVonNeumannCoeff
        (a : Lp ℂ 2 (Measure.count : Measure Γ) →L[ℂ] Lp ℂ 2 (Measure.count : Measure Γ)) g =
          if g ∈ K then 1 else 0 := by
      rw [groupVonNeumannCoeff_groupAlgebraToVonNeumannAlgebra, subgroupCharSum_coeff,
        one_apply]
    have hstar : star a = a := Subtype.ext <|
      eq_of_groupVonNeumannCoeff_eq (star a).property a.property fun g ↦ by
        rw [StarMemClass.coe_star, groupVonNeumannCoeff_star a.property, hcoeff, hcoeff,
          inv_mem_iff]
        split_ifs <;> simp
    have hsq : a * a = (Nat.card K : ℂ) • a := by
      rw [← map_mul, subgroupCharSum_mul_self, map_nsmul, Nat.cast_smul_eq_nsmul]
    have hE : H.vonNeumannExpectation a = 1 := Subtype.ext <|
      eq_of_forall_mem_groupVonNeumannCoeff_eq (Subtype.property _) (one_mem _) fun g hg ↦ by
        rw [groupVonNeumannCoeff_vonNeumannExpectation, ite_eq_left hg, hcoeff]
        rcases eq_or_ne g 1 with rfl | hg₁
        · simp
        · rw [ite_eq_right fun h ↦ hg₁ (disjoint_def.1 hK hg h), OneMemClass.coe_one,
            groupVonNeumannCoeff_one_of_ne hg₁]
    have hτ : groupVonNeumannTrace Γ a = 1 := by
      rw [groupVonNeumannTrace_apply, hcoeff, ite_eq_left K.one_mem]
    -- Conjugate the inequality for `a* a = |K| a` by `a` and take the trace: `c |K|³ ≤ |K|²`.
    have hle := star_left_conjugate_le_conjugate (hc _ (star_mul_self_nonneg a)) a
    have hmono := OrderHomClass.mono (groupVonNeumannPositiveTracialFunctional Γ) hle
    simp only [hstar, hsq, map_smul, hE, map_one, mul_smul_comm, smul_mul_assoc, mul_one,
      groupVonNeumannPositiveTracialFunctional_apply, hτ, smul_eq_mul] at hmono
    have hreal : c * (Nat.card K * (Nat.card K * Nat.card K)) ≤ (Nat.card K * Nat.card K : ℝ) := by
      exact_mod_cast hmono
    exact le_of_mul_le_mul_right (by linarith) (mul_pos hn hn)

end Subgroup
