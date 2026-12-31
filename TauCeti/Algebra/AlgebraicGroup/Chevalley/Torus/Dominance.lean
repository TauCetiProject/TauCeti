/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominant
import Mathlib.Data.Pi.Interval
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.LinearAlgebra.RootSystem.Dominance.TraceForm
import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

/-!
# The dominance order on the cocharacters of the torus of a Chevalley datum

Let `D` be a Chevalley datum with torus `T`. A cocharacter `l` of `T` is below `l'` in the
*dominance order* if `⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ` of `T`. This is a partial
order, since every character is a difference of two dominant ones, and only finitely many dominant
cocharacters lie below a given cocharacter.

The file also expresses a multiple of a dominant character `χ` through the weights `ω j` of the
representation of `D`, with multiplicity, as `∑ j, η (ω j) • ω j` for a dominant cocharacter `η`.
Hence an inequality `⟨l, χ⟩ ≤ ⟨l', χ⟩` follows from the inequalities for the sums of the weights
with `η (ω j) ≥ c`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.DominanceLE`: the relation `⟨l, χ⟩ ≤ ⟨l', χ⟩` for all dominant
  characters `χ`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.DominanceLE.antisymm`: the dominant characters separate
  cocharacters.
* `TauCeti.DynkinType.ChevalleyDatum.finite_setOf_dominanceLE`: only finitely many dominant
  cocharacters lie below a given cocharacter.
* `TauCeti.DynkinType.ChevalleyDatum.exists_nsmul_eq_sum_zsmul_coordinateWeight`: a multiple of a
  dominant character as a combination of the weights of the representation.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VI, §1, no. 6 and no. 10.
-/

public section

open scoped Matrix

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The **dominance order** on the cocharacters of the torus of a Chevalley datum: `l` is below `l'`
if `⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ`, that is, for every character that is
nonnegative on the simple coroots. For root pairings over an ordered field, this test on dominant
weights describes `RootPairing.rootConeLE`, by
`RootPairing.rootConeLE_iff_forall_toLinearMap_apply_le`. -/
def DominanceLE (l l' : Fin t.rank → ℤ) : Prop :=
  ∀ χ : Fin t.rank → ℤ, (∀ i, 0 ≤ D.weightLatticeEmbedding χ i) → l ⬝ᵥ χ ≤ l' ⬝ᵥ χ

variable {D}

/-- The defining property of the dominance order. -/
theorem dominanceLE_iff {l l' : Fin t.rank → ℤ} : D.DominanceLE l l' ↔
    ∀ χ : Fin t.rank → ℤ, (∀ i, 0 ≤ D.weightLatticeEmbedding χ i) → l ⬝ᵥ χ ≤ l' ⬝ᵥ χ :=
  .rfl

/-- The dominance order is reflexive. -/
@[refl, simp]
theorem DominanceLE.refl (l : Fin t.rank → ℤ) : D.DominanceLE l l :=
  fun _ _ ↦ le_rfl

/-- The dominance order is transitive. -/
@[trans]
theorem DominanceLE.trans {l l' l'' : Fin t.rank → ℤ} (h : D.DominanceLE l l')
    (h' : D.DominanceLE l' l'') : D.DominanceLE l l'' :=
  fun χ hχ ↦ (h χ hχ).trans (h' χ hχ)

variable (D) in
/-- The sum of the positive roots takes the value `2` at every simple coroot. -/
private theorem weightLatticeEmbedding_sum_coordinateRoot (i : Fin t.rank) :
    D.weightLatticeEmbedding (∑ γ ∈ posRootsFinset (t.simplyConnectedRootDatum ht)
      (t.simplyConnectedBase ht), D.coordinateRoot γ) i = 2 := by
  have := t.isReduced_simplyConnectedRootDatum ht
  simp only [map_sum, weightLatticeEmbedding_coordinateRoot]
  rw [← twoWeylVector_def, ← t.coroot'_simpleIndex_apply ht i (twoWeylVector _ _),
    coroot'_twoWeylVector]
  rw [← support_rationalBase]
  exact simpleIndex_mem_support i

/-- The dominance order is antisymmetric: the dominant characters separate cocharacters. -/
theorem DominanceLE.antisymm {l l' : Fin t.rank → ℤ} (h : D.DominanceLE l l')
    (h' : D.DominanceLE l' l) : l = l' := by
  have heq (χ : Fin t.rank → ℤ) (hχ : ∀ i, 0 ≤ D.weightLatticeEmbedding χ i) :
      l ⬝ᵥ χ = l' ⬝ᵥ χ := le_antisymm (h χ hχ) (h' χ hχ)
  refine dotProduct_eq _ _ fun χ ↦ ?_
  -- The sum of `χ` and a large multiple of the sum `ρ` of the positive roots is dominant.
  set ρ := ∑ γ ∈ posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht),
    D.coordinateRoot γ
  have hρ (i : Fin t.rank) : D.weightLatticeEmbedding ρ i = 2 :=
    D.weightLatticeEmbedding_sum_coordinateRoot i
  let n := ∑ i, (D.weightLatticeEmbedding χ i).natAbs
  have key := heq (χ + n • ρ) fun i ↦ by
    have hi : (D.weightLatticeEmbedding χ i).natAbs ≤ n :=
      Finset.single_le_sum (f := fun i ↦ (D.weightLatticeEmbedding χ i).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    rw [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, hρ, nsmul_eq_mul]
    lia
  rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
    heq ρ fun i ↦ (hρ i).symm ▸ zero_le_two] at key
  exact add_right_cancel key

variable (D)

/-- Only finitely many dominant cocharacters lie below a given cocharacter in the dominance order.
-/
theorem finite_setOf_dominanceLE (l : Fin t.rank → ℤ) :
    {m ∈ D.dominantCocharacters | D.DominanceLE m l}.Finite := by
  classical
  let M : Matrix (Fin t.rank) (Fin t.rank) ℤ := .of fun i ↦ D.coordinateRoot (t.simpleIndex ht i)
  have hM : M.det ≠ 0 := fun h ↦ by
    obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    refine hv (funext (Fintype.linearIndependent_iff.mp
      D.linearIndependent_coordinateRoot_simpleIndex v ?_))
    rwa [Matrix.vecMul_eq_sum] at h
  -- The sum of the positive roots is a dominant character.
  let χ := ∑ γ ∈ posRootsFinset (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht),
    D.coordinateRoot γ
  have hχ (i : Fin t.rank) : 0 ≤ D.weightLatticeEmbedding χ i :=
    (D.weightLatticeEmbedding_sum_coordinateRoot i).symm ▸ zero_le_two
  -- Its pairing with a dominant cocharacter bounds the pairings with the simple roots.
  refine Set.Finite.of_finite_image (f := M.mulVec)
    ((Set.finite_Icc 0 fun _ : Fin t.rank ↦ l ⬝ᵥ χ).subset ?_)
    (M.mulVec_injective_of_det_ne_zero hM).injOn
  rintro _ ⟨m, ⟨hm, hml⟩, rfl⟩
  have hmul (i : Fin t.rank) :
      (M *ᵥ m) i = m ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i) := dotProduct_comm _ _
  refine ⟨fun i ↦ (hmul i).symm ▸ D.mem_dominantCocharacters_iff.mp hm i, fun i ↦ ?_⟩
  refine (hmul i).trans_le (le_trans ?_ (hml χ hχ))
  rw [dotProduct_sum]
  refine Finset.single_le_sum (f := fun γ ↦ m ⬝ᵥ D.coordinateRoot γ) (fun γ hγ ↦ ?_)
    ((mem_posRootsFinset _ _ _).mpr (t.posRoots_rationalRootSystem ht ▸ simpleIndex_mem_posRoots i))
  refine D.dotProduct_nonneg_of_mem_dominantCocharacters hm ?_
  rw [weightLatticeEmbedding_coordinateRoot]
  exact root_mem_posRootCone_of_mem_posRoots _ _ ((mem_posRootsFinset _ _ _).mp hγ)

/-- A nonzero multiple of an additive map on the weight lattice of `D` extends to the lattice of all
integral weights, which has the same rank. -/
private theorem exists_addMonoidHom_apply_eq_nsmul (ξ : D.weightLattice →+ ℤ) :
    ∃ (N : ℕ) (η : (Fin t.rank → ℤ) →+ ℤ), N ≠ 0 ∧ ∀ μ : D.weightLattice, η μ = N * ξ μ := by
  have : Finite ((Fin t.rank → ℤ) ⧸ D.weightLattice) := by
    refine Submodule.finiteQuotientOfFreeOfRankEq _ ?_
    rw [Module.finrank_eq_card_basis D.weightLatticeBasis, Module.finrank_fintype_fun_eq_card]
  have : D.weightLattice.toAddSubgroup.FiniteIndex :=
    AddSubgroup.finiteIndex_iff_finite_quotient.mpr this
  let N := D.weightLattice.toAddSubgroup.index
  refine ⟨N, ξ.comp ((N • LinearMap.id).codRestrict D.weightLattice fun μ ↦
    D.weightLattice.toAddSubgroup.nsmul_index_mem μ).toAddMonoidHom,
    AddSubgroup.FiniteIndex.index_ne_zero, fun μ ↦ ?_⟩
  rw [← nsmul_eq_mul, ← map_nsmul, AddMonoidHom.comp_apply]
  exact congrArg ξ (Subtype.ext (by simp))

/-- A nonzero multiple of a dominant character `χ` is `∑ j, η (ω j) • ω j`, where the `ω j` are the
weights of the representation and `η` is nonnegative on the simple roots. -/
theorem exists_nsmul_eq_sum_zsmul_coordinateWeight {χ : Fin t.rank → ℤ}
    (hχ : ∀ i, 0 ≤ D.weightLatticeEmbedding χ i) :
    ∃ (n : ℕ) (η : (Fin t.rank → ℤ) →+ ℤ), n ≠ 0 ∧
      (∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) ∧
      n • χ = ∑ j, η (D.weight j) • D.coordinateWeight j := by
  let P := D.rootDatum
  let ω (j : Fin D.dim) : D.weightLattice := ⟨D.weight j, D.weight_mem_weightLattice j⟩
  have hcoroot (i : Fin t.rank) (μ : D.weightLattice) :
      P.coroot' (t.simpleIndex ht i) μ = (μ : Fin t.rank → ℤ) i := by
    rw [← t.coroot'_simpleIndex_apply ht i (μ : Fin t.rank → ℤ), ← D.rootDatum_coroot_apply]
    simp [P, RootPairing.coroot']
  have hω : AddSubgroup.closure (Set.range ω) = ⊤ := by
    have hrange : Set.range ω = (↑) ⁻¹' Set.range D.weight := by
      ext μ
      simp [ω, Subtype.ext_iff]
    rw [← Submodule.span_int_eq_addSubgroupClosure, hrange, Submodule.span_span_coe_preimage,
      Submodule.top_toAddSubgroup]
  have hrefl : ∀ i ∈ Set.range (t.simpleIndex ht), ∃ e : Equiv.Perm (Fin D.dim),
      ∀ j, ω (e j) = P.reflection i (ω j) := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨e, he⟩ := D.exists_perm_coordinateWeight_eq i
    refine ⟨e, fun j ↦ Subtype.ext ?_⟩
    have h := congrArg D.weightLatticeEmbedding (he j)
    rw [simpleReflectionCharacterMap_apply, map_sub, map_smul,
      weightLatticeEmbedding_coordinateRoot, weightLatticeEmbedding_coordinateWeight,
      weightLatticeEmbedding_coordinateWeight] at h
    rw [RootPairing.reflection_apply, hcoroot, Submodule.coe_sub, Submodule.coe_smul,
      coe_rootDatum_root]
    exact h
  have hx : ∀ i ∈ Set.range (t.simpleIndex ht),
      0 ≤ P.coroot' i (D.weightLatticeBasis.equivFun.symm χ) := by
    rintro _ ⟨i, rfl⟩
    rw [hcoroot, ← weightLatticeEmbedding_repr, ← Module.Basis.equivFun_apply,
      LinearEquiv.apply_symm_apply]
    exact hχ i
  obtain ⟨n, ξ, hn, hξ, h⟩ :=
    P.exists_nsmul_eq_sum_apply_zsmul_of_forall_coroot'_nonneg hω hrefl hx
  obtain ⟨N, η, hN, hη⟩ := D.exists_addMonoidHom_apply_eq_nsmul ξ
  refine ⟨N * n, η, mul_ne_zero hN hn, fun i ↦ ?_, ?_⟩
  · have := hη (P.root (t.simpleIndex ht i))
    rw [coe_rootDatum_root] at this
    rw [this]
    exact mul_nonneg N.cast_nonneg (hξ _ ⟨i, rfl⟩)
  · have h2 := congrArg (fun x ↦ (N • D.weightLatticeBasis.equivFun x)) h
    simp only [map_nsmul, LinearEquiv.apply_symm_apply, map_sum, map_zsmul] at h2
    rw [mul_smul, h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hη (ω j)
    dsimp only [ω] at hj ⊢
    rw [hj, mul_smul, natCast_zsmul, coordinateWeight_def, Module.Basis.equivFun_apply]

end TauCeti.DynkinType.ChevalleyDatum
