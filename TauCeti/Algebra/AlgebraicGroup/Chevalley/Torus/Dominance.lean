/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominant
public import TauCeti.LinearAlgebra.RootSystem.Dominance.Rational
import TauCeti.LinearAlgebra.FreeModule.Int
import TauCeti.LinearAlgebra.RootSystem.Dominance.Coweight
import TauCeti.LinearAlgebra.RootSystem.Dominance.TraceForm
import TauCeti.LinearAlgebra.RootSystem.Dominance.WellFounded
import TauCeti.LinearAlgebra.RootSystem.Flip

/-!
# The dominance order on the cocharacters of the torus of a Chevalley datum

Let `D` be a Chevalley datum with torus `T`. A cocharacter `l` of `T` is below `l'` in the
*dominance order* if some positive multiple of `l' - l` is a sum of simple coroots. This is the
rational dominance order `RootPairing.Base.RatLE` on the coweights of the root datum of `D`, in the
coordinates of `T`. Equivalently, `⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ` of `T`. Only
finitely many dominant cocharacters lie below a given cocharacter.

The file also expresses a multiple of a dominant character `χ` through the weights `ω j` of the
representation of `D`, with multiplicity, as `∑ j, η (ω j) • ω j` for a dominant cocharacter `η`.
Hence an inequality `⟨l, χ⟩ ≤ ⟨l', χ⟩` follows from the inequalities for the sums of the weights
with `η (ω j) ≥ c`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.DominanceLE`: the dominance order on cocharacters.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.dominanceLE_iff`: the dominance order is detected by the
  pairings with the dominant characters.
* `TauCeti.DynkinType.ChevalleyDatum.DominanceLE.antisymm`: the dominance order is antisymmetric.
* `TauCeti.DynkinType.ChevalleyDatum.DominanceLE.add`: the dominance order is compatible with
  addition.
* `TauCeti.DynkinType.ChevalleyDatum.finite_setOf_dominanceLE_mem_dominantCocharacters`: only
  finitely many dominant cocharacters lie below a given cocharacter.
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
if the coweight `μ ↦ ⟨l, μ⟩` is below `μ ↦ ⟨l', μ⟩` in the rational dominance order of the coweights
of the root datum of `D`, that is, if some positive multiple of `l' - l` is a sum of simple coroots.
Equivalently, `⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ`
(`TauCeti.DynkinType.ChevalleyDatum.dominanceLE_iff`). -/
def DominanceLE (l l' : Fin t.rank → ℤ) : Prop :=
  D.rootDatumBase.flip.RatLE (dotProductEquiv ℤ _ l ∘ₗ D.weightLatticeBasis.equivFun.toLinearMap)
    (dotProductEquiv ℤ _ l' ∘ₗ D.weightLatticeBasis.equivFun.toLinearMap)

/-- The dominance order on cocharacters is the rational dominance order on the coweights of the root
datum of `D`. -/
theorem dominanceLE_iff_ratLE {l l' : Fin t.rank → ℤ} : D.DominanceLE l l' ↔
    D.rootDatumBase.flip.RatLE
      (dotProductEquiv ℤ _ l ∘ₗ D.weightLatticeBasis.equivFun.toLinearMap)
      (dotProductEquiv ℤ _ l' ∘ₗ D.weightLatticeBasis.equivFun.toLinearMap) :=
  .rfl

/-- A cocharacter is determined by the coweight that it defines. -/
private theorem dotProductEquiv_comp_equivFun_injective :
    Function.Injective fun l : Fin t.rank → ℤ ↦
      dotProductEquiv ℤ _ l ∘ₗ D.weightLatticeBasis.equivFun.toLinearMap := fun _ _ h ↦
  (dotProductEquiv ℤ _).injective
    ((LinearMap.cancel_right D.weightLatticeBasis.equivFun.surjective).mp h)

variable {D}

/-- **The dominance order through dominant characters**: `l` is below `l'` exactly when
`⟨l, χ⟩ ≤ ⟨l', χ⟩` for every dominant character `χ`, that is, for every character that is
nonnegative on the simple coroots. -/
theorem dominanceLE_iff {l l' : Fin t.rank → ℤ} : D.DominanceLE l l' ↔
    ∀ χ : Fin t.rank → ℤ, (∀ i, 0 ≤ D.weightLatticeEmbedding χ i) → l ⬝ᵥ χ ≤ l' ⬝ᵥ χ := by
  let e := D.weightLatticeBasis.equivFun
  have hroot (i : Fin t.rank) (μ : D.weightLattice) :
      D.rootDatum.flip.root' (t.simpleIndex ht i) μ = D.weightLatticeEmbedding (e μ) i := by
    rw [RootPairing.flip_root', rootDatum_coroot'_simpleIndex_apply, Module.Basis.equivFun_apply,
      weightLatticeEmbedding_repr]
  rw [dominanceLE_iff_ratLE, RootPairing.Base.ratLE_iff_forall_toLinearMap_apply_le,
    e.surjective.forall]
  refine forall_congr' fun μ ↦ imp_congr ?_ (by simp [e])
  simp only [RootPairing.Base.flip_support, rootDatumBase_support, ← support_rationalBase, ← hroot]
  refine ⟨fun h i ↦ h _ (simpleIndex_mem_support i), fun h γ hγ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hγ
  exact h i

/-- The dominance order is reflexive. -/
@[refl, simp]
theorem DominanceLE.refl (l : Fin t.rank → ℤ) : D.DominanceLE l l :=
  D.dominanceLE_iff_ratLE.mpr (.refl _ _)

/-- The dominance order is transitive. -/
@[trans]
theorem DominanceLE.trans {l l' l'' : Fin t.rank → ℤ} (h : D.DominanceLE l l')
    (h' : D.DominanceLE l' l'') : D.DominanceLE l l'' :=
  D.dominanceLE_iff_ratLE.mpr
    ((D.dominanceLE_iff_ratLE.mp h).trans (D.dominanceLE_iff_ratLE.mp h'))

/-- The dominance order is antisymmetric. -/
theorem DominanceLE.antisymm {l l' : Fin t.rank → ℤ} (h : D.DominanceLE l l')
    (h' : D.DominanceLE l' l) : l = l' :=
  D.dotProductEquiv_comp_equivFun_injective
    ((D.dominanceLE_iff_ratLE.mp h).antisymm (D.dominanceLE_iff_ratLE.mp h'))

/-- The dominance order is compatible with adding cocharacters. -/
theorem DominanceLE.add {l l' m m' : Fin t.rank → ℤ} (h : D.DominanceLE l l')
    (h' : D.DominanceLE m m') : D.DominanceLE (l + m) (l' + m') := by
  rw [dominanceLE_iff_ratLE, map_add, map_add, LinearMap.add_comp, LinearMap.add_comp]
  exact (D.dominanceLE_iff_ratLE.mp h).add (D.dominanceLE_iff_ratLE.mp h')

variable (D)

/-- Adding a cocharacter on the right leaves the dominance order unchanged. -/
@[simp]
theorem dominanceLE_add_right_iff (l l' m : Fin t.rank → ℤ) :
    D.DominanceLE (l + m) (l' + m) ↔ D.DominanceLE l l' := by
  simp only [dominanceLE_iff_ratLE, map_add, LinearMap.add_comp,
    RootPairing.Base.ratLE_add_right_iff]

/-- Adding a cocharacter on the left leaves the dominance order unchanged. -/
@[simp]
theorem dominanceLE_add_left_iff (l l' m : Fin t.rank → ℤ) :
    D.DominanceLE (m + l) (m + l') ↔ D.DominanceLE l l' := by
  simp only [dominanceLE_iff_ratLE, map_add, LinearMap.add_comp,
    RootPairing.Base.ratLE_add_left_iff]

/-- Only finitely many dominant cocharacters lie below a given cocharacter in the dominance order.
-/
theorem finite_setOf_dominanceLE_mem_dominantCocharacters (l : Fin t.rank → ℤ) :
    {m ∈ D.dominantCocharacters | D.DominanceLE m l}.Finite := by
  refine ((D.rootDatumBase.flip.finite_setOf_ratLE_mem_dominantChamber _).preimage
    D.dotProductEquiv_comp_equivFun_injective.injOn).subset
      fun m ⟨hm, hml⟩ ↦ ⟨?_, D.dominanceLE_iff_ratLE.mp hml⟩
  rw [← RootPairing.coe_dominantWeights]
  exact D.mem_dominantCocharacters_iff_mem_dominantWeights.mp hm

/-- The simple reflections of the root datum of `D` permute the weights of the representation. -/
private theorem exists_perm_weight_eq_reflection (i : Fin t.rank) :
    ∃ e : Equiv.Perm (Fin D.dim), ∀ j,
      (⟨D.weight (e j), D.weight_mem_weightLattice _⟩ : D.weightLattice) =
        D.rootDatum.reflection (t.simpleIndex ht i) ⟨D.weight j, D.weight_mem_weightLattice j⟩ := by
  obtain ⟨e, he⟩ := D.exists_perm_coordinateWeight_eq i
  refine ⟨e, fun j ↦ Subtype.ext ?_⟩
  -- The coordinates and the inclusion of the weight lattice both intertwine the reflections.
  have h := congrArg D.weightLatticeEmbedding (he j)
  rw [weightLatticeEmbedding_simpleReflectionCharacterMap,
    weightLatticeEmbedding_coordinateWeight, weightLatticeEmbedding_coordinateWeight] at h
  have h' := D.rootDatumHom.weightMap_reflection (t.simpleIndex ht i)
    ⟨D.weight j, D.weight_mem_weightLattice j⟩
  rw [rootDatumHom_weightMap, rootDatumHom_indexEquiv, Equiv.refl_apply, Submodule.subtype_apply,
    Submodule.subtype_apply] at h'
  exact h.trans h'.symm

/-- A nonzero multiple of a dominant character `χ` is `∑ j, η (ω j) • ω j`, where the `ω j` are the
weights of the representation and `η` is nonnegative on the simple roots. -/
theorem exists_nsmul_eq_sum_zsmul_coordinateWeight {χ : Fin t.rank → ℤ}
    (hχ : ∀ i, 0 ≤ D.weightLatticeEmbedding χ i) :
    ∃ (n : ℕ) (η : (Fin t.rank → ℤ) →+ ℤ), n ≠ 0 ∧
      (∀ i, 0 ≤ η ((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))) ∧
      n • χ = ∑ j, η (D.weight j) • D.coordinateWeight j := by
  let P := D.rootDatum
  let ω (j : Fin D.dim) : D.weightLattice := ⟨D.weight j, D.weight_mem_weightLattice j⟩
  have hω : AddSubgroup.closure (Set.range ω) = ⊤ := by
    rw [← Submodule.span_int_eq_addSubgroupClosure, D.span_range_mk_weight_eq_top,
      Submodule.top_toAddSubgroup]
  have hx : ∀ i ∈ Set.range (t.simpleIndex ht),
      0 ≤ P.coroot' i (D.weightLatticeBasis.equivFun.symm χ) := by
    rintro _ ⟨i, rfl⟩
    rw [rootDatum_coroot'_simpleIndex_apply, ← weightLatticeEmbedding_repr,
      ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    exact hχ i
  obtain ⟨n, ξ, hn, hξ, h⟩ :=
    P.exists_nsmul_eq_sum_apply_zsmul_of_forall_coroot'_nonneg hω
      (Set.forall_mem_range.mpr D.exists_perm_weight_eq_reflection) hx
  -- A multiple of `ξ` extends to the lattice of all integral weights, which has the same rank.
  obtain ⟨N, hN, g, -, hg⟩ := LinearMap.exists_comp_eq_nsmul_id_of_injective
    D.weightLattice.injective_subtype (by
      rw [Module.finrank_eq_card_basis D.weightLatticeBasis, Module.finrank_fintype_fun_eq_card])
  let η : (Fin t.rank → ℤ) →+ ℤ := ξ.comp g.toAddMonoidHom
  have hη (μ : D.weightLattice) : η μ = N * ξ μ := by
    simpa [η] using congrArg ξ (LinearMap.congr_fun hg μ)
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
