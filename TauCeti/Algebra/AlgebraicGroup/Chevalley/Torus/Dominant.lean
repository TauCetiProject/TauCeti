/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
public import TauCeti.LinearAlgebra.RootSystem.Dominance.Monoid
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Word
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Dominant cocharacters of the torus of a Chevalley datum

Let `D` be a Chevalley datum with torus `T` and character lattice `Λ(D)`. The chosen basis of `Λ(D)`
identifies the cocharacters of `T` with `Fin t.rank → ℤ`, in such a way that the pairing of a
cocharacter with a character is the dot product. The cocharacter `l` sends `z` to the point of `T`
with coordinates `z ^ l i`. This file defines the submonoid `X_*(T)⁺` of dominant cocharacters, the
dominant coweights of the root datum of `D` in these coordinates. They are the cocharacters that are
nonnegative on the simple roots. It also proves the comparison `⟨l, w μ⟩ ≤ ⟨l, μ⟩` for a
dominant cocharacter `l`, a dominant character `μ` and a Weyl-group element `w`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.dominantCocharacters`: the submonoid `X_*(T)⁺`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.eq_zero_of_forall_dotProduct_coordinateRoot_eq_zero`: a
  cocharacter that vanishes on the simple roots is zero.
* `TauCeti.DynkinType.ChevalleyDatum.dotProduct_nonneg_of_mem_dominantCocharacters`: a dominant
  cocharacter is nonnegative on the cone spanned by the positive roots.
* `dotProduct_list_prod_simpleReflectionCharacterMap_le_of_mem_dominantCocharacters`, in the
  namespace `TauCeti.DynkinType.ChevalleyDatum`: the inequality `⟨l, w μ⟩ ≤ ⟨l, μ⟩`.

## References

* N. Bourbaki, *Groupes et algèbres de Lie*, Chapitre VI, §1, no. 6, Proposition 18.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- The **dominant cocharacters** `X_*(T)⁺` of the torus of a Chevalley datum, in the coordinates
dual to the chosen basis of its character lattice: the cocharacters `l` for which the coweight
`μ ↦ ⟨l, μ⟩` is dominant for the root datum of `D`. -/
noncomputable def dominantCocharacters : AddSubmonoid (Fin t.rank → ℤ) :=
  (D.rootDatum.flip.dominantWeights D.rootDatumBase.flip).comap
    (D.weightLatticeBasis.equivFun.toLinearMap.dualMap ∘ₗ (dotProductEquiv ℤ _).toLinearMap)

/-- A cocharacter `l` is dominant exactly when the coweight `μ ↦ ⟨l, μ⟩` is a dominant coweight of
the root datum of `D`. -/
theorem mem_dominantCocharacters_iff_mem_dominantWeights {l : Fin t.rank → ℤ} :
    l ∈ D.dominantCocharacters ↔
      dotProductEquiv ℤ _ l ∘ₗ D.weightLatticeBasis.equivFun.toLinearMap ∈
        D.rootDatum.flip.dominantWeights D.rootDatumBase.flip := by
  rw [dominantCocharacters, AddSubmonoid.mem_comap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearMap.dualMap_apply']

/-- A cocharacter is dominant exactly when its pairing with every simple root is nonnegative. -/
@[simp]
theorem mem_dominantCocharacters_iff {l : Fin t.rank → ℤ} :
    l ∈ D.dominantCocharacters ↔ ∀ i, 0 ≤ l ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i) := by
  have h (γ : Fin t.numRoots) : D.rootDatum.root' γ
      (dotProductEquiv ℤ _ l ∘ₗ D.weightLatticeBasis.equivFun.toLinearMap) =
        l ⬝ᵥ D.coordinateRoot γ := by
    simp [RootPairing.root']
  rw [mem_dominantCocharacters_iff_mem_dominantWeights, ← SetLike.mem_coe,
    RootPairing.coe_dominantWeights, RootPairing.mem_dominantChamber_flip_iff]
  simp only [h, rootDatumBase_support, ← support_rationalBase]
  refine ⟨fun hl i ↦ hl _ (simpleIndex_mem_support i), fun hl γ hγ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hγ
  exact hl i

/-- A cocharacter is zero if its pairing with every simple root is zero. -/
theorem eq_zero_of_forall_dotProduct_coordinateRoot_eq_zero {l : Fin t.rank → ℤ}
    (hl : ∀ i, l ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i) = 0) : l = 0 := by
  by_contra hne
  obtain ⟨v, hv, h⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr (Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨l, hne, show (Matrix.of fun i ↦ D.coordinateRoot (t.simpleIndex ht i)).mulVec l = 0 from
      funext fun i ↦ by simpa [Matrix.mulVec, dotProduct_comm] using hl i⟩)
  refine hv (funext (Fintype.linearIndependent_iff.mp D.linearIndependent_coordinateRoot_simpleIndex
    v (funext fun j ↦ ?_)))
  simpa [Matrix.vecMul, dotProduct] using congrFun h j

/-- A dominant cocharacter is nonnegative on every character in the cone of the positive roots. -/
theorem dotProduct_nonneg_of_mem_dominantCocharacters {l χ : Fin t.rank → ℤ}
    (hl : l ∈ D.dominantCocharacters)
    (hχ : D.weightLatticeEmbedding χ ∈
      posRootCone (t.simplyConnectedRootDatum ht) (t.simplyConnectedBase ht)) :
    0 ≤ l ⬝ᵥ χ := by
  obtain ⟨f, hf⟩ := (mem_posRootCone _ _).mp hχ
  have hχ' : χ = ∑ j ∈ (t.simplyConnectedBase ht).support, f j • D.coordinateRoot j :=
    D.weightLatticeEmbedding_injective (by
      simp only [hf, map_sum, map_nsmul, weightLatticeEmbedding_coordinateRoot])
  rw [hχ', dotProduct_sum]
  refine Finset.sum_nonneg fun j hj ↦ ?_
  obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support (by rwa [support_rationalBase])
  rw [dotProduct_smul]
  exact nsmul_nonneg (D.mem_dominantCocharacters_iff.mp hl i) _

/-- **A dominant cocharacter is largest on the dominant character of a Weyl orbit**:
`⟨l, w μ⟩ ≤ ⟨l, μ⟩` for dominant `l` and `μ`, where the Weyl-group element `w` is spelled by a word
in the simple reflections. -/
theorem dotProduct_list_prod_simpleReflectionCharacterMap_le_of_mem_dominantCocharacters
    {l χ : Fin t.rank → ℤ} (hl : l ∈ D.dominantCocharacters)
    (hχ : ∀ i, 0 ≤ D.weightLatticeEmbedding χ i) (w : List (Fin t.rank)) :
    l ⬝ᵥ (w.map D.simpleReflectionCharacterMap).prod χ ≤ l ⬝ᵥ χ := by
  have := t.isReduced_simplyConnectedRootDatum ht
  rw [← sub_nonneg, ← dotProduct_sub]
  refine D.dotProduct_nonneg_of_mem_dominantCocharacters hl ?_
  rw [map_sub, weightLatticeEmbedding_list_prod_simpleReflectionCharacterMap]
  refine sub_weylGroup_smul_mem_posRootCone_of_dominantIntegral (fun j hj ↦ ?_) _
  obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support (by rwa [support_rationalBase])
  exact ⟨_, by rw [t.coroot'_simpleIndex_apply ht]; exact (Int.toNat_of_nonneg (hχ i)).symm⟩

end TauCeti.DynkinType.ChevalleyDatum
