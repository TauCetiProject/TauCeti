/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Rational
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Word
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Dominant cocharacters of the torus of a Chevalley datum

Let `D` be a Chevalley datum with torus `T` and character lattice `Λ(D)`. The chosen basis of `Λ(D)`
identifies the cocharacters of `T` with `Fin t.rank → ℤ`, in such a way that the pairing of a
cocharacter with a character is the dot product. The cocharacter `l` sends `z` to the point of `T`
with coordinates `z ^ l i`. This file defines the submonoid `X_*(T)⁺` of dominant cocharacters,
those that are nonnegative on the simple roots, and proves the comparison `⟨l, w μ⟩ ≤ ⟨l, μ⟩` for a
dominant cocharacter `l`, a dominant character `μ` and a Weyl-group element `w`.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.dominantCocharacters`: the submonoid `X_*(T)⁺`.

## Main results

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
dual to the chosen basis of its character lattice: the cocharacters whose pairing with every simple
root is nonnegative. -/
noncomputable def dominantCocharacters : AddSubmonoid (Fin t.rank → ℤ) where
  carrier := {l | ∀ i, 0 ≤ l ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i)}
  zero_mem' i := by simp
  add_mem' hl hl' i := by
    rw [add_dotProduct]
    exact add_nonneg (hl i) (hl' i)

/-- A cocharacter is dominant exactly when its pairing with every simple root is nonnegative. -/
theorem mem_dominantCocharacters_iff {l : Fin t.rank → ℤ} :
    l ∈ D.dominantCocharacters ↔ ∀ i, 0 ≤ l ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i) :=
  Iff.rfl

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

/-- A dominant cocharacter is nonnegative on every positive root. -/
theorem dotProduct_coordinateRoot_nonneg_of_mem_dominantCocharacters {l : Fin t.rank → ℤ}
    (hl : l ∈ D.dominantCocharacters) {γ : Fin t.numRoots}
    (hγ : γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht)) :
    0 ≤ l ⬝ᵥ D.coordinateRoot γ := by
  refine D.dotProduct_nonneg_of_mem_dominantCocharacters hl ?_
  rw [weightLatticeEmbedding_coordinateRoot]
  exact root_mem_posRootCone_of_mem_posRoots _ _ (posRoots_rationalRootSystem t ht ▸ hγ)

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
