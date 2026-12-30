/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LiftedWord
import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Weyl

/-!
# Weyl words in the Chevalley group spelling `1` lie in the torus

For a Chevalley datum `D` over an arbitrary commutative ring `A`, conjugating Steinberg's Weyl
element `n_γ(s)` by `n_{αᵢ}(1)` produces `n_{sᵢ γ}(ε s)`
(`ChevalleyDatum.weylElement_conj_weylElement`), so the pinned simple Weyl representatives, the
elements `n_γ(s)` and the actual character-lattice torus `T_D(A)` satisfy the hypotheses of the
strong-exchange shortening of lifted words
(`TauCeti.DynkinType.list_prod_mem_of_simplyConnectedWeylWordProd_eq_one`, in
`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.LiftedWord`).

## Main results

* `ChevalleyDatum.weylWord_mem_range_torusPoints_of_simplyConnectedWeylWordProd_eq_one`: any
  word of pinned simple Weyl representatives spelling `1` in the Weyl group lies in
  `(D.torusPoints A).range`, over every commutative ring `A` and for every valid Dynkin type.
* `ChevalleyDatum.isCharacterMap_conj_inv_weylWord`: conjugation by the inverse of a word acts on
  the characters of the actual torus by the product of the simple reflections, which is the action
  of the Weyl-group element by
  `ChevalleyDatum.weightLatticeEmbedding_list_prod_simpleReflectionCharacterMap`.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemmas 19–22.
* R. W. Carter, *Simple Groups of Lie Type*, §7.2.
-/

public section

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- **Any word of simple Weyl representatives spelling `1` in the Weyl group lies in the actual
torus `T_D(A)`**, over an arbitrary commutative ring `A` and for every valid Dynkin type. -/
theorem weylWord_mem_range_torusPoints_of_simplyConnectedWeylWordProd_eq_one (A : Type v)
    [CommRing A] (l : List (Fin t.rank)) (hl : t.simplyConnectedWeylWordProd ht l = 1) :
    (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod ∈ (D.torusPoints A).range := by
  refine list_prod_mem_of_simplyConnectedWeylWordProd_eq_one
    (W := fun γ => Set.range (D.weylElement γ A))
    (fun i γ _ ⟨s, hs⟩ => ⟨_, hs ▸ (D.weylElement_conj_weylElement i γ A s).symm⟩)
    (fun i => D.weylElement_mem_normalizer_range_torusPoints i A) (fun i _ ⟨s, hs⟩ => ?_)
    (fun i => ⟨1, rfl⟩) l hl
  have h : D.weylElement (t.simpleIndex ht i) A 1 * D.weylElement (t.simpleIndex ht i) A s =
      D.weylElement (t.simpleIndex ht i) A 1 * D.torusPoints A (D.simpleCorootParameter i A s) *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ *
        (D.weylElement (t.simpleIndex ht i) A 1 * D.weylElement (t.simpleIndex ht i) A 1) := by
    rw [D.weylElement_simpleIndex_eq_torusPoints_mul A i s]
    group
  rw [← hs, h, D.weylElement_conj_torusPoints, D.weylElement_mul_self,
    D.simpleCorootPoints_eq_torusPoints, ← map_mul]
  exact ⟨_, rfl⟩

/-- On characters, a word of simple reflections acts through the Weyl-group element it spells. -/
theorem weightLatticeEmbedding_list_prod_simpleReflectionCharacterMap (l : List (Fin t.rank))
    (χ : Fin t.rank → ℤ) :
    D.weightLatticeEmbedding ((l.map D.simpleReflectionCharacterMap).prod χ) =
      t.simplyConnectedWeylWordProd ht l • D.weightLatticeEmbedding χ := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      weightLatticeEmbedding_simpleReflectionCharacterMap, ih, simplyConnectedWeylWordProd_cons,
      mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]

/-- **The action of a Weyl word on the actual torus.** If `n` is the word `n_{i₁} ⋯ n_{iₘ}` in the
simple Weyl representatives, then `t ↦ n⁻¹ t n` acts on characters by `s_{i₁} ⋯ s_{iₘ}`. -/
theorem isCharacterMap_conj_inv_weylWord (l : List (Fin t.rank)) (A : Type v) [CommRing A] :
    IsCharacterMap (D.torusPoints A)
      (MulAut.conj (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod⁻¹ :
        D.points A →* D.points A)
      (l.map D.simpleReflectionCharacterMap).prod := by
  induction l with
  | nil => exact isCharacterMap_iff.mpr fun s => by simp
  | cons i l ih =>
    refine isCharacterMap_iff.mpr fun s => ?_
    -- The simple reflection is an involution, so `n_i⁻¹` acts on the torus as `n_i` does.
    have hi : (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ * D.torusPoints A s *
        D.weylElement (t.simpleIndex ht i) A 1 =
          D.torusPoints A (torusPointMap (D.simpleReflectionCharacterMap i) s) := by
      have h := D.weylElement_conj_torusPoints i A (D.simpleReflectionTorusParameter i A s)
      rw [simpleReflectionTorusParameter_simpleReflectionTorusParameter] at h
      rw [torusPointMap_simpleReflectionCharacterMap, ← h]
      group
    have h := ih.map_apply (torusPointMap (D.simpleReflectionCharacterMap i) s)
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, torusPointMap_mul,
      MonoidHom.comp_apply, ← h, ← hi]
    simp [mul_assoc]

end TauCeti.DynkinType.ChevalleyDatum
