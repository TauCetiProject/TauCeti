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

end TauCeti.DynkinType.ChevalleyDatum
