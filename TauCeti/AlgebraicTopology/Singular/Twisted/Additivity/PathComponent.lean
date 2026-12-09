/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Twisted.Additivity.Basic

/-!
# Additivity of singular homology with local coefficients over path components

Let `X` be a space partitioned into pieces `s i` that are closed under joining by paths, such as
its path components or unions of them. The pieces need not be open: the path components of a space
that is not locally path connected are not. A singular simplex has a path connected image, so it
lies in exactly one piece, and it comes from exactly one singular simplex of that piece
(`TauCeti.toSSet_map_subtypeVal_app_bijective_of_joined`). So for a local coefficient system `L`
on `X`, the twisted homology of `X` is the coproduct of the twisted homologies of the pieces, with
the restricted systems and the maps induced by the inclusions as the cofan legs
(`TauCeti.LocalCoefficientSystem.isColimitCofanTwistedHomologyOfJoined`). This is the decomposition
of the second page of the Serre spectral sequence over a base that is not path connected.

## Main results

* `TauCeti.toSSet_map_subtypeVal_app_bijective_of_joined`: the singular simplices of `X` are those
  of the pieces of a partition of `X` into pieces closed under joining by paths.
* `TauCeti.LocalCoefficientSystem.isColimitCofanTwistedHomologyOfJoined`: twisted homology is
  additive over such a partition.

## References

* A. Hatcher, *Algebraic Topology*, Proposition 2.6 and Section 3.H.
-/

public section

noncomputable section

open CategoryTheory Limits TopCat Set Function Convexity
open scoped Simplicial

universe u v w

namespace TauCeti

variable {ι : Type v} {X : Type v} [TopologicalSpace X] (s : ι → Set X)
  (hs : Pairwise (Disjoint on s)) (hcover : ∀ x, ∃ i, x ∈ s i)
  (hjoined : ∀ i x y, Joined x y → x ∈ s i → y ∈ s i)

include hs hcover hjoined in
/-- **The singular simplices of a space are those of the pieces of a partition closed under
paths.** If `X` is partitioned into pairwise disjoint pieces `s i`, each closed under joining by
paths, then in each degree every singular simplex of `X` comes from a unique piece and a unique
singular simplex of that piece: the topological simplex is path connected. -/
lemma toSSet_map_subtypeVal_app_bijective_of_joined (n : SimplexCategoryᵒᵖ) : Function.Bijective
    (fun p : Σ i, (toSSet.obj (TopCat.of (s i))).obj n ↦
      (toSSet.map (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)).app n p.2) := by
  obtain ⟨x₀⟩ : Nonempty (StdSimplex ℝ (Fin (n.unop.len + 1))) := inferInstance
  refine ⟨?_, fun τ ↦ ?_⟩
  · rintro ⟨i, σ⟩ ⟨j, σ'⟩ h
    have h' (x) : ((toSSetObjEquiv (TopCat.of (s i)) n σ x : s i) : X) =
        ((toSSetObjEquiv (TopCat.of (s j)) n σ' x : s j) : X) := by
      have h₁ := congrArg (toSSetObjEquiv (TopCat.of X) n) h
      dsimp only at h₁
      rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app,
        TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app] at h₁
      simpa using congrArg (fun f ↦ f x) h₁
    obtain rfl : i = j := by
      by_contra hij
      exact (hs hij).ne_of_mem (toSSetObjEquiv _ n σ x₀).property
        (toSSetObjEquiv _ n σ' x₀).property (h' x₀)
    refine Sigma.ext rfl (heq_of_eq ((toSSetObjEquiv (TopCat.of (s i)) n).injective ?_))
    ext x
    exact h' x
  · let f := toSSetObjEquiv (TopCat.of X) n τ
    obtain ⟨i, hi⟩ := hcover (f x₀)
    have hrange (x) : f x ∈ s i :=
      hjoined i _ _ ((PathConnectedSpace.joined x₀ x).map f.continuous) hi
    refine ⟨⟨i, (toSSetObjEquiv (TopCat.of (s i)) n).symm
      ⟨fun x ↦ ⟨f x, hrange x⟩, by fun_prop⟩⟩, ?_⟩
    apply (toSSetObjEquiv (TopCat.of X) n).injective
    rw [TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, Equiv.apply_symm_apply]
    ext x
    simp [f]

namespace LocalCoefficientSystem

variable {R : Type u} [Ring R] (L : LocalCoefficientSystem.{u, v, max v w} R (TopCat.of X))

include hs hcover hjoined in
/-- **Twisted homology is additive over a partition closed under paths.** If `X` is partitioned
into pairwise disjoint pieces `s i`, each closed under joining by paths, such as its path
components, then in every degree the twisted homology of `X` with coefficients in `L` is the
coproduct of the twisted homologies of the pieces, with the restricted coefficient systems and the
maps induced by the inclusions as the cofan legs. -/
def isColimitCofanTwistedHomologyOfJoined (k : ℕ) :
    IsColimit (Cofan.mk (L.twistedHomology k)
      (fun _ ↦ twistedHomologyMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) L k) :
      Cofan fun i ↦ ((pullback (TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
        C(s i, X))).hom).obj L).twistedHomology k) := by
  refine isColimitCofanMkObjOfIsColimit (HomologicalComplex.homologyFunctor _ _ k) _ _ ?_
  refine HomologicalComplex.isColimitOfEval _ _ fun n ↦ ?_
  exact (isColimitMapCoconeCofanMkEquiv
    (HomologicalComplex.eval (ModuleCat.{max v w} R) (ComplexShape.down ℕ) n) _ _).symm
      (isColimitCofanTwistedChainComplexXOfBijective (fun i ↦ TopCat.of (s i))
        (fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) L n
        (toSSet_map_subtypeVal_app_bijective_of_joined s hs hcover hjoined (Opposite.op ⦋n⦌)))

end LocalCoefficientSystem

end TauCeti
