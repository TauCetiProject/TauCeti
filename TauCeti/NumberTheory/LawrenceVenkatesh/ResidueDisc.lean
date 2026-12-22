/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Orbit.Closure.Finiteness
public import TauCeti.NumberTheory.LawrenceVenkatesh.PeriodDimension

/-!
# Finiteness on a residue disc with field twists

A finite set of labels and transport up to a field automorphism put the
projected period points in finitely many orbits. Under the dimension
bounds below, the preimage condition for lower-dimensional closed sets
then implies finiteness of the original set of parameters.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*,
  [arXiv:1807.02721v3](https://arxiv.org/abs/1807.02721v3), §3.5, proof of
  Proposition 3.4, and §6, proof of Lemma 6.2.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Topology
open scoped CategoryTheory.Obj

namespace TauCeti.LawrenceVenkatesh

universe u

variable {k : Type u} [Field k] (G : Over (Spec (.of k))) {X : Over (Spec (.of k))}
  [MonObj G] [ModObj G X] [LocallyOfFiniteType G.hom] [CompactSpace G.left]
  {H T : Type*} [TopologicalSpace H] {j : H → X.left} (hj : IsInducing j) (Φ : T → H)
  (hΦ : ∀ Z : Set H, IsClosed Z →
    topologicalKrullDim Z < topologicalKrullDim (closure (Set.range Φ)) → (Φ ⁻¹' Z).Finite)

include hj hΦ

/-- Residue disc criterion with field twists. For a finite extension L/E
there are only finitely many automorphisms along which the data can be
transported. The dimension hypotheses suffice as soon as 8d < m(d+1),
in particular for m at least eight and positive d. -/
theorem finite_of_field_twists_of_topologicalKrullDim_le {E L : Type*} [Field E] [Field L]
    [Algebra E L] [FiniteDimensional E L] {d m : ℕ} (hd₀ : 0 < d) (hm : 8 * d < m * (d + 1))
    (hG : topologicalKrullDim G.left ≤ (((4 * d ^ 2 : ℕ) : ℕ∞) : WithBot ℕ∞))
    (hZ : (((m * d * (d + 1) / 2 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤
      topologicalKrullDim (closure (Set.range Φ)))
    {I : Type*} {S : Set T} (label : T → I) (hS : (label '' S).Finite)
    (x : T → (L ≃ₐ[E] L) → (𝟙_ (Over (Spec (.of k))) ⟶ X))
    (htr : ∀ s ∈ S, ∀ t ∈ S, label s = label t →
      ∃ (i : L ≃ₐ[E] L) (g : 𝟙_ (Over (Spec (.of k))) ⟶ G),
        (g • x s i).left (IsLocalRing.closedPoint k) = j (Φ t)) :
    S.Finite := by
  refine SchemeAction.finite_of_finite_labels_of_translates G hj Φ hΦ ?_ label hS x htr
  apply lt_of_le_of_lt hG
  apply lt_of_lt_of_le _ hZ
  rw [WithBot.coe_lt_coe, Nat.cast_lt]
  exact (four_mul_sq_lt_mul_mul_succ_div_two_iff hd₀ m).mpr hm

end TauCeti.LawrenceVenkatesh
