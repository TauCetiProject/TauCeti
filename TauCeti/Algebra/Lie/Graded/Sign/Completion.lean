/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Graded.CompletedBCHGroup
public import TauCeti.Algebra.Lie.Graded.Sign.Factorization

/-!
# Sign factorization of completed BCH groups

The completed sign subgroups are determined by their finite-order projections.
Ordered multiplication gives a set equivalence between the three sign subgroups
and the completed BCH group. Its inverse assembles the finite factorizations.
The zero sign factor is the one used to label a wall in scattering diagram reconstruction.

This is the completed factorization of T. Bridgeland, *Scattering diagrams, Hall algebras
and stability conditions*, §3.2 ([arXiv:1603.00416v4](https://arxiv.org/abs/1603.00416v4)).
Adapted from `Mei/Algebra/Lie/BCH/Sign/Completion.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
-/

public section

open TauCeti.CompletedGroup (projection)

namespace TauCeti.PositiveDegrees

variable {N R L A : Type*} [AddCommMonoid N] [DecidableEq N] [CommRing R] [SMul ℚ R]
  [LieRing L] [LieAlgebra R L] [LieAlgebra ℚ L] [IsScalarTower ℚ R L]
  [AddCommMonoid A] [LinearOrder A] [IsOrderedAddMonoid A]
  (d : PositiveDegrees N) (ℒ : N → Submodule R L) [GradedLieAlgebra ℒ] [IsPositiveGrading d ℒ]
  (θ : N →+ A)

/-- The subgroup whose logarithm at every order is supported in degrees of sign `s`. -/
noncomputable def completedSignSubgroup (s : SignType) : Subgroup (d.completedBCHGroup ℒ) :=
  ⨅ k : ℕ, (d.truncatedSignSubgroup ℒ θ k s).comap (projection k)

/-- Membership in a completed sign subgroup is tested in every finite truncation. -/
@[simp]
theorem mem_completedSignSubgroup {s : SignType} {a : d.completedBCHGroup ℒ} :
    a ∈ d.completedSignSubgroup ℒ θ s ↔
      ∀ k, projection k a ∈ d.truncatedSignSubgroup ℒ θ k s := by
  rw [completedSignSubgroup, Subgroup.mem_iInf]
  exact forall_congr' fun k => Subgroup.mem_comap

private noncomputable def completedSignFactor (a : d.completedBCHGroup ℒ) (s : SignType) :
    d.completedSignSubgroup ℒ θ s := by
  let c (k : ℕ) := (d.signFactorizationEquiv ℒ θ k).symm (projection k a) s
  let f (k : ℕ) : (d.bchTower ℒ).obj (Opposite.op k) :=
    (c k : BCHGroup (d.truncatedLie ℒ k))
  have hf : f ∈ d.completedBCHGroup ℒ := by
    refine (mem_completedGroup_iff _ _).mpr fun k l h => ?_
    rw [bchTower_map]
    -- The morphism in the tower evaluates by the concrete BCH truncation map.
    exact (d.truncationMap_signFactorizationEquiv_symm ℒ θ h (projection l a) s).trans
      (congrArg (fun x => ((d.signFactorizationEquiv ℒ θ k).symm x s :
        BCHGroup (d.truncatedLie ℒ k))) (BCHGroup.truncationMap_projection d ℒ h a))
  refine ⟨⟨f, hf⟩, (d.mem_completedSignSubgroup ℒ θ).mpr fun k => ?_⟩
  rw [CompletedGroup.projection_apply]
  exact (c k).property

private theorem projection_completedSignFactor (a : d.completedBCHGroup ℒ)
    (s : SignType) (k : ℕ) :
    projection k (d.completedSignFactor ℒ θ a s : d.completedBCHGroup ℒ) =
      ((d.signFactorizationEquiv ℒ θ k).symm (projection k a) s :
        BCHGroup (d.truncatedLie ℒ k)) := by
  rw [CompletedGroup.projection_apply, completedSignFactor]

/-- Multiplication in positive, zero and negative order identifies the three completed
sign subgroups with the completed BCH group as sets. -/
noncomputable def completedSignFactorizationEquiv :
    (∀ s, d.completedSignSubgroup ℒ θ s) ≃ d.completedBCHGroup ℒ where
  toFun a := a .pos * a .zero * a .neg
  invFun := d.completedSignFactor ℒ θ
  left_inv a := by
    funext s
    apply Subtype.ext
    refine CompletedGroup.ext fun k => ?_
    rw [projection_completedSignFactor]
    let c (t : SignType) : d.truncatedSignSubgroup ℒ θ k t :=
      ⟨projection k (a t : d.completedBCHGroup ℒ),
        (d.mem_completedSignSubgroup ℒ θ).mp (a t).property k⟩
    have hc : (d.signFactorizationEquiv ℒ θ k).symm (projection k
        ((a .pos : d.completedBCHGroup ℒ) * (a .zero : d.completedBCHGroup ℒ) *
          (a .neg : d.completedBCHGroup ℒ))) = c := by
      apply (d.signFactorizationEquiv ℒ θ k).symm_apply_eq.mpr
      simp only [signFactorizationEquiv_apply, c, map_mul]
      -- The coercions of the projected factors are the projections themselves, and the
      -- tower object at order k has the truncated BCH multiplication.
      rfl
    exact congrArg (fun f => (f s : BCHGroup (d.truncatedLie ℒ k))) hc
  right_inv a := by
    refine CompletedGroup.ext fun k => ?_
    simp only [map_mul, projection_completedSignFactor]
    have ha := (d.signFactorizationEquiv ℒ θ k).apply_symm_apply (projection k a)
    rw [signFactorizationEquiv_apply] at ha
    -- Multiplication at order k of the tower is the multiplication in the truncated BCH group.
    exact ha

/-- Completed recombination multiplies in positive, zero and negative order. -/
@[simp]
theorem completedSignFactorizationEquiv_apply (a : ∀ s, d.completedSignSubgroup ℒ θ s) :
    d.completedSignFactorizationEquiv ℒ θ a =
      (a .pos : d.completedBCHGroup ℒ) * a .zero * a .neg := (rfl)

/-- Each factor of a completed element projects to the corresponding finite factor. -/
@[simp]
theorem projection_completedSignFactorizationEquiv_symm (a : d.completedBCHGroup ℒ)
    (s : SignType) (k : ℕ) :
    projection k ((d.completedSignFactorizationEquiv ℒ θ).symm a s : d.completedBCHGroup ℒ) =
      ((d.signFactorizationEquiv ℒ θ k).symm (projection k a) s :
        BCHGroup (d.truncatedLie ℒ k)) :=
  d.projection_completedSignFactor ℒ θ a s k

/-- An element in the completed sign-`s` subgroup has itself as its `s`-factor and identity
factors at the other signs. -/
theorem completedSignFactorizationEquiv_symm_of_mem {s : SignType} {a : d.completedBCHGroup ℒ}
    (ha : a ∈ d.completedSignSubgroup ℒ θ s) (t : SignType) :
    ((d.completedSignFactorizationEquiv ℒ θ).symm a t : d.completedBCHGroup ℒ) =
      if t = s then a else 1 := by
  refine CompletedGroup.ext fun k => ?_
  rw [apply_ite (projection k), map_one, d.projection_completedSignFactorizationEquiv_symm ℒ θ]
  exact d.signFactorizationEquiv_symm_of_mem ℒ θ ((d.mem_completedSignSubgroup ℒ θ).mp ha k) t

/-- The three factors of the identity in the completion are identities. -/
@[simp]
theorem completedSignFactorizationEquiv_symm_one :
    (d.completedSignFactorizationEquiv ℒ θ).symm 1 = 1 := by
  funext s
  apply Subtype.ext
  simpa using d.completedSignFactorizationEquiv_symm_of_mem ℒ θ
    ((d.completedSignSubgroup ℒ θ s).one_mem) s

end TauCeti.PositiveDegrees
