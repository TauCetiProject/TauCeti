/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Special linear matrices in the coordinates of a family of endomorphisms

The 3–5 switch produces a fibre with a chosen frame of its 3-torsion. To pass from this
frame to every basis, we characterize the coordinate condition by an inclusion that makes
no reference to the basis or even its index type. That inclusion is preserved by conjugating the
family along a linear equivalence, as determinants are.
-/

public section

namespace Module.Basis

/-- A family realizes every special linear matrix in the coordinates of a given basis
exactly when it contains every endomorphism of determinant one. -/
theorem forall_specialLinearGroup_iff_det_one_subset_range
    {R V ι α : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] [DecidableEq ι] (b : Basis ι R V) (f : α → Module.End R V) :
    (∀ g : Matrix.SpecialLinearGroup ι R, ∃ a, ∀ v,
      b.equivFun (f a v) = (g : Matrix ι ι R).mulVec (b.equivFun v)) ↔
      {u : Module.End R V | LinearMap.det u = 1} ⊆ Set.range f := by
  constructor
  · intro h u hu
    obtain ⟨a, ha⟩ := h ⟨LinearMap.toMatrix b b u, (LinearMap.det_toMatrix b u).trans hu⟩
    refine ⟨a, LinearMap.ext fun v ↦ b.equivFun.injective ?_⟩
    rw [ha v, b.equivFun_apply, b.equivFun_apply]
    exact LinearMap.toMatrix_mulVec_repr b b u v
  · intro h g
    obtain ⟨a, ha⟩ := h (show LinearMap.det (Matrix.toLin b b (g : Matrix ι ι R)) = 1 from
      (LinearMap.det_toLin b _).trans g.det_coe)
    refine ⟨a, fun v ↦ ?_⟩
    rw [ha, b.equivFun_apply, b.equivFun_apply]
    exact Matrix.repr_toLin b b _ v

end Module.Basis

namespace LinearEquiv

/-- **Conjugation preserves containing the endomorphisms of determinant one.** For
`e : V ≃ₗ[R] W`, the image under conjugation by `e` of a set `S` of endomorphisms of `V` contains
every endomorphism of `W` of determinant one exactly when `S` contains every endomorphism of `V`
of determinant one. This is the set-level form of
`SpecialLinearGroup.range_toGeneralLinearGroup_le_range_comp_congrLinearEquiv_iff`. -/
theorem setOf_det_eq_one_subset_image_conj_iff {R V W : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] [AddCommGroup W] [Module R W] (e : V ≃ₗ[R] W) (S : Set (Module.End R V)) :
    {u : Module.End R W | LinearMap.det u = 1} ⊆ e.conj '' S ↔
      {u : Module.End R V | LinearMap.det u = 1} ⊆ S := by
  constructor
  · intro h u hu
    obtain ⟨v, hv, hvu⟩ := h (a := e.conj u) (by rwa [Set.mem_ofPred_eq, LinearMap.det_conj'])
    exact e.conj.injective hvu ▸ hv
  · intro h u hu
    exact ⟨e.symm.conj u, h (by rwa [Set.mem_ofPred_eq, LinearMap.det_conj']), by simp⟩

end LinearEquiv
