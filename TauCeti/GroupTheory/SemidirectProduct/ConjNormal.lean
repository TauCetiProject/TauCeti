/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.GroupTheory.SemidirectProduct.Graph

/-!
# Semidirect products with an action on a normal subgroup through its ambient group

Let `N` be a normal subgroup of a group `K` and let `s : W →* K` be a homomorphism. Then `W` acts on
`N` by conjugation through `s`, and `(n, w) ↦ n * s w` is a homomorphism `N ⋊ W →* K`. This file
compares homomorphisms from a monoid `L` to `N ⋊ W` with homomorphisms to `K`.

A homomorphism `L →* N ⋊ W` with given projection `p : L →* W` is determined by its composite with
`N ⋊ W →* K`. The homomorphisms `ρ : L →* K` that arise are those with `ρ g ∈ N * s (p g)`, and
conjugation by `N` corresponds to conjugation by `N`.

The example in view is the L-group of a quasi-split even special orthogonal group: there `N` is the
special orthogonal group in the orthogonal group `K`, and the Galois group acts through a
homomorphism to `K`.

## Main definitions

* `Subgroup.conjNormalLift`: the homomorphism `(n, w) ↦ n * s w` from `N ⋊ W` to `K`.

## Main results

* `Subgroup.exists_conjNormalLift_comp_eq_iff`: the homomorphisms to `K` that lift to
  `N ⋊ W` with a given projection to `W`.
* `Subgroup.eq_of_conjNormalLift_comp_eq`: the lift is unique.
* `Subgroup.eq_conj_inl_comp_iff`: conjugation by `N` before and after composing with
  `conjNormalLift`.
-/

public section

open SemidirectProduct

namespace Subgroup

variable {K W L : Type*} [Group K] [Group W] [Monoid L] {N : Subgroup K} [N.Normal]

variable (N) in
/-- The homomorphism `(n, w) ↦ n * s w` from the semidirect product `N ⋊ W` to `K`, where `W` acts
on the normal subgroup `N` of `K` by conjugation through `s : W →* K`. -/
def conjNormalLift (s : W →* K) : N ⋊[MulAut.conjNormal.comp s] W →* K :=
  lift N.subtype s fun w ↦ by ext; simp

/-- The homomorphism `conjNormalLift` is the instance of `SemidirectProduct.lift` given by the
inclusion of `N` and `s`. -/
theorem conjNormalLift_def (s : W →* K) :
    N.conjNormalLift s = lift N.subtype s fun w ↦ by ext; simp :=
  (rfl)

/-- The value of `conjNormalLift` at `x` is the product of `x.left` and the image of `x.right`. -/
theorem conjNormalLift_apply (s : W →* K) (x : N ⋊[MulAut.conjNormal.comp s] W) :
    N.conjNormalLift s x = x.left * s x.right :=
  lift_apply ..

/-- On the normal factor `conjNormalLift` is the inclusion. -/
@[simp]
theorem conjNormalLift_inl (s : W →* K) (n : N) : N.conjNormalLift s (inl n) = n :=
  lift_inl ..

/-- On `W` the homomorphism `conjNormalLift` is `s`. -/
@[simp]
theorem conjNormalLift_inr (s : W →* K) (w : W) : N.conjNormalLift s (inr w) = s w :=
  lift_inr ..

/-- The restriction of `conjNormalLift` to the normal factor is the inclusion. -/
@[simp]
theorem conjNormalLift_comp_inl (s : W →* K) : (N.conjNormalLift s).comp inl = N.subtype :=
  lift_comp_inl ..

/-- The restriction of `conjNormalLift` to `W` is `s`. -/
@[simp]
theorem conjNormalLift_comp_inr (s : W →* K) : (N.conjNormalLift s).comp inr = s :=
  lift_comp_inr ..

variable {s : W →* K} {φ ψ : L →* N ⋊[MulAut.conjNormal.comp s] W}

/-- An element of `N ⋊ W` is determined by its projection to `W` and its image in `K`. -/
theorem ext_of_conjNormalLift_eq {x y : N ⋊[MulAut.conjNormal.comp s] W}
    (hr : x.right = y.right) (h : N.conjNormalLift s x = N.conjNormalLift s y) : x = y := by
  rw [conjNormalLift_apply, conjNormalLift_apply, hr, mul_left_inj] at h
  exact SemidirectProduct.ext (Subtype.ext h) hr

/-- A homomorphism to `N ⋊ W` is determined by its projection to `W` and its composite with
`conjNormalLift`. -/
theorem eq_of_conjNormalLift_comp_eq (hp : rightHom.comp φ = rightHom.comp ψ)
    (h : (N.conjNormalLift s).comp φ = (N.conjNormalLift s).comp ψ) : φ = ψ :=
  MonoidHom.ext fun g ↦
    ext_of_conjNormalLift_eq (DFunLike.congr_fun hp g) (DFunLike.congr_fun h g)

/-- A homomorphism `ρ : L →* K` lifts to a homomorphism `L →* N ⋊ W` with projection `p` to `W` if
and only if `ρ` and `s ∘ p` agree modulo `N`. -/
theorem exists_conjNormalLift_comp_eq_iff {p : L →* W} {ρ : L →* K} :
    (∃ φ : L →* N ⋊[MulAut.conjNormal.comp s] W,
      rightHom.comp φ = p ∧ (N.conjNormalLift s).comp φ = ρ) ↔
      ∀ g, ρ g * (s (p g))⁻¹ ∈ N := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨φ, rfl, rfl⟩ g
    simp [conjNormalLift_apply]
  · -- The pair `(ρ, p)` takes values in the graph subgroup, which is isomorphic to `N ⋊ W`.
    have hN (w : W) : s w ∈ normalizer (N : Set K) := by
      simp [normalizer_eq_top]
    refine ⟨(SemidirectProduct.map (.id N) (.id W) fun w ↦ by ext; simp).comp
      ((N.semidirectGraphMulEquiv s hN).symm.toMonoidHom.comp ((ρ.prod p).codRestrict _
        fun g ↦ mem_semidirectGraph_iff_mul_inv_mem.mpr (h g))), ?_, ?_⟩ <;>
    ext g <;> simp [conjNormalLift_apply]

/-- Two homomorphisms to `N ⋊ W` with the same projection to `W` are conjugate by an element `n` of
`N` if and only if their composites with `conjNormalLift` are conjugate by `n`. -/
theorem eq_conj_inl_comp_iff (hp : rightHom.comp φ = rightHom.comp ψ) (n : N) :
    φ = (MulAut.conj (inl n)).toMonoidHom.comp ψ ↔
      (N.conjNormalLift s).comp φ =
        (MulAut.conj (n : K)).toMonoidHom.comp ((N.conjNormalLift s).comp ψ) := by
  have h : (N.conjNormalLift s).comp ((MulAut.conj (inl n)).toMonoidHom.comp ψ) =
      (MulAut.conj (n : K)).toMonoidHom.comp ((N.conjNormalLift s).comp ψ) := by
    ext g
    simp
  refine ⟨fun hφ ↦ by rw [← h, ← hφ], fun hφ ↦ eq_of_conjNormalLift_comp_eq ?_ (hφ.trans h.symm)⟩
  rw [hp]
  ext g
  simp

end Subgroup
