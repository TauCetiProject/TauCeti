/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import TauCeti.GroupTheory.Index.Two

/-!
# Partner places in Frobenius Riesz sums

In an abelian CM host, the places are the elements of a subgroup `K` of index two (the kernel
of a quadratic character), and complex conjugation `c` lies outside `K`. For a place `t`, the
partner of an element `g` of the nontrivial coset is `c * g * t`; this is the bijection
`Subgroup.notMemEquivOfIndexTwo` from the nontrivial coset onto `K`.

The thick places of `u` are the left translate `(c * σ * u) • S` of the thick set `S`, where `σ`
is the ramified involution. This file computes the elements whose partner is a thick place: they
form the translate `σ * u * S * t⁻¹` used in the thick part of the Frobenius average
(`TauCeti.FrobeniusRiesz.mul_mul_mem_smul_finset_iff`). When `u`, `S` and `t` lie in a subgroup
`A`, the thick places lie in the coset `(c * σ) • A` and these Frobenius elements in `σ • A`.

The separation of thick places from tops is not automatic. In the cyclic-host application of
FrobeniusRestrictedRieszSums §0.6, the place character is trivial on `c * σ`, the second
auxiliary character is nontrivial on `c * σ`, and the tops lie in the joint kernel of the two
characters. Taking `A` to be each of the two kernels then shows that the thick places are places
but not tops. The factor of two between the places and the joint kernel is
`MonoidHom.card_ker_eq_two_mul_card_inf_ker`.

The place convention is that of Levent Alpöge's `Formalism.HC.Frame.placeOf`; the thick
translate occurs in `Deduction.CharacterBalanceMoves.core` in `ChCore.lean` in the
[published formalization](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005).
-/

public section

open Pointwise

namespace TauCeti.FrobeniusRiesz

variable {G : Type*} [Group G]

/-- The element `c * g * t` is a thick place `(c * σ * u) • S` exactly when `g` lies in the
translate `σ * u * S * t⁻¹` used in the Frobenius average. -/
theorem mul_mul_mem_smul_finset_iff [DecidableEq G] {c σ u g t : G} {S : Finset G} :
    c * g * t ∈ (c * σ * u) • S ↔ ∃ s ∈ S, σ * u * s * t⁻¹ = g := by
  simp only [Finset.mem_smul_finset, smul_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [mul_assoc, mul_right_inj]

/-- A Frobenius element has a thick partner at the place `t` exactly when it lies in the
translate `σ * u * S * t⁻¹`. -/
theorem coe_notMemEquivOfIndexTwo_mem_smul_finset_iff [DecidableEq G] {K : Subgroup G}
    (hK : K.index = 2) {c : G} (hc : c ∉ K) (t : K) (g : {g : G // g ∉ K}) (σ u : G)
    (S : Finset G) :
    (K.notMemEquivOfIndexTwo hK hc t g : G) ∈ (c * σ * u) • S ↔
      ∃ s ∈ S, σ * u * s * (t : G)⁻¹ = g := by
  rw [Subgroup.coe_notMemEquivOfIndexTwo_apply, mul_mul_mem_smul_finset_iff]

/-- When `u` and the thick set lie in a subgroup `A`, the thick places lie in the coset
`(c * σ) • A`. -/
theorem coe_smul_finset_subset_smul_coe [DecidableEq G] {A : Subgroup G} {c σ u : G}
    {S : Finset G} (hu : u ∈ A) (hS : ∀ s ∈ S, s ∈ A) :
    (((c * σ * u) • S : Finset G) : Set G) ⊆ (c * σ) • (A : Set G) := by
  intro v hv
  rw [Finset.coe_smul_finset] at hv
  obtain ⟨s, hs, rfl⟩ := hv
  exact ⟨u * s, A.mul_mem hu (hS s hs), by simp [mul_assoc]⟩

/-- When `u` and the thick set lie in a subgroup `A`, a thick place lies in `A` exactly when
`c * σ` does. -/
theorem mem_iff_of_mem_smul_finset [DecidableEq G] {A : Subgroup G} {c σ u v : G}
    {S : Finset G} (hu : u ∈ A) (hS : ∀ s ∈ S, s ∈ A) (hv : v ∈ (c * σ * u) • S) :
    v ∈ A ↔ c * σ ∈ A := by
  obtain ⟨k, hk, rfl⟩ := coe_smul_finset_subset_smul_coe hu hS hv
  simp only [smul_eq_mul]
  exact A.mul_mem_cancel_right hk

/-- When `u`, the thick-set element `s` and the place `t` lie in a subgroup `A`, the Frobenius
element `σ * u * s * t⁻¹` lies in the coset `σ • A`. -/
theorem mul_mul_mul_inv_mem_smul_coe {A : Subgroup G} {σ u s t : G} (hu : u ∈ A) (hs : s ∈ A)
    (ht : t ∈ A) : σ * u * s * t⁻¹ ∈ σ • (A : Set G) :=
  ⟨u * s * t⁻¹, A.mul_mem (A.mul_mem hu hs) (A.inv_mem ht), by simp [mul_assoc]⟩

/-- If `σ ∉ K` while `u`, `s` and `t` lie in `K`, then `σ * u * s * t⁻¹ ∉ K`: every Frobenius
element in the thick translate lies in the nontrivial coset. -/
theorem mul_mul_mul_inv_notMem_of_notMem {K : Subgroup G} {σ u s t : G} (hσ : σ ∉ K)
    (hu : u ∈ K) (hs : s ∈ K) (ht : t ∈ K) : σ * u * s * t⁻¹ ∉ K := by
  rwa [K.mul_mem_cancel_right (K.inv_mem ht), K.mul_mem_cancel_right hs, K.mul_mem_cancel_right hu]

end TauCeti.FrobeniusRiesz
