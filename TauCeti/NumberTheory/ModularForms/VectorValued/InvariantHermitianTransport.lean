/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Transporting invariant Hermitian forms

A positive-definite Hermitian form can be transported along an arbitrary complex linear
equivalence.  If the equivalence intertwines two representations, the transported form is
invariant under the second representation.  The equivalence is not required to be unitary.
-/

public section

open Complex

namespace InnerProductSpace.Core

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Transport a positive-definite Hermitian form along a complex linear equivalence. -/
@[expose, instance_reducible]
def transport (H : InnerProductSpace.Core ℂ V) (P : V ≃ₗ[ℂ] W) :
    InnerProductSpace.Core ℂ W where
  inner x y := H.inner (P.symm x) (P.symm y)
  conj_inner_symm x y := H.conj_inner_symm _ _
  re_inner_nonneg x := H.re_inner_nonneg _
  add_left x y z := by
    simpa only [map_add] using H.add_left (P.symm x) (P.symm y) (P.symm z)
  smul_left x y r := by
    simpa only [map_smul] using H.smul_left (P.symm x) (P.symm y) r
  definite x hx := by
    apply P.symm.injective
    simpa using H.definite (P.symm x) hx

@[simp]
theorem transport_inner (H : InnerProductSpace.Core ℂ V) (P : V ≃ₗ[ℂ] W) (x y : W) :
    (H.transport P).inner x y = H.inner (P.symm x) (P.symm y) :=
  rfl

theorem transport_conj_inner_symm (H : InnerProductSpace.Core ℂ V) (P : V ≃ₗ[ℂ] W)
    (x y : W) :
    starRingEnd ℂ ((H.transport P).inner y x) = (H.transport P).inner x y :=
  (H.transport P).conj_inner_symm x y

theorem transport_re_inner_nonneg (H : InnerProductSpace.Core ℂ V) (P : V ≃ₗ[ℂ] W)
    (x : W) :
    0 ≤ ((H.transport P).inner x x).re :=
  (H.transport P).re_inner_nonneg x

theorem transport_inner_self_eq_zero (H : InnerProductSpace.Core ℂ V)
    (P : V ≃ₗ[ℂ] W) (x : W) :
    (H.transport P).inner x x = 0 ↔ x = 0 := by
  constructor
  · exact (H.transport P).definite x
  · rintro rfl
    change H.inner (P.symm 0) (P.symm 0) = 0
    simpa only [map_zero, zero_smul, zero_mul] using
      H.smul_left (0 : V) (0 : V) (0 : ℂ)

theorem symm_apply_intertwining {G : Type*} [Monoid G]
    (ρ : G →* (V ≃ₗ[ℂ] V)) (σ : G →* (W ≃ₗ[ℂ] W)) (P : V ≃ₗ[ℂ] W)
    (hP : ∀ g v, P (ρ g v) = σ g (P v)) (g : G) (w : W) :
    P.symm (σ g w) = ρ g (P.symm w) := by
  apply P.injective
  simpa using (hP g (P.symm w)).symm

theorem transport_invariant {G : Type*} [Monoid G]
    (H : InnerProductSpace.Core ℂ V) (ρ : G →* (V ≃ₗ[ℂ] V)) (σ : G →* (W ≃ₗ[ℂ] W))
    (P : V ≃ₗ[ℂ] W) (hP : ∀ g v, P (ρ g v) = σ g (P v))
    (hH : ∀ g v₁ v₂, H.inner (ρ g v₁) (ρ g v₂) = H.inner v₁ v₂)
    (g : G) (w₁ w₂ : W) :
    (H.transport P).inner (σ g w₁) (σ g w₂) = (H.transport P).inner w₁ w₂ := by
  simp only [transport_inner, symm_apply_intertwining ρ σ P hP]
  exact hH g (P.symm w₁) (P.symm w₂)

end InnerProductSpace.Core
