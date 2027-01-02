/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PicardGroup
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Duality after modification along a Cartier divisor

Let `I` be an invertible ideal of `R` and let `V ⊆ N` contain `I N`. Every `I`-valued linear
form on `V` extends uniquely to an `R`-valued linear form on `N`. Indeed, for each `y : N`
the map `a ↦ f (a • y)` is an endomorphism of the invertible module `I`, hence multiplication
by a unique scalar. This gives the extension without choosing a local equation of the divisor.

Consequently if a pairing identifies `M` with the dual of `N`, it identifies the vectors of
`M` pairing into `I` against `V` with the `I`-valued dual of `V`. This accounts for the change
of polarization line in elementary modifications of paired lattices.
-/

public section

open Module

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N] {I : Ideal R} [Module.Invertible R I]

/-- A form on a submodule containing `I N` with values in the invertible ideal `I`
extends uniquely to a scalar-valued form on the entire module. -/
theorem Submodule.existsUnique_dual_extension_of_invertible (V : Submodule R N)
    (hV : I • (⊤ : Submodule R N) ≤ V) (f : V →ₗ[R] I) :
    ∃! g : Dual R N, ∀ v : V, g v = (f v : R) := by
  let t : N →ₗ[R] I →ₗ[R] V := LinearMap.mk₂ R
    (fun y a ↦ ⟨(a : R) • y, hV (Submodule.smul_mem_smul a.property Submodule.mem_top)⟩)
    (by intros; ext; simp [smul_add]) (by intros; apply Subtype.ext; exact smul_comm _ _ _)
    (by intros; ext; simp [add_smul]) (by intros; ext; simp [mul_smul])
  -- Both bundles act by scalar multiplication on the ideal.
  have hsmul : ⇑(LinearMap.lsmul R I) = ⇑(Module.toModuleEnd R (S := R) I) := rfl
  let e : R ≃ₗ[R] End R I := LinearEquiv.ofBijective (LinearMap.lsmul R I)
    (by rw [hsmul]; exact Invertible.toModuleEnd_bijective R I)
  have he (r : R) (a : I) : e r a = r • a := by
    rw [LinearEquiv.ofBijective_apply, LinearMap.lsmul_apply]
  let g := e.symm.toLinearMap.comp ((LinearMap.llcomp R I V I f).comp t)
  have hg (y : N) (a : I) : g y • a = f (t y a) := by
    rw [← he, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply,
      LinearMap.comp_apply, LinearMap.llcomp_apply]
  refine ⟨g, ?_, ?_⟩
  · intro v
    apply eq_of_smul_eq_smul (α := I)
    intro a
    rw [hg]
    have ht : t v a = (a : R) • v := Subtype.ext rfl
    rw [ht, map_smul]
    exact Subtype.ext (mul_comm _ _)
  · intro l hl
    ext y
    apply eq_of_smul_eq_smul (α := I)
    intro a
    rw [hg]
    apply Subtype.ext
    rw [← hl]
    simp [t, mul_comm]

namespace LinearMap

/-- Restricting a duality to submodules orthogonal modulo an invertible ideal `I` gives
a duality with values in `I` if `V` contains `I N` and `U` contains every vector that pairs
into `I` against all of `V`. The restriction formula for `p` gives the reverse inclusion. -/
theorem bijective_of_restrict_pairing (B : M →ₗ[R] N →ₗ[R] R) (hB : Function.Bijective B)
    {U : Submodule R M} {V : Submodule R N} (hV : I • (⊤ : Submodule R N) ≤ V)
    (hU : ∀ x, (∀ y ∈ V, B x y ∈ I) → x ∈ U)
    (p : U →ₗ[R] V →ₗ[R] I) (hp : ∀ x y, (p x y : R) = B x y) :
    Function.Bijective p := by
  constructor
  · intro x x' h
    apply Subtype.ext
    apply hB.injective
    apply (Submodule.existsUnique_dual_extension_of_invertible V hV (p x)).unique
    · exact fun y ↦ (hp x y).symm
    · exact fun y ↦ by rw [h, hp]
  · intro f
    obtain ⟨l, hl, -⟩ := Submodule.existsUnique_dual_extension_of_invertible V hV f
    obtain ⟨x, rfl⟩ := hB.surjective l
    have hx : x ∈ U := hU x fun y hy ↦
      (hl ⟨y, hy⟩).symm ▸ (f ⟨y, hy⟩).property
    refine ⟨⟨x, hx⟩, LinearMap.ext fun y ↦ Subtype.ext ?_⟩
    exact (hp _ _).trans (hl y)

end LinearMap
