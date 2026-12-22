/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Alternating.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exactness of composition with alternating maps

Composing with a linear map `g : N →ₗ[R] N'` sends alternating maps `M [⋀^ι]→ₗ[R] N` to
alternating maps `M [⋀^ι]→ₗ[R] N'` (`LinearMap.compAlternatingMap`). This file shows that the
functor `N ↦ M [⋀^ι]→ₗ[R] N` is left exact: it preserves injective maps and exactness at the
middle of a sequence `0 → N₁ → N₂ → N₃`. When `M` is projective, so that every exterior power
`⋀[R]^n M` is projective (`exteriorPower.instProjective`), the functor `N ↦ M [⋀^Fin n]→ₗ[R] N`
also preserves surjections, and so is exact. These are the facts that turn a short exact
sequence of coefficient modules into a short exact sequence of cochain complexes built from
alternating maps, such as the Chevalley–Eilenberg complex of a Lie algebra.

## Main results

* `LinearMap.compAlternatingMap_injective`: composition with an injective linear map is
  injective.
* `LinearMap.exact_compAlternatingMap`: composition preserves exactness of `0 → N₁ → N₂ → N₃`.
* `LinearMap.compAlternatingMap_surjective`: when `M` is projective, composition with a
  surjective linear map is surjective on alternating maps indexed by `Fin n`.
-/

public section

namespace LinearMap

variable {R M N₁ N₂ N₃ ι : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N₁] [Module R N₁]
  [AddCommMonoid N₂] [Module R N₂] [AddCommMonoid N₃] [Module R N₃]

/-- Composition with an injective linear map is injective on alternating maps. -/
theorem compAlternatingMap_injective {f : N₁ →ₗ[R] N₂} (hf : Function.Injective f) :
    Function.Injective (f.compAlternatingMap : (M [⋀^ι]→ₗ[R] N₁) → M [⋀^ι]→ₗ[R] N₂) :=
  fun _ _ h ↦ AlternatingMap.ext fun v ↦ hf (AlternatingMap.congr_fun h v)

/-- Composition with alternating maps preserves exactness of a sequence `0 → N₁ → N₂ → N₃`: an
alternating map with values in `N₂` that `g` sends to zero takes values in the image of `f`,
and so factors through `f`. -/
theorem exact_compAlternatingMap {f : N₁ →ₗ[R] N₂} {g : N₂ →ₗ[R] N₃}
    (hf : Function.Injective f) (hfg : Function.Exact f g) :
    Function.Exact (f.compAlternatingMap : (M [⋀^ι]→ₗ[R] N₁) → M [⋀^ι]→ₗ[R] N₂)
      g.compAlternatingMap := by
  intro ω
  refine ⟨fun hω ↦ ?_, ?_⟩
  · have hmem (v : ι → M) : ω v ∈ range f :=
      (hfg (ω v)).1 (by simpa using AlternatingMap.congr_fun hω v)
    refine ⟨(LinearEquiv.ofInjective f hf).symm.toLinearMap.compAlternatingMap
      (ω.codRestrict (range f) hmem), AlternatingMap.ext fun v ↦ ?_⟩
    simp
  · rintro ⟨ω₁, rfl⟩
    ext v
    simp [hfg.apply_apply_eq_zero]

end Semiring

section CommRing

variable [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N₂] [Module R N₂]
  [AddCommGroup N₃] [Module R N₃]

/-- When `M` is projective, composition with a surjective linear map is surjective on
alternating maps indexed by `Fin n`: such a map is a linear map out of the projective module
`⋀[R]^n M`, which lifts along `g`. -/
theorem compAlternatingMap_surjective [Module.Projective R M] {g : N₂ →ₗ[R] N₃}
    (hg : Function.Surjective g) (n : ℕ) :
    Function.Surjective (g.compAlternatingMap : (M [⋀^Fin n]→ₗ[R] N₂) → M [⋀^Fin n]→ₗ[R] N₃) := by
  intro ω
  obtain ⟨h, hh⟩ := Module.projective_lifting_property g (exteriorPower.alternatingMapLinearEquiv ω)
    hg
  refine ⟨exteriorPower.alternatingMapLinearEquiv.symm h, AlternatingMap.ext fun v ↦ ?_⟩
  simpa [exteriorPower.alternatingMapLinearEquiv_symm_apply] using
    LinearMap.congr_fun hh (exteriorPower.ιMulti R n v)

end CommRing

end LinearMap
