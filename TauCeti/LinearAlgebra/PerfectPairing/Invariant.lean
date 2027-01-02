/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.RingTheory.OrzechProperty
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Endomorphisms preserving a perfect pairing or copairing

Let `f` and `g` be endomorphisms of modules `M` and `N` over a commutative ring, with `M` finitely
generated. If the pair `(f, g)` preserves a pairing `M × N → R` that identifies `M` with the dual
of `N`, or a tensor `θ ∈ M ⊗ N` whose contractions with functionals on `N` exhaust `M`, then `f` is
bijective. Nothing is assumed about `g`: this is why a monoid acting on a space that is in
invariant duality with another one acts through invertible maps.

## Main results

* `LinearMap.bijective_of_compl₁₂_eq_self`: endomorphisms preserving a pairing.
* `LinearMap.bijective_of_map_eq_self`: endomorphisms preserving a tensor.
-/

public section

open scoped TensorProduct

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommMonoid M] [Module R M] [Module.Finite R M]
  [AddCommMonoid N] [Module R N] {f : M →ₗ[R] M} {g : N →ₗ[R] N}

/-- If `p (f x) (g y) = p x y` for a pairing `p` that identifies the finitely generated module `M`
with the dual of `N`, then `f` is bijective. -/
theorem bijective_of_compl₁₂_eq_self {p : M →ₗ[R] N →ₗ[R] R} (hp : Function.Bijective p)
    (h : p.compl₁₂ f g = p) : Function.Bijective f := by
  -- The transpose of `g`, read on `M` through `p`, is a left inverse of `f`.
  let e : M ≃ₗ[R] Module.Dual R N := LinearEquiv.ofBijective p hp
  let l : M →ₗ[R] M := e.symm.toLinearMap ∘ₗ Module.Dual.transpose g ∘ₗ e.toLinearMap
  have hl (x : M) : l (f x) = x := e.symm_apply_eq.2 (LinearMap.congr_fun h x)
  have hinj := OrzechProperty.injective_of_surjective_endomorphism l fun x ↦ ⟨f x, hl x⟩
  exact ⟨Function.LeftInverse.injective hl, fun x ↦ ⟨l x, hinj (hl (l x))⟩⟩

/-- If `f ⊗ g` fixes a tensor `θ ∈ M ⊗ N` whose contractions with the functionals on `N` are all of
the finitely generated module `M`, then `f` is bijective. -/
theorem bijective_of_map_eq_self {θ : M ⊗[R] N}
    (hθ : Function.Surjective fun φ : Module.Dual R N ↦ tensorComponent φ θ)
    (h : TensorProduct.map f g θ = θ) : Function.Bijective f := by
  refine OrzechProperty.bijective_of_surjective_endomorphism f fun x ↦ ?_
  obtain ⟨φ, rfl⟩ := hθ x
  exact ⟨tensorComponent (φ ∘ₗ g) θ, by rw [← tensorComponent_map, h]⟩

end LinearMap
