/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Linear maps and inclusions for submodules

The inclusion maps `Submodule.inclusion` between nested submodules compose along the composite
inequality (`Submodule.inclusion_comp_inclusion`), as `Set.inclusion_comp_inclusion` does for sets,
and such an inclusion is onto exactly when the two submodules are equal
(`Submodule.inclusion_surjective_iff`).

When every `σ`-semilinear map `S →ₛₗ[σ] M` lands inside an `A`-submodule `p`, postcomposition
with `p.subtype` identifies `S →ₛₗ[σ] p` with `S →ₛₗ[σ] M` as `k`-modules
(`Submodule.linearMapSubtypeEquiv`).

A submodule `p` of a submodule `q` of a module over a ring is an additive group
(`Submodule.addCommGroupOfSubmodule`). Instance search does not find `Submodule.addCommGroup p`
by itself, because the submodules of `q` are taken over the additive monoid structure
`Submodule.addCommMonoid q`, which is not reducibly that of `Submodule.addCommGroup q`.
-/

public section

namespace Submodule

section Inclusion

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- Composing two inclusions of submodules gives the inclusion along the composite inequality. -/
@[simp]
theorem inclusion_comp_inclusion {p q r : Submodule R M} (h : p ≤ q) (h' : q ≤ r) :
    inclusion h' ∘ₗ inclusion h = inclusion (h.trans h') :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- The inclusion of a submodule `p ≤ q` into `q` is onto exactly when `p = q`. -/
theorem inclusion_surjective_iff {p q : Submodule R M} (h : p ≤ q) :
    Function.Surjective (inclusion h) ↔ p = q := by
  rw [← LinearMap.range_eq_top, range_inclusion, comap_subtype_eq_top]
  exact (le_antisymm_iff.trans (and_iff_right h)).symm

end Inclusion

section AddCommGroup

/-- A submodule of a submodule of a module over a ring is an additive group: the negation and
subtraction of `Submodule.addCommGroup`, which instance search does not find for the submodules of
a submodule `q`, taken over `Submodule.addCommMonoid q` rather than over `Submodule.addCommGroup q`.
Its additive monoid is `Submodule.addCommMonoid p`, the one the submodules of `p` are taken over. -/
instance addCommGroupOfSubmodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {q : Submodule R M} (p : Submodule R q) : AddCommGroup p :=
  { Submodule.addCommMonoid p, @Submodule.addCommGroup R q _ _ _ p with }

end AddCommGroup

section LinearMapSubtypeEquiv

variable (k : Type*) {R A S M : Type*} [Semiring k] [Semiring R] [Semiring A] [SMul k A]
  [AddCommMonoid S] [Module R S]
  [AddCommMonoid M] [Module k M] [Module A M] [IsScalarTower k A M] [SMulCommClass A k M]
  {σ : R →+* A}

/-- Postcomposition with `p.subtype` identifies `S →ₛₗ[σ] p` with `S →ₛₗ[σ] M` whenever every
`σ`-semilinear map from `S` to `M` lands inside the `A`-submodule `p`. The inverse is Mathlib's
`LinearMap.codRestrict`, and the `k`-module structures on both hom spaces are Mathlib's
`LinearMap.module`. -/
def linearMapSubtypeEquiv (p : Submodule A M) (hp : ∀ (f : S →ₛₗ[σ] M) (s : S), f s ∈ p) :
    (S →ₛₗ[σ] p) ≃ₗ[k] (S →ₛₗ[σ] M) where
  toFun g := p.subtype.comp g
  invFun f := f.codRestrict p (hp f)
  map_add' g₁ g₂ := by
    ext s
    simp
  map_smul' c g := by
    ext s
    simp
  left_inv g := LinearMap.ext fun s ↦ Subtype.ext <| LinearMap.codRestrict_apply ..
  right_inv f := f.subtype_comp_codRestrict p (hp f)

/-- Applying `p.linearMapSubtypeEquiv` postcomposes with `p.subtype`. -/
@[simp]
theorem linearMapSubtypeEquiv_apply (p : Submodule A M)
    (hp : ∀ (f : S →ₛₗ[σ] M) (s : S), f s ∈ p) (g : S →ₛₗ[σ] p) :
    p.linearMapSubtypeEquiv k hp g = p.subtype.comp g :=
  (rfl)

/-- Applying the inverse of `p.linearMapSubtypeEquiv` restricts the codomain to `p`. -/
@[simp]
theorem coe_linearMapSubtypeEquiv_symm_apply (p : Submodule A M)
    (hp : ∀ (f : S →ₛₗ[σ] M) (s : S), f s ∈ p) (f : S →ₛₗ[σ] M) (s : S) :
    ((p.linearMapSubtypeEquiv k hp).symm f s : M) = f s :=
  LinearMap.codRestrict_apply ..

end LinearMapSubtypeEquiv

end Submodule
