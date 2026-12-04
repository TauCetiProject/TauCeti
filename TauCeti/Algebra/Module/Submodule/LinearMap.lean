/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Linear maps and inclusions for submodules

The inclusion maps `Submodule.inclusion` between nested submodules compose along the composite
inequality (`Submodule.inclusion_comp_inclusion`), as `Set.inclusion_comp_inclusion` does for sets,
and successive images under powers of an endomorphism combine (`Submodule.map_pow_map_pow`).

When every `σ`-semilinear map `S →ₛₗ[σ] M` lands inside an `A`-submodule `p`, postcomposition
with `p.subtype` identifies `S →ₛₗ[σ] p` with `S →ₛₗ[σ] M` as `k`-modules
(`Submodule.linearMapSubtypeEquiv`).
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

/-- Mapping a submodule successively by powers `f ^ b` and `f ^ a` of an endomorphism is the same
as mapping by `f ^ (a + b)`. -/
theorem map_pow_map_pow (p : Submodule R M) (f : Module.End R M) (a b : ℕ) :
    (p.map (f ^ b)).map (f ^ a) = p.map (f ^ (a + b)) := by
  rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_add]

end Inclusion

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
