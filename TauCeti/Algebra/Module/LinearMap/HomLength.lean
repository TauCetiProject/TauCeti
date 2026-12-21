/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.Exact.Basic

/-!
# Additivity of Hom lengths

For a short exact sequence of modules over a possibly noncommutative ring, it suffices
that the last map after applying Hom is surjective. This formulation also applies to a
relative projective or injective on a filtered subcategory.

The covariant argument extends the dimension calculation in
`TauCeti.finrank_linearMap_quotient_add_finrank_linearMap`. The contravariant argument
uses the quotient construction of Mathlib's `LinearMap.exact_lcomp_of_exact_of_surjective`
with separate rings for the scalars and the module action.
-/

public section

namespace TauCeti

variable {A L M N : Type*} [Ring A] [AddCommGroup L] [Module A L]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

section Covariant

variable (R P : Type*) [Ring R] [AddCommGroup P] [Module A P]
  [Module R L] [SMulCommClass A R L] [Module R M] [SMulCommClass A R M]
  [Module R N] [SMulCommClass A R N]
  [LinearMap.CompatibleSMul L M R A] [LinearMap.CompatibleSMul M N R A]

/-- Hom lengths out of `P` add when every map from `P` to the last term lifts. -/
theorem length_linearMap_eq_add_of_lift {f : L →ₗ[A] M} {g : M →ₗ[A] N}
    (hf : Function.Injective f) (h : Function.Exact f g)
    (hlift : ∀ u : P →ₗ[A] N, ∃ v : P →ₗ[A] M, g ∘ₗ v = u) :
    Module.length R (P →ₗ[A] M) =
      Module.length R (P →ₗ[A] L) + Module.length R (P →ₗ[A] N) := by
  refine Module.length_eq_add_of_exact (LinearMap.compRight R f) (LinearMap.compRight R g)
    hf.injective_linearMapComp_left hlift ?_
  intro u
  simp only [LinearMap.compRight_apply, Set.mem_range]
  constructor
  · intro hu
    have hr := LinearMap.range_le_ker_iff.mpr hu
    rw [LinearMap.exact_iff.mp h] at hr
    have hu' (x : P) : u x ∈ LinearMap.range f := hr (LinearMap.mem_range_self u x)
    exact ⟨u.codLift f hf hu', u.comp_codLift f hf hu'⟩
  · rintro ⟨v, rfl⟩
    rw [← LinearMap.comp_assoc, h.linearMap_comp_eq_zero, LinearMap.zero_comp]

end Covariant

variable (R I : Type*) [Ring R] [AddCommGroup I] [Module A I] [Module R I] [SMulCommClass A R I]

/-- Hom lengths into `I` add when every map from the first term to `I` extends.
Only the target needs an action of the coefficient ring. -/
theorem length_linearMap_eq_add_of_extension {f : L →ₗ[A] M} {g : M →ₗ[A] N}
    (hg : Function.Surjective g) (h : Function.Exact f g)
    (hext : ∀ u : L →ₗ[A] I, ∃ v : M →ₗ[A] I, v ∘ₗ f = u) :
    Module.length R (M →ₗ[A] I) =
      Module.length R (N →ₗ[A] I) + Module.length R (L →ₗ[A] I) := by
  refine Module.length_eq_add_of_exact (g.lcomp R I) (f.lcomp R I)
    (LinearMap.lcomp_injective_of_surjective g hg) hext ?_
  intro u
  simp only [LinearMap.lcomp_apply', Set.mem_range]
  constructor
  · intro hu
    refine ⟨((LinearMap.range f).liftQ u (LinearMap.range_le_ker_iff.mpr hu)) ∘ₗ
      (h.linearEquivOfSurjective hg).symm.toLinearMap, ?_⟩
    ext x
    simp
  · rintro ⟨v, rfl⟩
    rw [LinearMap.comp_assoc, h.linearMap_comp_eq_zero, LinearMap.comp_zero]

end TauCeti
