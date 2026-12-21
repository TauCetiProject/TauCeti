/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.BilinearMap
import TauCeti.LinearAlgebra.Exact

/-!
# Additivity of Hom lengths

For a short exact sequence of modules over a possibly noncommutative ring, it suffices
that the last map after applying Hom is surjective. This formulation also applies to a
relative projective or injective on a filtered subcategory.

The two exactness steps use `Function.Exact.compRight_of_injective` and
`Function.Exact.lcomp_of_surjective`. For the covariant formula the action may
be over a semiring and the source need only be an additive commutative monoid.
-/

public section

namespace TauCeti

section Covariant

variable {A L M N : Type*} [Semiring A] [AddCommGroup L] [Module A L]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

variable (R P : Type*) [Ring R] [AddCommMonoid P] [Module A P]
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
  exact h.compRight_of_injective (T := R) P hf

end Covariant

variable {A L M N : Type*} [Ring A] [AddCommGroup L] [Module A L]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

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
  exact h.lcomp_of_surjective (T := R) I hg

end TauCeti
