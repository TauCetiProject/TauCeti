/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import TauCeti.Algebra.Module.Projective.FiniteFactorization

/-!
# Projective injective envelopes of finitely generated modules

If an injective envelope `f : M → Q` of a finitely generated module is projective, then `Q` is
finitely generated (`TauCeti.IsInjectiveEnvelope.finite_of_projective`), over any ring. Indeed `Q`
admits a map to a finite free module with a left inverse on the image of `M`, by
`LinearMap.exists_finite_free_comp_eq`. This map is injective on the image, hence injective on
`Q` by essentiality, and it splits because `Q` is injective.

This is what makes a projective-injective coresolution of a finitely generated module by injective
envelopes consist of finitely generated modules.

## Main results

* `TauCeti.IsInjectiveEnvelope.finite_of_projective`: a projective injective envelope of a finitely
  generated module is finitely generated.
-/

public section

universe w

namespace TauCeti

variable {R : Type*} [Ring R] {M : Type*} {Q : Type w} [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

/-- **A projective injective envelope of a finitely generated module is finitely generated.** -/
theorem IsInjectiveEnvelope.finite_of_projective [Small.{w} R] [Module.Finite R M]
    [Module.Projective R Q] {f : M →ₗ[R] Q} (hf : IsInjectiveEnvelope f) : Module.Finite R Q := by
  have := hf.moduleInjective
  obtain ⟨ι, _, p, a, hpa⟩ := f.exists_finite_free_comp_eq
  have hpf : Function.Injective (p ∘ₗ f) := by
    intro x y hxy
    apply hf.injective
    rw [← hpa]
    exact congrArg a hxy
  have hp : Function.Injective p := hf.isEssential_range.injective_of_injective_comp hpf
  obtain ⟨h, hhp⟩ := Module.Injective.extension_property R Q Q (ι →₀ R) p hp LinearMap.id
  exact Module.Finite.of_surjective h fun q ↦ ⟨p q, by simpa using congrArg (· q) hhp⟩

end TauCeti
