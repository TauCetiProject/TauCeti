/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
import TauCeti.Algebra.Module.Projective.Complement

/-!
# Projective injective envelopes of finitely generated modules

If an injective envelope `f : M → Q` of a finitely generated module is projective, then `Q` is
finitely generated (`TauCeti.IsInjectiveEnvelope.finite_of_projective`), over any ring. Indeed `Q`
is a direct summand of a free module, through a section `s : Q → R^(Q)` of the linear combination
map; the image of `M` lies in finitely many coordinates `T`, so the projection `Q → R^T` is
injective on `M`, hence injective on `Q` by essentiality, and it splits because `Q` is injective.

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
  -- `f` is fixed by `Q → Rⁿ → Q`, so the map `p : Q → Rⁿ` is injective on the image of `M`.
  obtain ⟨n, p, a, hap⟩ := f.exists_comp_comp_eq_self_of_projective
  have hpf : Function.Injective (p ∘ₗ f) := .of_comp (f := a) <| by
    rw [← LinearMap.coe_comp, ← LinearMap.comp_assoc, hap]
    exact hf.injective
  have hp : Function.Injective p := hf.isEssential_range.injective_of_injective_comp hpf
  obtain ⟨h, hhp⟩ := Module.Injective.extension_property R Q Q (Fin n → R) p hp LinearMap.id
  exact Module.Finite.of_surjective h fun q ↦ ⟨p q, by simpa using congrArg (· q) hhp⟩

end TauCeti
