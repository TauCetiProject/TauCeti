/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.RingTheory.CompositionSeries.Additivity
import TauCeti.Algebra.Module.Injective.Hom
import TauCeti.Algebra.Module.LinearMap.Defs
import TauCeti.RingTheory.SimpleModule.Essential

/-!
# Detecting composition factors by injective envelopes

Let `e : S →ₗ[R] I` be the injective envelope of a simple module. A module `M` admits a
nonzero map to `I` exactly when some submodule of `M` surjects onto `S`. Indeed, every nonzero
image in `I` contains the simple essential submodule `LinearMap.range e`, and injectivity extends
a map from a submodule to all of `M`. For finite-length `M` this detects whether the Jordan–Hölder
multiplicity of `S` in `M` is nonzero.

The extension step uses `Module.Injective.out` in the universe of `I`. We require only that
`M` be small in that universe, which is automatic for modules in the same universe.
-/

public section

namespace TauCeti

universe w

variable {R : Type*} [Ring R] {S : Type*} [AddCommGroup S] [Module R S]
  {I : Type w} [AddCommGroup I] [Module R I] {e : S →ₗ[R] I}

/-- A nonzero map from a composition factor to an injective module gives a nonzero map
from the finite-length module in which it occurs. -/
theorem exists_ne_zero_of_jordanHolderMultiplicity_ne_zero [Module.Injective R I] (he : e ≠ 0)
    {M : Type*} [AddCommGroup M] [Module R M] [Small.{w} M]
    [IsNoetherian R M] [IsArtinian R M] (h : jordanHolderMultiplicity R M S ≠ 0) :
    ∃ f : M →ₗ[R] I, f ≠ 0 := by
  obtain ⟨N, P, _, ⟨a⟩⟩ := exists_linearEquiv_subquotient_of_jordanHolderMultiplicity_ne_zero h
  have hq : Function.Surjective (a.toLinearMap ∘ₗ P.mkQ) := a.surjective.comp P.mkQ_surjective
  exact exists_ne_zero_of_submodule (mt (LinearMap.comp_eq_zero_iff_of_surjective hq e).mp he)

variable [IsSimpleModule R S]

/-- A nonzero map to an essential extension of a simple detects that composition factor.
This implication needs neither injectivity of the target nor a size bound on the source. -/
theorem IsEssential.jordanHolderMultiplicity_ne_zero_of_ne_zero
    (h : IsEssential (LinearMap.range e)) {M : Type*} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] {f : M →ₗ[R] I} (hf : f ≠ 0) :
    jordanHolderMultiplicity R M S ≠ 0 := by
  have he : e ≠ 0 := by
    rintro rfl
    exact hf (LinearMap.range_eq_bot.mp (h.eq_bot_of_disjoint (by simp)))
  have hr := h.range_le_range_of_ne_zero hf
  let g := e.codRestrict (LinearMap.range f) fun x ↦ hr (LinearMap.mem_range_self e x)
  have hg : Function.Injective g :=
    (LinearMap.injective_codRestrict_iff _).mpr (LinearMap.injective_of_ne_zero he)
  apply Nat.ne_of_gt
  calc
    0 < jordanHolderMultiplicity R S S := by
      rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S (.refl R S)]
      exact Nat.zero_lt_one
    _ ≤ jordanHolderMultiplicity R (LinearMap.range f) S :=
      jordanHolderMultiplicity_le_of_injective g hg
    _ ≤ jordanHolderMultiplicity R M S :=
      jordanHolderMultiplicity_le_of_surjective f.rangeRestrict f.surjective_rangeRestrict

namespace IsInjectiveEnvelope

variable (he : IsInjectiveEnvelope e)

include he

/-- A simple module `S` is a quotient of a submodule of `M` exactly when `M` admits a
nonzero map to the injective envelope of `S`. No finiteness assumption is needed. -/
theorem exists_surjective_from_submodule_iff_exists_ne_zero (M : Type*) [AddCommMonoid M]
    [Module R M] [Small.{w} M] :
    (∃ (N : Submodule R M) (q : N →ₗ[R] S), Function.Surjective q) ↔
      ∃ f : M →ₗ[R] I, f ≠ 0 := by
  constructor
  · rintro ⟨N, q, hq⟩
    have := IsSimpleModule.nontrivial R S
    have := he.moduleInjective
    exact exists_ne_zero_of_submodule (mt (LinearMap.comp_eq_zero_iff_of_surjective hq e).mp
      (LinearMap.ne_zero_of_injective he.injective))
  · rintro ⟨f, hf⟩
    let a := (LinearEquiv.ofInjective e he.injective).symm
    refine ⟨_, a.toLinearMap ∘ₗ f.submoduleComap (LinearMap.range e), a.surjective.comp ?_⟩
    rw [← LinearMap.range_eq_top, LinearMap.range_submoduleComap, Submodule.submoduleOf_eq_top]
    exact he.isEssential_range.range_le_range_of_ne_zero hf

/-- A simple module occurs in a finite-length module `M` exactly when `M` admits a nonzero
map to the simple module's injective envelope. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero (M : Type*) [AddCommGroup M]
    [Module R M] [Small.{w} M] [IsNoetherian R M] [IsArtinian R M] :
    jordanHolderMultiplicity R M S ≠ 0 ↔ ∃ f : M →ₗ[R] I, f ≠ 0 := by
  constructor
  · intro h
    have := he.moduleInjective
    have := IsSimpleModule.nontrivial R S
    exact exists_ne_zero_of_jordanHolderMultiplicity_ne_zero
      (LinearMap.ne_zero_of_injective he.injective) h
  · rintro ⟨f, hf⟩
    exact he.isEssential_range.jordanHolderMultiplicity_ne_zero_of_ne_zero hf

end IsInjectiveEnvelope

end TauCeti
