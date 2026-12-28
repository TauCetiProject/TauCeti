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
For the vanishing criterion on maps killing a submodule `q`, only `M ⧸ q` needs to be small.
-/

public section

namespace TauCeti

universe w

variable {R : Type*} [Ring R] {S : Type*} [AddCommGroup S] [Module R S]
  {I : Type w} [AddCommGroup I] [Module R I] {e : S →ₗ[R] I}

private theorem exists_ne_zero_of_surjective_from_submodule [Module.Injective R I] (he : e ≠ 0)
    {M : Type*} [AddCommMonoid M] [Module R M] [Small.{w} M]
    {N : Submodule R M} {q : N →ₗ[R] S} (hq : Function.Surjective q) :
    ∃ f : M →ₗ[R] I, f ≠ 0 :=
  exists_ne_zero_of_submodule (mt (LinearMap.comp_eq_zero_iff_of_surjective hq e).mp he)

/-- A nonzero map from a composition factor to an injective module gives a nonzero map
from the finite-length module in which it occurs. -/
theorem exists_ne_zero_of_jordanHolderMultiplicity_ne_zero [Module.Injective R I] (he : e ≠ 0)
    {M : Type*} [AddCommGroup M] [Module R M] [Small.{w} M]
    [IsNoetherian R M] [IsArtinian R M] (h : jordanHolderMultiplicity R M S ≠ 0) :
    ∃ f : M →ₗ[R] I, f ≠ 0 := by
  have : IsSimpleModule R S := by
    by_contra hn
    exact h (jordanHolderMultiplicity_eq_zero_of_not_isSimpleModule S hn)
  obtain ⟨N, q, hq⟩ := jordanHolderMultiplicity_ne_zero_iff_exists_surjective_from_submodule.mp h
  exact exists_ne_zero_of_surjective_from_submodule he hq

variable [IsSimpleModule R S]

/-- A nonzero map to an essential extension of a simple detects that composition factor.
This implication needs neither injectivity of the target nor a size bound on the source. -/
theorem IsEssential.jordanHolderMultiplicity_ne_zero_of_ne_zero
    (h : IsEssential (LinearMap.range e)) {M : Type*} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] {f : M →ₗ[R] I} (hf : f ≠ 0) :
    jordanHolderMultiplicity R M S ≠ 0 :=
  jordanHolderMultiplicity_ne_zero_iff_exists_surjective_from_submodule.mpr
    (h.exists_surjective_from_submodule_of_ne_zero hf)

/-- The intersection of an essential simple image with a nonzero submodule
has the same multiplicities as the simple module. -/
theorem IsEssential.jordanHolderMultiplicity_submoduleOf_range_eq
    (h : IsEssential (LinearMap.range e))
    {p : Submodule R I} (hp : p ≠ ⊥)
    [IsNoetherian R ((LinearMap.range e).submoduleOf p)]
    [IsArtinian R ((LinearMap.range e).submoduleOf p)]
    (T : Type*) [AddCommGroup T] [Module R T] :
    jordanHolderMultiplicity R ((LinearMap.range e).submoduleOf p) T =
      jordanHolderMultiplicity R S T := by
  have he : e ≠ 0 := by
    rintro rfl
    exact hp (h.eq_bot_of_disjoint (by simp))
  have hne : p.subtype ≠ 0 := fun h ↦ hp (by simpa using congrArg LinearMap.range h)
  have hle := (h.range_le_range_of_ne_zero hne).trans_eq p.range_subtype
  let a := LinearEquiv.ofInjective e (LinearMap.injective_of_ne_zero he)
  exact jordanHolderMultiplicity_eq_of_linearEquiv
    ((Submodule.submoduleOfEquivOfLe hle).trans a.symm) T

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
    exact exists_ne_zero_of_surjective_from_submodule
      (LinearMap.ne_zero_of_injective he.injective) hq
  · rintro ⟨f, hf⟩
    exact he.isEssential_range.exists_surjective_from_submodule_of_ne_zero hf

/-- A simple module occurs in a finite-length module `M` exactly when `M` admits a nonzero
map to the simple module's injective envelope. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero (M : Type*) [AddCommGroup M]
    [Module R M] [Small.{w} M] [IsNoetherian R M] [IsArtinian R M] :
    jordanHolderMultiplicity R M S ≠ 0 ↔ ∃ f : M →ₗ[R] I, f ≠ 0 :=
  jordanHolderMultiplicity_ne_zero_iff_exists_surjective_from_submodule.trans
    (he.exists_surjective_from_submodule_iff_exists_ne_zero M)

/-- Every map into the injective envelope of `S` that vanishes on `q` is zero exactly when
`q` accounts for the full multiplicity of `S` in the finite-length module `M`. -/
theorem forall_eq_zero_of_submodule_iff_jordanHolderMultiplicity_eq
    {M : Type*} [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] (q : Submodule R M) [Small.{w} (M ⧸ q)] :
    (∀ f : M →ₗ[R] I, (∀ x ∈ q, f x = 0) → f = 0) ↔
      jordanHolderMultiplicity R M S = jordanHolderMultiplicity R q S := by
  rw [jordanHolderMultiplicity_eq_submodule_add_quotient q, Nat.add_eq_left,
    ← not_ne_iff, he.jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero]
  constructor
  · rintro h ⟨g, hg⟩
    apply hg
    apply (LinearMap.comp_eq_zero_iff_of_surjective q.mkQ_surjective g).mp
    exact h _ fun x hx ↦ by simp [(Submodule.Quotient.mk_eq_zero q).mpr hx]
  · intro h f hf
    have hker : q ≤ LinearMap.ker f := fun x hx ↦ hf x hx
    have hg : q.liftQ f hker = 0 := by_contra fun hn ↦ h ⟨_, hn⟩
    rw [← Submodule.liftQ_mkQ q f hker, hg, LinearMap.zero_comp]

end IsInjectiveEnvelope

end TauCeti
