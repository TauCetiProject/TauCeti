/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Injective.Envelope.Indecomposable
public import TauCeti.Algebra.Module.Injective.SelfInjective
public import TauCeti.RingTheory.SimpleModule.Socle

/-!
# Socles of injectives and maps to indecomposable modules

If a map from an injective module to an indecomposable module is nonzero on a simple
submodule, it identifies the injective envelope of that submodule with the target.
When the source is indecomposable, the map itself is an isomorphism. When the source is
projective, the target is projective.

For an indecomposable injective left ideal, its socle therefore annihilates every
indecomposable module outside its own isomorphism class. This lets one select just the
exceptional projective-injectives when passing to a quotient.

Over a left self-injective ring the left socle of the ring annihilates
every nonprojective indecomposable left module. Taking the envelope inside the source
avoids any finiteness assumption on the ring or the modules.

We use Baer's criterion for injectivity across universes. For the regular module this
is equivalent to self-injectivity by `Module.Baer.iff_injective`.

## References

* T. Y. Lam, *Lectures on Modules and Rings*, §3D, for injective envelopes.
-/

public section

namespace TauCeti.IsIndecomposableModule

variable {R : Type*} [Ring R] {M P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P]

/-- An embedding of a nonzero injective module into an indecomposable module is bijective. -/
theorem bijective_of_injective_of_baer [Nontrivial P] (hM : IsIndecomposableModule R M)
    (hP : Module.Baer R P) {f : P →ₗ[R] M} (hf : Function.Injective f) :
    Function.Bijective f := by
  obtain ⟨g, hg⟩ := hP.extension_property f hf LinearMap.id
  exact hM.bijective_of_bijective_comp (g := g) (by rw [hg]; exact Function.bijective_id)

/-- Every nonisomorphism from an indecomposable injective to an indecomposable module
kills the socle of the source. -/
theorem socle_le_ker_of_not_bijective (hM : IsIndecomposableModule R M)
    (hP : IsIndecomposableModule R P) (hinj : Module.Baer R P) {f : P →ₗ[R] M}
    (hf : ¬ Function.Bijective f) : socle R P ≤ LinearMap.ker f := by
  have := hinj.injective
  have := hP.nontrivial
  refine socle_le fun S hS ↦ ?_
  have := IsSimpleModule.nontrivial R S
  have he := hP.isInjectiveEnvelope_of_injective S.injective_subtype
  rcases (f ∘ₗ S.subtype).injective_or_eq_zero with hi | hz
  · exact (hf (hM.bijective_of_injective_of_baer hinj
      (he.isEssential_range.injective_of_injective_comp hi))).elim
  · exact fun x hx ↦ LinearMap.congr_fun hz ⟨x, hx⟩

/-- The socle of an indecomposable injective left ideal annihilates every indecomposable
module not isomorphic to that ideal. The ambient ring need not be self-injective. -/
theorem map_socle_le_annihilator_of_not_linearEquiv {I : Ideal R} [Module.Injective R I]
    (hM : IsIndecomposableModule R M) (hI : IsIndecomposableModule R I)
    (hne : ¬ Nonempty (I ≃ₗ[R] M)) :
    (socle R I).map I.subtype ≤ Module.annihilator R M := by
  rintro _ ⟨x, hx, rfl⟩
  refine Module.mem_annihilator.mpr fun m ↦ ?_
  let f := LinearMap.toSpanSingleton R M m ∘ₗ I.subtype
  have hf : ¬ Function.Bijective f := fun hb ↦ hne ⟨LinearEquiv.ofBijective f hb⟩
  exact hM.socle_le_ker_of_not_bijective hI (Module.Baer.of_injective inferInstance) hf hx

/-- Every map from a projective-injective module to a nonprojective indecomposable
module kills the socle of the source, even if the source is decomposable. -/
theorem socle_le_ker_of_not_projective [Module.Projective R P]
    (hM : IsIndecomposableModule R M) (hn : ¬ Module.Projective R M)
    (hP : Module.Baer R P) (f : P →ₗ[R] M) : socle R P ≤ LinearMap.ker f := by
  have := hP.injective
  refine socle_le fun S hS ↦ ?_
  rcases (f ∘ₗ S.subtype).injective_or_eq_zero with hi | hz
  · obtain ⟨E, _, he⟩ := S.subtype.exists_isInjectiveEnvelope_submodule S.injective_subtype
    have := IsSimpleModule.nontrivial R S
    have := he.injective.nontrivial
    have := he.moduleInjective
    obtain ⟨r, hr⟩ := Module.Injective.out E.subtype E.injective_subtype LinearMap.id
    have := Module.Projective.of_split E.subtype r (LinearMap.ext hr)
    have hE := hP.of_leftInverse E.subtype r hr
    have hiE : Function.Injective (f ∘ₗ E.subtype) :=
      he.isEssential_range.injective_of_injective_comp (h := f ∘ₗ E.subtype) hi
    have hb := hM.bijective_of_injective_of_baer hE hiE
    exact (hn (Module.Projective.of_equiv' (LinearEquiv.ofBijective _ hb))).elim
  · exact fun x hx ↦ LinearMap.congr_fun hz ⟨x, hx⟩

/-- Over a left self-injective ring, every nonprojective indecomposable left module
is annihilated by the left socle of the regular module. -/
theorem socle_le_annihilator_of_not_projective [Module.Injective R R]
    (hM : IsIndecomposableModule R M) (hn : ¬ Module.Projective R M) :
    socle R R ≤ Module.annihilator R M := by
  intro r hr
  refine Module.mem_annihilator.mpr fun m ↦ ?_
  exact hM.socle_le_ker_of_not_projective hn (Module.Baer.of_injective inferInstance)
    (LinearMap.toSpanSingleton R M m) hr

end TauCeti.IsIndecomposableModule
