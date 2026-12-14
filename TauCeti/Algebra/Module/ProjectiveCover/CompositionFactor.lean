/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.RingTheory.CompositionSeries.Additivity

/-!
# Detecting composition factors with projective covers

If `p : P →ₗ[R] S` is a projective cover of a simple module, a module `M` admits a nonzero map
from `P` exactly when some submodule of `M` surjects onto `S`. For finite-length `M`, this is
equivalent to `S` occurring as a composition factor of `M`.
-/

public section

namespace TauCeti.IsProjectiveCover

variable {R : Type*} [Ring R] {P : Type*} [AddCommGroup P] [Module R P]
  {S : Type*} [AddCommGroup S] [Module R S] [IsSimpleModule R S]

/-- A simple module `S` with projective cover `P` is a quotient of a submodule of `M` exactly
when there is a nonzero map `P →ₗ[R] M`. Projectivity lifts the covering map along the quotient
in one direction. In the other direction, the kernel of a nonzero map is proper and therefore
contained in the covering kernel, so the cover factors through the range of the nonzero map. -/
theorem exists_surjective_submodule_iff_exists_ne_zero {p : P →ₗ[R] S}
    (hp : IsProjectiveCover p) (M : Type*) [AddCommGroup M] [Module R M] :
    (∃ (N : Submodule R M) (q : N →ₗ[R] S), Function.Surjective q) ↔
      ∃ f : P →ₗ[R] M, f ≠ 0 := by
  constructor
  · rintro ⟨N, q, hq⟩
    have := hp.projective
    have := IsSimpleModule.nontrivial R S
    obtain ⟨g, hg⟩ := Module.projective_lifting_property q p hq
    refine ⟨N.subtype ∘ₗ g, fun hz ↦ ?_⟩
    have hg' : g = 0 :=
      (LinearMap.cancel_left N.injective_subtype).mp (by simpa only [LinearMap.comp_zero] using hz)
    rw [hg', LinearMap.comp_zero] at hg
    exact LinearMap.ne_zero_of_surjective hp.surjective hg.symm
  · rintro ⟨f, hf⟩
    have hker : LinearMap.ker f.rangeRestrict ≤ LinearMap.ker p := by
      rw [LinearMap.ker_rangeRestrict]
      exact hp.le_ker_of_ne_top (fun h ↦ hf (LinearMap.ker_eq_top.mp h))
    refine ⟨LinearMap.range f,
      f.rangeRestrict.liftOfSurjective f.surjective_rangeRestrict ⟨p, hker⟩, ?_⟩
    intro s
    obtain ⟨x, rfl⟩ := hp.surjective s
    exact ⟨f.rangeRestrict x, LinearMap.equivOfSurjective_apply f.surjective_rangeRestrict hker⟩

/-- A simple module `S` occurs in a composition series of the finite-length module `M` exactly
when there is a nonzero map from its projective cover into `M`. -/
theorem jordanHolderMultiplicity_ne_zero_iff_exists_ne_zero {p : P →ₗ[R] S}
    (hp : IsProjectiveCover p) (M : Type*) [AddCommGroup M] [Module R M]
    [IsNoetherian R M] [IsArtinian R M] :
    jordanHolderMultiplicity R M S ≠ 0 ↔ ∃ f : P →ₗ[R] M, f ≠ 0 := by
  rw [← hp.exists_surjective_submodule_iff_exists_ne_zero M]
  constructor
  · intro h
    obtain ⟨N, K, -, ⟨e⟩⟩ :=
      exists_linearEquiv_subquotient_of_jordanHolderMultiplicity_ne_zero h
    exact ⟨N, e.toLinearMap ∘ₗ K.mkQ, e.surjective.comp K.mkQ_surjective⟩
  · rintro ⟨N, q, hq⟩
    have hle : jordanHolderMultiplicity R S S ≤ jordanHolderMultiplicity R M S :=
      (jordanHolderMultiplicity_le_of_surjective q hq).trans
        (jordanHolderMultiplicity_le_of_injective N.subtype N.injective_subtype)
    rw [jordanHolderMultiplicity_eq_one_of_isSimpleModule_of_linearEquiv S
      (LinearEquiv.refl R S)] at hle
    exact Nat.ne_of_gt hle

end TauCeti.IsProjectiveCover
