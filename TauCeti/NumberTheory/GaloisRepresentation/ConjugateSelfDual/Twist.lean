/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual.Basic

/-!
# Twisting conjugate self-dual representations by characters

Let `G` be a group with an automorphism `c`, `K` a commutative topological semiring, `χ : G →* K`
a character and `R : G →* Matrix ι ι K` conjugate self-dual with twist `t`
(`TauCeti.ConjSelfDual.IsConjSelfDual c χ t R`). For a continuous character `α : G →* Kˣ`, the
twist `R' = α • R`, `R'(g) = α(g) • R(g)`, has the same span as `R`, since each `α(g)` is a unit, so
its trace form is again nondegenerate; and `tr R'(c g) = α(c g) χ(g)^(t - 1) tr R(g⁻¹)`. So `R'` is
conjugate self-dual with twist `t'` as soon as `α(c g) χ(g)^(t - 1) = χ(g)^(t' - 1) α(g⁻¹)`.

For an `ℓ`-adic representation `R` of `G_E`, `c` the conjugation by a complex conjugation, `χ` the
inverse cyclotomic character and `α` the `ℓ`-adic avatar of an algebraic Hecke character `θ` with
`θ · θ^c = |·|^w`, the condition is `α · α^c = χ^((t' - 1) - (t - 1))`, which is how the twist by
an avatar changes the twist of a representation of a type.

## Main results

* `TauCeti.ConjSelfDual.IsConjSelfDual.of_apply_eq_smul`: the twist `α • R` of a conjugate
  self-dual `R` with twist `t` is conjugate self-dual with twist `t'` when
  `α(c g) χ(g)^(t - 1) = χ(g)^(t' - 1) α(g⁻¹)` for all `g`.

## Provenance

Adapted from the conjugate self-duality step of `New.Selmer.IsRepOfType.twist_avatar` in
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
Copyright 2026 Anthropic, PBC), there for the avatar of an algebraic Hecke character and the
inverse cyclotomic character, here for any character `α` and any `χ`.
-/

public section

namespace TauCeti.ConjSelfDual

variable {G K ι : Type*} [Group G] [CommSemiring K] [Fintype ι] [DecidableEq ι]
  [TopologicalSpace G] [TopologicalSpace K] [ContinuousMul K] {c : G ≃* G} {χ : G →* K}
  {t : ℕ} {R : G →* Matrix ι ι K}

/-- **Twisting a conjugate self-dual representation.** If `R` is conjugate self-dual with twist `t`
and `α : G →* Kˣ` is continuous with `α(c g) χ(g)^(t - 1) = χ(g)^(t' - 1) α(g⁻¹)` for all `g`, then
`R' = α • R` is conjugate self-dual with twist `t'`. -/
theorem IsConjSelfDual.of_apply_eq_smul (h : IsConjSelfDual c χ t R) {R' : G →* Matrix ι ι K}
    (α : G →* Kˣ) (hα : Continuous fun g ↦ (α g : K)) (hR' : ∀ g, R' g = (α g : K) • R g)
    {t' : ℕ} (hαχ : ∀ g, (α (c g) : K) * χ g ^ (t - 1) = χ g ^ (t' - 1) * (α g⁻¹ : K)) :
    IsConjSelfDual c χ t' R' where
  continuous := by
    rw [show (R' : G → Matrix ι ι K) = fun g ↦ (α g : K) • R g from funext hR']
    exact hα.smul h.continuous
  nondegenerate := by
    -- `R'(G)` and `R(G)` span the same submodule, as `R g = (α g)⁻¹ • R' g`.
    have hspan : Submodule.span K (Set.range R') = Submodule.span K (Set.range R) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
      · rintro _ ⟨g, rfl⟩
        rw [hR']
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
      · rintro _ ⟨g, rfl⟩
        have hg : R g = ((α g)⁻¹ : Kˣ) • R' g := by
          rw [hR', Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
            one_smul]
        rw [SetLike.mem_coe, hg, Units.smul_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
    rw [hspan]
    exact h.nondegenerate
  trace_conj g := by
    rw [hR', hR', Matrix.trace_smul, Matrix.trace_smul, h.trace_conj, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, hαχ, mul_assoc]

end TauCeti.ConjSelfDual
