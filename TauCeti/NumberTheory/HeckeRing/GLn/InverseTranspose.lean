/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.RepresentationTheory.HeckeOperator.Basic

import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Inverse-transpose duality for indicator Hecke operators of `GL_n`

Let `R` be a commutative ring with an algebra map to a field `K`, and let
`K₀ = integralGL R K (Fin n)`. The inverse-transpose automorphism `θ(g) = (g⁻¹)ᵀ`
(`Matrix.GeneralLinearGroup.inverseTranspose`) preserves `K₀`. Consequently, if a set `S'` is
stable under right multiplication by `K₀` and `g ↦ c⁻¹ · θ(g)` pulls `S'` back to `S`, then on any
representation `ρ` of `GL_n(K)` and any `K₀`-invariant vector `v`, the Hecke operator of
`S.indicator 1` for `ρ ∘ θ` equals `ρ c` applied to the Hecke operator of `S'.indicator 1` for `ρ`.

## Main results

* `Representation.heckeOperator_comp_inverseTranspose_indicator`: inverse-transpose duality for
  right-`GL_n(R)`-invariant indicator Hecke operators on `GL_n(R)`-invariant vectors.

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press (1971), Chapter 3.

## Provenance

Extracted as a general indicator-duality lemma from `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean`
(`New.partialHecke_dual`), generalized to arbitrary right-`GL_n(R)`-invariant indicator functions
and representations over any commutative semiring `A`.
-/

public section

open Matrix TauCeti HeckeRing.GLn

namespace Representation

variable {R K A W : Type*} [CommRing R] [Field K] [Algebra R K]
  [CommSemiring A] [AddCommMonoid W] [Module A W] {n : ℕ}

/-- **Inverse-transpose duality for right-`GL_n(R)`-invariant indicator Hecke operators.**
If `S'` is stable under right multiplication by `integralGL R K (Fin n)` and
`g ↦ c⁻¹ * (g⁻¹)ᵀ` pulls `S'` back to `S`, then on any `GL_n(R)`-invariant vector `v`, the Hecke
operator of `S.indicator 1` for `ρ ∘ θ` equals `ρ c` applied to the Hecke operator of
`S'.indicator 1` for `ρ`. -/
theorem heckeOperator_comp_inverseTranspose_indicator
    (ρ : Representation A (GL (Fin n) K) W) {S S' : Set (GL (Fin n) K)}
    (hS'_right : ∀ g, ∀ k ∈ integralGL R K (Fin n), g * k ∈ S' ↔ g ∈ S')
    (c : GL (Fin n) K)
    (hS : ∀ g : GL (Fin n) K, c⁻¹ * GeneralLinearGroup.inverseTranspose g ∈ S' ↔ g ∈ S)
    {v : W}
    (hv : v ∈ Representation.weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    Representation.heckeOperator (ρ.comp GeneralLinearGroup.inverseTranspose.toMonoidHom)
        (integralGL R K (Fin n)) (S.indicator 1) v =
      ρ c (ρ.heckeOperator (integralGL R K (Fin n)) (S'.indicator 1) v) := by
  classical
  have hcomap : (integralGL R K (Fin n)).comap GeneralLinearGroup.inverseTranspose.toMonoidHom =
      integralGL R K (Fin n) := by
    ext g; exact inverseTranspose_mem_integralGL_iff
  have hfun : (fun g : GL (Fin n) K ↦
      S'.indicator (1 : GL (Fin n) K → A)
        (c⁻¹ * GeneralLinearGroup.inverseTranspose.toMonoidHom g)) =
      S.indicator 1 := by
    ext g
    simp [Set.indicator_apply, hS g]
  have h := Representation.heckeOperator_comp_apply_inv_mul (ρ := ρ) (K := integralGL R K (Fin n))
    (f := S'.indicator (1 : GL (Fin n) K → A))
    GeneralLinearGroup.inverseTranspose.toMonoidHom
    (QuotientGroup.mk_surjective.comp GeneralLinearGroup.inverseTranspose.surjective)
    (fun g k hk ↦ by simp [Set.indicator_apply, hS'_right g k hk]) hv c
  rwa [hcomap, hfun] at h

end Representation
