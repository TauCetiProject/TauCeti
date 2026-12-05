/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Newforms.Satake
import TauCeti.NumberTheory.ModularForms.Newforms.Embedding.SelfDual

/-!
# Galois conjugation of Satake parameters

Conjugating the coefficients of a newform conjugates the roots of its local Hecke polynomial
with their multiplicities. This includes the zero parameter at a prime dividing the level.
Any two extensions of a coefficient-field embedding therefore give the same multiset for
its conjugate newform.

## Provenance

David Roe formalized newform Satake parameters in
[Tau Ceti #11415](https://github.com/TauCetiProject/TauCeti/pull/11415).
Xiangmiao Yin used the map on roots of the local Hecke polynomial to prove
how coefficient embeddings map Satake parameters with their multiplicities.
-/

public section

open UpperHalfPlane TauCeti Polynomial

namespace HeckeRing.GL2.Newform

/-- Coefficientwise conjugate newforms have conjugate multisets of Satake parameters at every
positive index. At primes this carries both local parameters, counted with multiplicity. -/
theorem satakeParameters_eq_map_of_qExpansion_coeff_eq_map {N : ℕ} [NeZero N] {k : ℤ}
    {f g : Newform N k} (σ : ℂ →+* ℂ)
    (h : ∀ n : ℕ+, (qExpansion 1 g.toCuspForm).coeff n = σ ((qExpansion 1 f.toCuspForm).coeff n))
    (p : ℕ+) : g.satakeParameters p = (f.satakeParameters p).map σ := by
  let e : CoefficientField f →+* ℂ := σ.comp (CoefficientField f).val.toRingHom
  have hχ : g.dirichletLift p = σ (f.dirichletLift p) := by
    by_cases hp : Nat.Coprime p N
    · rw [g.dirichletLift_apply_of_coprime hp, f.dirichletLift_apply_of_coprime hp]
      exact χ_apply_eq_of_qExpansion_coeff_eq_map (f := f) (g := g) e h _
    · simp [g.dirichletLift_apply_eq_zero p hp, f.dirichletLift_apply_eq_zero p hp]
  rw [g.satakeParameters_def, f.satakeParameters_def,
    ← (IsAlgClosed.splits _).roots_map σ]
  simp [h p, hχ]

end HeckeRing.GL2.Newform
