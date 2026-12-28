/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.FieldTheory.GaloisGroups.Symmetric.Basic

/-!
# Full symmetric Galois groups in prime degree

`Irreducible.hasFullSymmetricGaloisGroup_of_prime_degree` gives the full symmetric group
for an irreducible rational polynomial of prime degree with exactly two nonreal roots.
It applies Mathlib's `Polynomial.Gal.galActionHom_bijective_of_prime_degree'` to the action
on complex roots.

## References

* I. Stewart, *Galois Theory*, 4th ed., Lemma 15.9 (the prime-degree criterion)
  and Theorem 15.10 (an application to a quintic).
-/

public section

open Polynomial

namespace Irreducible

variable {p : ℚ[X]}

attribute [local instance] Gal.splits_ℚ_ℂ

/-- An irreducible rational polynomial of prime degree with between one and three nonreal complex
roots (hence exactly two) has full symmetric Galois group. -/
theorem hasFullSymmetricGaloisGroup_of_prime_degree (hirr : Irreducible p)
    (hdeg : p.natDegree.Prime)
    (hroots₁ : Fintype.card (p.rootSet ℝ) + 1 ≤ Fintype.card (p.rootSet ℂ))
    (hroots₂ : Fintype.card (p.rootSet ℂ) ≤ Fintype.card (p.rootSet ℝ) + 3) :
    p.HasFullSymmetricGaloisGroup :=
  (hasFullSymmetricGaloisGroup_iff_separable_and_surjective_galActionHom ℂ).2
    ⟨hirr.separable, (Gal.galActionHom_bijective_of_prime_degree' hirr hdeg hroots₁ hroots₂).2⟩

end Irreducible
