/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

import TauCeti.FieldTheory.GaloisCohomology.KalethaGroup.FirstCohomology.Basic
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Existence
import TauCeti.NumberTheory.LocalField.Unramified.Existence

/-!
# The first cohomology of Kaletha's group over a nonarchimedean local field

Let `F` be a nonarchimedean local field with absolute Galois group `Γ`. Then `H¹(Γ, u) = 0` for
Kaletha's profinite group `u = lim Res_{E/F} μ_n / μ_n`, the limit over the finite Galois
extensions `E / F` and the `n` invertible in `F`. For `F` of characteristic zero this is the first
half of Kaletha's theorem on the cohomology of `u`; the second half computes `H²(Γ, u)`. The
statement here extends the vanishing to every characteristic.

The proof verifies the criterion `TauCeti.KalethaGroup.subsingleton_H1_of_forall_exists`. The
unramified extensions of `F` provide extensions of degree divisible by a given `n`, and local
existence provides extensions whose norms are `n`-th powers. The characteristic of `F` is
arbitrary; if it is positive, only the prime-to-`p` part of the limit appears.

## Main results

* `TauCeti.KalethaGroup.subsingleton_H1_of_isNonarchimedeanLocalField`: `H¹(Γ, u) = 0`.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Theorem 3.1, which is the case of
  characteristic zero.
-/

public section

namespace TauCeti.KalethaGroup

open ContCohomology _root_.IntermediateField

/-- **The first cohomology of Kaletha's group vanishes over a nonarchimedean local field**
of any characteristic. The case of characteristic zero is part of Kaletha's Theorem 3.1. -/
theorem subsingleton_H1_of_isNonarchimedeanLocalField (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    Subsingleton (H1 (AbsoluteGaloisGroup F) (KalethaGroup F)) := by
  refine subsingleton_H1_of_forall_exists (fun n hn E => ?_) fun n hn E =>
    ClassFieldTheory.exists_finiteGalois_normGroup_le_powerSubgroup hn _ _
  have hn0 : n ≠ 0 := fun h => hn (by rw [h, Nat.cast_zero])
  have hd : Module.finrank F E.toIntermediateField ≠ 0 := Module.finrank_pos.ne'
  let U : FiniteGaloisIntermediateField F (SeparableClosure F) :=
    ⟨unramifiedExtension F (SeparableClosure F) (Module.finrank F E.toIntermediateField * n)⟩
  refine ⟨E ⊔ U, le_sup_left, ?_⟩
  have h := finrank_dvd_of_le_right (show U.toIntermediateField ≤ (E ⊔ U).toIntermediateField
    from (le_sup_right : U ≤ E ⊔ U))
  rw [finrank_unramifiedExtension (mul_ne_zero hd hn0)] at h
  refine Nat.dvd_of_mul_dvd_mul_left Module.finrank_pos (h.trans (dvd_of_eq ?_))
  exact (finrank_bot_mul_relfinrank (show E.toIntermediateField ≤ (E ⊔ U).toIntermediateField
    from (le_sup_left : E ≤ E ⊔ U))).symm

end TauCeti.KalethaGroup
