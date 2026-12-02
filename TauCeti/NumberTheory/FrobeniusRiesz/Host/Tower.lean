/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Relrank
public import TauCeti.NumberTheory.FrobeniusRiesz.Host.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank

/-!
# The full dyadic layer above a host

Adjoining `i` to a dyadic host replaces its real cyclotomic factor by the full dyadic
cyclotomic field. This realizes the compositum as a cyclotomic layer over the base field
with `i` and the auxiliary square roots adjoined. Its degree over the host is at most two,
which is the index needed when restricting from the full layer back to the host. This
is the field comparison used in the wild-kernel window argument of Levent Alpöge's
`UpperTheory.Top.VWin` in [`ExistsPageN.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/ExistsPageN.lean
-/

public section

open IntermediateField

namespace TauCeti.FrobeniusRiesz

variable {N n : ℕ} [NeZero N] {L : Type*} [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L]

/-- Adjoining a primitive fourth root to the dyadic host gives the full dyadic layer over the
base field enlarged by that fourth root and the auxiliary quadratic fields. -/
theorem dyadicHost_sup_adjoin_eq (M : IntermediateField ℚ L) (Q : Finset ℕ)
    (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : Q, (p : ℕ) ∣ N)
    (hp : ∀ p : Q, (p : ℕ).Prime) (hodd : ∀ p : Q, Odd p.val)
    (r : Q → L) (hr : ∀ p, r p ^ 2 = (Multiquadratic.oddPrimeDiscriminant p.val : L)) {ι ζ : L}
    (hι : IsPrimitiveRoot ι 4) (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    dyadicHost M Q h₂ hQ ⊔ ℚ⟮ι⟯ = (M ⊔ ℚ⟮ι⟯ ⊔ ⨆ p : Q, ℚ⟮r p⟯) ⊔ ℚ⟮ζ⟯ := by
  have hdiv : 4 ∣ 2 ^ (n + 2) := pow_dvd_pow 2 (by omega : 2 ≤ n + 2)
  have hfull := IsCyclotomicExtension.Rat.realCyclotomicSubfield_sup_adjoin_eq_adjoin h₂ hdiv hι hζ
  have hιle : ℚ⟮ι⟯ ≤ ℚ⟮ζ⟯ := hfull ▸ (le_sup_right : ℚ⟮ι⟯ ≤ _ ⊔ ℚ⟮ι⟯)
  rw [dyadicHost_eq_sup_iSup_adjoin_oddPrimeDiscriminant M Q h₂ hQ hp hodd r hr]
  calc
    _ = (M ⊔ ⨆ p : Q, ℚ⟮r p⟯) ⊔ (IsCyclotomicExtension.Rat.realCyclotomicSubfield h₂ ⊔ ℚ⟮ι⟯) :=
      by ac_rfl
    _ = (M ⊔ ⨆ p : Q, ℚ⟮r p⟯) ⊔ ℚ⟮ζ⟯ := by rw [hfull]
    _ = (M ⊔ ⨆ p : Q, ℚ⟮r p⟯) ⊔ (ℚ⟮ι⟯ ⊔ ℚ⟮ζ⟯) := by
      rw [sup_eq_right.mpr hιle]
    _ = _ := by ac_rfl

/-- The full dyadic cyclotomic layer over the enlarged base has relative degree at most two
above the host. No linear disjointness between the base and the quadratic fields is needed. -/
theorem relfinrank_dyadicHost_sup_adjoin_le_two (M : IntermediateField ℚ L) (Q : Finset ℕ)
    (h₂ : 2 ^ (n + 2) ∣ N) (hQ : ∀ p : Q, (p : ℕ) ∣ N)
    (hp : ∀ p : Q, (p : ℕ).Prime) (hodd : ∀ p : Q, Odd p.val)
    (r : Q → L) (hr : ∀ p, r p ^ 2 = (Multiquadratic.oddPrimeDiscriminant p.val : L)) {ι ζ : L}
    (hι : IsPrimitiveRoot ι 4) (hζ : IsPrimitiveRoot ζ (2 ^ (n + 2))) :
    (dyadicHost M Q h₂ hQ).relfinrank ((M ⊔ ℚ⟮ι⟯ ⊔ ⨆ p : Q, ℚ⟮r p⟯) ⊔ ℚ⟮ζ⟯) ≤ 2 := by
  rw [← dyadicHost_sup_adjoin_eq M Q h₂ hQ hp hodd r hr hι hζ]
  let E := dyadicHost M Q h₂ hQ
  have := hι.intermediateField_adjoin_isCyclotomicExtension ℚ
  have hi : Module.finrank ℚ ℚ⟮ι⟯ = 2 := (IsCyclotomicExtension.Rat.finrank 4 _).trans (by decide)
  have hpos : 0 < (⊥ : IntermediateField ℚ L).relfinrank E := by
    rw [relfinrank_bot_left]
    exact Module.finrank_pos
  have h := relfinrank_sup_le_of_le (M := ℚ⟮ι⟯) (bot_le : ⊥ ≤ E) hpos
  rwa [bot_sup_eq, relfinrank_bot_left, hi] at h

end TauCeti.FrobeniusRiesz
