/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Henselian.NonUnitalSubring
import Mathlib.NumberTheory.Padics.PadicIntegers

/-!
# Checks for henselian nonunital subrings

The ideal `pℤ_p` of the `p`-adic integers is a henselian nonunital subring, through the
comparison with henselian pairs and the completeness of `ℤ_p`. The ideal `2ℤ` of `ℤ` is not,
since `2` has no quasi-inverse in `2ℤ`, and neither is the whole of `ℤ`, since `-1` has none.
-/

public section

open IsLocalRing

namespace TauCeti.Examples.HenselianNonUnitalSubring

-- `pℤ_p` is the maximal ideal of the complete local ring `ℤ_p`, which is henselian.
example (p : ℕ) [Fact p.Prime] :
    (NonUnitalSubring.ofClass (Ideal.span {(p : ℤ_[p])})).IsHenselianNonunitalSubring := by
  rw [← PadicInt.maximalIdeal_eq_span_p, ← Ideal.henselianRing_iff_isHenselianNonunitalSubring]
  infer_instance

-- `(ℤ, 2ℤ)` is not henselian: `(1 + 2) * (1 + y) = 1` has no integer solution.
example : ¬ (NonUnitalSubring.ofClass (Ideal.span {(2 : ℤ)})).IsHenselianNonunitalSubring := by
  intro h
  obtain ⟨y, -, hy⟩ :=
    (NonUnitalSubring.isHenselianNonunitalSubring_iff.1 h).1 2 (Ideal.mem_span_singleton_self 2)
  omega

-- `ℤ` is not a henselian nonunital subring of itself.
example : ¬ (⊤ : NonUnitalSubring ℤ).IsHenselianNonunitalSubring :=
  NonUnitalSubring.not_isHenselianNonunitalSubring_top

end TauCeti.Examples.HenselianNonUnitalSubring
