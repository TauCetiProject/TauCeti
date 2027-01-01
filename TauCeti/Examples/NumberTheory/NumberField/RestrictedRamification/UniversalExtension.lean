/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.UniversalExtension
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.NumberField.ComplexConjugation.AlgebraicClosure
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Cyclotomic
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Checks: the universal extension of `ℤ_p(2k - 1)` over `ℚ`

Let `p` be an odd prime, `ℚ(p)` the maximal algebraic extension of `ℚ` unramified at the finite
places other than `p`, and `G = Gal(ℚ(p) / ℚ)`. For every integer `k` the representation
`ℤ_p(2k - 1)` of `G` has a universal continuous extension with trivial action on the kernel. The
hypotheses of the general theorem hold: `ℚ(p)` contains the roots of unity of `p`-power order, and
`G` contains the complex conjugation of any embedding of `ℚ(p)` into `ℂ`.
-/

public section

open CategoryTheory IsDedekindDomain Limits NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

/-- For an odd prime `p` and every integer `k`, the representation `ℤ_p(2k - 1)` of `Gal(ℚ(p) / ℚ)`
has a universal continuous extension with trivial action on the kernel. -/
theorem hasInitial_continuousTrivialKernelExtension_rat (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (k : ℤ) :
    let L := maxUnramifiedOutside ℚ (AlgebraicClosure ℚ) {v | (p : 𝓞 ℚ) ∈ v.asIdeal}
    HasInitial (ContinuousTrivialKernelExtension (Ideal.span {(p : ℤ_[p])})
      (Rep.of (Representation.ofLinearCharacter
        (((cyclotomicCharacter L p).comp (MulSemiringAction.toRingAut Gal(L/ℚ) L)) ^
          (2 * k - 1))))) := by
  intro L
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have (i : ℕ) : HasEnoughRootsOfUnity L (p ^ i) :=
    hasEnoughRootsOfUnity_maxUnramifiedOutside fun v hv h ↦
      hv (v.isPrime.mem_of_pow_mem i (by exact_mod_cast h))
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨c, hc⟩ := NumberField.exists_isConj φ.toRingHom
  exact hasInitial_continuousTrivialKernelExtension_cyclotomic
    (finite_setOf_mem_asIdeal (Nat.cast_ne_zero.2 hp0)) le_rfl hp hc ⟨k - 1, by ring⟩

end TauCeti.Examples.RestrictedRamification
