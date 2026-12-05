/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.Heegaard.Grading
public import TauCeti.LowDimTopology.Heegaard.LensSpace.Diagram

/-!
# Maslov gradings on the genus-one diagrams of lens spaces

On the genus-one diagram `TauCeti.HeegaardRegionSystem.lensSpace p q r` of `L(p, q)` a domain
joins only a generator to itself, and is then a multiple of the whole surface. So every function
of the generators is a Maslov grading.

## Main results

* `TauCeti.HeegaardRegionSystem.isMaslovGrading_lensSpace`: every function of the generators of
  the genus-one diagram of `L(p, q)` is a Maslov grading.
-/

public section

namespace TauCeti

namespace HeegaardRegionSystem

variable {p : ℕ} [NeZero p] {q : (ZMod p)ˣ} {r : ZMod p}

/-- On the genus-one diagram of `L(p, q)` **every function of the generators is a Maslov
grading**: a domain joins only a generator to itself, and is then a multiple `m Σ` of the whole
surface, with `μ(m Σ) = 2 m = 2 n_z(m Σ)`. -/
theorem isMaslovGrading_lensSpace (gr : (lensSpace p q r).Generator → ℚ) :
    (lensSpace p q r).IsMaslovGrading 1 gr where
  sub_eq {x y D} hD := by
    obtain rfl := exists_isDomainBetween_lensSpace_iff.mp ⟨D, hD⟩
    have hP := (isDomainBetween_self_iff_sub_smul_one_mem_periodicDomains ()).mp hD
    rw [periodicDomains_lensSpace, AddSubgroup.mem_bot, sub_eq_zero] at hP
    rw [hP, map_zsmul, maslovIndex_one_eq_two (by simp [ZMod.card]) x x, zsmul_eq_mul]
    simp only [sub_self, lensSpace_basepoint, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Finset.univ_unique, Finset.sum_singleton]
    ring

end HeegaardRegionSystem

end TauCeti
