/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Prismatic.Ainf
import TauCeti.RingTheory.Prismatic.Crystalline
import TauCeti.RingTheory.Prismatic.Perfect

/-!
# Checks for the torsion bound on perfect prisms

* Let `A` be an integral perfectoid ring which is a domain with `p ≠ 0`, such as `𝒪_C`. The prism
  `(A_inf(A), ker θ)` is transversal: `A_inf(A) ⧸ ker θ` is `A`, which has no `p`-torsion.
* For a perfect ring `k` of characteristic `p`, the bound for `(W(k), (p))` is attained: `p` kills
  all of `W(k) ⧸ (p)`, which is not zero if `k` is not.
-/

namespace TauCeti.PerfectPrismChecks

open DeltaRing

variable {p : ℕ} [Fact p.Prime]

section Ainf

variable {A : Type*} [CommRing A] [Perfectoid.IsIntegralPerfectoid p A] [Fact ¬IsUnit (p : A)]

/-- If `A` is a domain in which `p ≠ 0`, then `(A_inf(A), ker θ)` is transversal. -/
example [IsDomain A] (hp : (p : A) ≠ 0) : (Prism.ainf p A).IsTransversal := by
  let e : WittVector p (PreTilt A p) ⧸ (Prism.ainf p A).ideal ≃+* A :=
    (Ideal.quotEquivOfEq Prism.ainf_ideal).trans <| RingHom.quotientKerEquivOfSurjective
      (Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta (p := p) (A := A))
  refine (Prism.isTransversal_iff _).2 fun x y hxy ↦ e.injective ?_
  have h := congrArg e hxy
  simp only [map_mul, map_natCast] at h
  exact mul_left_cancel₀ hp h

end Ainf

section WittVector

variable {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]

/-- For the prism `(W(k), (p))`, all of `W(k) ⧸ (p)` is `p`-power torsion. -/
example : Submodule.torsion' (WittVector p k ⧸ (Prism.wittVector (p := p) (k := k)).ideal)
    (WittVector p k ⧸ (Prism.wittVector (p := p) (k := k)).ideal)
    (Submonoid.powers (p : WittVector p k ⧸ (Prism.wittVector (p := p) (k := k)).ideal)) = ⊤ := by
  have hp : (p : WittVector p k ⧸ (Prism.wittVector (p := p) (k := k)).ideal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Prism.wittVector_ideal]
    exact Ideal.mem_span_singleton_self _
  rw [Prism.torsion'_powers_eq_torsionBy_of_isPerfect _ isPerfect_wittVector, eq_top_iff]
  intro x _
  rw [Submodule.mem_torsionBy_iff, hp, zero_smul]

/-- If `k` is not zero, then `W(k) ⧸ (p)` is not zero, so `p`-torsion does occur. -/
example [Nontrivial k] :
    Nontrivial (WittVector p k ⧸ (Prism.wittVector (p := p) (k := k)).ideal) := by
  rw [Prism.wittVector_ideal]
  exact WittVector.quotientPEquiv.toEquiv.nontrivial

end WittVector

end TauCeti.PerfectPrismChecks
