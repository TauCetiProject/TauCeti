/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn

/-!
# The root span and the coweights killed by every root

A coweight `z` of a root pairing is killed by every root, `⟨α, z⟩ = 0`, exactly when it lies in
the central kernel `P.flip.corootKer` of the flipped pairing. Such a coweight pairs to zero with
the whole root span. Dually, if the coroots span the coweight space, then only the weight `0` is
killed by every coroot.

## Main results

* `RootPairing.rootSpan_flip`: the root span of the flipped pairing is the coroot span.
* `RootPairing.toLinearMap_apply_eq_zero_of_mem_rootSpan`: the root span pairs to zero with every
  coweight killed by the roots.
* `RootPairing.corootKer_eq_bot_of_corootSpan_eq_top`: if the coroots span `N`, then only `0` pairs
  to zero with every coroot.
* `RootPairing.corootKer_eq_bot_of_isTorsion_quotient_corootSpan`: the same if the coroots span `N`
  up to torsion.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {z : N}

/-- The root span of the flipped pairing is the coroot span. -/
theorem rootSpan_flip (P : RootPairing ι R M N) (S : Type*) [CommRing S] [Module S N] :
    P.flip.rootSpan S = P.corootSpan S :=
  (rfl)

/-- **The root span pairs to zero with a coweight killed by every root.** -/
theorem toLinearMap_apply_eq_zero_of_mem_rootSpan (hz : z ∈ P.flip.corootKer) {y : M}
    (hy : y ∈ P.rootSpan R) : P.toLinearMap y z = 0 := by
  rw [corootKer_def, ← P.flip.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot'] at hz
  obtain ⟨φ, hφ, rfl⟩ := hz
  simpa using (Submodule.mem_dualAnnihilator φ).mp hφ y hy

/-- **If the coroots span `N`, then only `0` pairs to zero with every coroot.** -/
theorem corootKer_eq_bot_of_corootSpan_eq_top (P : RootPairing ι R M N)
    (hN : P.corootSpan R = ⊤) : P.corootKer = ⊥ := by
  rw [corootKer_def, ← P.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot', hN,
    Submodule.dualAnnihilator_top, Submodule.map_bot]

/-- **If the coroots span `N` up to torsion, then only `0` pairs to zero with every coroot.** -/
theorem corootKer_eq_bot_of_isTorsion_quotient_corootSpan (P : RootPairing ι R M N)
    (hN : Module.IsTorsion R (N ⧸ P.corootSpan R)) : P.corootKer = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ P.toLinearMap.toPerfPair.injective ?_
  refine LinearMap.ext fun y ↦ ?_
  obtain ⟨a, ha⟩ := @hN (Submodule.Quotient.mk y)
  have h : (a : R) • y ∈ P.corootSpan R := (Submodule.Quotient.mk_eq_zero _).mp ha
  have h0 : a * P.toLinearMap x y = 0 := by
    simpa using P.flip.toLinearMap_apply_eq_zero_of_mem_rootSpan (z := x) hx h
  simpa using (mul_right_mem_nonZeroDivisors_eq_zero_iff a.property).mp ((mul_comm _ _).trans h0)

end RootPairing
