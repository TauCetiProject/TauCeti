/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Basic
public import Mathlib.LinearAlgebra.RootSystem.IsValuedIn
import TauCeti.LinearAlgebra.Dual.Basic

/-!
# The root span and the coweights killed by every root

A coweight `z` of a root pairing is killed by every root, `⟨α, z⟩ = 0`, exactly when it lies in
the central kernel `P.flip.corootKer` of the flipped pairing. Such a coweight pairs to zero with
the whole root span. Dually, if the coroots span the coweight space up to torsion, then only
the weight `0` is killed by every coroot.

## Main results

* `RootPairing.rootSpan_flip`: the root span of the flipped pairing is the coroot span.
* `RootPairing.toLinearMap_apply_eq_zero_of_mem_rootSpan`: the root span pairs to zero with every
  coweight killed by the roots.
* `RootPairing.corootKer_eq_bot_of_isTorsion_quotient_corootSpan` and
  `RootPairing.corootKer_eq_bot_of_corootSpan_eq_top`: if the coroots span `N` up to torsion, in
  particular if they span `N`, then only `0` pairs to zero with every coroot.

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

/-- **If the coroots span `N` up to torsion, then only `0` pairs to zero with every coroot.** -/
theorem corootKer_eq_bot_of_isTorsion_quotient_corootSpan (P : RootPairing ι R M N)
    (hN : Module.IsTorsion R (N ⧸ P.corootSpan R)) : P.corootKer = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦
    (LinearMap.IsPerfPair.bijective_left P.toLinearMap).1 <| Eq.trans ?_ (map_zero _).symm
  refine (P.corootSpan R).dualRestrict_injective_of_forall_exists_smul_mem (fun y ↦ ?_) ?_
  · obtain ⟨a, ha⟩ := @hN (Submodule.Quotient.mk y)
    exact ⟨a, (isRegular_iff_mem_nonZeroDivisors.mpr a.property).left,
      (Submodule.Quotient.mk_eq_zero _).mp (by rwa [Submodule.Quotient.mk_smul])⟩
  · ext y
    simpa using P.flip.toLinearMap_apply_eq_zero_of_mem_rootSpan (z := x)
      (by rwa [flip_flip]) (by simp [rootSpan_flip])

/-- **If the coroots span `N`, then only `0` pairs to zero with every coroot.** -/
theorem corootKer_eq_bot_of_corootSpan_eq_top (P : RootPairing ι R M N)
    (hN : P.corootSpan R = ⊤) : P.corootKer = ⊥ := by
  have := Submodule.Quotient.subsingleton_iff.mpr hN
  exact P.corootKer_eq_bot_of_isTorsion_quotient_corootSpan fun _ ↦ ⟨1, Subsingleton.elim _ _⟩

end RootPairing
