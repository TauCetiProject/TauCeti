/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.BaseChange.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction

/-!
# Coweights killed by every root

A coweight `z` of a root pairing is killed by every root, `⟨α, z⟩ = 0`, exactly when it lies in
the central kernel `P.flip.corootKer` of the flipped pairing. For the root datum of a reductive
group these are the cocharacters of the connected centre, and the pairings `⟨x, z⟩` with them
record the central character of a weight `x`. Such a coweight pairs to zero with the whole root
span. The Weyl group moves every weight by an element of the root span, and so does the dot action
`w ⬝ x = w (x + ρ) - ρ`; hence neither changes the pairing of a weight with `z`: all the weights of
a dot orbit have the same central character.

## Main results

* `RootPairing.toLinearMap_apply_eq_zero_of_mem_rootSpan`: the root span pairs to zero with every
  coweight killed by the roots.
* `RootPairing.weylGroup.toLinearMap_smul_apply_of_mem_corootKer_flip`: the Weyl group preserves
  the pairing with such a coweight.
* `RootPairing.tmul_mem_corootKer_flip_baseChange`: extension of scalars keeps such coweights
  killed by every root.
* `TauCeti.dotAction_sub_mem_rootSpan`: the dot action moves a weight by an element of the root
  span.
* `TauCeti.toLinearMap_dotAction_apply_of_mem_corootKer_flip`: the dot action preserves the pairing
  with a coweight killed by every root.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Ch. VI, §1.
-/

public section

open TensorProduct

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} {z : N}

/-- **The root span pairs to zero with a coweight killed by every root.** -/
theorem toLinearMap_apply_eq_zero_of_mem_rootSpan (hz : z ∈ P.flip.corootKer) {y : M}
    (hy : y ∈ P.rootSpan R) : P.toLinearMap y z = 0 := by
  rw [corootKer_def, ← P.flip.corootSpan_dualAnnihilator_map_eq_iInf_ker_coroot'] at hz
  obtain ⟨φ, hφ, rfl⟩ := hz
  simpa using (Submodule.mem_dualAnnihilator φ).mp hφ y hy

/-- **The Weyl group preserves the pairing with a coweight killed by every root**: `x` and `w • x`
pair to the same value with it. -/
theorem weylGroup.toLinearMap_smul_apply_of_mem_corootKer_flip (hz : z ∈ P.flip.corootKer)
    (w : P.weylGroup) (x : M) : P.toLinearMap (w • x) z = P.toLinearMap x z := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  exact toLinearMap_apply_eq_zero_of_mem_rootSpan hz (weylGroup.smul_sub_mem_rootSpan w x)

/-- **Extension of scalars keeps a coweight killed by every root**: if every root kills `z`, every
root of `P.baseChange S` kills `a ⊗ z`. -/
theorem tmul_mem_corootKer_flip_baseChange (S : Type*) [CommRing S] [Algebra R S]
    [FaithfulSMul R S] [Module.Free R N] [Module.Finite R N] (hz : z ∈ P.flip.corootKer) (a : S) :
    a ⊗ₜ z ∈ (P.baseChange S).flip.corootKer := by
  refine mem_corootKer.mpr fun i ↦ ?_
  have h := mem_corootKer.mp hz i
  simp only [coroot', flip_toLinearMap, LinearMap.flip_flip, flip_coroot] at h ⊢
  rw [← root', baseChange_root'_tmul, root', h, map_zero, mul_zero]

end RootPairing

namespace TauCeti

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) [CharZero R] (b : P.Base) [Finite ι] [Invertible (2 : R)]

/-- **The dot action moves a weight by an element of the root span**: `w ⬝ x - x` is a combination
of roots. -/
theorem dotAction_sub_mem_rootSpan (w : P.weylGroup) (x : M) :
    dotAction P b w x - x ∈ P.rootSpan R := by
  rw [dotAction_def, sub_sub, add_comm (weylVector P b) x]
  exact RootPairing.weylGroup.smul_sub_mem_rootSpan w _

/-- **The dot action preserves the pairing with a coweight killed by every root**: `x` and `w ⬝ x`
pair to the same value with it. For the root datum of a reductive group and a cocharacter of its
centre, all the weights of a dot orbit have the same central character. -/
theorem toLinearMap_dotAction_apply_of_mem_corootKer_flip {z : N} (hz : z ∈ P.flip.corootKer)
    (w : P.weylGroup) (x : M) : P.toLinearMap (dotAction P b w x) z = P.toLinearMap x z := by
  rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  exact RootPairing.toLinearMap_apply_eq_zero_of_mem_rootSpan hz
    (dotAction_sub_mem_rootSpan P b w x)

end TauCeti
