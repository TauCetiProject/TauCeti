/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Triple.Free

/-!
# Freeness of relative homology along a filtration of a space

Let `X : ℤ → Set Y` be an increasing family of subsets of a topological space `Y`, and let `V` be
a module over a principal ideal ring `k` without zero divisors, such as `ℤ` (in any universe). For
`a ≤ b`, the relative homology `Hₙ(X b, X a; V)` is free as soon as every step
`(X (q + 1), X q)`, `a ≤ q < b`, has free homology in degree `n` and vanishing homology in degree
`n + 1` (`Monotone.free_singularHomology_ofInclusion_of_forall_mem_Ico`). No rank needs to be
finite.

This is the integral counterpart of the vanishing and finiteness statements along a filtration,
`Monotone.isZero_singularHomology_ofInclusion_of_forall_mem_Ico` and
`Monotone.finite_singularHomology_ofInclusion_of_forall_mem_Ico`. Induction on `b` adds one step at
a time through the long exact sequence of the triple `(X (q + 1), X q, X a)`
(`TauCeti.TopTriple.free_singularHomology_totalPair`).

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 2.1, the long exact sequence of a triple.
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  Section 5.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w

namespace Monotone

open TauCeti

variable {Y : TopCat.{w}} {X : ℤ → Set Y} (hX : Monotone X) {k : Type*} [Ring k]
  [NoZeroDivisors k] [IsPrincipalIdealRing k] (V : ModuleCat.{w} k)

/-- **Freeness along a filtration.** Over a principal ideal ring without zero divisors (in any
universe, including `ℤ`), if every step `(X (q + 1), X q)`, `a ≤ q < b`, has free relative homology
in degree `n` and vanishing relative homology in degree `n + 1`, then `Hₙ(X b, X a)` is free, with
no finiteness assumption on any rank. -/
theorem free_singularHomology_ofInclusion_of_forall_mem_Ico {a b : ℤ} (hab : a ≤ b) (n : ℕ)
    (hfree : ∀ q ∈ Finset.Ico a b, Module.Free k
      ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V n : ModuleCat k))
    (hzero : ∀ q ∈ Finset.Ico a b,
      IsZero ((TopPair.ofInclusion (hX (lt_add_one q).le)).singularHomology V (n + 1))) :
    Module.Free k ((TopPair.ofInclusion (hX hab)).singularHomology V n : ModuleCat k) := by
  induction b, hab using Int.leInduction with
  | base =>
    have := ModuleCat.isZero_iff_subsingleton.1
      (TopPair.isZero_singularHomology_ofInclusion_self V (X a) n)
    infer_instance
  | succ b hab ih =>
    -- Add the step `(X (b + 1), X b)` through the triple `(X (b + 1), X b, X a)`.
    let T := TopTriple.ofInclusions (hX hab) (hX (lt_add_one b).le)
    have hb : b ∈ Finset.Ico a (b + 1) := Finset.mem_Ico.2 ⟨hab, lt_add_one b⟩
    have : Module.Free k ((TopTriple.innerPair.obj T).singularHomology V n : ModuleCat k) :=
      ih (fun q hq ↦ hfree q (Finset.Ico_subset_Ico_right (lt_add_one b).le hq))
        fun q hq ↦ hzero q (Finset.Ico_subset_Ico_right (lt_add_one b).le hq)
    have : Module.Free k ((TopTriple.outerPair.obj T).singularHomology V n : ModuleCat k) :=
      hfree b hb
    exact T.free_singularHomology_totalPair V n (hzero b hb)

end Monotone
