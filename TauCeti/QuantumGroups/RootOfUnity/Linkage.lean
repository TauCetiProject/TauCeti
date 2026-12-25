/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Linkage
public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic

/-!
# Strong linkage at a root of unity

Let `P` be a finite, reduced, crystallographic root pairing over a field `K` of characteristic zero
with a relation `≤`, with a base `b`, a symmetrizer `d` and a level `ℓ > 0`, and put
`ℓ_β = ℓ / gcd(ℓ, d_β)` (`TauCeti.rootLevel`). Strong linkage at level `ℓ` is the relation
`RootPairing.Base.StronglyLinked` for the levels `ℓ_β`. This file relates it to the level-`ℓ` affine
Weyl group `W_ℓ = (P.levelPairing hd ℓ).affineWeylGroup` and its dot action
`f ⬝ x = f (x + ρ) - ρ`: the steps from `x` are the generators `s_{β,n}` of `W_ℓ` with `β > 0` and
`n ℓ_β ≤ ⟨x + ρ, β^∨⟩`, so strongly linked weights lie in one dot orbit of `W_ℓ`.

The results of this file assume nothing on the relation `≤` of `K`. If `K` is an ordered field, each
step lowers the weight or fixes it, and strong linkage is a partial order
(`RootPairing.Base.StronglyLinked.rootConeLE`, `RootPairing.Base.StronglyLinked.antisymm`).

## Main results

* `RootPairing.Base.linkageStep_rootLevel_iff`: the steps in terms of the dot action.
* `RootPairing.Base.StronglyLinked.exists_eq_dotAction`: **strongly linked weights lie in one dot
  orbit of `W_ℓ`.**

If `K` is an Archimedean linearly ordered field, the theorem
`RootPairing.Base.StronglyLinked.of_eq_smul`, on the conjugates of a reflected weight, applies to
the levels `ℓ_β`: they are constant on the orbits of the Weyl group by
`RootPairing.IsSymmetrizer.rootLevel_reflectionPerm`.

## References

* H. H. Andersen, *The strong linkage principle for quantum groups at roots of 1*, J. Algebra 260
  (2003), §3.
* J. C. Jantzen, *Representations of algebraic groups*, Part II, 6.1–6.9.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [LE K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] [Finite ι]
  {P : RootPairing ι K M N} [P.IsCrystallographic] {b : P.Base} {d : ι → ℕ} {ℓ : ℕ} {ρ x y : M}

section DotAction

variable [P.IsReduced] (hd : P.IsSymmetrizer d) [NeZero ℓ]

/-- A step of strong linkage at level `ℓ` is the dot action of a generator `s_{β,n}` of `W_ℓ` with
`β > 0` and `n ℓ_β ≤ ⟨x + ρ, β^∨⟩`. -/
theorem linkageStep_rootLevel_iff :
    b.LinkageStep (rootLevel d ℓ) ρ x y ↔ ∃ i, b.IsPos i ∧ ∃ n : ℤ,
      (n : K) * rootLevel d ℓ i ≤ P.coroot' i (x + ρ) ∧
        y = AffineEquiv.dotAction ρ ((P.levelPairing hd ℓ).affineCoreflection i n) x := by
  simp only [linkageStep_iff, dotAction_affineCoreflection_levelPairing]

/-- **Strongly linked weights lie in one dot orbit of `W_ℓ`.** -/
theorem StronglyLinked.exists_eq_dotAction (h : b.StronglyLinked (rootLevel d ℓ) ρ y x) :
    ∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup, y = AffineEquiv.dotAction ρ f x := by
  refine h.induction_on ⟨1, one_mem _, by simp⟩ fun y z _ hyz ⟨f, hf, hy⟩ ↦ ?_
  obtain ⟨i, -, n, -, hz⟩ := (linkageStep_rootLevel_iff hd).mp hyz
  refine ⟨(P.levelPairing hd ℓ).affineCoreflection i n * f,
    mul_mem ((P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup i n) hf, ?_⟩
  rw [hz, hy, map_mul, AffineEquiv.coe_mul, Function.comp_apply]

end DotAction

end RootPairing.Base
