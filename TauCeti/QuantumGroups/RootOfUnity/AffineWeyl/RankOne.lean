/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.RankOne

/-!
# The level-`ℓ` affine Weyl group in semisimple rank one

This file computes the orbits of the dot action of the level-`ℓ` affine Weyl group in semisimple
rank one, from the orbits of the affine Weyl group in
`TauCeti/LinearAlgebra/RootSystem/Weyl/Affine/RankOne.lean`.

Let `P` be a finite, reduced, crystallographic root pairing over a field of characteristic zero
whose base has a single simple root `α`, with Weyl vector `ρ`, a symmetrizer `d` and a level
`ℓ > 0`. The dot orbit of a weight `x` under the level-`ℓ` affine Weyl group is

`W_ℓ ⬝ x = {x + m ℓ_α α} ∪ {x - (⟨x, α^∨⟩ + 1) α + m ℓ_α α}`, for `m` an integer.

For `SL₂` with `d = 1`, where a weight is the integer `n = ⟨x, α^∨⟩`, `α` is the weight `2` and
`ℓ_α = ℓ`, this is `W_ℓ ⬝ n = {n + 2ℓm} ∪ {-n - 2 + 2ℓm}`
(the second result below). That form needs a weight to be determined by its value on `α^∨`. It fails
for `GL₂`, where `n` and `n'` do not see the determinant; the first form still holds.

## Main results

In the namespace `RootPairing.Base`:

* `exists_mem_affineWeylGroup_levelPairing_dotAction_eq_iff_of_support_eq_singleton`:
  the dot orbits of `W_ℓ`.
* `exists_mem_affineWeylGroup_levelPairing_dotAction_eq_iff_intCast_of_support_eq_singleton`:
  the same by values on `α^∨`, when no nonzero weight is killed by `α^∨`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
-/

public section

open TauCeti

namespace RootPairing.Base

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N} [P.IsCrystallographic]
  [P.IsReduced] [Invertible (2 : K)] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
  {b : P.Base}

/-- **The dot orbits of `W_ℓ` in semisimple rank one**: let `P` be a finite, reduced,
crystallographic root pairing over a field of characteristic zero, whose base has a single simple
root `αᵢ`, and let `ℓ > 0`. Then `y` is in the dot orbit of `x` under the level-`ℓ` affine Weyl
group exactly when `y = x + m ℓ_i αᵢ` or `y = x - (⟨x, αᵢ^∨⟩ + 1) αᵢ + m ℓ_i αᵢ` for an
integer `m`. -/
theorem exists_mem_affineWeylGroup_levelPairing_dotAction_eq_iff_of_support_eq_singleton {i : ι}
    (h : b.support = {i}) {x y : M} :
    (∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
        AffineEquiv.dotAction (weylVector P b) f x = y) ↔
      ∃ m : ℤ, y = x + (m * rootLevel d ℓ i : K) • P.root i ∨
        y = x - (P.coroot' i x + 1) • P.root i + (m * rootLevel d ℓ i : K) • P.root i := by
  have hi : i ∈ b.support := h ▸ Finset.mem_singleton_self i
  have hs : (b.levelPairing hd ℓ).support = {i} := by rw [levelPairing_support, h]
  simp only [AffineEquiv.dotAction_apply, sub_eq_iff_eq_add]
  rw [exists_mem_affineWeylGroup_apply_eq_iff_of_support_eq_singleton hs]
  refine exists_congr fun m ↦ or_congr ?_ ?_
  · rw [levelPairing_coroot, smul_smul, add_right_comm, add_left_inj]
  · rw [← affineCoreflection_apply, affineCoreflection_levelPairing, coroot'_add_weylVector P b hi]
    constructor <;> intro e <;> linear_combination (norm := module) e

/-- **The dot orbits of `W_ℓ` for `SL₂`**: let `P` be a finite, reduced, crystallographic root
pairing over a field of characteristic zero, whose base has a single simple root `αᵢ` and in which
only `0` is killed by every coroot, and let `ℓ > 0`. If `x` and `y` are the weights with values
`n` and `n'` on `αᵢ^∨`, then `y` is in the dot orbit of `x` under the level-`ℓ` affine Weyl group
exactly when `n' = n + 2 ℓ_i m` or `n' = -n - 2 + 2 ℓ_i m` for an integer `m`. -/
theorem exists_mem_affineWeylGroup_levelPairing_dotAction_eq_iff_intCast_of_support_eq_singleton
    {i : ι} (h : b.support = {i}) (hP : P.corootKer = ⊥) {x y : M} {n n' : ℤ}
    (hx : P.coroot' i x = n) (hy : P.coroot' i y = n') :
    (∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
        AffineEquiv.dotAction (weylVector P b) f x = y) ↔
      ∃ m : ℤ, n' = n + 2 * rootLevel d ℓ i * m ∨ n' = -n - 2 + 2 * rootLevel d ℓ i * m := by
  have h2 : P.coroot' i (P.root i) = 2 := by rw [root_coroot'_eq_pairing, pairing_same]
  -- a weight is determined by its value on `αᵢ^∨`
  have hinj (u v : M) : u = v ↔ P.coroot' i u = P.coroot' i v := by
    refine ⟨fun h ↦ h ▸ rfl, fun huv ↦ sub_eq_zero.mp ?_⟩
    rw [← Submodule.mem_bot K, ← hP, ← b.iInf_ker_coroot'_support_eq_corootKer]
    simp only [h, Finset.mem_singleton, iInf_iInf_eq_left, LinearMap.mem_ker, map_sub,
      huv, sub_self]
  rw [exists_mem_affineWeylGroup_levelPairing_dotAction_eq_iff_of_support_eq_singleton hd h]
  refine exists_congr fun m ↦ or_congr ?_ ?_
  · rw [hinj, map_add, map_smul, h2, hx, hy, smul_eq_mul, ← Int.cast_inj (α := K)]
    push_cast
    constructor <;> intro e <;> linear_combination e
  · rw [hinj, map_add, map_sub, map_smul, map_smul, h2, hx, hy, smul_eq_mul, smul_eq_mul,
      ← Int.cast_inj (α := K)]
    push_cast
    constructor <;> intro e <;> linear_combination e

end RootPairing.Base
