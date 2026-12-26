/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Stabilizer

/-!
# Weights reached from a wall of the level-`ℓ` affine Weyl group

Let `P` be a finite, reduced, crystallographic root pairing over a linearly ordered field, with
Weyl group `W`, a symmetrizer `d` and a level `ℓ > 0`, and put `ℓ_β = ℓ / gcd(ℓ, d_β)`
(`TauCeti.rootLevel`). The walls of the level-`ℓ` affine Weyl group `W_ℓ` are the hyperplanes
`⟨x, β^∨⟩ = n ℓ_β`, and `W_ℓ` acts on the weights by the dot action `f ⬝ x = f (x + ρ) - ρ`.

Let `x + ρ` lie on no wall, and let `μ + ρ` lie in the closure of the alcove of `x + ρ`, on exactly
one wall. The translation of modules from the orbit of `μ` to the orbit of `x` is the tensor product
with a module that has `x - μ` as an extremal weight, followed by the projection to the orbit of
`x`. The weights `μ + w (x - μ)`, for `w ∈ W`, which lie in the orbit of `x` are `x` and its image
under the reflection in the wall of `μ`
(`RootPairing.exists_dotAction_eq_add_smul_sub_iff`). The vector `ρ` is arbitrary here, and `P` need
not be irreducible.

## References

* H. H. Andersen, *Tensor products of quantized tilting modules*, Comm. Math. Phys. 149 (1992), §5.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 7.
-/

public section

open Set TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] [Finite ι] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
include hd

/-- **Translation off a single wall, on weights.** Let `P` be a finite, reduced, crystallographic
root pairing over a linearly ordered field, with a symmetrizer `d` and a level `ℓ > 0`. Let `x + ρ`
lie on no wall `⟨·, βᵢ^∨⟩ = m ℓ_i`, and suppose that no wall separates `μ + ρ` from `x + ρ`. If
`μ + ρ` lies on the wall `⟨·, βⱼ^∨⟩ = n ℓ_j`, and on the walls of no roots other than `±βⱼ`, then
`μ + w (x - μ)`, for `w` in the Weyl group, lies in the dot orbit of `x` under the level-`ℓ` affine
Weyl group exactly when it is `x` or `s ⬝ x = x - (⟨x + ρ, βⱼ^∨⟩ - n ℓ_j) βⱼ`, for the reflection
`s` in that wall. Every root of the level-`ℓ` pairing is assumed to be bounded below by an integer
at `x + ρ`. This holds over an archimedean field, and for `x + ρ` integral on every coroot
(`RootPairing.exists_intCast_lt_root'_levelPairing`). -/
theorem exists_dotAction_eq_add_smul_sub_iff {ρ x μ : M}
    (hx : ∀ i, ∃ m : ℤ, (m : K) < (P.levelPairing hd ℓ).root' i (x + ρ))
    (hreg : ∀ i (m : ℤ), P.coroot' i (x + ρ) ≠ m * rootLevel d ℓ i)
    (hμ : ∀ i (m : ℤ), m * rootLevel d ℓ i < P.coroot' i (x + ρ) →
      m * rootLevel d ℓ i ≤ P.coroot' i (μ + ρ))
    {j : ι} {n : ℤ} (hn : P.coroot' j (μ + ρ) = n * rootLevel d ℓ j)
    (hj : ∀ i (m : ℤ), P.coroot' i (μ + ρ) = m * rootLevel d ℓ i →
      i = j ∨ i = P.reflectionPerm j j)
    (w : P.weylGroup) :
    (∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup,
        AffineEquiv.dotAction ρ f x = μ + w • (x - μ)) ↔
      μ + w • (x - μ) = x ∨
        μ + w • (x - μ) = x - (P.coroot' j (x + ρ) - n * rootLevel d ℓ j) • P.root j := by
  have hl (i : ι) : (0 : K) < rootLevel d ℓ i := Nat.cast_pos.mpr (rootLevel_pos i)
  have hsep : (P.levelPairing hd ℓ).separatingAffineRoots (x + ρ) (μ + ρ) = ∅ := by
    refine eq_empty_of_forall_notMem fun ⟨i, m⟩ him ↦ ?_
    obtain ⟨h1, h2⟩ := (mem_separatingAffineRoots _).mp him
    rw [root'_levelPairing_eq_div] at h1 h2
    exact (hμ i m ((lt_div_iff₀ (hl i)).mp h1)).not_gt ((div_lt_iff₀ (hl i)).mp h2)
  have hw : Equiv.weightHom P w ∈ Subgroup.closure (range (P.levelPairing hd ℓ).coreflection) := by
    rw [funext (P.coreflection_levelPairing hd ℓ), ← range_weylGroup_weightHom]
    exact ⟨w, rfl⟩
  have key := (P.levelPairing hd ℓ).exists_mem_affineWeylGroup_apply_eq_add_iff hx
    (fun i m ↦ (P.root'_levelPairing_eq_intCast_iff hd ℓ).not.mpr (hreg i m)) hsep
    ((P.root'_levelPairing_eq_intCast_iff hd ℓ).mpr hn)
    (fun i m h ↦ by
      rw [levelPairing_reflectionPerm]
      exact hj i m ((P.root'_levelPairing_eq_intCast_iff hd ℓ).mp h)) hw
  -- translate from the affine action at `x + ρ` to the dot action at `x`
  have hadd (v : M) : μ + ρ + v = μ + v + ρ := add_right_comm μ ρ v
  rw [add_sub_add_right_eq_sub] at key
  simp only [Equiv.weightHom_apply_eq_smul, ← Subgroup.smul_def, hadd,
    affineCoreflection_levelPairing, add_sub_right_comm x ρ, add_left_inj] at key
  simpa only [AffineEquiv.dotAction_apply, sub_eq_iff_eq_add] using key

end RootPairing
