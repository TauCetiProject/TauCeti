/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Stabilizer
import TauCeti.LinearAlgebra.RootSystem.Weyl.CorootForm

/-!
# Weights reached from a wall of the level-`ℓ` affine Weyl group

Let `P` be a finite, reduced, crystallographic root pairing over a linearly ordered field, with
Weyl group `W`, a symmetrizer `d` and a level `ℓ > 0`, and put `ℓ_β = ℓ / gcd(ℓ, d_β)`
(`TauCeti.rootLevel`). The walls of the level-`ℓ` affine Weyl group `W_ℓ` are the hyperplanes
`⟨x, β^∨⟩ = n ℓ_β`, and `W_ℓ` acts on the weights by the dot action `f ⬝ x = f (x + ρ) - ρ`.

Let `x + ρ` lie on no wall, and let `μ + ρ` lie in the closure of the alcove of `x + ρ`, on exactly
one wall. Assume that every root of the level-`ℓ` pairing is bounded below by an integer at `x + ρ`.
This always holds over an archimedean field, and for `x + ρ` integral on every coroot. The vector
`ρ` is arbitrary here, and `P` need not be irreducible.

The translation of modules from the orbit of `μ` to the orbit of `x` is the tensor product with the
Weyl module whose highest weight is conjugate to `x - μ`, followed by the projection to the orbit of
`x`. The weights `v` of this Weyl module lie in the convex hull of the Weyl group orbit of `x - μ`,
so their norm is at most that of `x - μ`, for the canonical form of the level-`ℓ` pairing.

## Main results

* `RootPairing.exists_mem_affineWeylGroup_levelPairing_dotAction_eq_add_iff`: for `v` of norm at
  most that of `x - μ`, the weight `μ + v` lies in the orbit of `x` exactly when it is `x` or its
  image under the reflection in the wall of `μ`.
* `RootPairing.exists_mem_affineWeylGroup_levelPairing_dotAction_eq_add_smul_sub_iff`: the case
  `v = w (x - μ)` for `w ∈ W`.

## References

* H. H. Andersen, *Tensor products of quantized tilting modules*, Comm. Math. Phys. 149 (1992), §5.
* J. C. Jantzen, *Representations of Algebraic Groups*, Part II, Chapter 7.
-/

public section

open Set TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M]
  [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N} [P.IsCrystallographic]
  [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) {ℓ : ℕ} [NeZero ℓ]
include hd

/-- **Translation off a single wall, on weights.** Let `P` be a finite, reduced, crystallographic
root pairing over a linearly ordered field, with a symmetrizer `d` and a level `ℓ > 0`. Let `x + ρ`
lie on no wall `⟨·, βᵢ^∨⟩ = m ℓ_i`, and suppose that no wall separates `μ + ρ` from `x + ρ`. Suppose
that `μ + ρ` lies on the wall `⟨·, βⱼ^∨⟩ = n ℓ_j`, and on the walls of no roots other than `±βⱼ`.
Let `v` be a vector whose norm for the canonical form of the level-`ℓ` pairing is at most that of
`x - μ`. Then `μ + v` lies in the dot orbit of `x` under the level-`ℓ` affine Weyl group exactly
when it is `x` or `s ⬝ x = x - (⟨x + ρ, βⱼ^∨⟩ - n ℓ_j) βⱼ`, for the reflection `s` in that wall. Every
root of the level-`ℓ` pairing is assumed to be bounded below by an integer at `x + ρ`. This holds
over an archimedean field, and for `x + ρ` integral on every coroot
(`RootPairing.exists_intCast_lt_root'_levelPairing`). -/
theorem exists_mem_affineWeylGroup_levelPairing_dotAction_eq_add_iff [Fintype ι] {ρ x μ : M}
    (hx : ∀ i, ∃ m : ℤ, (m : K) < (P.levelPairing hd ℓ).root' i (x + ρ))
    (hreg : ∀ i (m : ℤ), P.coroot' i (x + ρ) ≠ m * rootLevel d ℓ i)
    (hμ : ∀ i (m : ℤ), m * rootLevel d ℓ i < P.coroot' i (x + ρ) →
      m * rootLevel d ℓ i ≤ P.coroot' i (μ + ρ))
    {j : ι} {n : ℤ} (hn : P.coroot' j (μ + ρ) = n * rootLevel d ℓ j)
    (hj : ∀ i (m : ℤ), P.coroot' i (μ + ρ) = m * rootLevel d ℓ i →
      i = j ∨ i = P.reflectionPerm j j)
    {v : M} (hv : (P.levelPairing hd ℓ).CorootForm v v ≤
      (P.levelPairing hd ℓ).CorootForm (x - μ) (x - μ)) :
    (∃ f ∈ (P.levelPairing hd ℓ).affineWeylGroup, AffineEquiv.dotAction ρ f x = μ + v) ↔
      μ + v = x ∨ μ + v = x - (P.coroot' j (x + ρ) - n * rootLevel d ℓ j) • P.root j := by
  have hl (i : ι) : (0 : K) < rootLevel d ℓ i := Nat.cast_pos.mpr (rootLevel_pos i)
  have hsep : (P.levelPairing hd ℓ).separatingAffineRoots (x + ρ) (μ + ρ) = ∅ := by
    refine eq_empty_of_forall_notMem fun ⟨i, m⟩ him ↦ ?_
    obtain ⟨h1, h2⟩ := (mem_separatingAffineRoots _).mp him
    rw [root'_levelPairing_eq_div] at h1 h2
    exact (hμ i m ((lt_div_iff₀ (hl i)).mp h1)).not_gt ((div_lt_iff₀ (hl i)).mp h2)
  have key := (P.levelPairing hd ℓ).exists_mem_affineWeylGroup_apply_eq_add_iff hx
    (fun i m ↦ (P.root'_levelPairing_eq_intCast_iff hd ℓ).not.mpr (hreg i m)) hsep
    ((P.root'_levelPairing_eq_intCast_iff hd ℓ).mpr hn)
    (fun i m h ↦ by
      rw [levelPairing_reflectionPerm]
      exact hj i m ((P.root'_levelPairing_eq_intCast_iff hd ℓ).mp h))
    (v := v) (by rwa [add_sub_add_right_eq_sub])
  -- translate from the affine action at `x + ρ` to the dot action at `x`
  simp only [add_right_comm μ ρ v, affineCoreflection_levelPairing, add_sub_right_comm x ρ,
    add_left_inj] at key
  simpa only [AffineEquiv.dotAction_apply, sub_eq_iff_eq_add] using key

/-- **Translation off a single wall, on extremal weights**: the case `v = w (x - μ)` of
`RootPairing.exists_mem_affineWeylGroup_levelPairing_dotAction_eq_add_iff`, under the same
hypotheses on `P`, `d`, `ℓ`, `x` and `μ`, for `w` in the Weyl group. The weight `μ + w (x - μ)` lies
in the dot orbit of `x` under the level-`ℓ` affine Weyl group exactly when it is `x` or its image
under the reflection in the wall `⟨·, βⱼ^∨⟩ = n ℓ_j`. -/
theorem exists_mem_affineWeylGroup_levelPairing_dotAction_eq_add_smul_sub_iff [Finite ι]
    {ρ x μ : M}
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
  have := Fintype.ofFinite ι
  have hw : Equiv.weightHom P w ∈ Subgroup.closure (range (P.levelPairing hd ℓ).coreflection) := by
    rw [funext (P.coreflection_levelPairing hd ℓ), ← range_weylGroup_weightHom]
    exact ⟨w, rfl⟩
  refine exists_mem_affineWeylGroup_levelPairing_dotAction_eq_add_iff hd hx hreg hμ hn hj ?_
  have h := (P.levelPairing hd ℓ).corootForm_apply_apply_of_mem_closure_range_coreflection hw
    (x - μ) (x - μ)
  rw [Equiv.weightHom_apply_eq_smul, ← Subgroup.smul_def] at h
  exact h.le

end RootPairing
