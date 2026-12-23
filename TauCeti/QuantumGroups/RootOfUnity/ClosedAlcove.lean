/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.AffineWeyl.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.DominanceMinimal

/-!
# Points of the closed fundamental alcove of `W_ℓ` are minimal in their orbits

Let `P` be a finite reduced crystallographic root pairing with a base `b`, let `d` be a symmetrizer
and let `W_ℓ` be the level-`ℓ` affine Weyl group. Write `ℓ_β = ℓ / gcd(ℓ, d_β)`. Let `x`
be a point of the closed fundamental alcove of `W_ℓ`, that is, `0 ≤ ⟨x, β^∨⟩ ≤ ℓ_β` for every
positive root `β`. Then no other dominant point of the orbit `W_ℓ x` is below `x` in the order by
the cone of the simple roots.

No shift by `ρ` is built in: `W_ℓ` acts here by its linear and translation action, not by the dot
action. A weight `λ` is in the closed alcove for the dot action when `x = λ + ρ` is a point as
above. If in addition `λ` is dominant and integral, so that there is a Weyl module `Δ(λ)`, the
theorem for `x = λ + ρ` is the reason why `Δ(λ)` is simple, by the linkage principle at a root of
unity.

## Main results

* `RootPairing.Base.eq_of_mem_affineWeylGroup_levelPairing_of_rootConeLE`.

## References

* H. H. Andersen, *The strong linkage principle for quantum groups at roots of 1*, J. Algebra 260
  (2003), 2–15.
-/

public section

open Set TauCeti

namespace RootPairing.Base

variable {ι K M N : Type*} [Finite ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {P : RootPairing ι K M N}
  [P.IsCrystallographic] [P.IsReduced] {d : ι → ℕ} {ℓ : ℕ} [NeZero ℓ]

/-- **A point `x` of the closed fundamental alcove of `W_ℓ` is minimal among the dominant points of
its orbit under `W_ℓ`**: if `0 ≤ ⟨x, β^∨⟩ ≤ ℓ_β` for every positive root `β`, and `f ∈ W_ℓ` is such
that `f x` is dominant and at most `x`, then `f x = x`. For a weight `λ` and the dot action, apply
this to `x = λ + ρ`. -/
theorem eq_of_mem_affineWeylGroup_levelPairing_of_rootConeLE (b : P.Base)
    (hd : P.IsSymmetrizer d) {f : M ≃ᵃ[K] M} (hf : f ∈ (P.levelPairing hd ℓ).affineWeylGroup)
    {x : M} (hx : x ∈ dominantChamber P b)
    (hxℓ : ∀ j, b.IsPos j → P.coroot' j x ≤ rootLevel d ℓ j)
    (hfx : f x ∈ dominantChamber P b) (hle : P.rootConeLE b (f x) x) : f x = x := by
  have := Fintype.ofFinite ι
  have hpos (i : ι) : (0 : K) < rootLevel d ℓ i := by exact_mod_cast rootLevel_pos i
  have hbound {i : ι} (hi : b.IsPos i) : |P.coroot' i x| ≤ rootLevel d ℓ i := by
    have h0 := coroot'_nonneg_of_mem_posRoots P b hx ((mem_posRoots P b i).mpr hi)
    exact abs_le.mpr ⟨by linarith [hpos i], hxℓ i hi⟩
  refine (b.levelPairing hd ℓ).eq_of_mem_affineWeylGroup_of_sub_mem_hull hf
    (fun i ↦ ?_) (fun i hi ↦ ?_) ?_
  · rw [root'_levelPairing, abs_mul, abs_inv, abs_of_pos (hpos i), inv_mul_le_one₀ (hpos i)]
    rcases IsPos.or_neg b i with hi | hi
    · exact hbound hi
    · let := P.indexNeg
      have h := hbound hi
      rw [P.indexNeg_neg, P.coroot'_reflectionPerm_self, LinearMap.neg_apply, abs_neg,
        hd.rootLevel_reflectionPerm] at h
      exact h
  · rw [root'_levelPairing]
    exact mul_nonneg (inv_nonneg.mpr (hpos i).le)
      ((mem_dominantChamber P b (f x)).mp hfx i (by simpa using hi))
  · -- The simple coroots of the level pairing are positive multiples of the simple roots.
    rw [rootConeLE_iff_sub_mem_hull] at hle
    refine Submodule.span_le.mpr ?_ hle
    rintro _ ⟨i, hi, rfl⟩
    have h := PointedCone.smul_mem (PointedCone.hull K ((P.levelPairing hd ℓ).coroot ''
      ((b.levelPairing hd ℓ).support : Set ι))) (inv_nonneg.mpr (hpos i).le)
      (Submodule.subset_span ⟨i, by simpa using hi, rfl⟩)
    rwa [levelPairing_coroot, inv_smul_smul₀ (hpos i).ne'] at h

end RootPairing.Base
