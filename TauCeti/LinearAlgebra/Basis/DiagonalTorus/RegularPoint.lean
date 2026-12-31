/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.DiagonalTorus.Basic
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.Data.Matrix.DotProduct

/-!
# Regular points of a split torus

A point of a split torus is *regular* for a family of weights if no weight of the family takes the
value `1` at it. For the roots of a reductive group these are the regular elements of the torus.
This file shows that every point can be moved to a regular one by a point whose coordinates lie in a
given infinite group of units, for finitely many nonzero weights over an integral domain. For
example, over the fraction field of a local ring the units of the ring suffice, if there are
infinitely many.

## Main results

* `TauCeti.exists_forall_torusCharacter_mul_ne_one`: a point can be multiplied by units off the
  kernels of finitely many nonzero weights.
-/

public section

open Matrix

namespace TauCeti

/-- **Avoiding the kernels of finitely many weights.** Let `φ` be an injective homomorphism from an
infinite group to the units of an integral domain. Every point of a split torus can be multiplied by
a point with coordinates in the image of `φ` such that none of finitely many given nonzero weights
takes the value `1`. -/
theorem exists_forall_torusCharacter_mul_ne_one {G K ι κ : Type*} [Group G] [Infinite G]
    [CommRing K] [IsDomain K] [Fintype κ] [Finite ι] {φ : G →* Kˣ} (hφ : Function.Injective φ)
    {μ : ι → κ → ℤ} (hμ : ∀ i, μ i ≠ 0) (s : κ → Kˣ) :
    ∃ r : κ → G, ∀ i, torusCharacter (s * fun j ↦ φ (r j)) (μ i) ≠ 1 := by
  classical
  have := Fintype.ofFinite ι
  -- an integral cocharacter that is nonzero on every weight
  obtain ⟨h, hh⟩ := (Finset.univ.image μ).exists_forall_dotProduct_ne_zero (by simpa using hμ)
  have hfin (n : ℤ) (hn : n ≠ 0) (c : Kˣ) : {v : G | φ v ^ n = c}.Finite := by
    have hpow (k : ℕ) (hk : 0 < k) (c : Kˣ) : {v : G | φ v ^ k = c}.Finite :=
      (((Set.finite_singleton (c : K)).preimage_pow hk).preimage
        (Units.val_injective.comp hφ).injOn).subset fun v hv ↦ by
          simpa using congrArg Units.val hv
    obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa only [zpow_natCast] using hpow k (by lia) c
    · simpa only [zpow_neg, zpow_natCast, inv_eq_iff_eq_inv] using hpow k (by lia) c⁻¹
  obtain ⟨v, hv⟩ := (Set.finite_iUnion fun i ↦ hfin _ (hh (μ i) (by simp))
    (torusCharacter s (μ i))⁻¹).infinite_compl.nonempty
  refine ⟨fun j ↦ v ^ h j, fun i hi ↦ hv (Set.mem_iUnion.mpr ⟨i, ?_⟩)⟩
  simp only [map_zpow] at hi
  rwa [torusCharacter_mul, torusCharacter_zpow, ← dotProduct, mul_comm,
    mul_eq_one_iff_eq_inv] at hi

end TauCeti
