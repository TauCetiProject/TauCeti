/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.RootOfUnity.Alcove.Basic
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.B.RankTwo.HighestRoot
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Rational.HighestRoot
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.HighestRoot

/-!
# The level-`ℓ` alcove in fundamental-weight coordinates

For the pinned simply connected root system of a Dynkin type, a weight is the vector `x` of its
values on the simple coroots, and `⟨x + ρ, β^∨⟩ = ∑ₖ (xₖ + 1) cₖ` for a coroot `β^∨ = ∑ₖ cₖ αₖ^∨`.
So the alcove `C_ℓ` is cut out of the vectors of natural numbers by one linear inequality, with the
coefficients of the coroot of the highest root `θ` if the lacing number divides `ℓ`, and of the
coroot of the highest short root `θ_s` otherwise.

## Main results

* `TauCeti.DynkinType.mem_levelAlcove_rationalBase_iff`: the alcove in coordinates, for every type.
* `TauCeti.DynkinType.levelAlcove_B_two_seven`, `ncard_levelAlcove_B_two_seven`: for `B₂` at
  `ℓ = 7`, which the lacing number `2` does not divide, `C_ℓ` is `2 a + b ≤ 3`, with `6` weights.
* `TauCeti.DynkinType.levelAlcove_F4_twentySix`: for `F₄` at `ℓ = 26 = 2 (4 + 9)`, the alcove is
  that of level `k = 4`, namely `2 x₀ + 3 x₁ + 2 x₂ + x₃ ≤ 4`.

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications
  15 (2006), §2.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates II and VIII.
-/

public section

namespace TauCeti.DynkinType

open _root_.Matrix

section General

variable (t : DynkinType) (ht : t.Valid) [Nonempty (Fin t.numRoots)]

/-- **The level-`ℓ` alcove in fundamental-weight coordinates**: for the pinned simply connected
root system of a valid Dynkin type, `C_ℓ` consists of the vectors `x` of natural numbers with
`m ∑ₖ (xₖ + 1) cₖ < ℓ` if the lacing number `m` divides `ℓ`, where `cₖ` are the coefficients of
the coroot of the highest root, and with `∑ₖ (xₖ + 1) cₖ < ℓ` otherwise, where `cₖ` are those of the
coroot of the highest short root. -/
theorem mem_levelAlcove_rationalBase_iff {ℓ : ℕ} {x : Fin t.rank → ℚ} :
    x ∈ (t.rationalBase ht).levelAlcove ℓ ↔ (∀ k, ∃ n : ℕ, x k = n) ∧
      if (t.rationalBase ht).lacingNumber ∣ (ℓ : ℤ) then
        ((t.rationalBase ht).lacingNumber : ℚ) * ∑ k, (x k + 1) *
          ((t.simplyConnectedRootDatum ht).coroot (t.rationalBase ht).highestRoot k : ℚ) < ℓ
      else ∑ k, (x k + 1) *
        ((t.simplyConnectedRootDatum ht).coroot (t.rationalBase ht).highestShortRoot k : ℚ) <
          ℓ := by
  rw [RootPairing.Base.mem_levelAlcove_iff, forall_mem_support_exists_natCast_coroot'_iff]
  simp only [weylVector_rationalRootSystem, coroot'_rationalRootSystem_apply, Pi.add_apply]

end General

/-! ### `B₂` at `ℓ = 7`

The rank of `B 2` reduces to `2`. The `change` steps below replace sums and quantifiers over
`Fin (B 2).rank` by those over `Fin 2`. -/

section B2

variable (ht : (B 2).Valid)

/-- **The alcove of `B₂` at `ℓ = 7`** in fundamental-weight coordinates, with the long simple root
first: the lacing number `2` does not divide `7` and `θ_s^∨ = 2 α₀^∨ + α₁^∨`, so the condition is
`2 (a + 1) + (b + 1) < 7`. -/
theorem levelAlcove_B_two_seven :
    ((B 2).rationalBase ht).levelAlcove 7 =
      {x : Fin 2 → ℚ | ∃ a b : ℕ, 2 * a + b ≤ 3 ∧ x = ![(a : ℚ), (b : ℚ)]} := by
  ext x
  rw [mem_levelAlcove_rationalBase_iff, lacingNumber_rationalBase_B_two,
    ite_eq_right (by decide), highestShortRoot_rationalBase_B_two, coroot_b2RootIndex]
  -- `Set.mem_ofPred_eq` does not rewrite the right side, where `x` has the index type
  -- `Fin (B 2).rank` and the set has `Fin 2`, so this step unfolds the membership too
  change ((∀ k : Fin 2, _) ∧ ∑ k : Fin 2, _ < _) ↔
    ∃ a b : ℕ, 2 * a + b ≤ 3 ∧ x = ![(a : ℚ), (b : ℚ)]
  rw [Fin.forall_fin_two, Fin.sum_univ_two]
  have h (a b : ℕ) : ((a : ℚ) + 1) * 2 + ((b : ℚ) + 1) * 1 < (7 : ℕ) ↔ 2 * a + b ≤ 3 := by
    rw [← Nat.lt_succ_iff, ← Nat.cast_lt (α := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨⟨⟨a, ha⟩, b, hb⟩, hx⟩
    refine ⟨a, b, (h a b).mp ?_, ?_⟩
    · simpa [ha, hb, b2Coroot] using hx
    · ext k; fin_cases k <;> simp [ha, hb]
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨⟨⟨a, by simp⟩, b, by simp⟩, by simpa [b2Coroot] using (h a b).mpr hab⟩

/-- **The alcove of `B₂` at `ℓ = 7` has `6` weights.** -/
@[simp]
theorem ncard_levelAlcove_B_two_seven :
    (((B 2).rationalBase ht).levelAlcove 7).ncard = 6 := by
  let f : ℕ × ℕ → Fin 2 → ℚ := fun p ↦ ![(p.1 : ℚ), (p.2 : ℚ)]
  have hf : Function.Injective f := (finTwoArrowEquiv ℚ).symm.injective.comp
    ((Nat.cast_injective (R := ℚ)).prodMap (Nat.cast_injective (R := ℚ)))
  have hS : ((B 2).rationalBase ht).levelAlcove 7 =
      f '' ((Finset.range 4 ×ˢ Finset.range 4).filter fun p ↦ 2 * p.1 + p.2 ≤ 3 : Finset _) := by
    rw [levelAlcove_B_two_seven]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_product, Finset.mem_range, Prod.exists, f]
    exact ⟨fun ⟨a, b, h, hx⟩ ↦ ⟨a, b, ⟨⟨by omega, by omega⟩, h⟩, hx.symm⟩,
      fun ⟨a, b, h, hx⟩ ↦ ⟨a, b, h.2, hx.symm⟩⟩
  rw [hS]
  refine (Set.ncard_image_of_injective _ hf).trans ?_
  rw [Set.ncard_coe_finset]
  decide

end B2

/-! ### `F₄` at `ℓ = 26`

Since `26 = 2 (4 + 9)`, the alcove is given by the inequality `⟨x, θ^∨⟩ ≤ 4`, and the coefficients
of `θ^∨` on the simple coroots are `2, 3, 2, 1`. The rank of `F4` reduces to `4`; the `change` step
below replaces the sum over `Fin F4.rank` by one over `Fin 4`. -/

section F4

variable (ht : F4.Valid)

/-- **The alcove of `F₄` at `ℓ = 26` is the one of level `k = 4`**: `26 = 2 (4 + 9)` for the lacing
number `2` and the dual Coxeter number `9`, and `θ^∨ = 2 α₀^∨ + 3 α₁^∨ + 2 α₂^∨ + α₃^∨`. -/
theorem levelAlcove_F4_twentySix :
    (F4.rationalBase ht).levelAlcove 26 = {x : Fin 4 → ℚ | (∀ k, ∃ n : ℕ, x k = n) ∧
      2 * x 0 + 3 * x 1 + 2 * x 2 + x 3 ≤ 4} := by
  refine ((F4.rationalBase ht).levelAlcove_eq_setOf_coroot'_highestRoot_le (k := 4)
    (by rw [lacingNumber_rationalBase_F4, dualCoxeterNumber_rationalBase_F4]; norm_num)).trans ?_
  ext x
  refine and_congr (forall_mem_support_exists_natCast_coroot'_iff F4 ht) ?_
  rw [highestRoot_rationalBase_F4, coroot'_rationalRootSystem_apply, simplyConnectedRootDatum_F4,
    f4SimplyConnectedRootDatum_coroot]
  have h23 : f4Coroot 23 = ![2, 3, 2, 1] := by decide
  change ∑ k : Fin 4, x k * (f4Coroot 23 k : ℚ) ≤ _ ↔ _
  rw [h23, Fin.sum_univ_four]
  simp [mul_comm]

end F4

end TauCeti.DynkinType
