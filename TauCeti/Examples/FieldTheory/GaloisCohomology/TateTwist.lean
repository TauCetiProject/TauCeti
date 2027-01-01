/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.GaloisCohomology.MuTwo.Basic
public import TauCeti.FieldTheory.GaloisCohomology.TateTwist.Basic

/-!
# Checks for the finite Tate twists

These checks run the results of `TauCeti.FieldTheory.GaloisCohomology.TateTwist.Basic` in small
cases.

* For `n = 5`, replacing the primitive root `ζ` by `ζ ^ 2` multiplies the basis vector of `ℤ/5(j)`
  by `2`, `4`, `3` in the weights `j = 1`, `2`, `-1`. The factors `2` and `3` are inverse to each
  other modulo `5`, so the new basis vectors in weights `-1` and `1` still pair to `1`.
* For `n = 2` the primitive-root trivialization of `μ₂` is the canonical dictionary
  `TauCeti.mu2EquivZMod2`, whatever the root.
* The hypothesis `ζ ∈ K` is not needed for `ℤ/n(j)` to be a trivial Galois module in a given weight:
  `ℤ/3(2)` is trivial over every field, although `ℤ/3(1) = μ₃` is not trivial over `ℚ`.
-/

public section

namespace TauCeti.TateTwistChecks

open tensorZPow

variable {K : Type*} [Field K]

section Five

variable {ζ : K} (hζ : IsPrimitiveRoot ζ 5) (hζ2 : IsPrimitiveRoot (ζ ^ 2) 5)

/-- For `n = 5`, the basis vector of `ζ ^ 2` in weight `1` is `2` times that of `ζ`. -/
theorem five_weight_one : hζ2.tateTwistTrivialization 1 1 = hζ.tateTwistTrivialization 1 2 :=
  (hζ.tateTwistTrivialization_pow_apply hζ2 (u := ⟨2, 3, by decide, by decide⟩) (by decide)
    1 1).trans (congrArg _ (by decide))

/-- For `n = 5`, the basis vector of `ζ ^ 2` in weight `2` is `4` times that of `ζ`. -/
theorem five_weight_two : hζ2.tateTwistTrivialization 2 1 = hζ.tateTwistTrivialization 2 4 :=
  (hζ.tateTwistTrivialization_pow_apply hζ2 (u := ⟨2, 3, by decide, by decide⟩) (by decide)
    2 1).trans (congrArg _ (by decide))

/-- For `n = 5`, the basis vector of `ζ ^ 2` in weight `-1` is `3` times that of `ζ`. -/
theorem five_weight_neg_one :
    hζ2.tateTwistTrivialization (-1) 1 = hζ.tateTwistTrivialization (-1) 3 :=
  (hζ.tateTwistTrivialization_pow_apply hζ2 (u := ⟨2, 3, by decide, by decide⟩) (by decide)
    (-1) 1).trans (congrArg _ (by decide))

include hζ in
/-- For `n = 5`, the basis vectors of `ζ ^ 2` in weights `-1` and `1`, computed from those of `ζ`,
pair to `3 * 2 = 1`. -/
theorem five_dualEquiv :
    dualEquiv (ZMod 5) (KummerCoeff K 5) 1 (hζ2.tateTwistTrivialization (-1) 1)
      (hζ2.tateTwistTrivialization 1 1) = 1 := by
  rw [five_weight_neg_one hζ, five_weight_one hζ, hζ.dualEquiv_tateTwistTrivialization]
  decide

end Five

/-- For `n = 2`, the primitive-root trivialization of `μ₂` is the canonical dictionary between `μ₂`
and `ℤ/2`. -/
theorem kummerCoeffTrivialization_two [Invertible (2 : K)] {ζ : K} (hζ : IsPrimitiveRoot ζ 2)
    (r : ZMod 2) : hζ.kummerCoeffTrivialization r = (mu2EquivZMod2 K).symm r := by
  rw [AddEquiv.eq_symm_apply]
  obtain rfl | rfl : r = 0 ∨ r = 1 := by decide +revert
  · simp
  · have h (a : ZMod 2) (ha : a ≠ 0) : a = 1 := by decide +revert
    exact h _ (by simp)

/-- `G_K` acts trivially on `ℤ/3(2)`, for every field `K`. -/
theorem smul_three_weight_two_eq_self (g : AbsoluteGaloisGroup K)
    (x : FiniteTateTwist K 3 2) : g • x = x := by
  -- the squares of the units of `ℤ/3` are trivial
  have h (u : (ZMod 3)ˣ) : u ^ (2 : ℤ) = 1 := by decide +revert
  rw [FiniteTateTwist.smul_def, congr_eq_det_zpow_smul, h, one_smul]

/-- `G_ℚ` does not act trivially on `ℤ/3(1) = μ₃`. -/
theorem exists_smul_three_weight_one_ne :
    ∃ (g : AbsoluteGaloisGroup ℚ) (x : FiniteTateTwist ℚ 3 1), g • x ≠ x := by
  by_contra! H
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (SeparableClosure ℚ) 3
  have : NeZero ((3 : ℕ) : ℚ) := ⟨by norm_num⟩
  let y : KummerCoeff ℚ 3 := Additive.ofMul hz.toRootsOfUnity
  have hy (g : AbsoluteGaloisGroup ℚ) : g • y = y :=
    (oneEquiv (ZMod 3) (KummerCoeff ℚ 3)).injective <| by rw [FiniteTateTwist.oneEquiv_smul, H]
  -- so `z` is fixed by `G_ℚ`, hence rational; but a root of unity of order `3` is not
  obtain ⟨q, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed z).2 fun g ↦ by
    simpa [y] using congrArg (fun x : KummerCoeff ℚ 3 ↦
      ((x.toMul : (SeparableClosure ℚ)ˣ) : SeparableClosure ℚ)) (hy g)
  have hq := hz.of_map_of_injective (algebraMap ℚ (SeparableClosure ℚ)).injective
  exact hq.ne_one (by norm_num) ((Odd.strictMono_pow (by decide : Odd 3)).injective
    (hq.pow_eq_one.trans (one_pow 3).symm))

end TauCeti.TateTwistChecks
