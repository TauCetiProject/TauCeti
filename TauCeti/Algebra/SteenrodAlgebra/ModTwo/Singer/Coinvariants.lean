/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Augmentation
public import TauCeti.Algebra.SteenrodAlgebra.ModTwo.Singer.Basic
import TauCeti.Algebra.Group.Pow
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Lift
import TauCeti.NumberTheory.Padics.Choose.Digit
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# The Singer augmentation and modules which are bounded below

Let `A` be the mod 2 Steenrod algebra with augmentation ideal `I`, let `M` be an `A`-module, and let
`ε : R₊(M) → M` be the augmentation of the Singer construction. This file proves that `ε` cannot be
distinguished from an isomorphism by maps into modules which are bounded below: every `A`-linear map
from `R₊(M)` to such a module factors uniquely through `ε`. No condition is imposed on `M`. For
`M ≠ 0` the module `R₊(M)` is itself not bounded below, and its identity does not factor
through `ε`.

The reason is that the kernel of `ε` satisfies `ker ε = I • ker ε`, so that it has no nonzero map to
a module which is bounded below, by Nakayama's lemma. In terms of `Tor`, this says that `ε` induces
an isomorphism on `𝔽₂ ⊗_A -` and a surjection on `Tor₁^A(𝔽₂, -)`.

## Main results

* `TauCeti.SingerModule.augmentation_mem_augmentationIdeal_smul_top_iff`: an element `v` of `R₊(M)`
  is decomposable, that is, lies in `I • R₊(M)`, if and only if `ε v` is decomposable.
* `TauCeti.SingerModule.coinvariantsEquiv`: `ε` induces an isomorphism on coinvariants.
* `TauCeti.SingerModule.augmentationIdeal_smul_ker_augmentation`: `I • ker ε = ker ε`.
* `TauCeti.SingerModule.existsUnique_comp_augmentation_eq_of_forall_lt_eq_bot`: every linear map
  from `R₊(M)` to a module which is bounded below factors uniquely through `ε`.

## The proof

The elements `x^r ⊗ a` with `r ≠ -1` are decomposable. Indeed, write `r + 1 = 2^n m` with `m` odd.
In Singer's formula for `Sq^(2^n) (x^(r - 2^n) ⊗ a)`, the coefficient of `x^r ⊗ a` is odd, and the
exponents `t` of the other terms are such that `t + 1` is less divisible by `2`. In the formula for
`Sq^(2 i) (x^(-1 - i) ⊗ a)`, the only term with exponent `-1` is `x⁻¹ ⊗ Sq^i a`, which is therefore
decomposable for `i > 0`. This gives the isomorphism on coinvariants.

If `M` is free, then `ker ε ∩ I • R₊(M) = I • ker ε`, and the left-hand side is `ker ε`. In general,
choose a surjection `F → M` from a free module. As `R₊` is exact and the augmentation of the kernel
of `F → M` is surjective, `ker ε_F → ker ε_M` is surjective.

## References

* J. F. Adams, J. H. Gunawardena and H. Miller, *The Segal conjecture for elementary abelian
  p-groups*, Topology 24 (1985), 435–460, Section 2, for the coinvariants of `R₊(M)` with `M` free.
* S. Lunøe-Nielsen and J. Rognes, *The topological Singer construction*, Documenta Mathematica 17
  (2012), 861–909, Section 3.1.1.
-/

public section

noncomputable section

namespace TauCeti.SingerModule

open Finset ModTwoSteenrodAlgebra

variable {M N : Type*} [AddCommGroup M] [Module ModTwoSteenrodAlgebra M] [AddCommGroup N]
  [Module ModTwoSteenrodAlgebra N]

/-! ### Decomposable elements -/

/-- The binomial coefficient `(2^(n + 1) k - 1 choose 2^n)` is odd for every integer `k`. -/
private theorem odd_choose_two_pow (n : ℕ) (k : ℤ) :
    Odd (Ring.choose (2 ^ (n + 1) * k - 1) (2 ^ n)) := by
  have hpow := Nat.one_le_two_pow (n := n)
  have h : (2 ^ (n + 1) * k - 1 : ℤ) ≡ (2 ^ (n + 1) - 1 : ℕ) [ZMOD (2 : ℕ) ^ (n + 1)] := by
    refine (Int.modEq_iff_dvd.2 ⟨k - 1, ?_⟩).symm
    rw [Nat.cast_sub Nat.one_le_two_pow]
    push_cast
    ring
  have hdiv : (2 ^ (n + 1) - 1) / 2 ^ n = 1 := Nat.div_eq_of_lt_le (by lia) (by lia)
  rw [← ZMod.intCast_eq_one_iff_odd, TauCeti.Ring.intCast_choose_pow_of_modEq h, hdiv, Nat.cast_one]

/-- If `r + 1` is `2^n` times an odd number, then `x^r ⊗ a` is decomposable. -/
private theorem single_mem_of_add_one_eq (n : ℕ) (m r : ℤ) (hr : r + 1 = 2 ^ n * (2 * m + 1))
    (a : M) :
    single r a ∈ augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) := by
  induction n using Nat.strong_induction_on generalizing m r a with
  | _ n ih =>
    have hsq : steenrodSq (2 ^ n) • single (r - 2 ^ n) a ∈
        augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) :=
      Submodule.smul_mem_smul (steenrodSq_mem_augmentationIdeal (by positivity)) trivial
    rw [steenrodSq_smul_single, sum_range_succ'] at hsq
    -- The term of index `0` is an odd multiple of `x^r ⊗ a`.
    have h₀ : Ring.choose (r - 2 ^ n - (0 : ℕ)) (2 ^ n - 2 * 0) •
        single (r - 2 ^ n + (2 ^ n : ℕ) - (0 : ℕ)) (steenrodSq 0 • a) = single r a := by
      rw [show r - 2 ^ n - (0 : ℕ) = 2 ^ (n + 1) * m - 1 by push_cast; rw [pow_succ]; linarith,
        show r - 2 ^ n + (2 ^ n : ℕ) - (0 : ℕ) = r by push_cast; ring, mul_zero, Nat.sub_zero,
        zsmul_eq_self_of_two_nsmul_eq_zero_of_odd (ModTwoSteenrodAlgebra.two_nsmul_eq_zero _)
          (odd_choose_two_pow n m), steenrodSq_zero, one_smul]
    rw [h₀] at hsq
    refine (add_mem_cancel_left (sum_mem fun j hj ↦ zsmul_mem ?_ _)).1 hsq
    -- In the term of index `j + 1`, the exponent plus one is less divisible by `2`.
    rw [mem_range] at hj
    obtain ⟨k, l, hl, hjk⟩ := Nat.exists_eq_two_pow_mul_odd (n := j + 1) (by lia)
    obtain ⟨l, rfl⟩ := hl
    have hkn : k < n := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).1 <|
      (Nat.le_mul_of_pos_right _ (by lia)).trans_lt (hjk ▸ by lia : 2 ^ k * (2 * l + 1) < 2 ^ n)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hkn
    refine ih k hkn (2 ^ t * (2 * m + 1) - l - 1) _ ?_ _
    have hj' : ((j + 1 : ℕ) : ℤ) = 2 ^ k * (2 * l + 1) := by exact_mod_cast hjk
    rw [hj', show r - 2 ^ (k + t + 1) + ((2 ^ (k + t + 1) : ℕ) : ℤ) - 2 ^ k * (2 * l + 1) + 1 =
      r + 1 - 2 ^ k * (2 * l + 1) by push_cast; ring, hr]
    ring

/-- The elements `x^r ⊗ a` with `r ≠ -1` of the Singer construction are decomposable. -/
theorem single_mem_augmentationIdeal_smul_top {r : ℤ} (hr : r ≠ -1) (a : M) :
    single r a ∈ augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) := by
  obtain ⟨m, hrm, hm⟩ := (Int.finiteMultiplicity_iff (a := 2) (b := r + 1)).2
    ⟨by decide, by lia⟩ |>.exists_eq_pow_mul_and_not_dvd
  obtain ⟨k, rfl⟩ : Odd m := by rwa [← Int.not_even_iff_odd, even_iff_two_dvd]
  exact single_mem_of_add_one_eq _ k r hrm a

/-- The elements `x⁻¹ ⊗ Sq^i a` with `i > 0` of the Singer construction are decomposable. -/
private theorem single_neg_one_steenrodSq_smul_mem {i : ℕ} (hi : i ≠ 0) (a : M) :
    single (-1) (steenrodSq i • a) ∈
      augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) := by
  have hsq : steenrodSq (2 * i) • single (-1 - i : ℤ) a ∈
      augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) :=
    Submodule.smul_mem_smul (steenrodSq_mem_augmentationIdeal (by lia)) trivial
  rw [steenrodSq_smul_single, Nat.mul_div_cancel_left i two_pos, sum_range_succ, Nat.sub_self,
    Ring.choose_zero_right, one_smul,
    show (-1 - i + (2 * i : ℕ) - i : ℤ) = -1 by push_cast; ring] at hsq
  refine (add_mem_cancel_left (sum_mem fun j hj ↦ zsmul_mem ?_ _)).1 hsq
  rw [mem_range] at hj
  exact single_mem_augmentationIdeal_smul_top (by push_cast; lia) _

/-- An element `v` of the Singer construction is decomposable if and only if `ε v` is. -/
@[simp]
theorem augmentation_mem_augmentationIdeal_smul_top_iff {v : SingerModule M} :
    augmentation v ∈ augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra M) ↔
      v ∈ augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ Submodule.smul_top_le_comap_smul_top _ _ hv⟩
  -- `v` is congruent to `x⁻¹ ⊗ ε v`, which is decomposable.
  have h₁ {y : M} (hy : y ∈ augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra M)) :
      single (-1) y ∈
        augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) :=
    augmentationIdeal_smul_induction_on hy
      (fun y z hy hz ↦ by simpa using add_mem hy hz)
      fun i hi x _ ↦ single_neg_one_steenrodSq_smul_mem hi x
  have h₂ (v : SingerModule M) : v - single (-1) (augmentation v) ∈
      augmentationIdeal • (⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)) := by
    induction v using induction with
    | zero => simp
    | add v w hv hw => simpa [add_sub_add_comm] using add_mem hv hw
    | single r a =>
      obtain rfl | hr := eq_or_ne r (-1)
      · simp
      refine sub_mem (single_mem_augmentationIdeal_smul_top hr a) ?_
      rw [augmentation_single]
      split_ifs with h
      · exact single_neg_one_steenrodSq_smul_mem (by lia) a
      · simp
  simpa using add_mem (h₂ v) (h₁ hv)

/-- The augmentation of the Singer construction induces an isomorphism on coinvariants, that is, on
quotients by the decomposable elements. -/
def coinvariantsEquiv :
    (SingerModule M ⧸
        (augmentationIdeal • ⊤ : Submodule ModTwoSteenrodAlgebra (SingerModule M)))
      ≃ₗ[ModTwoSteenrodAlgebra]
        M ⧸ (augmentationIdeal • ⊤ : Submodule ModTwoSteenrodAlgebra M) :=
  (Submodule.quotEquivOfEq _ _ (by ext; simp)).trans
    (augmentation.quotientComapEquivOfSupEqTop _
      (by simp [LinearMap.range_eq_top.2 augmentation_surjective]))

@[simp]
theorem coinvariantsEquiv_mk (v : SingerModule M) :
    coinvariantsEquiv (Submodule.Quotient.mk v) = Submodule.Quotient.mk (augmentation v) := by
  simp [coinvariantsEquiv]

/-- The inverse of the isomorphism on coinvariants is induced by `a ↦ x⁻¹ ⊗ a`. -/
@[simp]
theorem coinvariantsEquiv_symm_mk (a : M) :
    (coinvariantsEquiv (M := M)).symm (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (single (-1) a) := by
  simp [LinearEquiv.symm_apply_eq]

/-! ### The kernel of the augmentation -/

/-- Every element of the kernel of the augmentation of the Singer construction is decomposable
within the kernel. -/
theorem augmentationIdeal_smul_ker_augmentation :
    augmentationIdeal • LinearMap.ker (augmentation (M := M)) = LinearMap.ker augmentation := by
  refine le_antisymm Submodule.smul_le_right fun v hv ↦ ?_
  -- Choose a surjection `p` from a free module, and lift `v` to an element `w` of the kernel.
  let p := Finsupp.linearCombination ModTwoSteenrodAlgebra (id : M → M)
  have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective _ M
  obtain ⟨u, rfl⟩ := map_surjective hp v
  rw [LinearMap.mem_ker, augmentation_map] at hv
  let w := u - single (-1) (augmentation u)
  have hw : w ∈ LinearMap.ker augmentation := by simp [w]
  have hwu : map p w = map p u := by simp [w, hv]
  -- As the target of `augmentation` is free, the decomposable elements of the kernel are
  -- decomposable within the kernel.
  have hw' : w ∈ augmentationIdeal • LinearMap.ker (augmentation (M := M →₀ _)) := by
    rw [← LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat _ _ augmentation_surjective]
    exact ⟨hw, augmentation_mem_augmentationIdeal_smul_top_iff.1 (by simp [LinearMap.mem_ker.1 hw])⟩
  rw [← hwu]
  have h := Submodule.mem_map_of_mem (f := map p) hw'
  rw [Submodule.map_smul''] at h
  refine Submodule.smul_mono le_rfl ?_ h
  rintro _ ⟨z, hz, rfl⟩
  rw [LinearMap.mem_ker, augmentation_map, LinearMap.mem_ker.1 hz, map_zero]

/-! ### Maps to modules which are bounded below -/

/-- Let `N` be a module over the mod 2 Steenrod algebra whose only submodule `P` with `P ≤ I • P`,
for the augmentation ideal `I`, is zero. Then every linear map from the Singer construction `R₊(M)`
to `N` factors uniquely through the augmentation `R₊(M) → M`. -/
theorem existsUnique_comp_augmentation_eq
    (hN : ∀ P : Submodule ModTwoSteenrodAlgebra N, P ≤ augmentationIdeal • P → P = ⊥)
    (f : SingerModule M →ₗ[ModTwoSteenrodAlgebra] N) :
    ∃! g : M →ₗ[ModTwoSteenrodAlgebra] N, g ∘ₗ augmentation = f := by
  rw [LinearMap.existsUnique_comp_eq_iff_ker_le f _ augmentation_surjective,
    LinearMap.le_ker_iff_map]
  refine hN _ ?_
  rw [← Submodule.map_smul'', augmentationIdeal_smul_ker_augmentation]

/-- **Maps from the Singer construction to modules which are bounded below.** Let `N` be a graded
module over the mod 2 Steenrod algebra, such that `Sq^i` raises degrees by `i` and the grading
vanishes below some degree. Then every linear map from the Singer construction `R₊(M)` to `N`
factors uniquely through the augmentation `R₊(M) → M`. No condition is imposed on `M`, and the map
need not preserve degrees. -/
theorem existsUnique_comp_augmentation_eq_of_forall_lt_eq_bot (𝒩 : ℤ → AddSubgroup N)
    [DirectSum.Decomposition 𝒩]
    (h𝒩 : ∀ (i : ℕ) (e : ℤ), ∀ x ∈ 𝒩 e, steenrodSq i • x ∈ 𝒩 (e + i)) {d₀ : ℤ}
    (hd₀ : ∀ d < d₀, 𝒩 d = ⊥) (f : SingerModule M →ₗ[ModTwoSteenrodAlgebra] N) :
    ∃! g : M →ₗ[ModTwoSteenrodAlgebra] N, g ∘ₗ augmentation = f :=
  existsUnique_comp_augmentation_eq (fun _ ↦ eq_bot_of_le_augmentationIdeal_smul 𝒩 h𝒩 hd₀) f

/-- For gradings `ℳ` of `M` and `𝒩` of `N`, where `Sq^i` raises degrees in `M` by `i`, a linear map
`g : M → N` raises degrees by `t` if and only if its composite `R₊(M) → M → N` with the augmentation
does. -/
theorem forall_comp_augmentation_mem_iff {ℳ : ℤ → AddSubgroup M}
    (hℳ : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e, steenrodSq i • a ∈ ℳ (e + i)) {𝒩 : ℤ → AddSubgroup N}
    {t : ℤ} {g : M →ₗ[ModTwoSteenrodAlgebra] N} :
    (∀ d, ∀ v ∈ grading ℳ d, (g ∘ₗ augmentation) v ∈ 𝒩 (d + t)) ↔
      ∀ d, ∀ a ∈ ℳ d, g a ∈ 𝒩 (d + t) :=
  forall_congr' fun d ↦ by simp [← map_augmentation_grading hℳ d]

/-- The identity of the Singer construction of a nonzero module does not factor through the
augmentation. So the hypothesis that the target is bounded below cannot be dropped from
`TauCeti.SingerModule.existsUnique_comp_augmentation_eq_of_forall_lt_eq_bot`. -/
theorem not_exists_comp_augmentation_eq_id [Nontrivial M] :
    ¬ ∃ g : M →ₗ[ModTwoSteenrodAlgebra] SingerModule M, g ∘ₗ augmentation = LinearMap.id := by
  rintro ⟨g, hg⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  -- The augmentation vanishes on `x⁻² ⊗ a`.
  have h := congrArg (coeff (-2)) (LinearMap.congr_fun hg (single (-2) a))
  exact ha (by simpa [augmentation_single] using h.symm)

end TauCeti.SingerModule
