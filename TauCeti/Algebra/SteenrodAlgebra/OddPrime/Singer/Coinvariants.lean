/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Augmentation
public import TauCeti.Algebra.SteenrodAlgebra.OddPrime.Singer.Basic
import Mathlib.RingTheory.Multiplicity
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.Quotient.Lift
import TauCeti.NumberTheory.Padics.Choose.Digit
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# The Singer augmentation at an odd prime and modules which are bounded below

Let `p` be a prime, `A` the mod `p` Steenrod algebra with augmentation ideal `I`, `M` an `A`-module,
and `ε : R₊(M) → M` the augmentation of the Singer construction. This file proves that `ε` cannot be
distinguished from an isomorphism by maps into modules which are bounded below: every `A`-linear map
from `R₊(M)` to such a module factors uniquely through `ε`. No condition is imposed on `M`. For
`M ≠ 0` the module `R₊(M)` is itself not bounded below, and its identity does not factor
through `ε`.

The reason is that the kernel of `ε` satisfies `ker ε = I • ker ε`, so that it has no nonzero map to
a module which is bounded below, by Nakayama's lemma. In terms of `Tor`, this says that `ε` induces
an isomorphism on `𝔽_p ⊗_A -` and a surjection on `Tor₁^A(𝔽_p, -)`.

## Main results

* `TauCeti.SingerModule.OddPrime.single_mem_augmentationIdeal_smul_top`: the elements `t_d ⊗ a`
  with `t_d ≠ x y⁻¹` are decomposable.
* `TauCeti.SingerModule.OddPrime.augmentation_mem_augmentationIdeal_smul_top_iff`: an element `v`
  of `R₊(M)` is decomposable, that is, lies in `I • R₊(M)`, if and only if `ε v` is decomposable.
* `TauCeti.SingerModule.OddPrime.coinvariantsEquiv`: `ε` induces an isomorphism on coinvariants.
* `TauCeti.SingerModule.OddPrime.augmentationIdeal_smul_ker_augmentation`: `I • ker ε = ker ε`.
* `TauCeti.SingerModule.OddPrime.existsUnique_comp_augmentation_eq_of_forall_lt_eq_bot`: every
  linear map from `R₊(M)` to a module which is bounded below factors uniquely through `ε`.

## The proof

Recall that `t_(2 k) = y^k` and `t_(2 k + 1) = x y^k`. The terms `y^k ⊗ a` are decomposable, as
`β (x y^(k - 1) ⊗ a) = -y^k ⊗ a`. For the terms `x y^k ⊗ a` with `k ≠ -1`, write `k + 1 = p^n m`
with `m` prime to `p`. In Singer's formula for `P^(p^n) (x y^(k - (p - 1) p^n) ⊗ a)`, the
coefficient of `x y^k ⊗ a` is congruent to `m` modulo `p` by Lucas' theorem, and the exponents `l`
of the other terms are such that `l + 1` is less divisible by `p`. In the formula for
`P^(p i) (x y^(-1 - (p - 1)^2 i) ⊗ a)`, the only term with `x y⁻¹` is `x y⁻¹ ⊗ P^i a`, which is
therefore decomposable for `i > 0`; similarly `x y⁻¹ ⊗ β a` is a term of `P^1 (y^(1 - p) ⊗ a)`, all
of whose other terms are `y^l ⊗ b`. Now `v - x y⁻¹ ⊗ ε v` is a sum of differences
`t_d ⊗ a - x y⁻¹ ⊗ ε (t_d ⊗ a)` with `d ≠ -1`, in which `ε (t_d ⊗ a)` is decomposable because
`t_d ⊗ a` is. This gives the isomorphism on coinvariants.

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

namespace TauCeti.SingerModule.OddPrime

open Finset OddPrimeSteenrodAlgebra

variable {p : ℕ} [Fact p.Prime] {M N : Type*} [AddCommGroup M]
  [Module (OddPrimeSteenrodAlgebra p) M] [AddCommGroup N] [Module (OddPrimeSteenrodAlgebra p) N]

/-! ### Decomposable elements -/

/-- The elements `y^k ⊗ a` of the Singer construction are decomposable. -/
private theorem single_two_mul_mem (k : ℤ) (a : M) :
    single (2 * k) a ∈ augmentationIdeal p •
      (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) := by
  have h : (bockstein : OddPrimeSteenrodAlgebra p) • single (2 * (k - 1) + 1) a ∈
      augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) :=
    Submodule.smul_mem_smul bockstein_mem_augmentationIdeal trivial
  rw [bockstein_smul_single_two_mul_add_one, sub_add_cancel, neg_mem_iff] at h
  exact h

/-- If `k + 1` is `p^n` times an integer prime to `p`, then `x y^k ⊗ a` is decomposable. -/
private theorem single_two_mul_add_one_mem_of_add_one_eq (n : ℕ) (m k : ℤ)
    (hm : (m : ZMod p) ≠ 0) (hk : k + 1 = p ^ n * m) (a : M) :
    single (2 * k + 1) a ∈ augmentationIdeal p •
      (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) := by
  have hp := (Fact.out : p.Prime)
  induction n using Nat.strong_induction_on generalizing m k a with
  | _ n ih =>
    have hsq : (reducedPower (p ^ n) : OddPrimeSteenrodAlgebra p) •
        single (2 * (k - (p - 1) * p ^ n) + 1) a ∈
          augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) :=
      Submodule.smul_mem_smul (reducedPower_mem_augmentationIdeal (pow_ne_zero _ hp.ne_zero))
        trivial
    rw [reducedPower_smul_single_two_mul_add_one, sum_range_succ'] at hsq
    -- The term of index `0` is a multiple of `x y^k ⊗ a` by an integer congruent to `m`.
    have h₀ : Ring.choose (k - (p - 1) * p ^ n - (p - 1) * (0 : ℕ)) (p ^ n - p * 0) •
        single (2 * (k - (p - 1) * p ^ n + (p - 1) * ((p ^ n : ℕ) - (0 : ℕ))) + 1)
          ((reducedPower 0 : OddPrimeSteenrodAlgebra p) • a) =
        Ring.choose ((p : ℤ) ^ n * (m - p + 1) - 1) (p ^ n) • single (2 * k + 1) a := by
      rw [reducedPower_zero, one_smul, mul_zero, Nat.sub_zero,
        show k - (p - 1) * p ^ n - (p - 1) * ((0 : ℕ) : ℤ) = (p : ℤ) ^ n * (m - p + 1) - 1 by
          push_cast
          linear_combination hk,
        show 2 * (k - (p - 1) * p ^ n + (p - 1) * (((p ^ n : ℕ) : ℤ) - ((0 : ℕ) : ℤ))) + 1 =
          2 * k + 1 by push_cast; ring]
    -- This integer is a unit in the Steenrod algebra.
    have hc : IsUnit ((Ring.choose ((p : ℤ) ^ n * (m - p + 1) - 1) (p ^ n) : ℤ) :
        OddPrimeSteenrodAlgebra p) := by
      rw [← map_intCast (algebraMap (ZMod p) (OddPrimeSteenrodAlgebra p))]
      refine IsUnit.map _ (Ne.isUnit ?_)
      rw [TauCeti.Ring.intCast_choose_pow_mul_sub_one]
      simpa using hm
    rw [h₀, ← Int.cast_smul_eq_zsmul (OddPrimeSteenrodAlgebra p)] at hsq
    refine (Submodule.smul_mem_iff_of_isUnit _ hc).1
      ((add_mem_cancel_left (sum_mem fun j hj ↦ zsmul_mem ?_ _)).1 hsq)
    -- In the term of index `j + 1`, the exponent plus one is less divisible by `p`.
    rw [mem_range] at hj
    obtain ⟨e, l, hl, hjl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := j + 1) (by lia) p
      hp.ne_one
    have hl₀ : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; exact hl (dvd_zero p))
    have hen : e < n := (Nat.pow_lt_pow_iff_right hp.one_lt).1 <|
      (hjl ▸ Nat.le_mul_of_pos_right _ hl₀ : p ^ e ≤ j + 1).trans_lt <|
        (Nat.succ_le_of_lt hj).trans_lt (Nat.div_lt_self (pow_pos hp.pos n) hp.one_lt)
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt hen
    refine ih e hen (p ^ (t + 1) * m - (p - 1) * l) _ ?_ ?_ _
    · -- The new cofactor is congruent to `l` modulo `p`.
      have hl' : ((l : ℤ) : ZMod p) ≠ 0 := by
        rwa [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
      push_cast
      simpa [pow_succ] using hl'
    · have hj' : ((j + 1 : ℕ) : ℤ) = p ^ e * l := by exact_mod_cast hjl
      rw [show k - (p - 1) * p ^ (e + t + 1) + (p - 1) * ((p ^ (e + t + 1) : ℕ) - ((j + 1 : ℕ) : ℤ))
        + 1 = k + 1 - (p - 1) * ((j + 1 : ℕ) : ℤ) by push_cast; ring, hk, hj']
      ring

/-- **Decomposable elements of the Singer construction.** The elements `t_d ⊗ a` with `d ≠ -1`, that
is, with `t_d ≠ x y⁻¹`, are decomposable. -/
theorem single_mem_augmentationIdeal_smul_top {d : ℤ} (hd : d ≠ -1) (a : M) :
    single d a ∈ augmentationIdeal p •
      (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' d
  · exact single_two_mul_mem k a
  obtain ⟨m, hk, hm⟩ := (Int.finiteMultiplicity_iff (a := (p : ℤ)).2 ⟨by simpa using hp.ne_one,
    (by lia : k + 1 ≠ 0)⟩).exists_eq_pow_mul_and_not_dvd
  exact single_two_mul_add_one_mem_of_add_one_eq _ m k
    (by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]) hk a

/-- The elements `x y⁻¹ ⊗ P^i a` with `i > 0` of the Singer construction are decomposable. -/
private theorem single_neg_one_reducedPower_smul_mem {i : ℕ} (hi : i ≠ 0) (a : M) :
    single (-1) ((reducedPower i : OddPrimeSteenrodAlgebra p) • a) ∈
      augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) := by
  have hp := (Fact.out : p.Prime)
  have hsq : (reducedPower (p * i) : OddPrimeSteenrodAlgebra p) •
      single (2 * (-1 - (p - 1) * (p - 1) * i) + 1) a ∈
        augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) :=
    Submodule.smul_mem_smul (reducedPower_mem_augmentationIdeal (mul_ne_zero hp.ne_zero hi))
      trivial
  rw [reducedPower_smul_single_two_mul_add_one, Nat.mul_div_cancel_left i hp.pos, sum_range_succ,
    Nat.sub_self, Ring.choose_zero_right, one_smul,
    show 2 * (-1 - ((p : ℤ) - 1) * (p - 1) * i + (p - 1) * ((p * i : ℕ) - i)) + 1 = -1 by
      push_cast; ring] at hsq
  refine (add_mem_cancel_left (sum_mem fun j hj ↦ zsmul_mem ?_ _)).1 hsq
  rw [mem_range] at hj
  refine single_mem_augmentationIdeal_smul_top ?_ _
  -- The exponent is `-1 + 2 (p - 1) (i - j)`, with `i > j`.
  have hij : (j : ℤ) < i := by exact_mod_cast hj
  have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℤ) < (p - 1) * (i - j) := mul_pos (sub_pos.2 hp1) (sub_pos.2 hij)
  push_cast
  intro h
  linarith

/-- The elements `x y⁻¹ ⊗ β a` of the Singer construction are decomposable. -/
private theorem single_neg_one_bockstein_smul_mem (a : M) :
    single (-1) ((bockstein : OddPrimeSteenrodAlgebra p) • a) ∈
      augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) := by
  have hsq : (reducedPower (0 + 1) : OddPrimeSteenrodAlgebra p) • single (2 * (1 - p)) a ∈
      augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) :=
    Submodule.smul_mem_smul (reducedPower_mem_augmentationIdeal one_ne_zero) trivial
  rw [reducedPower_succ_smul_single_two_mul] at hsq
  -- All terms other than `x y⁻¹ ⊗ β a` are of the form `y^l ⊗ b`.
  have h := (add_mem_cancel_left (sum_mem fun j _ ↦ zsmul_mem (single_two_mul_mem _ _) _)).1 hsq
  convert h using 1
  rw [Nat.zero_div, zero_add, sum_range_one, Nat.cast_zero, mul_zero, sub_zero, Nat.zero_sub,
    Ring.choose_zero_right, one_smul, reducedPower_zero, one_smul]
  congr 2
  push_cast
  ring

/-- The elements `x y⁻¹ ⊗ a` with `a` decomposable are decomposable. -/
private theorem single_neg_one_mem {a : M}
    (ha : a ∈ augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) M)) :
    single (-1) a ∈
      augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) :=
  augmentationIdeal_smul_induction_on ha (fun a b ha hb ↦ by simpa using add_mem ha hb)
    (fun a _ ↦ single_neg_one_bockstein_smul_mem a)
    fun _ hi a _ ↦ single_neg_one_reducedPower_smul_mem hi a

/-- An element `v` of the Singer construction is decomposable if and only if `ε v` is. -/
@[simp]
theorem augmentation_mem_augmentationIdeal_smul_top_iff {v : SingerModule M} :
    augmentation p v ∈ augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) M) ↔
      v ∈ augmentationIdeal p •
        (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ Submodule.smul_top_le_comap_smul_top _ _ hv⟩
  -- `v` is congruent to `x y⁻¹ ⊗ ε v`, which is decomposable.
  have h (v : SingerModule M) : v - single (-1) (augmentation p v) ∈
      augmentationIdeal p • (⊤ : Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)) := by
    induction v using induction with
    | zero => simp
    | add v w hv hw => simpa [add_sub_add_comm] using add_mem hv hw
    | single d a =>
      obtain rfl | hd := eq_or_ne d (-1)
      · simp
      have ha := single_mem_augmentationIdeal_smul_top (p := p) hd a
      exact sub_mem ha (single_neg_one_mem (Submodule.smul_top_le_comap_smul_top _ _ ha))
  simpa using add_mem (h v) (single_neg_one_mem hv)

variable (p M) in
/-- The augmentation of the Singer construction induces an isomorphism on coinvariants, that is, on
quotients by the decomposable elements. -/
def coinvariantsEquiv :
    (SingerModule M ⧸ (augmentationIdeal p • ⊤ :
        Submodule (OddPrimeSteenrodAlgebra p) (SingerModule M)))
      ≃ₗ[OddPrimeSteenrodAlgebra p]
        M ⧸ (augmentationIdeal p • ⊤ : Submodule (OddPrimeSteenrodAlgebra p) M) :=
  (Submodule.quotEquivOfEq _ _ (by ext; simp)).trans
    ((augmentation p).quotientComapEquivOfSupEqTop _
      (by simp [LinearMap.range_eq_top.2 augmentation_surjective]))

@[simp]
theorem coinvariantsEquiv_mk (v : SingerModule M) :
    coinvariantsEquiv p M (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (augmentation p v) := by
  simp [coinvariantsEquiv]

/-- The inverse of the isomorphism on coinvariants is induced by `a ↦ x y⁻¹ ⊗ a`. -/
@[simp]
theorem coinvariantsEquiv_symm_mk (a : M) :
    (coinvariantsEquiv p M).symm (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk (single (-1) a) := by
  simp [LinearEquiv.symm_apply_eq]

/-! ### The kernel of the augmentation -/

/-- Every element of the kernel of the augmentation of the Singer construction is decomposable
within the kernel. -/
@[simp]
theorem augmentationIdeal_smul_ker_augmentation :
    augmentationIdeal p • LinearMap.ker (augmentation p (M := M)) =
      LinearMap.ker (augmentation p) := by
  refine le_antisymm Submodule.smul_le_right fun v hv ↦ ?_
  -- Choose a surjection `q` from a free module, and lift `v` to an element `w` of the kernel.
  let q := Finsupp.linearCombination (OddPrimeSteenrodAlgebra p) (id : M → M)
  have hq : Function.Surjective q := Finsupp.linearCombination_id_surjective _ M
  obtain ⟨u, rfl⟩ := map_surjective hq v
  rw [LinearMap.mem_ker, augmentation_map] at hv
  let w := u - single (-1) (augmentation p u)
  have hw : w ∈ LinearMap.ker (augmentation p) := by simp [w]
  have hwu : map q w = map q u := by simp [w, hv]
  -- As the target of `augmentation` is free, the decomposable elements of the kernel are
  -- decomposable within the kernel.
  have hw' : w ∈ augmentationIdeal p • LinearMap.ker (augmentation p (M := M →₀ _)) := by
    rw [← LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat _ _ augmentation_surjective]
    exact ⟨hw, augmentation_mem_augmentationIdeal_smul_top_iff.1
      (by simp [LinearMap.mem_ker.1 hw])⟩
  rw [← hwu]
  have h := Submodule.mem_map_of_mem (f := map q) hw'
  rw [Submodule.map_smul''] at h
  refine Submodule.smul_mono le_rfl ?_ h
  rintro _ ⟨z, hz, rfl⟩
  rw [LinearMap.mem_ker, augmentation_map, LinearMap.mem_ker.1 hz, map_zero]

/-! ### Maps to modules which are bounded below -/

/-- Let `N` be a module over the mod `p` Steenrod algebra whose only submodule `P` with `P ≤ I • P`,
for the augmentation ideal `I`, is zero. Then every linear map from the Singer construction `R₊(M)`
to `N` factors uniquely through the augmentation `R₊(M) → M`. -/
theorem existsUnique_comp_augmentation_eq
    (hN : ∀ P : Submodule (OddPrimeSteenrodAlgebra p) N, P ≤ augmentationIdeal p • P → P = ⊥)
    (f : SingerModule M →ₗ[OddPrimeSteenrodAlgebra p] N) :
    ∃! g : M →ₗ[OddPrimeSteenrodAlgebra p] N, g ∘ₗ augmentation p = f := by
  rw [LinearMap.existsUnique_comp_eq_iff_ker_le f _ augmentation_surjective,
    LinearMap.le_ker_iff_map]
  refine hN _ ?_
  rw [← Submodule.map_smul'', augmentationIdeal_smul_ker_augmentation]

/-- **Maps from the Singer construction to modules which are bounded below.** Let `N` be a graded
module over the mod `p` Steenrod algebra, such that `β` raises degrees by one, `P^i` raises them by
`2 (p - 1) i`, and the grading vanishes below some degree. Then every linear map from the Singer
construction `R₊(M)` to `N` factors uniquely through the augmentation `R₊(M) → M`. No condition is
imposed on `M`, and the map need not preserve degrees. -/
theorem existsUnique_comp_augmentation_eq_of_forall_lt_eq_bot (𝒩 : ℤ → AddSubgroup N)
    [DirectSum.Decomposition 𝒩]
    (hβ : ∀ e, ∀ x ∈ 𝒩 e, (bockstein : OddPrimeSteenrodAlgebra p) • x ∈ 𝒩 (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ x ∈ 𝒩 e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • x ∈ 𝒩 (e + 2 * ((p - 1) * i)))
    {d₀ : ℤ} (hd₀ : ∀ d < d₀, 𝒩 d = ⊥) (f : SingerModule M →ₗ[OddPrimeSteenrodAlgebra p] N) :
    ∃! g : M →ₗ[OddPrimeSteenrodAlgebra p] N, g ∘ₗ augmentation p = f :=
  existsUnique_comp_augmentation_eq (fun _ ↦ eq_bot_of_le_augmentationIdeal_smul 𝒩 hβ hP hd₀) f

/-- For gradings `ℳ` of `M` and `𝒩` of `N`, where `β` raises degrees in `M` by one and `P^i` by
`2 (p - 1) i`, a linear map `g : M → N` raises degrees by `t` if and only if its composite
`R₊(M) → M → N` with the augmentation does. -/
theorem forall_comp_augmentation_mem_iff {ℳ : ℤ → AddSubgroup M}
    (hβ : ∀ e, ∀ a ∈ ℳ e, (bockstein : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 1))
    (hP : ∀ (i : ℕ) (e : ℤ), ∀ a ∈ ℳ e,
      (reducedPower i : OddPrimeSteenrodAlgebra p) • a ∈ ℳ (e + 2 * ((p - 1) * i)))
    {𝒩 : ℤ → AddSubgroup N} {t : ℤ} {g : M →ₗ[OddPrimeSteenrodAlgebra p] N} :
    (∀ d, ∀ v ∈ grading ℳ d, (g ∘ₗ augmentation p) v ∈ 𝒩 (d + t)) ↔
      ∀ d, ∀ a ∈ ℳ d, g a ∈ 𝒩 (d + t) :=
  forall_congr' fun d ↦ by simp [← map_augmentation_grading hβ hP d]

/-- The identity of the Singer construction of a nonzero module does not factor through the
augmentation. So the hypothesis that the target is bounded below cannot be dropped from
`TauCeti.SingerModule.OddPrime.existsUnique_comp_augmentation_eq_of_forall_lt_eq_bot`. -/
theorem not_exists_comp_augmentation_eq_id [Nontrivial M] :
    ¬ ∃ g : M →ₗ[OddPrimeSteenrodAlgebra p] SingerModule M,
      g ∘ₗ augmentation p = LinearMap.id := by
  rintro ⟨g, hg⟩
  obtain ⟨a, ha⟩ := exists_ne (0 : M)
  -- The augmentation vanishes on `y⁻¹ ⊗ a`.
  have h := congrArg (coeff (-2)) (LinearMap.congr_fun hg (single (-2) a))
  have h₀ (n : ℕ) : (-2 : ℤ) ≠ 2 * ((p - 1) * n) := by
    have : (0 : ℤ) ≤ (p - 1) * n :=
      mul_nonneg (by have := (Fact.out : p.Prime).one_lt; lia) n.cast_nonneg
    lia
  have h₁ (n : ℕ) : (-2 : ℤ) ≠ 2 * ((p - 1) * n) - 1 := by lia
  rw [LinearMap.comp_apply, augmentation_single_eq_zero h₀ h₁, map_zero] at h
  exact ha (by simpa using h.symm)

end TauCeti.SingerModule.OddPrime
