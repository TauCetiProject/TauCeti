/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Tower.ProZero

/-!
# Towers whose transitions land in `I` times the target

Let `I` be an ideal of a commutative ring `R` and `A₀ ← A₁ ← A₂ ← ⋯` a tower of `R`-modules. Suppose
that from some level `d` on every transition map `Aₖ₊₁ → Aₖ` lands in `I • Aₖ`. Then the
composite transition `A_{w+n} → A_w` lands in `Iⁿ • A_w` for `w ≥ d`, and if moreover each `Aₙ` is
killed by a power of `I`, the tower is pro-zero.

This is the Artin–Rees step in Huber's proof that a Huber ring with a noetherian ring of
definition is sheafy. There `Aₖ = Hᵖ(Y, Iᵏ𝒢)` for `p ≥ 1` and a coherent sheaf `𝒢` on a scheme
`Y` proper over a noetherian ring `C` with ideal `I`, and the transitions are induced by the
inclusions `Iᵏ⁺¹𝒢 ⊆ Iᵏ𝒢`. The direct sum `⨁ₖ Aₖ` is a finitely generated graded module over the
Rees algebra `C[It]` (EGA III, 3.3.2). So by
`reesAlgebra.exists_forall_ge_piece_add_one_eq_grade_one_smul` every element of `Aₖ₊₁`, for `k`
large, is a sum of products `(a t) • x` with `a ∈ I` and `x ∈ Aₖ`. The transition sends such a
product to `a • x`, so it lands in `I • Aₖ`. When `Y → Spec C` is an isomorphism over the
complement of `V(I)`, as for the submodule blowup of Huber's proof, a power of `I` kills each `Aₖ`
(`TauCeti.Huber.PairOfDefinition.exists_pow_le_annihilator_cohomology_submoduleBlowup`). The tower
is then pro-zero: for each `u` there is `v` such that every class of `A_v` dies in `A_u`.

The torsion hypothesis cannot be dropped. In the tower `ℤ ← ℤ ← ⋯` whose transitions are
multiplication by a prime `p` (`TauCeti.ModuleTower.multiplicationTower`), every transition lands
in `p • ℤ`, but the tower is not pro-zero (`TauCeti.ModuleTower.isProZero_multiplicationTower_iff`).

## Main results

* `TauCeti.ModuleTower.range_transitionOfLE_le_pow_smul_top`: if the transitions between levels
  `w` and `k` land in `I` times their targets, the composite transition `Aₖ → A_w` lands in
  `I ^ (k - w) • A_w`.
* `TauCeti.ModuleTower.transitionOfLE_eq_zero_of_pow_le_annihilator`: an explicit level from
  which the composite transitions into `Aₙ` vanish, when `I ^ c` kills `Aₙ`.
* `TauCeti.ModuleTower.isProZero_of_range_transition_le_smul_top`: a tower whose transitions
  eventually land in `I` times their targets, and whose terms are killed by powers of `I`, is
  pro-zero.

## References

* R. Huber, *A generalization of formal schemes and rigid analytic varieties*, Math. Z. 217
  (1994), §2, proof of (1.3.1)(i), p. 528.
* A. Grothendieck, *Éléments de géométrie algébrique III*, Publ. Math. IHÉS 11 (1961),
  Ch. III, (3.3.1) and (3.3.2).
-/

public section

namespace TauCeti.ModuleTower

open CategoryTheory Opposite

universe v u

variable {R : Type u} [CommRing R] (F : ModuleTower.{v} R) (I : Ideal R)

/-- If every transition `Aⱼ₊₁ → Aⱼ` with `w ≤ j < k` lands in `I • Aⱼ`, then the composite
transition `Aₖ → A_w` lands in `I ^ (k - w) • A_w`. -/
theorem range_transitionOfLE_le_pow_smul_top {w k : ℕ} (hwk : w ≤ k)
    (hF : ∀ j, w ≤ j → j < k → LinearMap.range (F.transition j) ≤ I • ⊤) :
    LinearMap.range (F.transitionOfLE hwk) ≤ I ^ (k - w) • ⊤ := by
  induction k, hwk using Nat.le_induction with
  | base => simp
  | succ k hwk ih =>
    rw [← F.transitionOfLE_comp_transitionOfLE hwk (Nat.le_succ k), transitionOfLE_succ,
      LinearMap.range_comp, Nat.sub_add_comm hwk, pow_succ', Submodule.mul_smul]
    calc (LinearMap.range (F.transition k)).map (F.transitionOfLE hwk)
        _ ≤ (I • ⊤ : Submodule R (F.obj (op k))).map (F.transitionOfLE hwk) :=
          Submodule.map_mono (hF k hwk k.lt_succ_self)
        _ = I • LinearMap.range (F.transitionOfLE hwk) := by
          rw [Submodule.map_smul'', Submodule.map_top]
        _ ≤ I • I ^ (k - w) • ⊤ :=
          Submodule.smul_mono le_rfl (ih fun j hwj hjk ↦ hF j hwj (hjk.trans k.lt_succ_self))

/-- **An explicit vanishing level.** Suppose `I ^ c` kills `Aₙ`, and every transition
`Aⱼ₊₁ → Aⱼ` with `w ≤ j < k` lands in `I • Aⱼ`, where `n ≤ w` and `w + c ≤ k`. Then the composite
transition `Aₖ → Aₙ` vanishes. -/
theorem transitionOfLE_eq_zero_of_pow_le_annihilator {n k : ℕ} (h : n ≤ k) {w c : ℕ}
    (hnw : n ≤ w) (hwk : w + c ≤ k)
    (hF : ∀ j, w ≤ j → j < k → LinearMap.range (F.transition j) ≤ I • ⊤)
    (hc : I ^ c ≤ Module.annihilator R (F.obj (op n))) :
    F.transitionOfLE h = 0 := by
  have hw : w ≤ k := (Nat.le_add_right w c).trans hwk
  rw [← LinearMap.range_eq_bot, ← F.transitionOfLE_comp_transitionOfLE hnw hw,
    LinearMap.range_comp, eq_bot_iff]
  calc (LinearMap.range (F.transitionOfLE hw)).map (F.transitionOfLE hnw)
      _ ≤ (I ^ c • ⊤ : Submodule R (F.obj (op w))).map (F.transitionOfLE hnw) :=
        Submodule.map_mono <| (F.range_transitionOfLE_le_pow_smul_top I hw hF).trans <|
          Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega))
      _ ≤ I ^ c • ⊤ := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
      _ = ⊥ := by
        rw [← Submodule.le_annihilator_iff, Submodule.annihilator_top]
        exact hc

/-- **Pro-zero towers from `I`-contracting transitions.** If from some level on every transition
`Aₖ₊₁ → Aₖ` lands in `I • Aₖ`, and every term `Aₙ` is killed by some power of `I`, then the tower
is pro-zero: every `Aₙ` is killed by some composite transition `Aₘ → Aₙ`.

This is the Artin–Rees step of Huber's proof of (1.3.1)(i), applied to the cohomology modules
`Aₖ = Hᵖ(Y, Iᵏ𝒢)`. -/
theorem isProZero_of_range_transition_le_smul_top
    (hF : ∃ d, ∀ k ≥ d, LinearMap.range (F.transition k) ≤ I • ⊤)
    (htors : ∀ n, ∃ c, I ^ c ≤ Module.annihilator R (F.obj (op n))) :
    F.IsProZero := by
  obtain ⟨d, hd⟩ := hF
  rw [isProZero_iff_exists_transitionOfLE_eq_zero]
  intro n
  obtain ⟨c, hc⟩ := htors n
  refine ⟨max n d + c, by omega, ?_⟩
  exact F.transitionOfLE_eq_zero_of_pow_le_annihilator I _ (le_max_left n d) le_rfl
    (fun j hj _ ↦ hd j ((le_max_right n d).trans hj)) hc

end TauCeti.ModuleTower
