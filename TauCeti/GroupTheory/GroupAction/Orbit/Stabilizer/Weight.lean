/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Algebra.BigOperators.Quotient
import TauCeti.GroupTheory.GroupAction.Orbit.Finsum
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Stabiliser weights and equivariant orbit weights

Let a finite group `G` act on a type `X` and let `c` be an element of an additive commutative
monoid `A`. A *stabiliser weight* is a function `u : X → A` whose translates add up to `c`, that
is `∑_{g ∈ G} u (g • x) = c` for every `x`. The sum `∑_g u (g • x)` is `|Stab(x)|` times the sum
of `u` over the orbit of `x` (`TauCeti.MulAction.sum_smul_eq_natCard_stabilizer_nsmul`). Hence a
stabiliser weight exists exactly when `c` is a multiple `|Stab(x)| • w` for every `x`. For the
converse, choose such a `w` on each orbit and place it at the chosen representative of the orbit.
No finiteness of `X` is needed. For `A = ℕ` the condition is that every stabiliser order
divides `c`.

Multiplication by a stabiliser weight is an operator on functions on `X` whose conjugates under
the translation action add up to `c`; see
`Representation.sum_funLeft_inv_comp_piMap_comp_funLeft`.

More generally, for an arbitrary (not necessarily finite) group `K` acting on `X` together with
homomorphisms `π : K →* Q` and `ψ : Δ →* Q` from a finite group `Δ`,
`MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` constructs a `Δ`-indexed equivariant
weight `u : X → Δ → ℕ` summing to `c` over `Δ` and satisfying the `π`/`ψ`-twisted equivariance
`u (y⁻¹ • x) 1 = u x d` whenever `π y = ψ d⁻¹`, under the pointwise divisibility condition
`Nat.card (((stabilizer K x).map π).comap ψ) ∣ c`. This feeds the Higman averaging operator on
coinduced representations in `TauCeti/RepresentationTheory/Coinduced/Higman.lean`.

## Main results

* `TauCeti.MulAction.exists_sum_smul_eq_iff`: a weight `u : X → A` with `∑_g u (g • x) = c` for
  every `x` exists if and only if `c` is a multiple `|Stab(x)| • w` for every `x`.
* `TauCeti.MulAction.exists_sum_smul_eq_iff_natCard_stabilizer_dvd`: for `A = ℕ`, such a weight
  exists if and only if every stabiliser order divides `c`.
* `MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd`: given homomorphisms `π : K →* Q`
  and `ψ : Δ →* Q` with `Δ` finite and `K` acting on `X`, existence of an equivariant `ℕ`-valued
  weight `u : X → Δ → ℕ` summing to `c` over `Δ` under the pointwise divisibility hypothesis
  `Nat.card (((stabilizer K q).map π).comap ψ) ∣ c`.

## Provenance

The finite-group weight follows `New.Patching.exists_orbit_weight` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic, PBC), and the
`Δ`-indexed equivariant weight `MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` is
adapted and generalized from `New.Patching.BaseLevel.exists_orbit_weight` in
`grh/src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean` (commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace TauCeti.MulAction

open _root_.MulAction

variable {G X : Type*} [Group G] [Fintype G] [MulAction G X]

/-- If `c` is a multiple `|Stab(x)| • w` for every `x`, some `u : X → A` satisfies
`∑_g u (g • x) = c` for every `x`. -/
theorem exists_sum_smul_eq_of_forall_exists_nsmul_eq {A : Type*} [AddCommMonoid A] {c : A}
    (hc : ∀ x : X, ∃ w : A, Nat.card (stabilizer G x) • w = c) :
    ∃ u : X → A, ∀ x, ∑ g : G, u (g • x) = c := by
  classical
  choose w hw using hc
  -- `u` is `w q.out` at the chosen representative `q.out` of each orbit `q` and `0` elsewhere.
  let W : orbitRel.Quotient G X → A := fun q ↦ w q.out
  let u : X → A := fun y ↦
    if y = (Quotient.mk (orbitRel G X) y).out then W (Quotient.mk (orbitRel G X) y) else 0
  refine ⟨u, fun x ↦ (sum_smul_eq_natCard_stabilizer_nsmul u x).trans ?_⟩
  have hout : orbitRel G X (Quotient.mk (orbitRel G X) x).out x := Quotient.mk_out x
  have hsum : ∑ᶠ y ∈ orbit G x, u y = W (Quotient.mk (orbitRel G X) x) :=
    finsum_mem_ite_eq_out_eq W (fun y hy ↦ Quotient.sound (orbitRel_apply.mpr hy))
      (orbitRel_apply.mp hout)
  rw [hsum, ← TauCeti.card_stabilizer_of_orbitRel hout]
  exact hw _

/-- A weight `u : X → A` with `∑_g u (g • x) = c` for every `x` exists if and only if `c` is a
multiple `|Stab(x)| • w` for every `x`. -/
theorem exists_sum_smul_eq_iff {A : Type*} [AddCommMonoid A] {c : A} :
    (∃ u : X → A, ∀ x, ∑ g : G, u (g • x) = c) ↔
      ∀ x : X, ∃ w : A, Nat.card (stabilizer G x) • w = c :=
  ⟨fun ⟨u, hu⟩ x ↦ ⟨_, (sum_smul_eq_natCard_stabilizer_nsmul u x).symm.trans (hu x)⟩,
    exists_sum_smul_eq_of_forall_exists_nsmul_eq⟩

/-- A weight `u : X → ℕ` with `∑_g u (g • x) = c` for every `x` exists if and only if every
stabiliser order divides `c`. -/
theorem exists_sum_smul_eq_iff_natCard_stabilizer_dvd {c : ℕ} :
    (∃ u : X → ℕ, ∀ x, ∑ g : G, u (g • x) = c) ↔ ∀ x : X, Nat.card (stabilizer G x) ∣ c :=
  exists_sum_smul_eq_iff.trans <| forall_congr' fun _ ↦
    ⟨fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩, fun ⟨w, hw⟩ ↦ ⟨w, hw.symm⟩⟩

end TauCeti.MulAction

namespace MonoidHom

open MulAction Subgroup

/-- If `K` acts on `X`, `π : K →* Q` and `ψ : Δ →* Q` are homomorphisms with `Δ` finite, and `c`
is divisible by `Nat.card (((stabilizer K q).map π).comap ψ)` for every `q : X`, then there is an
`ℕ`-valued weight `u : X → Δ → ℕ` satisfying `u (y⁻¹ • q) 1 = u q d` whenever `π y = ψ d⁻¹` and
`∑ d : Δ, u q d = c` for every `q : X`. -/
theorem exists_sum_eq_of_natCard_comap_map_stabilizer_dvd {K Q Δ X : Type*} [Group K] [Group Q]
    [Group Δ] [Fintype Δ] [MulAction K X] (π : K →* Q) {ψ : Δ →* Q} {c : ℕ}
    (h_dvd : ∀ q : X, Nat.card (((stabilizer K q).map π).comap ψ) ∣ c) :
    ∃ u : X → Δ → ℕ,
      (∀ (q : X) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : X, ∑ d : Δ, u q d = c := by
  classical
  have h_out : ∀ a : X, ∃ x : ψ.range.comap π,
      x • a = Quotient.out (Quotient.mk (orbitRel (ψ.range.comap π) X) a) := fun a ↦
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.mk_out (s := orbitRel (ψ.range.comap π) X) a))
  choose x hx using h_out
  let A (q : X) : Subgroup Q := (stabilizer K ((x q).val • q)).map π
  refine ⟨fun q d ↦ if π (x q).val / ψ d ∈ A q then c / Nat.card ((A q).comap ψ) else 0,
    fun q y d hy ↦ ?_, fun q ↦ ?_⟩
  · have h_point : (x (y⁻¹ • q)).val • y⁻¹ • q = (x q).val • q := by
      simp only [← Subgroup.smul_def, hx]
      have hy_mem : y ∈ ψ.range.comap π := ⟨d⁻¹, hy.symm⟩
      refine congrArg Quotient.out (Quotient.sound (MulAction.orbitRel_apply.mpr ?_))
      exact MulAction.mem_orbit_iff.mpr
        ⟨(⟨y, hy_mem⟩ : ψ.range.comap π)⁻¹, by simp [Subgroup.smul_def]⟩
    have hA : A (y⁻¹ • q) = A q := by
      simp only [A, h_point]
    have h_stab : (x (y⁻¹ • q)).val * y⁻¹ / (x q).val ∈ stabilizer K ((x q).val • q) := by
      simp [mul_smul, h_point, division_def]
    have h_mem : π ((x (y⁻¹ • q)).val * y⁻¹ / (x q).val) ∈ A q := mem_map_of_mem π h_stab
    have h_eq : π ((x (y⁻¹ • q)).val * y⁻¹ / (x q).val) * (π (x q).val / ψ d) =
        π (x (y⁻¹ • q)).val / ψ 1 := by
      simp [hy, div_eq_mul_inv, mul_assoc]
    have h_iff : π (x (y⁻¹ • q)).val / ψ 1 ∈ A (y⁻¹ • q) ↔ π (x q).val / ψ d ∈ A q := by
      rw [hA, ← h_eq, mul_mem_cancel_left h_mem]
    simp_rw [h_iff, hA]
  · have h_dvd' : Nat.card ((A q).comap ψ) ∣ c := h_dvd ((x q).val • q)
    obtain ⟨k, hk⟩ : ∃ k : Δ, ψ k = π (x q).val := (x q).property
    have h_cond (d : Δ) :
        π (x q).val / ψ ((Equiv.divLeft k).symm d) ∈ A q ↔ d ∈ (A q).comap ψ := by
      simp [← hk]
    rw [← (Equiv.divLeft k).symm.sum_comp]
    simp_rw [h_cond]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    have h_card : (Finset.univ.filter fun d : Δ ↦ d ∈ (A q).comap ψ).card =
        Nat.card ((A q).comap ψ) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [h_card]
    exact Nat.mul_div_cancel' h_dvd'

end MonoidHom
