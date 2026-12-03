/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Higman operators on coinduced representations

Given subgroups `Γ, K ≤ G`, a homomorphism `π : K →* Q`, an injective homomorphism `ψ : Δ →* Q`
from a finite group `Δ`, and a natural number `c` divisible by the order of every Mackey
stabilizer `Γ ∩ g K g⁻¹`, we construct an equivariant `ℕ`-valued weight on `G ⧸ Γ` summing
to `c` over `Δ` (`TauCeti.exists_sum_eq_of_natCard_mackeySubgroup_dvd`). Pointwise scaling by this
weight on a coinduced representation `Representation.coind φ ρ` produces an endomorphism `Ψ` that
commutes with `ker π`, preserves every pointwise `ℕ`-stable lattice, and satisfies the Higman norm
identity `∑ d : Δ, coind φ ρ (lift d)⁻¹ * Ψ * coind φ ρ (lift d) = c` for every section
`lift : Δ → K` of `ψ` along `π` (`Representation.exists_higman_operator_coind`).

## Main results

* `TauCeti.natCard_comap_map_stabilizer_dvd`: the preimage under an injective `ψ : Δ →* Q` of the
  `π`-image of the `K`-stabilizer of a coset `g Γ` has order dividing `|Γ ∩ g⁻¹ K g|`.
* `TauCeti.exists_sum_eq_of_natCard_mackeySubgroup_dvd`: existence of an equivariant `ℕ`-valued
  weight `u : G ⧸ Γ → Δ → ℕ` summing to `c` over `Δ`.
* `Representation.exists_higman_operator_coind`: existence of a pointwise `ℕ`-scaling Higman
  endomorphism `Ψ` on `coindV φ ρ` commuting with `ker π` whose `Δ`-conjugates sum to `c`.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181, §3.

## Provenance

Adapted and generalized from `New.Patching.BaseLevel.card_comap_map_stabilizer_dvd`,
`New.Patching.BaseLevel.exists_orbit_weight`, and `New.Patching.BaseLevel.exists_higman_operator`
in `grh/src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), there stated for complex algebraic modular forms on
definite unitary groups.
-/

public section

open MulAction Subgroup

namespace TauCeti

/-- For a coset `g Γ` in `G ⧸ Γ`, the preimage under an injective homomorphism `ψ : Δ →* Q` of the
`π`-image of the `K`-stabilizer of `g Γ` has cardinality dividing any multiple `c` of
`Nat.card (mackeySubgroup g⁻¹ K Γ)`. -/
theorem natCard_comap_map_stabilizer_dvd {G Q Δ : Type*} [Group G] [Group Q] [Group Δ]
    {Γ K : Subgroup G} (π : K →* Q) {ψ : Δ →* Q} (hψ : Function.Injective ψ) {c : ℕ}
    {g : G} (h_aut : Nat.card (mackeySubgroup g⁻¹ K Γ) ∣ c) :
    Nat.card (((stabilizer K (g : G ⧸ Γ)).map π).comap ψ) ∣ c := by
  have h_stab : Nat.card (stabilizer K (g : G ⧸ Γ)) ∣ c := by
    have h_card := natCard_mackeySubgroup_inv_subgroupOf Γ K g⁻¹
    rw [inv_inv] at h_card
    rw [stabilizer_eq_mackeySubgroup_subgroupOf, h_card]
    exact h_aut
  calc
    Nat.card (((stabilizer K (g : G ⧸ Γ)).map π).comap ψ)
      ∣ Nat.card ((stabilizer K (g : G ⧸ Γ)).map π) :=
        ((stabilizer K (g : G ⧸ Γ)).map π).card_comap_dvd_of_injective _ hψ
    _ ∣ Nat.card (stabilizer K (g : G ⧸ Γ)) := (stabilizer K (g : G ⧸ Γ)).card_map_dvd π
    _ ∣ c := h_stab

/-- If `π : K →* Q` is a homomorphism, `ψ : Δ →* Q` embeds a finite group `Δ` into `Q`, and `c`
is a common multiple of the orders of all Mackey stabilizers `Γ ∩ g K g⁻¹`, then there is an
`ℕ`-valued weight `u : G ⧸ Γ → Δ → ℕ` satisfying `u (y⁻¹ • q) 1 = u q d` whenever
`π y = ψ d⁻¹` and `∑ d : Δ, u q d = c` for every `q : G ⧸ Γ`. -/
theorem exists_sum_eq_of_natCard_mackeySubgroup_dvd {G Q Δ : Type*} [Group G] [Group Q] [Group Δ]
    [Fintype Δ] {Γ K : Subgroup G} (π : K →* Q) {ψ : Δ →* Q} (hψ : Function.Injective ψ)
    {c : ℕ} (h_aut : ∀ g : G, Nat.card (mackeySubgroup g K Γ) ∣ c) :
    ∃ u : G ⧸ Γ → Δ → ℕ,
      (∀ (q : G ⧸ Γ) (y : K) (d : Δ), π y = ψ d⁻¹ → u (y⁻¹ • q) 1 = u q d) ∧
      ∀ q : G ⧸ Γ, ∑ d : Δ, u q d = c := by
  classical
  have h_out : ∀ a : G ⧸ Γ, ∃ x : ψ.range.comap π,
      x • a = Quotient.out (Quotient.mk (orbitRel (ψ.range.comap π) (G ⧸ Γ)) a) := fun a ↦
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
      (Quotient.mk_out (s := orbitRel (ψ.range.comap π) (G ⧸ Γ)) a))
  choose x hx using h_out
  let A (q : G ⧸ Γ) : Subgroup Q := (stabilizer K ((x q).val • q)).map π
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
      rw [map_div, map_mul, map_inv, hy, map_inv, map_one, div_one, inv_inv,
        div_mul_div_cancel, mul_div_cancel_right]
    have h_iff : π (x (y⁻¹ • q)).val / ψ 1 ∈ A (y⁻¹ • q) ↔ π (x q).val / ψ d ∈ A q := by
      rw [hA, ← h_eq, mul_mem_cancel_left h_mem]
    simp_rw [h_iff, hA]
  · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective ((x q).val • q)
    have h_dvd : Nat.card ((A q).comap ψ) ∣ c := by
      simpa only [A, ← hg] using natCard_comap_map_stabilizer_dvd π hψ (h_aut g⁻¹)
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
    exact Nat.mul_div_cancel' h_dvd

end TauCeti

namespace Representation

open TauCeti

/-- **Higman operator on a coinduced representation.** Let `φ : H →* G`, `ρ` a representation of
`H` on `V` over a semiring `R`, `π : K →* Q` a homomorphism on a subgroup `K ≤ G`, and
`ψ : Δ →* Q` an injective homomorphism from a finite group `Δ`. If `c : ℕ` is divisible by the
order of every Mackey stabilizer `φ(H) ∩ g K g⁻¹`, then there exist a weight `w : G → ℕ` and an
`R`-linear endomorphism `Ψ` of `coindV φ ρ` acting pointwise by `w g • f g`, commuting with
`coind φ ρ` on `ker π`, and satisfying `∑ d : Δ, coind φ ρ (lift d)⁻¹ * Ψ * coind φ ρ (lift d) = c`
for every section `lift : Δ → K` of `ψ` along `π`. -/
theorem exists_higman_operator_coind {R H G Q Δ V : Type*} [Semiring R] [Group H] [Group G]
    [Group Q] [Group Δ] [Fintype Δ] [AddCommMonoid V] [Module R V]
    (φ : H →* G) (ρ : Representation R H V) {K : Subgroup G} (π : K →* Q)
    {ψ : Δ →* Q} (hψ : Function.Injective ψ) {c : ℕ}
    (h_aut : ∀ g : G, Nat.card (mackeySubgroup g K φ.range) ∣ c) :
    ∃ (w : G → ℕ) (Ψ : Module.End R (coindV φ ρ)),
      (∀ (f : coindV φ ρ) (g : G), (Ψ f).val g = w g • f.val g) ∧
      (∀ k : K, k ∈ π.ker → Commute (coind φ ρ k.val) Ψ) ∧
      ∀ (lift : Δ → K), (∀ d : Δ, π (lift d) = ψ d) →
        ∑ d : Δ, coind φ ρ (lift d).val⁻¹ * Ψ * coind φ ρ (lift d).val = c := by
  obtain ⟨u, h_shift, h_sum⟩ := exists_sum_eq_of_natCard_mackeySubgroup_dvd π hψ h_aut
  let w : G → ℕ := fun g ↦ u (QuotientGroup.mk g⁻¹) 1
  have hw_left (h : H) (g : G) : w (φ h * g) = w g := by
    have hq : (QuotientGroup.mk (φ h * g)⁻¹ : G ⧸ φ.range) = QuotientGroup.mk g⁻¹ := by
      rw [mul_inv_rev, QuotientGroup.eq]
      simp
    exact congrArg (fun q ↦ u q 1) hq
  have hw_mul (g : G) (y : K) (d : Δ) (hy : π y = ψ d⁻¹) :
      w (g * y.val) = u (QuotientGroup.mk g⁻¹) d := by
    have hq : (QuotientGroup.mk (g * y.val)⁻¹ : G ⧸ φ.range) = y⁻¹ • QuotientGroup.mk g⁻¹ := by
      rw [mul_inv_rev, Subgroup.smul_def, InvMemClass.coe_inv]
      rfl
    simpa only [w, hq] using h_shift (QuotientGroup.mk g⁻¹) y d hy
  let Ψ : Module.End R (coindV φ ρ) :=
    { toFun := fun f ↦
        ⟨fun g ↦ w g • f.val g, mem_coindV.mpr fun h g ↦ by
          rw [hw_left, mem_coindV.mp f.property, map_nsmul]⟩
      map_add' := fun f₁ f₂ ↦ Subtype.ext (funext fun g ↦ smul_add _ _ _)
      map_smul' := fun r f ↦ Subtype.ext (funext fun g ↦ smul_comm _ _ _) }
  refine ⟨w, Ψ, fun _ _ ↦ rfl, fun k hk ↦ ?_, fun lift hlift ↦ ?_⟩
  · ext f g
    have hk_w : w (g * k.val) = w g :=
      hw_mul g k 1 (by rw [MonoidHom.mem_ker.mp hk, inv_one, map_one])
    simp [Ψ, hk_w]
  · ext f g
    have h_term (d : Δ) :
        ((coind φ ρ (lift d).val⁻¹ * Ψ * coind φ ρ (lift d).val) f).val g =
          u (QuotientGroup.mk g⁻¹) d • f.val g := by
      have h_w : w (g * (lift d).val⁻¹) = u (QuotientGroup.mk g⁻¹) d :=
        hw_mul g (lift d)⁻¹ d (by rw [map_inv, map_inv, hlift])
      simp [Ψ, h_w]
    calc
      ((∑ d : Δ, coind φ ρ (lift d).val⁻¹ * Ψ * coind φ ρ (lift d).val) f).val g
        = ∑ d : Δ, ((coind φ ρ (lift d).val⁻¹ * Ψ * coind φ ρ (lift d).val) f).val g := by
          simp [LinearMap.sum_apply, Finset.sum_apply]
      _ = ∑ d : Δ, u (QuotientGroup.mk g⁻¹) d • f.val g := Finset.sum_congr rfl fun d _ ↦ h_term d
      _ = ((c : Module.End R (coindV φ ρ)) f).val g := by
          rw [← Finset.sum_smul, h_sum]
          simp [natCast_apply_eq_smul]

end Representation
