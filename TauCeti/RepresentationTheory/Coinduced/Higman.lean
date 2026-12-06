/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import TauCeti.RepresentationTheory.Coinduced
import TauCeti.GroupTheory.GroupAction.Orbit.StabilizerWeight

/-!
# Higman operators on coinduced representations

Given a group homomorphism `φ : H →* G`, a representation `ρ` of `H` over a semiring `R`, a
subgroup `K ≤ G`, homomorphisms `π : K →* Q` and `ψ : Δ →* Q` from a finite group `Δ`, and a
natural number `c` divisible by `Nat.card (((MulAction.stabilizer K q).map π).comap ψ)` for every
`q : G ⧸ φ.range` (in particular, via `MonoidHom.exists_sum_eq_of_natCard_mackeySubgroup_dvd`
in `TauCeti.RepresentationTheory.Induction.Mackey.Weight`, whenever `ψ` is injective and `c` is
divisible by every Mackey stabilizer order), pointwise scaling by the equivariant
`ℕ`-valued weight from `MonoidHom.exists_sum_eq_of_natCard_comap_map_stabilizer_dvd` produces a
weight `w : G → ℕ` and an `R`-linear endomorphism `Ψ` of `coindV φ ρ` acting pointwise by
`(Ψ f).val g = w g • f.val g`, commuting with `coind φ ρ` on `ker π`, and satisfying the Higman
norm identity `∑ d : Δ, coind φ ρ (lift d)⁻¹ * Ψ * coind φ ρ (lift d) = c` for every section
`lift : Δ → K` of `ψ` along `π` (`MonoidHom.exists_higman_operator_coind`).

## Main results

* `MonoidHom.exists_higman_operator_coind`: existence of a pointwise `ℕ`-scaling Higman
  endomorphism `Ψ` on `coindV φ ρ` commuting with `ker π` whose `Δ`-conjugates sum to `c`.

## References

* R. Taylor and A. Wiles, *Ring-theoretic properties of certain Hecke algebras*, Ann. of Math.
  141 (1995), 553–572.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. IHÉS 108 (2008), 1–181, §3.

## Provenance

Adapted and generalized from `New.Patching.BaseLevel.exists_higman_operator` in
`grh/src/Lib/GaloisRep/TaylorWiles.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), there stated for complex algebraic modular forms on
definite unitary groups.
-/

public section

open TauCeti Representation

namespace MonoidHom

/-- **Higman operator on a coinduced representation.** Let `φ : H →* G`, `ρ` a representation of
`H` on `V` over a semiring `R`, `π : K →* Q` a homomorphism on a subgroup `K ≤ G`, and
`ψ : Δ →* Q` a homomorphism from a finite group `Δ`. If `c : ℕ` is divisible by
`Nat.card (((MulAction.stabilizer K q).map π).comap ψ)` for every `q : G ⧸ φ.range`, then there
exist a weight `w : G → ℕ` and an `R`-linear endomorphism `Ψ` of `coindV φ ρ` acting pointwise by
`w g • f g`, commuting with `coind φ ρ` on `ker π`, and satisfying
`∑ d : Δ, coind φ ρ (lift d)⁻¹ * Ψ * coind φ ρ (lift d) = c` for every section `lift : Δ → K` of
`ψ` along `π`. -/
theorem exists_higman_operator_coind {R H G Q Δ V : Type*} [Semiring R] [Group H] [Group G]
    [Group Q] [Group Δ] [Fintype Δ] [AddCommMonoid V] [Module R V]
    (φ : H →* G) (ρ : Representation R H V) {K : Subgroup G} (π : K →* Q)
    {ψ : Δ →* Q} {c : ℕ}
    (h_dvd : ∀ q : G ⧸ φ.range, Nat.card (((MulAction.stabilizer K q).map π).comap ψ) ∣ c) :
    ∃ (w : G → ℕ) (Ψ : Module.End R (coindV φ ρ)),
      (∀ (f : coindV φ ρ) (g : G), (Ψ f).val g = w g • f.val g) ∧
      (∀ k : K, k ∈ π.ker → Commute (coind φ ρ k.val) Ψ) ∧
      ∀ (lift : Δ → K), (∀ d : Δ, π (lift d) = ψ d) →
        ∑ d : Δ, coind φ ρ (lift d).val⁻¹ * Ψ * coind φ ρ (lift d).val = c := by
  obtain ⟨u, h_shift, h_sum⟩ := exists_sum_eq_of_natCard_comap_map_stabilizer_dvd π h_dvd
  let w : G → ℕ := fun g ↦ u (QuotientGroup.mk g⁻¹) 1
  have hw_left (h : H) (g : G) : w (φ h * g) = w g := by
    have hq : (QuotientGroup.mk (φ h * g)⁻¹ : G ⧸ φ.range) = QuotientGroup.mk g⁻¹ := by
      rw [mul_inv_rev, QuotientGroup.eq]
      simp
    exact congrArg (fun q ↦ u q 1) hq
  have hw_mul (g : G) (y : K) (d : Δ) (hy : π y = ψ d⁻¹) :
      w (g * y.val) = u (QuotientGroup.mk g⁻¹) d := by
    have hq : (QuotientGroup.mk (g * y.val)⁻¹ : G ⧸ φ.range) = y⁻¹ • QuotientGroup.mk g⁻¹ := by
      rw [mul_inv_rev, Subgroup.smul_def, InvMemClass.coe_inv, MulAction.Quotient.smul_mk,
        smul_eq_mul]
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

end MonoidHom
