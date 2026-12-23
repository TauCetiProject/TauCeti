/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Over
public import TauCeti.Algebra.Algebra.Equiv
public import TauCeti.GroupTheory.FixedSubgroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.GroupTheory.FixedSubgroup.Orbit
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Primes above a completely split prime fixed by an involution

Let `E/K` be a Galois extension of number fields and `𝔭` a prime of `K` that splits completely in
`E`, so that `Gal(E/K)` acts freely and transitively on the primes of `E` above `𝔭`. A ring
automorphism `σ` of `E` restricting to an automorphism `τ` of `K` with `τ 𝔭 = 𝔭` permutes these
primes, and `σ (g P) = (σ g σ⁻¹) (σ P)` for `g ∈ Gal(E/K)`. If `σ` is an involution and `[E : K]`
is odd, then `σ` fixes some prime `P₀` above `𝔭`, and the primes fixed by `σ` are the `g P₀` with
`σ g σ⁻¹ = g`. So `σ` fixes exactly one prime above `𝔭` exactly when conjugation by `σ` fixes only
the identity of `Gal(E/K)`
(`TauCeti.NumberField.existsUnique_mem_primesOver_map_eq_self_iff_fixedSubgroup_eq_bot`).

This is the counting argument behind the criterion of Feng, Galatius and Venkatesh for the primes
above `p` fixed by complex conjugation in the `p`-Hilbert class field of `ℚ(ζ_{p ^ n})`, where
`𝔭 = (1 - ζ)` is principal and so splits completely.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, Remark 7.9.
-/

public section

open NumberField

namespace TauCeti.NumberField

variable {K E : Type*} [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]
  [IsGalois K E]

/-- **Primes above a completely split prime fixed by an involution.** Let `E/K` be a Galois
extension of number fields of odd degree in which a prime `𝔭` of `K` splits completely, and `σ`
an involution of `E` restricting to an automorphism `τ` of `K` with `τ 𝔭 = 𝔭`. Then `σ` fixes
exactly one prime of `E` above `𝔭` exactly when conjugation by `σ` fixes only the identity of
`Gal(E/K)`. -/
theorem existsUnique_mem_primesOver_map_eq_self_iff_fixedSubgroup_eq_bot {τ : K ≃+* K}
    {σ : E ≃+* E} (hσ : ∀ x, σ (σ x) = x)
    (hτ : ∀ x : K, σ (algebraMap K E x) = algebraMap K E (τ x)) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.map (RingOfIntegers.mapRingEquiv τ) = 𝔭)
    (hsplit : (𝔭.primesOver (𝓞 E)).ncard = Module.finrank K E)
    (hodd : Odd (Module.finrank K E)) :
    (∃! P, P ∈ 𝔭.primesOver (𝓞 E) ∧ P.map (RingOfIntegers.mapRingEquiv σ) = P) ↔
      fixedSubgroup (RingEquiv.algAutCongr τ σ hτ : Gal(E/K) →* Gal(E/K)) = ⊥ := by
  -- `σ` maps the primes above `𝔭` to the primes above `τ 𝔭 = 𝔭`.
  have hmap (P : 𝔭.primesOver (𝓞 E)) :
      P.val.map (RingOfIntegers.mapRingEquiv σ) ∈ 𝔭.primesOver (𝓞 E) := by
    obtain ⟨_, _⟩ := P.property
    refine ⟨Ideal.map_isPrime_of_equiv _, ⟨?_⟩⟩
    rw [← Ideal.comap_symm, RingEquiv.under_comap_mapRingEquiv_symm τ σ hτ,
      ← Ideal.over_def P.val 𝔭, h𝔭]
  -- It does so semilinearly for the conjugation `g ↦ σ g σ⁻¹`.
  let Φ : 𝔭.primesOver (𝓞 E) →ₑ[(RingEquiv.algAutCongr τ σ hτ : Gal(E/K) →* Gal(E/K))]
      𝔭.primesOver (𝓞 E) :=
    { toFun P := ⟨_, hmap P⟩
      map_smul' g P := Subtype.ext <| by
        simp only [TauCeti.coe_smul_primesOver_ringOfIntegers, smul_ideal_eq_map_mapRingEquiv,
          Ideal.map_map]
        refine congrArg (Ideal.map · P.val) (RingHom.ext fun x ↦ RingOfIntegers.ext ?_)
        simp }
  have hΦ (P : 𝔭.primesOver (𝓞 E)) :
      (Φ P : Ideal (𝓞 E)) = P.val.map (RingOfIntegers.mapRingEquiv σ) := rfl
  -- As `𝔭` splits completely, `Gal(E/K)` acts freely on the primes above it.
  have hstab (P : 𝔭.primesOver (𝓞 E)) : MulAction.stabilizer Gal(E/K) P = ⊥ := by
    obtain ⟨_, _⟩ := P.property
    rw [TauCeti.stabilizer_primesOver_ringOfIntegers]
    exact (NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot K E 𝔭 P.val).mp hsplit
  -- `Φ` is an involution of a set with `[E : K]` elements, an odd number, so it has a fixed point.
  have hσσ : (RingOfIntegers.mapRingEquiv σ : 𝓞 E →+* 𝓞 E).comp
      (RingOfIntegers.mapRingEquiv σ) = RingHom.id (𝓞 E) :=
    RingHom.ext fun x ↦ RingOfIntegers.ext (by simp [hσ])
  have hinv : Function.Involutive Φ := fun P ↦ Subtype.ext <| by
    rw [hΦ, hΦ, Ideal.map_map, hσσ, Ideal.map_id]
  have := (Set.finite_of_ncard_ne_zero (hsplit ▸ Module.finrank_pos.ne')).fintype
  have hcard : ¬ 2 ∣ Fintype.card (𝔭.primesOver (𝓞 E)) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hsplit]
    exact hodd.not_two_dvd_nat
  obtain ⟨P₀, hP₀⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) hcard
    (σ := Function.Involutive.toPerm _ hinv) (Equiv.ext fun P ↦ hinv P)
  rw [← MulActionHom.existsUnique_map_eq_self_iff_fixedSubgroup_eq_bot Φ hP₀ (hstab P₀)]
  constructor
  · rintro ⟨P, ⟨hP, hfix⟩, huniq⟩
    refine ⟨⟨P, hP⟩, Subtype.ext ((hΦ _).trans hfix), fun Q hQ ↦ Subtype.ext ?_⟩
    exact huniq Q.val ⟨Q.property, (hΦ Q).symm.trans (congrArg Subtype.val hQ)⟩
  · rintro ⟨P, hP, huniq⟩
    refine ⟨P.val, ⟨P.property, (hΦ P).symm.trans (congrArg Subtype.val hP)⟩,
      fun Q ⟨hQ, hQ'⟩ ↦ ?_⟩
    exact congrArg Subtype.val (huniq ⟨Q, hQ⟩ (Subtype.ext ((hΦ _).trans hQ')))

end TauCeti.NumberField
