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
import Mathlib.GroupTheory.FixedPointFree
import TauCeti.GroupTheory.FixedSubgroup.Orbit.Basic
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.RamificationInertia.Galois

/-!
# Primes above a completely split prime fixed by an automorphism

Let `E/K` be a Galois extension of number fields and `𝔭` a prime of `K` that splits completely in
`E`, so that `Gal(E/K)` acts freely and transitively on the primes of `E` above `𝔭`. A ring
automorphism `σ` of `E` restricting to an automorphism `τ` of `K` with `τ 𝔭 = 𝔭` permutes these
primes, and `σ (g P) = (σ g σ⁻¹) (σ P)` for `g ∈ Gal(E/K)`. If `σ` fixes a prime `P₀` above `𝔭`,
the primes fixed by `σ` are the `g P₀` with `σ g σ⁻¹ = g`. If conjugation by `σ` fixes only the
identity of `Gal(E/K)`, then `g ↦ g⁻¹ (σ g σ⁻¹)` is a bijection of this finite group, and `σ` does
fix some prime above `𝔭`. So `σ` fixes exactly one prime above `𝔭` exactly when conjugation by `σ`
fixes only the identity of `Gal(E/K)`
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

variable {K E : Type*} [Field K] [Field E] [NumberField E] [Algebra K E]
  [IsGalois K E]

/-- **Primes above a completely split prime fixed by an automorphism.** Let `E/K` be a Galois
extension of number fields in which a prime `𝔭` of `K` splits completely, and `σ` a ring
automorphism of `E` restricting to an automorphism `τ` of `K` with `τ 𝔭 = 𝔭`. Then `σ` fixes
exactly one prime of `E` above `𝔭` exactly when conjugation by `σ` fixes only the identity of
`Gal(E/K)`. -/
theorem existsUnique_mem_primesOver_map_eq_self_iff_fixedSubgroup_eq_bot {τ : K ≃+* K}
    {σ : E ≃+* E} (hτ : ∀ x : K, σ (algebraMap K E x) = algebraMap K E (τ x)) {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭.map (RingOfIntegers.mapRingEquiv τ) = 𝔭)
    (hsplit : (𝔭.primesOver (𝓞 E)).ncard = Module.finrank K E) :
    (∃! P, P ∈ 𝔭.primesOver (𝓞 E) ∧ P.map (RingOfIntegers.mapRingEquiv σ) = P) ↔
      fixedSubgroup (RingEquiv.algAutCongr τ σ hτ : Gal(E/K) →* Gal(E/K)) = ⊥ := by
  have : CharZero K := (algebraMap K E).charZero
  have : NumberField K := NumberField.of_tower ℚ E K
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
  have hiff (P : 𝔭.primesOver (𝓞 E)) (hP : Φ P = P) :=
    Φ.existsUnique_map_eq_self_iff_fixedSubgroup_eq_bot hP (hstab P)
  have htrans : (∃! P, P ∈ 𝔭.primesOver (𝓞 E) ∧ P.map (RingOfIntegers.mapRingEquiv σ) = P) ↔
      ∃! P : 𝔭.primesOver (𝓞 E), Φ P = P := by
    simp only [Subtype.ext_iff, hΦ]
    exact Equiv.existsUnique_subtype_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  rw [htrans]
  refine ⟨fun h ↦ (hiff _ h.exists.choose_spec).mp h, fun h ↦ ?_⟩
  -- If conjugation by `σ` fixes only the identity, its Lang map is injective on the finite group
  -- `Gal(E/K)`, hence surjective, so `Φ` has a fixed point.
  have : Nonempty (𝔭.primesOver (𝓞 E)) :=
    (Set.nonempty_of_ncard_ne_zero (hsplit ▸ Module.finrank_pos.ne')).to_subtype
  have hfree : MonoidHom.FixedPointFree
      (RingEquiv.algAutCongr τ σ hτ : Gal(E/K) →* Gal(E/K)) := fun g hg ↦
    (Subgroup.eq_bot_iff_forall _).mp h g (mem_fixedSubgroup.mpr hg)
  obtain ⟨P₀, hP₀⟩ := Φ.nonempty_fixedPoints fun a ↦ by
    obtain ⟨g, rfl⟩ := hfree.commutatorMap_surjective a
    exact ⟨g⁻¹, by simp [div_eq_mul_inv]⟩
  exact (hiff P₀ hP₀).mpr h

end TauCeti.NumberField
