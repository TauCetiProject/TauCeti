/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Tower
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Finrank
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.NumberField.Cyclotomic.DyadicSplitting
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.Ideal.CountingOver
import TauCeti.RingTheory.Ideal.PrimesOver

/-!
# Auxiliary prime counts over the dyadic cyclotomic tower

Adjoining a fixed number field to the full dyadic cyclotomic tower multiplies the number of
primes over `q ≡ 3 mod 4` by at most the degree of the field. The finite-layer splitting law
bounds every layer; the bound on finite counts gives stabilization under contraction. In
particular adjoining one rational square root costs at most a further factor of two. These
bounds control the numbers of places supporting ramification in quadratic steps over a
cyclotomic tower.

The application to primes `3 mod 8` and `7 mod 16` is the dyadic rank argument in Levent
Alpöge's [formalization of Dirichlet GRH](https://github.com/leanprover-community/riemann-hypothesis).
The finite-layer count and contraction argument build on
`TauCeti.NumberField.ncard_primesOver_two_pow_of_mod_four_eq_three` and the proof of its
full-tower counterpart.
-/

public section

open Ideal Module NumberField TauCeti
open scoped NumberField

namespace IntermediateField

variable {L : Type*} [Field L] [CharZero L]

/-- In a compositum with a finite dyadic cyclotomic layer, each prime of the layer has at
most `[M : ℚ]` primes above it. For `q ≡ 3 mod 4` this gives a bound in terms of the exact count
at the dyadic layer. -/
theorem ncard_primesOver_sup_dyadic_le (M F : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] {n q : ℕ} [IsCyclotomicExtension {2 ^ n} ℚ F] [Fact q.Prime]
    (hq : q % 4 = 3) :
    ((span {(q : ℤ)}).primesOver (𝓞 ↥(F ⊔ M))).ncard ≤
      2 ^ min (n - 2) (multiplicity 2 (q + 1) - 1) * finrank ℚ M := by
  have : NumberField F := IsCyclotomicExtension.numberField {2 ^ n} ℚ F
  have : NumberField (F ⊔ M : IntermediateField ℚ L) :=
    { to_finiteDimensional := finiteDimensional_sup F M }
  let : Algebra F (F ⊔ M : IntermediateField ℚ L) := (inclusion le_sup_left).toAlgebra
  let : IsScalarTower ℚ F (F ⊔ M : IntermediateField ℚ L) :=
    IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  let p : Ideal ℤ := span {(q : ℤ)}
  have : p.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have hrank : finrank F (F ⊔ M : IntermediateField ℚ L) ≤ finrank ℚ M := by
    have hpos : 0 < (⊥ : IntermediateField ℚ L).relfinrank F := by
      rw [relfinrank_bot_left]
      exact finrank_pos
    have h := relfinrank_sup_le_of_le (M := M) (bot_le : ⊥ ≤ F) hpos
    rw [bot_sup_eq, relfinrank_bot_left, relfinrank_eq_finrank_of_le le_sup_left] at h
    exact h
  have hcount := p.ncard_primesOver_le_mul_of_tower (S := 𝓞 F) (T := 𝓞 ↥(F ⊔ M))
    (IsDedekindDomain.primesOver_finite p (𝓞 F)) fun P _ ↦
      (RamificationInertia.ncard_primesOver_le_finrank (S := 𝓞 ↥(F ⊔ M)) P).trans
        ((IsFractionRing.finrank_eq (𝓞 F) F (𝓞 ↥(F ⊔ M)) ↥(F ⊔ M)).symm.trans_le hrank)
  have hF : (p.primesOver (𝓞 F)).ncard = 2 ^ min (n - 2) (multiplicity 2 (q + 1) - 1) :=
    TauCeti.NumberField.ncard_primesOver_two_pow_of_mod_four_eq_three (K := F) (m := n) hq
  exact hF ▸ hcount

/-- In the compositum of a number field and the full dyadic cyclotomic tower, the primes above
`q ≡ 3 mod 4` form a finite set of size at most `2^(v₂(q+1)-1) * [M : ℚ]`. No disjointness
between the field and the tower is assumed. -/
theorem finite_ncard_primesOver_sup_dyadicTower_le
    [∀ n : ℕ, HasEnoughRootsOfUnity L (2 ^ n)] (M : IntermediateField ℚ L)
    [FiniteDimensional ℚ M] {q : ℕ} [Fact q.Prime] (hq : q % 4 = 3) :
    let P := (span {(q : ℤ)}).primesOver (𝓞 ↥(cyclotomicTower 2 ℚ L ⊔ M))
    P.Finite ∧ P.ncard ≤ 2 ^ (multiplicity 2 (q + 1) - 1) * finrank ℚ M := by
  let E := cyclotomicTower 2 ℚ L ⊔ M
  let F (n : ℕ) := adjoin ℚ {x : L | x ^ 2 ^ n = 1}
  let D (n : ℕ) := F n ⊔ M
  have hFE (n : ℕ) : D n ≤ E := sup_le_sup_right (adjoin_pow_eq_one_le_cyclotomicTower 2 ℚ L n) M
  let g (n : ℕ) : 𝓞 (D n) →ₐ[ℤ] 𝓞 E :=
    (RingOfIntegers.mapRingHom (inclusion (hFE n)).toRingHom).toIntAlgHom
  let S (n : ℕ) := (g n).range
  have hg (n : ℕ) (y : 𝓞 (D n)) : (((g n y : 𝓞 E) : E) : L) = ((y : D n) : L) := by
    simp [g, RingOfIntegers.mapRingHom_apply, coe_inclusion]
  have hmem (n : ℕ) (y : 𝓞 E) : y ∈ S n ↔ ((y : E) : L) ∈ D n := by
    constructor
    · rintro ⟨z, rfl⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hg]
      exact (z : D n).property
    · intro hy
      let z : D n := ⟨((y : E) : L), hy⟩
      have hz : IsIntegral ℤ z :=
        (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ (D n) L) Subtype.val_injective).mp
          (y.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ E L))
      exact ⟨⟨z, hz⟩, RingOfIntegers.ext (Subtype.ext (hg n ⟨z, hz⟩))⟩
  have hmono : Monotone D := fun _ _ hij ↦ sup_le_sup_right (monotone_adjoin_pow_eq_one 2 ℚ L hij) M
  have hsup : E = ⨆ n, D n := by simp only [E, D, cyclotomicTower_eq_iSup, iSup_sup, F]
  have hcover (y : 𝓞 E) : ∃ n, y ∈ S n := by
    have hy : ((y : E) : L) ∈ ⨆ n, D n := hsup ▸ (y : E).property
    rw [← SetLike.mem_coe, coe_iSup_of_directed hmono.directed_le, Set.mem_iUnion] at hy
    exact hy.imp fun n hn ↦ (hmem n y).mpr hn
  let p : Ideal ℤ := span {(q : ℤ)}
  have : p.IsMaximal := Int.ideal_span_isMaximal_of_prime q
  have hbound (n : ℕ) : (p.primesOver (S n)).Finite ∧ (p.primesOver (S n)).ncard ≤
      2 ^ (multiplicity 2 (q + 1) - 1) * finrank ℚ M := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot L (2 ^ n)
    let : IsCyclotomicExtension {2 ^ n} ℚ (F n) := by
      rw [Subsingleton.elim (DivisionRing.toRatAlgebra : Algebra ℚ (F n)) (F n).algebra']
      exact hζ.isCyclotomicExtension_adjoin_nth_roots (K := ℚ)
    have : NumberField (F n) := IsCyclotomicExtension.numberField {2 ^ n} ℚ (F n)
    have : NumberField (D n) := { to_finiteDimensional := finiteDimensional_sup (F n) M }
    have hgn : Function.Injective (g n) := fun x y h ↦ RingOfIntegers.ext <| Subtype.ext <| by
      rw [← hg, ← hg, h]
    have e := AlgEquiv.ofInjective (g n) hgn
    have hfin : (p.primesOver (S n)).Finite := by
      rw [← p.image_comap_primesOver e.symm.toAlgHom e.symm.injective
        (RingHom.isIntegral_of_surjective _ e.symm.surjective)]
      exact (IsDedekindDomain.primesOver_finite p (𝓞 (D n))).image _
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2)
      (min_le_right (n - 2) (multiplicity 2 (q + 1) - 1))
    exact ⟨hfin, (p.ncard_primesOver_congr e).trans_le
      ((M.ncard_primesOver_sup_dyadic_le (F n) (n := n) hq).trans (Nat.mul_le_mul_right _ hpow))⟩
  obtain ⟨n, hn⟩ := p.exists_bijOn_under_primesOver_of_bounded_ncard S
    (fun i j hij _ hy ↦ (hmem j _).mpr (hmono hij ((hmem i _).mp hy))) hcover hbound
  exact ⟨Set.Finite.of_injOn hn.mapsTo hn.injOn (hbound n).1, hn.ncard_eq.trans_le (hbound n).2⟩

end IntermediateField
