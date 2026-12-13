/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.Chebotarev.Density.FixedField

/-!
# The Chebotarev density theorem

Let `L / K` be a finite Galois extension of number fields with group `G`, and let `C` be a
conjugacy class of `G`. The primes of `𝓞 K` whose Frobenius in `L` lies in `C` have Dirichlet
density `#C / #G`.

## Main results

* `NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet`: the Chebotarev density theorem,
  for Dirichlet density.
* `NumberField.Chebotarev.hasDirichletDensity_splitCompletely`: the primes that split completely in
  `L` have Dirichlet density `1 / #Gal(L/K)`.
* `NumberField.Chebotarev.infinite_frobeniusPrimeSet`: every conjugacy class of `Gal(L/K)` is the
  Frobenius class of infinitely many primes of `𝓞 K`.
* `NumberField.Chebotarev.hasDirichletDensity_biUnion_frobeniusPrimeSet_mk`: for a subset `X` of
  `Gal(L/K)` closed under conjugation, the primes whose Frobenius lies in `X` have Dirichlet density
  `#X / #G`.
* `NumberField.Chebotarev.hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet`: a set of
  primes differing from a Frobenius fibre in finitely many primes has Dirichlet density `δ` exactly
  when `δ = #C / #G`.

## References

* R. Sharifi, *Algebraic Number Theory*, Theorem 7.2.2.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
-/

public section

open scoped NumberField symmDiff

namespace NumberField.Chebotarev

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- **The Chebotarev density theorem.** For a finite Galois extension `L / K` of number fields
and a conjugacy class `C` of `Gal(L/K)`, the primes of `𝓞 K` whose Frobenius in `L` lies in `C`
have Dirichlet density `#C / #Gal(L/K)`. -/
theorem hasDirichletDensity_frobeniusPrimeSet (C : ConjClasses (L ≃ₐ[K] L)) :
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L C)
      ((Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  refine hasDirichletDensity_frobeniusPrimeSet_of_fixedField _ σ ConjClasses.mem_carrier_mk ?_
  exact AlgEquiv.card_algEquiv_fixedField_zpowers σ ▸ hasDirichletDensity_abelianFrobenius _ L
    σ.fixedField_zpowers_mul_comm σ.toFixedFieldAlgEquiv

/-- **The completely split primes have density `1 / #Gal(L/K)`.** The primes of `𝓞 K` that split
completely in `L`, whose Frobenius class is trivial, have Dirichlet density `1 / #Gal(L/K)`. This
is `hasDirichletDensity_frobeniusPrimeSet` for the class of the identity. The same density, in the
form `1 / [L : K]`, is `hasDirichletDensity_frobeniusPrimeSet_one`, which is proved directly by
counting primes and is used before this theorem is available. -/
theorem hasDirichletDensity_splitCompletely :
    NumberField.Set.HasDirichletDensity (frobeniusPrimeSet K L 1)
      (1 / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  simpa [ConjClasses.one_eq_mk_one] using hasDirichletDensity_frobeniusPrimeSet K L 1

/-- **Every Frobenius class occurs infinitely often.** For every conjugacy class `C` of
`Gal(L/K)`, infinitely many primes of `𝓞 K` are unramified in `L` with Frobenius class `C`. -/
theorem infinite_frobeniusPrimeSet (C : ConjClasses (L ≃ₐ[K] L)) :
    (frobeniusPrimeSet K L C).Infinite :=
  (hasDirichletDensity_frobeniusPrimeSet K L C).infinite
    (C.card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))

variable {K L} in
open scoped Classical in
/-- **The Chebotarev density theorem for a union of classes.** For a subset `X` of `Gal(L/K)`
closed under conjugation, the primes of `𝓞 K` whose Frobenius in `L` lies in `X` have Dirichlet
density `#X / #Gal(L/K)`. -/
theorem hasDirichletDensity_biUnion_frobeniusPrimeSet_mk {X : Set (L ≃ₐ[K] L)}
    (hX : ∀ σ ∈ X, ∀ τ, IsConj σ τ → τ ∈ X) :
    NumberField.Set.HasDirichletDensity (⋃ σ ∈ X, frobeniusPrimeSet K L (ConjClasses.mk σ))
      ((Nat.card X : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ)) := by
  have h := NumberField.Set.hasDirichletDensity_biUnion_finset
    (s := Finset.univ.filter (fun C : ConjClasses (L ≃ₐ[K] L) ↦ C.carrier ⊆ X))
    (fun C _ ↦ hasDirichletDensity_frobeniusPrimeSet K L C)
    ((pairwise_disjoint_frobeniusPrimeSet K L).set_pairwise _)
  rw [← Finset.sum_div, ← Nat.cast_sum, ConjClasses.sum_card_carrier_eq_card hX] at h
  convert h using 1
  -- The classes meeting `X` are those contained in it.
  ext 𝔭
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  refine ⟨fun ⟨σ, hσ, h𝔭⟩ ↦ ⟨_, fun τ hτ ↦ hX σ hσ τ ?_, h𝔭⟩, fun ⟨C, hC, h𝔭⟩ ↦ ?_⟩
  · exact (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hτ)).symm
  · obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    exact ⟨σ, hC ConjClasses.mem_carrier_mk, h𝔭⟩

variable {K L} in
/-- **Chebotarev density up to finitely many primes.** A set `S` of primes of `𝓞 K` that differs
from the Frobenius fibre of a conjugacy class `C` of `Gal(L/K)` in only finitely many primes has
Dirichlet density `δ` if and only if `δ = #C / #Gal(L/K)`. -/
theorem hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet
    {S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} {C : ConjClasses (L ≃ₐ[K] L)} {δ : ℝ}
    (hS : (S ∆ frobeniusPrimeSet K L C).Finite) :
    NumberField.Set.HasDirichletDensity S δ ↔
      δ = (Nat.card C.carrier : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) := by
  have hC := hasDirichletDensity_frobeniusPrimeSet K L C
  rw [NumberField.Set.hasDirichletDensity_iff_of_finite_symmDiff hS]
  exact ⟨fun h ↦ h.unique hC, fun h ↦ h ▸ hC⟩

open Filter IsDedekindDomain in
variable {K L} in
/-- A property determined by a Frobenius class holds outside finitely many primes exactly when
it holds on every class. -/
theorem eventually_cofinite_iff_forall_frobeniusClass
    {P : HeightOneSpectrum (𝓞 K) → Prop} {S : ConjClasses (L ≃ₐ[K] L) → Prop}
    (h : ∀ {v C}, v ∈ frobeniusPrimeSet K L C → (P v ↔ S C)) :
    (∀ᶠ v in cofinite, P v) ↔ ∀ C, S C := by
  constructor
  · intro hp C
    obtain ⟨v, hv, hP⟩ :=
      ((infinite_frobeniusPrimeSet K L C).frequently_cofinite.and_eventually hp).exists
    exact (h hv).mp hP
  · intro hC
    filter_upwards [(ramifiedPrimes K L).eventually_cofinite_notMem] with v hv
    obtain ⟨C, hvC, -⟩ := existsUnique_mem_frobeniusPrimeSet hv
    exact (h hvC).mpr (hC C)

end NumberField.Chebotarev
