/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.DirichletDensity
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.DirichletDensityBounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Abelian
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.NumberTheory.Chebotarev.Density.FixedField
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.SplittingField
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.RingTheory.DedekindDomain.PrimesAbove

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
* `NumberField.Chebotarev.infinite_setOf_isArithFrobAt`: every element of `Gal(L/K)` occurs as
  arithmetic Frobenius at infinitely many primes of `𝓞 L`.
* `NumberField.Chebotarev.infinite_image_absNorm_frobeniusPrimeSet_sdiff`: over `ℚ`, the norms of
  the primes in a Frobenius fibre are infinitely many rational primes, also outside a finite set.
* `NumberField.Chebotarev.infinite_setOf_of_forall_mem_frobeniusPrimeSet`: infinitely many natural
  numbers satisfy `P` if, for every finite Galois extension `N / ℚ` containing a given number field
  and a primitive `ℓ`-th root of unity and every Frobenius element `σ` of `N` above a fixed prime
  `p`, the norms other than `ℓ` of the primes in the Frobenius fibre of `σ` satisfy `P`.
* `NumberField.Chebotarev.hasDirichletDensity_biUnion_frobeniusPrimeSet_mk`: for a subset `X` of
  `Gal(L/K)` closed under conjugation, the primes whose Frobenius lies in `X` have Dirichlet density
  `#X / #G`.
* `NumberField.Chebotarev.hasDirichletDensity_iff_of_finite_symmDiff_frobeniusPrimeSet`: a set of
  primes differing from a Frobenius fibre in finitely many primes has Dirichlet density `δ` exactly
  when `δ = #C / #G`.
* `NumberField.Chebotarev.one_sub_mul_card_le_card_of_isUpperDirichletDensityBound`: if every
  unramified prime outside an exceptional set of upper Dirichlet density at most `η` has its
  Frobenius elements in a subset `X`, then `(1 - η) #G ≤ #X`.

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

open IsDedekindDomain in
variable {K L} in
omit [NumberField K] in
/-- Each element of a finite Galois group occurs as arithmetic Frobenius at infinitely
many primes of the extension field. -/
theorem infinite_setOf_isArithFrobAt (σ : Gal(L/K)) :
    {Q : HeightOneSpectrum (𝓞 L) | IsArithFrobAt (𝓞 K) σ Q.asIdeal}.Infinite := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := NumberField.of_tower ℚ L K
  apply Set.Infinite.of_image (f := HeightOneSpectrum.under (𝓞 K))
  refine (infinite_frobeniusPrimeSet K L (ConjClasses.mk σ)).mono ?_
  intro v hv
  obtain ⟨⟨Q, hQ, hQv⟩, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hv
  exact ⟨⟨Q, hQ, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q⟩, hσ,
    HeightOneSpectrum.under_eq_iff_liesOver.mpr hQv⟩

/-- **Every Frobenius class over `ℚ` occurs at infinitely many rational primes.** For a finite
Galois extension `N / ℚ` and a conjugacy class `C` of `Gal(N/ℚ)`, infinitely many natural numbers
outside a given finite set are norms of primes with Frobenius class `C`. -/
theorem infinite_image_absNorm_frobeniusPrimeSet_sdiff {N : Type*} [Field N] [NumberField N]
    [IsGalois ℚ N] (C : ConjClasses (N ≃ₐ[ℚ] N)) {s : Set ℕ} (hs : s.Finite) :
    ((fun v ↦ Ideal.absNorm v.asIdeal) '' frobeniusPrimeSet ℚ N C \ s).Infinite :=
  ((infinite_frobeniusPrimeSet ℚ N C).image
    Rat.HeightOneSpectrum.absNorm_asIdeal_injective.injOn).sdiff hs

/-- **Transfer along Frobenius fibres.** Let `L` be a number field, `ℓ > 0` and `p` a prime.
Suppose that, for every finite Galois extension `N / ℚ` containing `L` and a primitive `ℓ`-th root
of unity and every Frobenius element `σ` at a prime of `N` above `p`, the norms other than `ℓ` of
the primes in the Frobenius fibre of `σ` satisfy `P`. Then infinitely many natural numbers satisfy
`P`. -/
theorem infinite_setOf_of_forall_mem_frobeniusPrimeSet (L : Type*) [Field L] [NumberField L]
    {P : ℕ → Prop} {p : ℕ} (hp : p.Prime) (ℓ : ℕ) [NeZero ℓ]
    (h : ∀ (N : Type) [Field N] [NumberField N] [IsGalois ℚ N] [Algebra L N] {ζ : N},
      IsPrimitiveRoot ζ ℓ → ∀ (Q₀ : Ideal (𝓞 N)) [Q₀.IsPrime] [Q₀.LiesOver (Ideal.span {(p : ℤ)})]
      {σ : N ≃ₐ[ℚ] N}, IsArithFrobAt ℤ σ Q₀ →
      ∀ v ∈ frobeniusPrimeSet ℚ N (ConjClasses.mk σ), Ideal.absNorm v.asIdeal ≠ ℓ →
        P (Ideal.absNorm v.asIdeal)) :
    {q | P q}.Infinite := by
  -- Embed `L` in a finite Galois extension `N / ℚ` containing a primitive `ℓ`-th root of unity.
  obtain ⟨N, _, _, _, i, ζ, hζ⟩ := exists_isGalois_algHom_isPrimitiveRoot L ℓ
  let _ : Algebra L N := i.toRingHom.toAlgebra
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q₀, hQ₀⟩ : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 N)).Nonempty :=
    Set.nonempty_coe_sort.mp inferInstance
  have := hQ₀.1
  have := hQ₀.2
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt_int_of_liesOver (K := N) (p := p) Q₀
  refine (infinite_image_absNorm_frobeniusPrimeSet_sdiff (ConjClasses.mk σ)
    (Set.finite_singleton ℓ)).mono ?_
  rintro _ ⟨⟨v, hv, rfl⟩, hvℓ⟩
  exact h N hζ Q₀ hσ v hv hvℓ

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

variable {K L} in
/-- **Chebotarev cardinality bound from an exceptional prime set.** Let `L / K` be a finite Galois
extension of number fields and let `X ⊆ Gal(L/K)`. If a set `E` of primes of `𝓞 K` has upper
Dirichlet density at most `η` and every unramified prime outside `E` has every representative of
its Frobenius class in `X`, then `(1 - η) * #Gal(L/K) ≤ #X`. -/
theorem one_sub_mul_card_le_card_of_isUpperDirichletDensityBound
    {X : Set (L ≃ₐ[K] L)}
    {E : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))} {η : ℝ}
    (hE : NumberField.Set.IsUpperDirichletDensityBound E η)
    (hsub : ∀ {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {σ : L ≃ₐ[K] L},
      v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ) → v ∉ E → σ ∈ X) :
    (1 - η) * (Nat.card (L ≃ₐ[K] L) : ℝ) ≤ (Nat.card X : ℝ) := by
  let X' : Set (L ≃ₐ[K] L) :=
    {σ | ∃ v, v ∉ E ∧ v ∈ frobeniusPrimeSet K L (ConjClasses.mk σ)}
  have hX' : ∀ σ ∈ X', ∀ τ, IsConj σ τ → τ ∈ X' := fun σ ⟨v, hvE, hv⟩ τ hστ ↦
    ⟨v, hvE, ConjClasses.mk_eq_mk_iff_isConj.mpr hστ ▸ hv⟩
  have hcomp := (hasDirichletDensity_biUnion_frobeniusPrimeSet_mk hX').compl
  let R : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) := ramifiedPrimes K L
  have hcov : (⋃ σ ∈ X', frobeniusPrimeSet K L (ConjClasses.mk σ))ᶜ ⊆ E ∪ R := by
    intro v hv
    by_cases hram : v ∈ ramifiedPrimes K L
    · exact Or.inr hram
    · left
      by_contra hvE
      obtain ⟨C, hvC, -⟩ := existsUnique_mem_frobeniusPrimeSet hram
      obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
      exact hv (Set.mem_biUnion ⟨v, hvE, hvC⟩ hvC)
  have hfin : ((E ∪ R) ∆ E).Finite := (ramifiedPrimes K L).finite_toSet.subset fun v hv ↦ by
    simp only [R, Set.mem_symmDiff, Set.mem_union, Finset.mem_coe] at hv
    tauto
  have hle : 1 - (Nat.card X' : ℝ) / (Nat.card (L ≃ₐ[K] L) : ℝ) ≤ η :=
    hcomp.isLowerDirichletDensityBound.le_of_isUpperDirichletDensityBound
      ((hE.of_finite_symmDiff hfin).mono_set hcov)
  have hG : (0 : ℝ) < (Nat.card (L ≃ₐ[K] L) : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hsub' : X' ⊆ X := fun _ ⟨_, hvE, hv⟩ ↦ hsub hv hvE
  have hcard : (Nat.card X' : ℝ) ≤ (Nat.card X : ℝ) := by
    exact_mod_cast
      Nat.card_le_card_of_injective (Set.inclusion hsub') (Set.inclusion_injective hsub')
  exact ((le_div_iff₀ hG).mp (by linarith)).trans hcard

end NumberField.Chebotarev
