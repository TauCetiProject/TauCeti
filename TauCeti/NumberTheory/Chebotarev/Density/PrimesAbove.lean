/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.Compositum
public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.RingTheory.DedekindDomain.PrimesAbove
public import Mathlib.NumberTheory.NumberField.DirichletDensity
import TauCeti.Algebra.Group.ConjFinite
import TauCeti.GroupTheory.Coset.Fiber
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Chebotarev.Primes.AboveRamifiedPrimes
import TauCeti.NumberTheory.NumberField.Frobenius.Restriction
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# The density of a Chebotarev set pulled back to a finite extension

Let `M / K` be a finite Galois extension of number fields, `C` a conjugacy class of `Gal(M/K)`, and
`L / K` any finite extension, with `M` and `L` inside a common field. The primes of `L` above the
primes of `K` with Frobenius class `C` in `M` have a Dirichlet density, and it is
`#(C ∩ H) / #H`, where `H = Gal(M / M ∩ L)`. So a set of primes given by a Frobenius condition
keeps its density in every finite extension linearly disjoint from `M`, and may lose all of it in
an extension that meets `M`: the primes that do not split completely in `M` pull back to a set of
density zero over `M`.

The proof reads the pulled-back set over `L`. A prime `𝔓` of `L` of residue degree one over `K`, at
which nothing ramifies, has a Frobenius class in the compositum `M L / L`, and restriction to `M`
carries that class to the Frobenius class in `M / K` of the prime below `𝔓`. So up to a set of
density zero the pulled-back set is given by a Frobenius condition for `M L / L`, whose density the
Chebotarev theorem computes; the restrictions of `Gal(M L / L)` to `M` are exactly `H`.

## Main results

* `NumberField.Chebotarev.map_restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg`: restriction along
  a change of base field carries the Frobenius class of a prime `𝔓` to the power `f` of the
  Frobenius class of the prime below, where `f` is the residue degree of `𝔓` over the smaller base.
* `NumberField.Chebotarev.hasDirichletDensity_primesAbove_biUnion_frobeniusPrimeSet_mk`: the
  density of the pull-back, for a set of automorphisms closed under conjugation and in a tower of
  fields.
* `NumberField.Chebotarev.hasDirichletDensity_primesAbove_frobeniusPrimeSet`: the density
  `#(C ∩ H) / #H` of the pull-back of one Frobenius fibre.
* `NumberField.Chebotarev.dirichletDensity_primesAbove_frobeniusPrimeSet_pos_iff`: that density is
  positive exactly when `C` meets `H`.
* `NumberField.Chebotarev.hasDirichletDensity_primesAbove_frobeniusPrimeSet_of_inf_eq_bot` and
  `NumberField.Chebotarev.hasDirichletDensity_primesAbove_frobeniusPrimeSet_one`: the two cases in
  which it is always positive, `M ∩ L = K`, where it is still `#C / #Gal(M/K)`, and the trivial
  class, where it is `1 / [M : M ∩ L]`.

## References

* A. Ivanov, *Stable sets of primes in number fields*, Algebra & Number Theory 10 (2016),
  Proposition 3.3.
-/

public section

open scoped NumberField symmDiff
open IsDedekindDomain IntermediateField NumberField

namespace NumberField.Chebotarev

section Tower

variable {F K H L : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
  [Field H] [NumberField H] [Field L] [NumberField L]
  [Algebra F K] [Algebra F H] [Algebra F L] [Algebra K L] [Algebra H L]
  [IsScalarTower F K L] [IsScalarTower F H L] [IsGalois F H] [IsGalois K L]

/-- **Frobenius classes along a change of base field.** Let `H / F` and `L / K` be Galois extensions
of number fields with `H ⊆ L` over `F ⊆ K`, and let `𝔓` be a prime of `K` that is unramified in `L`
and lies above a prime of `F` that is unramified in `H`. Restriction `Gal(L/K) → Gal(H/F)` carries
the Frobenius class of `𝔓` to the `f`-th power of the Frobenius class of the prime below, where `f`
is the residue degree of `𝔓` over `F`. -/
theorem map_restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg {𝔓 : HeightOneSpectrum (𝓞 K)}
    {C : ConjClasses Gal(L/K)} {D : ConjClasses Gal(H/F)}
    (h𝔓 : 𝔓 ∈ frobeniusPrimeSet K L C) (h𝔭 : 𝔓.under (𝓞 F) ∈ frobeniusPrimeSet F H D) :
    C.map (restrictRestrictAlgEquivMapHom F H K L) = D ^ 𝔓.asIdeal.inertiaDeg (𝓞 F) := by
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  obtain ⟨τ, rfl⟩ := ConjClasses.mk_surjective D
  obtain ⟨⟨Q, hQ, hQ𝔓⟩, hσ⟩ := exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔓
  have hQK : Q.under (𝓞 K) = 𝔓.asIdeal := hQ𝔓.over.symm
  have hQF : (Q.under (𝓞 H)).LiesOver (𝔓.under (𝓞 F)).asIdeal := ⟨by
    rw [Ideal.under_under, HeightOneSpectrum.under_asIdeal, ← hQK, Ideal.under_under]⟩
  obtain ⟨γ, hγ⟩ := exists_isArithFrobAt_conj_of_mem_frobeniusPrimeSet_mk h𝔭 (Q.under (𝓞 H))
  have := isUnramifiedAt_of_mem_frobeniusPrimeSet h𝔭 (Q.under (𝓞 H))
  have h := restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg (F := F) (H := H) hσ hγ
  rw [hQK] at h
  rw [ConjClasses.map_mk, h, ← ConjClasses.mk_pow]
  exact congrArg (· ^ _) (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨γ, rfl⟩).symm)

/-- At a prime of residue degree one over `F` at which nothing ramifies, the restriction to `H` of
its Frobenius class in `L / K` is the Frobenius class in `H / F` of the prime below. -/
private theorem under_mem_biUnion_frobeniusPrimeSet_mk_iff {X : Set Gal(H/F)}
    (hX : ∀ σ ∈ X, ∀ τ, IsConj σ τ → τ ∈ X) {𝔓 : HeightOneSpectrum (𝓞 K)}
    (hdeg : 𝔓.asIdeal.inertiaDeg (𝓞 F) = 1) (hK : 𝔓 ∉ ramifiedPrimes K L)
    (hF : 𝔓.under (𝓞 F) ∉ ramifiedPrimes F H) :
    𝔓.under (𝓞 F) ∈ ⋃ τ ∈ X, frobeniusPrimeSet F H (ConjClasses.mk τ) ↔
      𝔓 ∈ ⋃ σ ∈ restrictRestrictAlgEquivMapHom F H K L ⁻¹' X,
        frobeniusPrimeSet K L (ConjClasses.mk σ) := by
  simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
  constructor
  · rintro ⟨τ, hτ, h⟩
    obtain ⟨C, hC, -⟩ := existsUnique_mem_frobeniusPrimeSet hK
    obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
    have hmap := map_restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg hC h
    rw [hdeg, ConjClasses.pow_one, ConjClasses.map_mk, ConjClasses.mk_eq_mk_iff_isConj] at hmap
    exact ⟨σ, hX τ hτ _ hmap.symm, hC⟩
  · rintro ⟨σ, hσ, h⟩
    obtain ⟨D, hD, -⟩ := existsUnique_mem_frobeniusPrimeSet hF
    have hmap := map_restrictRestrictAlgEquivMapHom_eq_pow_inertiaDeg h hD
    rw [hdeg, ConjClasses.pow_one, ConjClasses.map_mk] at hmap
    exact ⟨_, hσ, hmap ▸ hD⟩

/-- **The density of a pulled-back Frobenius condition, in a tower.** Let `H / F` be a finite Galois
extension of number fields and `X` a subset of `Gal(H/F)` closed under conjugation. Let `K / F` be a
finite extension, and `L` any finite Galois extension of `K` containing `H`. The primes of `K` above
the primes of `F` whose Frobenius in `H` lies in `X` have Dirichlet density `#(X ∩ R) / #R`, where
`R` is the group of restrictions to `H` of the automorphisms of `L / K`. By
`IntermediateField.range_restrictRestrictAlgEquivMapHom`, `R` is the subgroup fixing `H ∩ K`. -/
theorem hasDirichletDensity_primesAbove_biUnion_frobeniusPrimeSet_mk (L : Type*) [Field L]
    [NumberField L] [Algebra F L] [Algebra K L] [Algebra H L]
    [IsScalarTower F K L] [IsScalarTower F H L] [IsGalois K L] {X : Set Gal(H/F)}
    (hX : ∀ σ ∈ X, ∀ τ, IsConj σ τ → τ ∈ X) :
    (HeightOneSpectrum.primesAbove (𝓞 F) (𝓞 K)
      (⋃ τ ∈ X, frobeniusPrimeSet F H (ConjClasses.mk τ))).HasDirichletDensity
      ((Nat.card ↥(X ∩ (restrictRestrictAlgEquivMapHom F H K L).range) : ℝ) /
        Nat.card (restrictRestrictAlgEquivMapHom F H K L).range) := by
  set f := restrictRestrictAlgEquivMapHom F H K L
  -- The proportion of `Gal(L/K)` restricting into `X` is the proportion of `X` in the range of
  -- restriction, because all nonempty fibres of restriction have the same size.
  have hcard (t : Set Gal(H/F)) :
      Nat.card (f ⁻¹' t) = Nat.card ↥(t ∩ f.range) * Nat.card f.ker := by
    have hpre : f ⁻¹' t = f.rangeRestrict ⁻¹' ((↑) ⁻¹' t) := by ext; simp
    rw [hpre, f.rangeRestrict.natCard_preimage_of_surjective f.rangeRestrict_surjective,
      f.ker_rangeRestrict, ← Nat.card_image_of_injective Subtype.val_injective,
      Set.image_preimage_eq_inter_range, Subtype.range_coe]
  have hG := hcard Set.univ
  rw [Set.preimage_univ, Set.univ_inter, Nat.card_univ] at hG
  -- By the Chebotarev theorem for `L / K`, that is the density of the primes of `K` whose
  -- Frobenius restricts into `X`.
  have hdens := hasDirichletDensity_biUnion_frobeniusPrimeSet_mk (X := f ⁻¹' X)
    fun σ hσ τ h ↦ hX _ hσ _ (f.map_isConj h)
  rw [hcard, hG, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')] at hdens
  -- Those primes are the primes above the given ones, up to the primes of residue degree greater
  -- than one, which have density zero, and finitely many others.
  rw [← TauCeti.hasDirichletDensity_inter_compl_higherDegreePrimes_iff] at hdens ⊢
  refine hdens.of_finite_symmDiff
    (((primesAboveRamifiedPrimes F H K).finite_toSet.union
      (ramifiedPrimes K L).finite_toSet).subset fun 𝔓 h𝔓 ↦ ?_)
  by_contra hram
  rw [Set.mem_union, not_or, Finset.mem_coe, Finset.mem_coe,
    mem_primesAboveRamifiedPrimes_iff] at hram
  have hiff (hdeg : 𝔓 ∉ TauCeti.higherDegreePrimes K) :=
    under_mem_biUnion_frobeniusPrimeSet_mk_iff hX
      (le_antisymm (not_lt.mp (mt TauCeti.mem_higherDegreePrimes_of_one_lt_inertiaDeg hdeg))
        (Ideal.inertiaDeg_pos _ _)) hram.2 hram.1
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_compl_iff,
    HeightOneSpectrum.mem_primesAbove_iff] at h𝔓
  tauto

end Tower

section IntermediateField

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  (M L : IntermediateField K Ω) [NumberField M] [NumberField L] [IsGalois K M]
  (C : ConjClasses Gal(M/K))

/-- **The density of a Chebotarev set pulled back to a finite extension** (Ivanov, Proposition 3.3).
Let `M / K` be finite Galois and `L / K` finite, inside a common field. The primes of `L` above the
primes of `K` with Frobenius class `C` in `M` have Dirichlet density `#(C ∩ H) / #H`, where `H` is
the subgroup of `Gal(M/K)` fixing `M ∩ L`, here `L.comap M.val`. -/
theorem hasDirichletDensity_primesAbove_frobeniusPrimeSet :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (frobeniusPrimeSet K M C)).HasDirichletDensity
      ((Nat.card ↥(C.carrier ∩ (L.comap M.val).fixingSubgroup) : ℝ) /
        Nat.card (L.comap M.val).fixingSubgroup) := by
  have : FiniteDimensional K M := FiniteDimensional.right ℚ K M
  have : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  have : NumberField ↥(M ⊔ L) := NumberField.of_module_finite K _
  let := (inclusion (le_sup_left : M ≤ M ⊔ L)).toAlgebra
  let := (inclusion (le_sup_right : L ≤ M ⊔ L)).toAlgebra
  have := isGalois_sup_right M L
  have h := hasDirichletDensity_primesAbove_biUnion_frobeniusPrimeSet_mk (F := K) (H := M)
    (K := L) ↥(M ⊔ L) (X := C.carrier) fun _ hσ _ h ↦
      (ConjClasses.mem_carrier_iff_of_isConj h).mp hσ
  rw [range_restrictRestrictAlgEquivMapHom_sup] at h
  convert h
  ext 𝔭
  obtain ⟨σ, rfl⟩ := ConjClasses.mk_surjective C
  simp only [Set.mem_iUnion, exists_prop, ConjClasses.mem_carrier_iff_mk_eq]
  exact ⟨fun h ↦ ⟨σ, rfl, h⟩, fun ⟨_, hτ, h⟩ ↦ hτ ▸ h⟩

/-- A Chebotarev set for `M / K` keeps its density `#C / #Gal(M/K)` in every finite extension `L`
of `K` with `M ∩ L = K`. -/
theorem hasDirichletDensity_primesAbove_frobeniusPrimeSet_of_inf_eq_bot (h : M ⊓ L = ⊥) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (frobeniusPrimeSet K M C)).HasDirichletDensity
      ((Nat.card C.carrier : ℝ) / Nat.card Gal(M/K)) := by
  have hL : L.comap M.val = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hx' : (x : Ω) ∈ M ⊓ L := ⟨x.property, hx⟩
    obtain ⟨y, hy⟩ := mem_bot.mp (h ▸ hx')
    exact mem_bot.mpr ⟨y, Subtype.ext hy⟩
  simpa [hL] using hasDirichletDensity_primesAbove_frobeniusPrimeSet M L C

/-- The primes of `L` above the primes of `K` that split completely in `M` have Dirichlet density
`1 / [M : M ∩ L]`. In particular the density is positive for every `L`. -/
theorem hasDirichletDensity_primesAbove_frobeniusPrimeSet_one :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (frobeniusPrimeSet K M 1)).HasDirichletDensity
      (1 / Module.finrank (L.comap M.val) M) := by
  have h := hasDirichletDensity_primesAbove_frobeniusPrimeSet M L 1
  have hone : (1 : ConjClasses Gal(M/K)).carrier ∩ (L.comap M.val).fixingSubgroup = {1} := by
    rw [ConjClasses.one_eq_mk_one, ConjClasses.carrier_mk_one, Set.inter_eq_left,
      Set.singleton_subset_iff]
    exact one_mem _
  rwa [hone, Nat.card_unique, Nat.cast_one, IsGalois.card_fixingSubgroup_eq_finrank] at h

variable {M L C} in
/-- The pull-back to `L` of the Chebotarev set of `C` has positive density if and only if `C`
contains an automorphism of `M` that fixes `M ∩ L`. Otherwise it has density zero. -/
theorem dirichletDensity_primesAbove_frobeniusPrimeSet_pos_iff :
    0 < (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (frobeniusPrimeSet K M C)).dirichletDensity ↔
      (C.carrier ∩ (L.comap M.val).fixingSubgroup).Nonempty := by
  have : FiniteDimensional K M := FiniteDimensional.right ℚ K M
  rw [(hasDirichletDensity_primesAbove_frobeniusPrimeSet M L C).dirichletDensity_eq,
    div_pos_iff_of_pos_right (Nat.cast_pos.mpr Nat.card_pos), Nat.cast_pos, Finite.card_pos_iff,
    Set.nonempty_coe_sort]

end IntermediateField

end NumberField.Chebotarev
