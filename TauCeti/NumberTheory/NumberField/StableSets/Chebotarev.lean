/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Chebotarev.FrobeniusPrimeSet
public import TauCeti.NumberTheory.NumberField.StableSets.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.PrimesAbove
import TauCeti.NumberTheory.Chebotarev.Density.PrimesAbove

/-!
# Stability of Chebotarev sets

Let `M / K` be a finite Galois extension of number fields, `C` a conjugacy class of `Gal(M/K)`, and
`S` a set of primes of `K` that agrees with the primes of Frobenius class `C` up to a set of density
zero. Let `𝓛 / K` be an extension inside a field containing `M`, possibly infinite. Over a finite
subextension `L` of `𝓛 / K` the density of `S` depends only on `M ∩ L`, by the Chebotarev density
theorem, so it no longer changes once `L` contains `M ∩ 𝓛`.

It follows that `S` is persistent for `𝓛 / K`, with persisting field `M ∩ 𝓛`, as soon as some
element of `C` fixes `M ∩ 𝓛`. Otherwise `S` has density zero over `M ∩ 𝓛` and is not stable. So for
these sets stable and persistent mean the same.

Two cases stand out. The primes that split completely in `M` are persistent for every `𝓛 / K`,
although their density `1 / [M : K]` can be as small as one likes. The primes that do not split
completely in `M` are not stable for any `𝓛` that contains `M`, although their density
`1 - 1 / [M : K]` can be as close to one as one likes.

The fixing subgroup of `M ∩ 𝓛` in `Gal(M/K)` is written `(𝓛.comap M.val).fixingSubgroup`.

## Main results

* `NumberField.Set.isPersisting_of_frobeniusPrimeSet_sdiff`: the field `M ∩ 𝓛` is persisting.
* `NumberField.Set.isStable_iff_of_symmDiff_frobeniusPrimeSet` and
  `NumberField.Set.isPersistent_iff_of_symmDiff_frobeniusPrimeSet`: the criterion for `S` to be
  stable, or persistent.
* `NumberField.Set.isStable_iff_forall_dirichletDensity_pos_of_symmDiff_frobeniusPrimeSet`: for
  these sets it is enough that the density is positive over every finite subextension.
* `NumberField.Set.isPersistent_of_almostSubset_frobeniusPrimeSet_one`: a set containing almost all
  primes that split completely in `M` is persistent for every `𝓛 / K`.
* `NumberField.Set.not_isStable_compl_frobeniusPrimeSet_one`: the primes that do not split
  completely in `M` are not stable for `𝓛 ⊇ M`.

## References

* A. Ivanov, *Stable sets of primes in number fields*, Algebra & Number Theory 10 (2016),
  Corollaries 3.4 and 3.6.
-/

public section

open IsDedekindDomain NumberField IntermediateField
open NumberField.Chebotarev
open scoped symmDiff

namespace NumberField.Set

variable {K Ω : Type*} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
  {M : IntermediateField K Ω} [NumberField M] [IsGalois K M]
  {C : ConjClasses Gal(M/K)} {S : Set (HeightOneSpectrum (𝓞 K))} {𝓛 : IntermediateField K Ω}

/-- A Chebotarev set for `M / K` has the same density over every finite `L` between `M ∩ 𝓛` and
`𝓛`. -/
private theorem hasDirichletDensity_primesAbove_frobeniusPrimeSet_of_inf_le
    (C : ConjClasses Gal(M/K)) {L : IntermediateField K Ω} [NumberField L] (h₀ : M ⊓ 𝓛 ≤ L)
    (h₁ : L ≤ 𝓛) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) (frobeniusPrimeSet K M C)).HasDirichletDensity
      ((Nat.card ↥(C.carrier ∩ (𝓛.comap M.val).fixingSubgroup) : ℝ) /
        Nat.card (𝓛.comap M.val).fixingSubgroup) := by
  have h : L.comap M.val = 𝓛.comap M.val :=
    le_antisymm (fun x hx ↦ h₁ hx) fun x hx ↦ h₀ ⟨x.property, hx⟩
  exact h ▸ hasDirichletDensity_primesAbove_frobeniusPrimeSet M L C

/-- **Persistence of Chebotarev sets** (Ivanov, Corollary 3.4). Let `S` contain almost all primes of
`K` with Frobenius class `C` in `M`. If some element of `C` fixes `M ∩ 𝓛`, then `M ∩ 𝓛` is a
persisting field for `S`. -/
theorem isPersisting_of_frobeniusPrimeSet_sdiff
    (hS : (frobeniusPrimeSet K M C \ S).HasDirichletDensity 0)
    (hC : (C.carrier ∩ (𝓛.comap M.val).fixingSubgroup).Nonempty) :
    S.IsPersisting 𝓛 (M ⊓ 𝓛) := by
  have := FiniteDimensional.right ℚ K M
  have := hC.to_subtype
  refine IsPersisting.of_sdiff ⟨inf_le_right, .of_module_finite K _, _, subset_rfl, _, ?_,
    fun L h₀ h₁ _ ↦ hasDirichletDensity_primesAbove_frobeniusPrimeSet_of_inf_le C h₀ h₁⟩ hS
  exact div_pos (mod_cast Nat.card_pos) (mod_cast Nat.card_pos)

/-- If no element of `C` fixes `M ∩ 𝓛`, a set that agrees with the primes of Frobenius class `C` up
to density zero has density zero over `M ∩ 𝓛`. -/
private theorem hasDirichletDensity_zero_of_symmDiff_frobeniusPrimeSet
    (hS : (S ∆ frobeniusPrimeSet K M C).HasDirichletDensity 0) [NumberField ↥(M ⊓ 𝓛)]
    (hC : ¬ (C.carrier ∩ (𝓛.comap M.val).fixingSubgroup).Nonempty) :
    (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 ↥(M ⊓ 𝓛)) S).HasDirichletDensity 0 := by
  have h := hasDirichletDensity_primesAbove_frobeniusPrimeSet_of_inf_le C
    (le_refl (M ⊓ 𝓛)) inf_le_right
  rw [Set.not_nonempty_iff_eq_empty.mp hC, Nat.card_of_isEmpty, Nat.cast_zero, zero_div] at h
  exact h.of_symmDiff (hS.primesAbove_symmDiff _)

/-- **Stability of Chebotarev sets** (Ivanov, Corollaries 3.4 and 3.6). Let `S` agree with the
primes of `K` of Frobenius class `C` in `M`, up to density zero. Then `S` is stable for `𝓛 / K` if
and only if some element of `C` fixes `M ∩ 𝓛`. -/
theorem isStable_iff_of_symmDiff_frobeniusPrimeSet
    (hS : (S ∆ frobeniusPrimeSet K M C).HasDirichletDensity 0) :
    S.IsStable 𝓛 ↔ (C.carrier ∩ (𝓛.comap M.val).fixingSubgroup).Nonempty := by
  refine ⟨fun h ↦ ?_, fun hC ↦ (isPersisting_of_frobeniusPrimeSet_sdiff
    (hS.zero_of_subset Set.subset_union_right) hC).isPersistent.isStable⟩
  by_contra hC
  have := FiniteDimensional.right ℚ K M
  have : NumberField ↥(M ⊓ 𝓛) := .of_module_finite K _
  exact (h.pos_of_hasDirichletDensity inf_le_right
    (hasDirichletDensity_zero_of_symmDiff_frobeniusPrimeSet hS hC)).false

/-- **Stability of Chebotarev sets** (Ivanov, Corollaries 3.4 and 3.6). Let `S` agree with the
primes of `K` of Frobenius class `C` in `M`, up to density zero. Then `S` is persistent for `𝓛 / K`
if and only if some element of `C` fixes `M ∩ 𝓛`. -/
theorem isPersistent_iff_of_symmDiff_frobeniusPrimeSet
    (hS : (S ∆ frobeniusPrimeSet K M C).HasDirichletDensity 0) :
    S.IsPersistent 𝓛 ↔ (C.carrier ∩ (𝓛.comap M.val).fixingSubgroup).Nonempty :=
  ⟨fun h ↦ (isStable_iff_of_symmDiff_frobeniusPrimeSet hS).mp h.isStable, fun hC ↦
    (isPersisting_of_frobeniusPrimeSet_sdiff
      (hS.zero_of_subset Set.subset_union_right) hC).isPersistent⟩

/-- A set that agrees with a Chebotarev set up to density zero is stable for `𝓛 / K` if and only if
it has positive density over every finite subextension of `𝓛 / K` (Ivanov, Corollary 3.6). For
general sets positivity is not enough: stability asks for a lower bound that does not depend on the
subextension. -/
theorem isStable_iff_forall_dirichletDensity_pos_of_symmDiff_frobeniusPrimeSet
    (hS : (S ∆ frobeniusPrimeSet K M C).HasDirichletDensity 0) :
    S.IsStable 𝓛 ↔ ∀ L ≤ 𝓛, ∀ [NumberField L],
      0 < (HeightOneSpectrum.primesAbove (𝓞 K) (𝓞 L) S).dirichletDensity := by
  refine ⟨fun h L hL _ ↦ ?_, fun H ↦ ?_⟩
  · have hd := (hasDirichletDensity_primesAbove_frobeniusPrimeSet M L C).of_symmDiff
      (hS.primesAbove_symmDiff L)
    rw [hd.dirichletDensity_eq]
    exact h.pos_of_hasDirichletDensity hL hd
  · rw [isStable_iff_of_symmDiff_frobeniusPrimeSet hS]
    by_contra hC
    have := FiniteDimensional.right ℚ K M
    have : NumberField ↥(M ⊓ 𝓛) := .of_module_finite K _
    exact (H _ inf_le_right).ne'
      (hasDirichletDensity_zero_of_symmDiff_frobeniusPrimeSet hS hC).dirichletDensity_eq

/-- A set containing almost all primes of `K` that split completely in `M` is persistent for every
extension `𝓛 / K` (Ivanov, Corollary 3.4). -/
theorem isPersistent_of_almostSubset_frobeniusPrimeSet_one
    (hS : (frobeniusPrimeSet K M 1 \ S).HasDirichletDensity 0) (𝓛 : IntermediateField K Ω) :
    S.IsPersistent 𝓛 :=
  (isPersisting_of_frobeniusPrimeSet_sdiff hS
    ⟨1, ConjClasses.mem_carrier_mk, one_mem _⟩).isPersistent

/-- The primes of `K` that do not split completely in `M` are not stable for any extension `𝓛 / K`
containing `M`: only finitely many primes of `M` above them, all of them ramified, have residue
degree one, so they have density zero over `M`. -/
theorem not_isStable_compl_frobeniusPrimeSet_one (hM : M ≤ 𝓛) :
    ¬ (frobeniusPrimeSet K M 1)ᶜ.IsStable 𝓛 := fun hS ↦ by
  have h := (hasDirichletDensity_primesAbove_frobeniusPrimeSet_one M M).primesAbove_compl
  rw [comap_val_self, IntermediateField.finrank_top, Nat.cast_one, div_one, sub_self] at h
  exact (hS.pos_of_hasDirichletDensity hM h).false

end NumberField.Set
