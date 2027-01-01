/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import TauCeti.NumberTheory.NumberField.Discriminant.RamifiedSupport.Hermite
import TauCeti.NumberTheory.NumberField.ExistsRamified
import TauCeti.NumberTheory.NumberField.Frobenius.DecompositionGroup
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.Padics.HeightOneSpectrum.Norm
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.NumberField.Unramified.Subextension

/-!
# The maximal extension unramified outside a set of places

Let `K` be a number field, `Ω` an extension of `K` and `S` a set of finite places of `K`. A finite
subextension `L` of `Ω / K` is *unramified outside `S`* when every place `v ∉ S` is unramified in
`𝓞 L`, in the sense of Mathlib's `Algebra.IsUnramifiedIn`; archimedean places impose nothing. This
quantified statement is used directly; no wrapper predicate is defined.

This file defines the compositum `K_S` of these subextensions,
`TauCeti.RestrictedRamification.maxUnramifiedOutside`, and its Galois group
`G_{K,S} = Gal(K_S / K)`, `TauCeti.RestrictedRamification.galoisGroupS`, with its Krull topology.
When `Ω` is a separable closure of `K`, `K_S` is the maximal extension of `K` unramified outside
`S`.

Unramifiedness at a place `v` is read on the inertia groups of a finite Galois extension containing
the fields in question (`Ideal.isUnramifiedIn_iff_forall_inertia_le`), so it passes to composita
and subextensions. It is also invariant under isomorphisms of extensions, in particular under
conjugation by `Gal(Ω / K)` (`Ideal.isUnramifiedIn_map_iff`). The facts about composita and
subextensions are in `TauCeti/NumberTheory/NumberField/Unramified/Subextension.lean`. So a finite
subextension lies in `K_S` exactly when it is unramified outside `S`, and `K_S / K` is Galois when
`Ω / K` is normal.

For finite `S`, Hermite's theorem
`TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset` says that only finitely many
subextensions of bounded degree are unramified outside `S`.

## Main definitions

* `TauCeti.RestrictedRamification.maxUnramifiedOutside`: the compositum `K_S` in `Ω` of the finite
  subextensions of `Ω / K` unramified outside `S`.
* `TauCeti.RestrictedRamification.galoisGroupS`: `G_{K,S} = Gal(K_S / K)`.

## Main results

* `TauCeti.RestrictedRamification.mem_maxUnramifiedOutside_iff`: an element lies in `K_S` exactly
  when it lies in a finite subextension unramified outside `S`.
* `TauCeti.RestrictedRamification.le_maxUnramifiedOutside_iff`: a finite subextension lies in
  `K_S` exactly when it is unramified outside `S`.
* `TauCeti.RestrictedRamification.maxUnramifiedOutside_le_iff`: `K_S` lies in an intermediate
  field `M` exactly when every finite subextension unramified outside `S` does.
* `TauCeti.RestrictedRamification.comap_maxUnramifiedOutside`: `K_S` is compatible with embeddings
  of the ambient field.
* `TauCeti.RestrictedRamification.maxUnramifiedOutside_univ`: for `S` the set of all finite places,
  `K_S` is the algebraic closure of `K` in `Ω`.
* `TauCeti.RestrictedRamification.inertia_maxUnramifiedOutside_eq_bot`: the primes of `K_S` outside
  `S` have trivial inertia.
* `TauCeti.RestrictedRamification.isAlgebraic_maxUnramifiedOutside`: `K_S / K` is algebraic.
* `TauCeti.RestrictedRamification.isGalois_maxUnramifiedOutside`: `K_S / K` is Galois when
  `Ω / K` is normal.
* `TauCeti.RestrictedRamification.finite_unramifiedOutside_of_finrank_le`: Hermite's theorem, for
  finite `S` there are finitely many subextensions of bounded degree unramified outside `S`.
* `TauCeti.RestrictedRamification.notMem_maxUnramifiedOutside_of_not_isUnramifiedIn`: over `ℚ`, if
  a rational prime `p` with no place of `S` above it ramifies in `ℚ(x)`, then `x ∉ ℚ_S`.
* `TauCeti.RestrictedRamification.maxUnramifiedOutside_rat_empty`: Minkowski's theorem, `ℚ_∅ = ℚ`.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, §4.
-/

public section

open IntermediateField IsDedekindDomain Module

open scoped NumberField Pointwise

namespace TauCeti.RestrictedRamification

variable (K Ω : Type*) [Field K] [NumberField K] [Field Ω] [Algebra K Ω]

/-- **The maximal extension unramified outside `S`.** `K_S` is the compositum in `Ω` of the
finite subextensions `L / K` that are unramified at every finite place `v ∉ S`, in the sense of
Mathlib's `Algebra.IsUnramifiedIn`: every prime of `𝓞 L` over `v` is unramified. Infinite places
impose nothing. -/
noncomputable def maxUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    IntermediateField K Ω :=
  ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
    (_ : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal), L

omit [NumberField K] in
/-- The definition of `K_S` as a compositum. -/
theorem maxUnramifiedOutside_def (S : Set (HeightOneSpectrum (𝓞 K))) :
    maxUnramifiedOutside K Ω S = ⨆ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (_ : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal), L :=
  (rfl)

/-- **The Galois group `G_{K,S}`** of the maximal extension `K_S` of `K` unramified outside `S`,
with its Krull topology. -/
abbrev galoisGroupS (S : Set (HeightOneSpectrum (𝓞 K))) :=
  maxUnramifiedOutside K Ω S ≃ₐ[K] maxUnramifiedOutside K Ω S

variable {K Ω}

omit [NumberField K] in
/-- A finite subextension unramified outside `S` lies in `K_S`. -/
theorem le_maxUnramifiedOutside {S : Set (HeightOneSpectrum (𝓞 K))} {L : IntermediateField K Ω}
    [FiniteDimensional K L] (hL : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) :
    L ≤ maxUnramifiedOutside K Ω S := by
  rw [maxUnramifiedOutside_def]
  exact le_iSup₂_of_le L ‹_› (le_iSup_of_le hL le_rfl)

omit [NumberField K] in
/-- **The universal property of `K_S`.** If every finite subextension unramified outside `S` lies
in `M`, then `K_S` lies in `M`. -/
theorem maxUnramifiedOutside_le {S : Set (HeightOneSpectrum (𝓞 K))} {M : IntermediateField K Ω}
    (h : ∀ L : IntermediateField K Ω, FiniteDimensional K L →
      (∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) → L ≤ M) :
    maxUnramifiedOutside K Ω S ≤ M := by
  rw [maxUnramifiedOutside_def]
  exact iSup₂_le fun L hL ↦ iSup_le (h L hL)

omit [NumberField K] in
/-- `K_S` lies in `M` exactly when every finite subextension unramified outside `S` does. -/
theorem maxUnramifiedOutside_le_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {M : IntermediateField K Ω} :
    maxUnramifiedOutside K Ω S ≤ M ↔ ∀ L : IntermediateField K Ω, FiniteDimensional K L →
      (∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) → L ≤ M :=
  ⟨fun h _ _ hL ↦ (le_maxUnramifiedOutside hL).trans h, maxUnramifiedOutside_le⟩

omit [NumberField K] in
/-- **Enlarging `S` enlarges `K_S`.** -/
theorem maxUnramifiedOutside_mono {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') :
    maxUnramifiedOutside K Ω S ≤ maxUnramifiedOutside K Ω S' :=
  maxUnramifiedOutside_le fun _ _ hL ↦ le_maxUnramifiedOutside fun v hv ↦ hL v (mt (@h v) hv)

omit [NumberField K] in
/-- **`K_S` for the set of all finite places** is the algebraic closure of `K` in `Ω`. -/
@[simp]
theorem maxUnramifiedOutside_univ :
    maxUnramifiedOutside K Ω Set.univ = algebraicClosure K Ω := by
  refine le_antisymm (maxUnramifiedOutside_le fun L _ _ ↦ le_algebraicClosure _ _ L) fun x hx ↦ ?_
  -- an algebraic element generates a finite subextension, and the condition outside `univ` is
  -- empty
  have := adjoin.finiteDimensional (mem_algebraicClosure_iff.1 hx).isIntegral
  exact le_maxUnramifiedOutside (L := K⟮x⟯) (fun v hv ↦ absurd (Set.mem_univ v) hv)
    (mem_adjoin_simple_self K x)

/-- **Finitely generated subextensions of `K_S`.** A subextension of `Ω / K` generated by a finite
set `t` lies in `K_S` exactly when it lies in a finite subextension unramified outside `S`. -/
theorem adjoin_le_maxUnramifiedOutside_iff {S : Set (HeightOneSpectrum (𝓞 K))} (t : Finset Ω) :
    adjoin K (t : Set Ω) ≤ maxUnramifiedOutside K Ω S ↔ ∃ E : IntermediateField K Ω,
      adjoin K (t : Set Ω) ≤ E ∧ FiniteDimensional K E ∧
        ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  refine ⟨fun ht ↦ ?_, fun ⟨E, ht, hE, hES⟩ ↦ ht.trans (le_maxUnramifiedOutside (L := E) hES)⟩
  -- the generating family, indexed by a subtype
  let ι := {E : IntermediateField K Ω //
    FiniteDimensional K E ∧ ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}
  let f : ι → IntermediateField K Ω := fun E ↦ E.val
  replace ht : adjoin K (t : Set Ω) ≤ ⨆ E, f E := ht.trans <| iSup₂_le fun E hE ↦ iSup_le fun hE' ↦
    le_iSup_of_le (f := f) ⟨E, hE, hE'⟩ le_rfl
  -- `adjoin K t` is a compact element, so it lies in a finite subcompositum
  obtain ⟨s, hs⟩ := (adjoin_finset_isCompactElement t).exists_finset_of_le_iSup _ ht
  refine ⟨⨆ E ∈ s, f E, hs, ?_⟩
  clear hs ht
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [← Finset.sup_eq_iSup, Finset.sup_empty]
    exact ⟨inferInstance, fun v _ ↦ isUnramifiedIn_bot K Ω v.asIdeal⟩
  | insert E s _ ih =>
    rw [Finset.iSup_insert]
    have := E.property.1
    have := ih.1
    exact ⟨inferInstance, fun v hv ↦
      (isUnramifiedIn_sup_iff _ _ _).2 ⟨E.property.2 v hv, ih.2 v hv⟩⟩

/-- **The elements of `K_S`.** An element of `Ω` lies in `K_S` exactly when it lies in a finite
subextension of `Ω / K` unramified outside `S`. -/
theorem mem_maxUnramifiedOutside_iff {S : Set (HeightOneSpectrum (𝓞 K))} {x : Ω} :
    x ∈ maxUnramifiedOutside K Ω S ↔ ∃ E : IntermediateField K Ω,
      x ∈ E ∧ FiniteDimensional K E ∧ ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal := by
  have h := adjoin_le_maxUnramifiedOutside_iff (K := K) (S := S) {x}
  simp only [Finset.coe_singleton, adjoin_simple_le_iff] at h
  exact h

/-- **`K_S` and embeddings.** For a `K`-embedding `f : Ω' → Ω`, the maximal extension unramified
outside `S` in `Ω'` is the preimage under `f` of the one in `Ω`. -/
theorem comap_maxUnramifiedOutside {S : Set (HeightOneSpectrum (𝓞 K))} {Ω' : Type*} [Field Ω']
    [Algebra K Ω'] (f : Ω' →ₐ[K] Ω) :
    (maxUnramifiedOutside K Ω S).comap f = maxUnramifiedOutside K Ω' S := by
  ext x
  rw [mem_comap, mem_maxUnramifiedOutside_iff, mem_maxUnramifiedOutside_iff]
  constructor
  · rintro ⟨E, hxE, _, hE⟩
    have hx : IsIntegral K x := (isIntegral_algHom_iff f f.injective).1
      (isIntegral_iff.1 (IsIntegral.of_finite K (⟨f x, hxE⟩ : E)))
    have hle : K⟮x⟯.map f ≤ E := by
      rw [adjoin_map, Set.image_singleton]
      exact adjoin_simple_le_iff.2 hxE
    exact ⟨K⟮x⟯, mem_adjoin_simple_self K x, adjoin.finiteDimensional hx, fun v hv ↦
      (Ideal.isUnramifiedIn_map_iff v.asIdeal _ f).1 (isUnramifiedIn_of_le hle (hE v hv))⟩
  · rintro ⟨E, hxE, _, hE⟩
    exact ⟨E.map f, ⟨x, hxE, rfl⟩, (E.equivMap f).toLinearEquiv.finiteDimensional,
      fun v hv ↦ (Ideal.isUnramifiedIn_map_iff v.asIdeal E f).2 (hE v hv)⟩

/-- **The finite subextensions of `K_S`.** A finite subextension `L` of `Ω / K` lies in `K_S`
exactly when it is unramified at every finite place outside `S`. -/
theorem le_maxUnramifiedOutside_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    {L : IntermediateField K Ω} [FiniteDimensional K L] :
    L ≤ maxUnramifiedOutside K Ω S ↔ ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal := by
  refine ⟨fun hL ↦ ?_, le_maxUnramifiedOutside⟩
  -- `L` is generated by a finite set, so it lies in a finite subextension unramified outside `S`
  obtain ⟨t, rfl⟩ : ∃ t : Finset Ω, adjoin K (t : Set Ω) = L :=
    (essFiniteType_iff.1 inferInstance).imp fun _ h ↦ h
  obtain ⟨E, hle, _, hE⟩ := (adjoin_le_maxUnramifiedOutside_iff t).1 hL
  exact fun v hv ↦ isUnramifiedIn_of_le hle (hE v hv)

omit [NumberField K] in
/-- `K_S / K` is algebraic, for every extension `Ω` of `K`. -/
instance isAlgebraic_maxUnramifiedOutside (S : Set (HeightOneSpectrum (𝓞 K))) :
    Algebra.IsAlgebraic K (maxUnramifiedOutside K Ω S) :=
  (le_algebraicClosure_iff K Ω _).1
    ((maxUnramifiedOutside_mono S.subset_univ).trans maxUnramifiedOutside_univ.le)

/-- **`K_S / K` is Galois** when `Ω / K` is normal. -/
instance isGalois_maxUnramifiedOutside [Normal K Ω] (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsGalois K (maxUnramifiedOutside K Ω S) := by
  -- conjugation by `Gal(Ω / K)` permutes the finite subextensions unramified outside `S`
  have : Normal K (maxUnramifiedOutside K Ω S) := by
    refine normal_iff_forall_map_le'.2 fun σ ↦ ?_
    simp only [maxUnramifiedOutside_def, IntermediateField.map_iSup, iSup_le_iff]
    intro L _ hL
    have : FiniteDimensional K (L.map (σ : Ω →ₐ[K] Ω)) :=
      (L.equivMap (σ : Ω →ₐ[K] Ω)).toLinearEquiv.finiteDimensional
    exact le_maxUnramifiedOutside fun v hv ↦
      (Ideal.isUnramifiedIn_map_iff v.asIdeal L (σ : Ω →ₐ[K] Ω)).2 (hL v hv)
  exact IsGalois.mk

/-- **Hermite's theorem.** For a finite set `S` of finite places of `K` and `n : ℕ`, only finitely
many subextensions of `Ω / K` of degree at most `n` are unramified outside `S`. The fields are
counted as subfields of the fixed `Ω`, as in Mathlib's `NumberField.finite_of_discr_bdd`. -/
theorem finite_unramifiedOutside_of_finrank_le (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : S.Finite) (n : ℕ) :
    {L : IntermediateField K Ω | FiniteDimensional K L ∧ finrank K L ≤ n ∧
      ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal}.Finite := by
  refine ((TauCeti.NumberField.finite_of_finrank_le_of_ramifiedSupport_subset Ω n
    hS.toFinset).image Subtype.val).subset ?_
  rintro L ⟨hfin, hn, hL⟩
  have : NumberField L := NumberField.of_module_finite K L
  refine ⟨⟨L, hfin⟩, ⟨hn, fun v hv ↦ ?_⟩, rfl⟩
  rw [Set.Finite.mem_toFinset]
  by_contra hvS
  exact TauCeti.NumberField.notMem_ramifiedSupport_of_isUnramifiedIn (hL v hvS) hv

/-- **A prime ramified in `ℚ(x)` keeps `x` out of `ℚ_S`.** If the rational prime `p` ramifies in
`ℚ(x)` and no place of `S` lies above `p`, then `x` does not lie in `ℚ_S`. -/
theorem notMem_maxUnramifiedOutside_of_not_isUnramifiedIn {Ω : Type*} [Field Ω] [Algebra ℚ Ω]
    {S : Set (HeightOneSpectrum (𝓞 ℚ))} {x : Ω} {p : ℕ} (hp : p.Prime)
    (hS : ∀ v ∈ S, (p : 𝓞 ℚ) ∉ v.asIdeal)
    (hram : ¬ Algebra.IsUnramifiedIn (𝓞 ℚ⟮x⟯) (Ideal.span {(p : ℤ)})) :
    x ∉ maxUnramifiedOutside ℚ Ω S := by
  intro h
  obtain ⟨E, hxE, hE, -⟩ := mem_maxUnramifiedOutside_iff.1 h
  let : Algebra ℚ E := E.algebra'
  have := adjoin.finiteDimensional (isIntegral_iff.1 (IsIntegral.of_finite ℚ (⟨x, hxE⟩ : E)))
  have hur := le_maxUnramifiedOutside_iff.1 (adjoin_simple_le_iff.2 h)
  -- Use the intermediate-field algebra, in which `K_S` is stated, for the algebra `𝓞 ℚ → 𝓞 ℚ(x)`.
  let : Algebra ℚ ℚ⟮x⟯ := ℚ⟮x⟯.algebra'
  refine hram fun P hP hPl ↦ ?_
  -- `P` lies over the prime `v` of `𝓞 ℚ` above `p`, which is not in `S`.
  obtain ⟨v, hvp⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq (𝓞 ℚ) hp
  have : P.LiesOver (Ideal.span {((Ideal.absNorm v.asIdeal : ℕ) : ℤ)}) := by rwa [hvp]
  have hvS : v ∉ S := fun hvS ↦ hS v hvS <|
    (Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd v).2 (hvp ▸ dvd_rfl)
  have := hur v hvS P hP (Rat.HeightOneSpectrum.liesOver_of_liesOver_span_absNorm v P)
  exact Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime P)

/-- **`K_S` has trivial inertia outside `S`.** Let `K'` be a field between `K` and `K_S`. The
inertia group in `Gal(K_S/K')` of a prime of `K_S` that lies over no place in `S` is trivial. The
extension `K_S/K` need not be Galois. -/
theorem inertia_maxUnramifiedOutside_eq_bot {S : Set (HeightOneSpectrum (𝓞 K))}
    (K' : Type*) [Field K'] [Algebra K K'] [Algebra K' (maxUnramifiedOutside K Ω S)]
    [IsScalarTower K K' (maxUnramifiedOutside K Ω S)]
    (Q : Ideal (𝓞 (maxUnramifiedOutside K Ω S))) [Q.IsPrime]
    (hQ : ∀ v ∈ S, Q.under (𝓞 K) ≠ v.asIdeal) :
    Q.inertia Gal(maxUnramifiedOutside K Ω S/K') = ⊥ := by
  have hK : Q.inertia Gal(maxUnramifiedOutside K Ω S/K) = ⊥ := by
    refine Q.inertia_eq_bot_of_forall_isUnramifiedAt fun E _ ↦ ?_
    by_cases h0 : Q.under (𝓞 K) = ⊥
    · exact Algebra.isUnramifiedIn_bot _ inferInstance ⟨h0.symm.trans (Ideal.under_under Q).symm⟩
    · have : FiniteDimensional K (lift E) := (liftAlgEquiv E).toLinearEquiv.finiteDimensional
      have h := le_maxUnramifiedOutside_iff.1 (lift_le E) ⟨Q.under (𝓞 K), inferInstance, h0⟩
        fun h ↦ hQ _ h rfl
      exact (Ideal.isUnramifiedIn_map_iff _ _ _).1 h _ inferInstance ⟨(Ideal.under_under Q).symm⟩
  -- The inertia group over `K'` is contained in the one over `K`.
  refine (Subgroup.map_eq_bot_iff_of_injective _ (AlgEquiv.restrictScalarsHom_injective K)).1 ?_
  rw [Q.map_inertia_restrictScalarsHom, hK, bot_inf_eq]

/-- **Minkowski's theorem: `ℚ` has no nontrivial extension unramified at every finite prime**,
`ℚ_∅ = ℚ`. Every number field of degree `> 1` has a ramified prime
(`NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn`). -/
@[simp]
theorem maxUnramifiedOutside_rat_empty (Ω : Type*) [Field Ω] [Algebra ℚ Ω] :
    maxUnramifiedOutside ℚ Ω ∅ = ⊥ := by
  refine eq_bot_iff.2 (maxUnramifiedOutside_le fun L hfin hL ↦ ?_)
  -- the `ℚ`-algebra structure of `L` as an intermediate field, as in `maxUnramifiedOutside`
  let : Algebra ℚ L := L.algebra'
  have : NumberField L := NumberField.of_module_finite ℚ L
  -- Minkowski over the degree-one base `ℚ`, applicable as no prime of `𝓞 ℚ` lies outside `∅`
  have h := NumberField.finrank_eq_one_of_finrank_eq_one_of_isUnramifiedIn (F := ℚ) (M := L)
    (Module.finrank_self ℚ) fun q hq h0 ↦ hL ⟨q, hq, h0⟩ (Set.notMem_empty _)
  -- `h` uses the module structure of `L.algebra'`, `finrank_eq_one_iff` that of `L.module'`;
  -- the only remaining goal is that these two `ℚ`-module structures agree, which holds as
  -- `Module ℚ L` is a subsingleton
  refine (IntermediateField.finrank_eq_one_iff.1 ?_).le
  convert h
  exact Subsingleton.elim _ _

end TauCeti.RestrictedRamification
