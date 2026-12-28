/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.AbelianVariety.Selmer.Basic
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Inflation
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.QuasiInverse
import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Kernel
import TauCeti.AlgebraicGeometry.GoodReduction.AdicCompletion
import TauCeti.AlgebraicGeometry.GoodReduction.Inertia
import TauCeti.NumberTheory.NumberField.RestrictedRamification.Unramified.Finiteness
import TauCeti.RepresentationTheory.Homological.ContCohomology.Unramified

/-!
# Finiteness of the Selmer group of an isogeny

Let `φ : A ⟶ B` be an isogeny of abelian varieties over a number field `K`. The Selmer group
`Sel_φ(A/K)`, here `numberFieldSelmerGroup φ`, is finite.

Choose a homomorphism `ψ : B ⟶ A` with `φ ≫ ψ = [n]` and `n ≠ 0`, and let `S` be the finite set of
finite places of `K` that divide `n` or at which `A` has bad reduction. The local Kummer condition
at a place outside `S` consists of unramified classes
(`AbelianVariety.localKummerCondition_le_unramifiedH1`), so `Sel_φ(A/K)` lies in the group of
classes of `H¹(G_K, A(Kˢ)[φ])` unramified outside `S`. This group is finite, since `A(Kˢ)[φ]` is
(`TauCeti.RestrictedRamification.finite_unramifiedOutsideH1`).

By the descent sequence, the kernel of `Sha(A/K) → Sha(B/K)` is a quotient of `Sel_φ(A/K)`, so it is
finite, and so is `Sha(A/K)[n]` for every `n ≠ 0`. It follows that finiteness of the
Tate–Shafarevich group is invariant under isogeny.

## Main results

* `AbelianVariety.numberFieldSelmerGroup_le_unramifiedOutsideH1`: Selmer classes are unramified at
  the places of good reduction that do not divide `n`.
* `AbelianVariety.IsIsogeny.finite_numberFieldSelmerGroup`: the Selmer group of an isogeny is
  finite.
* `AbelianVariety.finite_torsionBy_classicalSha` and `AbelianVariety.finite_torsionBy_sha`: the
  `n`-torsion of the Tate–Shafarevich group is finite, for `n ≠ 0`.
* `AbelianVariety.IsIsogeny.finite_ker_classicalShaMap` and
  `AbelianVariety.IsIsogeny.finite_ker_shaMap`: the map of Tate–Shafarevich groups of an isogeny has
  finite kernel.
* `AbelianVariety.IsIsogeny.finite_classicalSha_iff` and `AbelianVariety.IsIsogeny.finite_sha_iff`:
  finiteness of the Tate–Shafarevich group is invariant under isogeny.

The statements are proved for both forms of the Tate–Shafarevich group: `classicalSha`,
with the local coefficients `A(K_vˢ)`, and `sha`, with the coefficients `A(Kˢ)` at every place.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, I, §6.
-/

public section

open CategoryTheory AlgebraicGeometry IsDedekindDomain ValuativeRel
open scoped CategoryTheory.MonObj NumberField

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open TauCeti.ContCohomology TauCeti.GlobalNumberFields TauCeti.RestrictedRamification

universe u

variable {K : Type u} [Field K] [NumberField K] {A B : AbelianVariety K} {φ : A ⟶ B} {ψ : B ⟶ A}

/-! ### The Selmer group -/

/-- **Selmer classes are unramified outside the bad places.** Let `φ ≫ ψ = [n]`, and let `S` be a
set of finite places of the number field `K` that contains the places dividing `n` and those at
which `A` has bad reduction. Then the classes in `Sel_φ(A/K)` are unramified outside `S`. -/
theorem numberFieldSelmerGroup_le_unramifiedOutsideH1 {n : ℤ} (h : φ ≫ ψ = mulBy A n)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hn : ∀ v ∉ S, (n : 𝓞 K) ∉ v.asIdeal)
    (hA : ∀ v ∉ S, (A.baseChange (v.adicCompletion K)).HasGoodModel 𝒪[v.adicCompletion K]) :
    numberFieldSelmerGroup φ ≤ unramifiedOutsideH1 K S (KerCoeff K φ) := by
  intro x hx
  refine mem_unramifiedOutsideH1_iff.2 fun v hv τ ↦ ?_
  -- `n` is nonzero in the residue field of `K_v`
  have hnv : (n : 𝓀[v.adicCompletion K]) ≠ 0 := fun h0 ↦ hn v hv <| by
    have h1 := (map_intCast (v.residueFieldEquivAdicCompletion (K := K)) n).trans h0
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_intCast (Ideal.Quotient.mk v.asIdeal) n).trans
      ((map_eq_zero_iff _ (RingEquiv.injective _)).1 h1))
  -- the restriction of `x` to `K_v` satisfies the local Kummer condition, so it is unramified
  have hloc : kerRes τ φ x ∈ localKummerCondition (v.adicCompletion K) φ := by
    rw [mem_localKummerCondition_iff, ← pointRes_explicitCoeff1_kerSubtype,
      pointRes_eq_pointRes (A := A) τ IsSepClosed.lift]
    exact (mem_classicalSha_iff fun _ ↦ IsSepClosed.lift).1 (mem_numberFieldSelmerGroup_iff.1 hx)
      (.inl v)
  replace hloc := localKummerCondition_le_unramifiedH1 (hA v hv) hnv h hloc
  have hI := smul_kerCoeff_eq_self (hA v hv) hnv h
  induction x using QuotientAddGroup.induction_on with | H z => ?_
  rw [kerRes_eq_explicitMap1, explicitMap1_mk, mem_unramifiedH1_iff,
    Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self _ hI] at hloc
  -- the image of the inertia group in `G_K` acts trivially on `A(Kˢ)[φ]`
  rw [Subgroup.explicitRes1_mk_eq_zero_iff_of_smul_eq_self]
  · rintro ⟨_, g, hg, rfl⟩
    refine kerCoeffBaseChange_injective τ ?_
    rw [map_zero]
    exact (cocyclesMap1_apply ..).symm.trans (hloc ⟨g, hg⟩)
  · rintro ⟨_, g, hg, rfl⟩ P
    exact kerCoeffBaseChange_injective τ ((kerCoeffBaseChange_smul τ g P).trans (hI ⟨g, hg⟩ _))

/-- **The Selmer group of a homomorphism that divides `[n]` is finite**, for `n ≠ 0`. -/
theorem finite_numberFieldSelmerGroup_of_comp_eq_mulBy {n : ℤ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) : Finite (numberFieldSelmerGroup φ) := by
  have hn' : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot, Int.cast_eq_zero]
  let S : Set (HeightOneSpectrum (𝓞 K)) := {v | v.asIdeal ∣ Ideal.span {(n : 𝓞 K)}} ∪
    {v | ¬ (A.baseChange (v.adicCompletion K)).HasGoodModel 𝒪[v.adicCompletion K]}
  have hS : S.Finite :=
    (Ideal.finite_factors hn').union (finite_setOf_not_hasGoodModel_adicCompletion (𝓞 K) A)
  have := finite_kerCoeff_of_comp_eq_mulBy K hn h
  have := finite_unramifiedOutsideH1 K hS (KerCoeff K φ)
  exact Finite.of_injective _ <| AddSubgroup.inclusion_injective <|
    numberFieldSelmerGroup_le_unramifiedOutsideH1 h (S := S)
      (fun v hv hnv ↦ hv (.inl (Ideal.dvd_span_singleton.2 hnv)))
      fun v hv ↦ not_not.1 fun hA ↦ hv (.inr hA)

/-- **The Selmer group of an isogeny is finite.** For an isogeny `φ : A ⟶ B` of abelian varieties
over a number field `K`, the group `Sel_φ(A/K)` is finite. -/
theorem IsIsogeny.finite_numberFieldSelmerGroup (hφ : IsIsogeny φ) :
    Finite (numberFieldSelmerGroup φ) := by
  obtain ⟨ψ, h, -⟩ := hφ.exists_comp_eq_mulBy_deg
  exact finite_numberFieldSelmerGroup_of_comp_eq_mulBy (Nat.cast_ne_zero.2 (deg_pos hφ).ne') h

/-! ### Torsion in the Tate–Shafarevich group -/

variable (A) in
/-- **`Sha(A/K)[n]` is finite for `n ≠ 0`**, for the classical Tate–Shafarevich group of an abelian
variety over a number field. -/
theorem finite_torsionBy_classicalSha {n : ℤ} (hn : n ≠ 0) :
    Finite (AddSubgroup.torsionBy A.classicalSha n) := by
  have hA := isIsogeny_mulBy A hn
  have := hA.etale_of_charZero
  have := hA.finite_numberFieldSelmerGroup
  rw [← ker_classicalShaMap_mulBy]
  exact Finite.of_surjective _ (numberFieldSelmerShaMap_surjective (mulBy A n))

variable (A) in
/-- **`Sha(A/K)[n]` is finite for `n ≠ 0`**, for the Tate–Shafarevich group `A.sha` defined with the
coefficients `A(Kˢ)` at every place. -/
theorem finite_torsionBy_sha {n : ℤ} (hn : n ≠ 0) : Finite (AddSubgroup.torsionBy A.sha n) := by
  have := A.finite_torsionBy_classicalSha hn
  let F : AddSubgroup.torsionBy A.sha n → AddSubgroup.torsionBy A.classicalSha n := fun x ↦
    ⟨A.shaToClassicalSha x, (Submodule.mem_torsionBy_iff _ _).2 <| by
      rw [← map_zsmul, (Submodule.mem_torsionBy_iff _ _).1 x.property, map_zero]⟩
  exact Finite.of_injective F fun _ _ hxy ↦
    Subtype.ext (A.shaToClassicalSha_injective (congrArg Subtype.val hxy))

/-! ### The map of Tate–Shafarevich groups of an isogeny -/

/-- **If `φ ≫ ψ = [n]` with `n ≠ 0`, the map `φ_* : Sha(A/K) → Sha(B/K)` has finite kernel.** -/
theorem finite_ker_classicalShaMap_of_comp_eq_mulBy {n : ℤ} (hn : n ≠ 0)
    (h : φ ≫ ψ = mulBy A n) : Finite (classicalShaMap φ).ker :=
  have := A.finite_torsionBy_classicalSha hn
  Finite.of_injective _ (AddSubgroup.inclusion_injective (ker_classicalShaMap_le_torsionBy h))

/-- **The map `Sha(A/K) → Sha(B/K)` of an isogeny has finite kernel.** -/
theorem IsIsogeny.finite_ker_classicalShaMap (hφ : IsIsogeny φ) :
    Finite (classicalShaMap φ).ker := by
  obtain ⟨ψ, h, -⟩ := hφ.exists_comp_eq_mulBy_deg
  exact finite_ker_classicalShaMap_of_comp_eq_mulBy (Nat.cast_ne_zero.2 (deg_pos hφ).ne') h

/-- **If `φ ≫ ψ = [n]` with `n ≠ 0`, the map `φ_*` of the groups `sha` has finite kernel.** -/
theorem finite_ker_shaMap_of_comp_eq_mulBy {n : ℤ} (hn : n ≠ 0) (h : φ ≫ ψ = mulBy A n) :
    Finite (shaMap φ).ker :=
  have := A.finite_torsionBy_sha hn
  Finite.of_injective _ (AddSubgroup.inclusion_injective (ker_shaMap_le_torsionBy h))

/-- **The map `A.sha → B.sha` of an isogeny has finite kernel.** -/
theorem IsIsogeny.finite_ker_shaMap (hφ : IsIsogeny φ) : Finite (shaMap φ).ker := by
  obtain ⟨ψ, h, -⟩ := hφ.exists_comp_eq_mulBy_deg
  exact finite_ker_shaMap_of_comp_eq_mulBy (Nat.cast_ne_zero.2 (deg_pos hφ).ne') h

/-- If `φ ≫ ψ = [n]` with `n ≠ 0` and the classical Tate–Shafarevich group of `B` is finite, so is
that of `A`. -/
theorem finite_classicalSha_of_comp_eq_mulBy {n : ℤ} (hn : n ≠ 0) (h : φ ≫ ψ = mulBy A n)
    [Finite B.classicalSha] : Finite A.classicalSha :=
  (classicalShaMap φ).finite_iff_finite_ker_range.2
    ⟨finite_ker_classicalShaMap_of_comp_eq_mulBy hn h, inferInstance⟩

/-- **Finiteness of the Tate–Shafarevich group is invariant under isogeny.** -/
theorem IsIsogeny.finite_classicalSha_iff (hφ : IsIsogeny φ) :
    Finite A.classicalSha ↔ Finite B.classicalSha := by
  obtain ⟨ψ, hA, hB⟩ := hφ.exists_comp_eq_mulBy_deg
  have hn : ((deg φ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos hφ).ne'
  exact ⟨fun _ ↦ finite_classicalSha_of_comp_eq_mulBy hn hB,
    fun _ ↦ finite_classicalSha_of_comp_eq_mulBy hn hA⟩

/-- The Tate–Shafarevich group of `A` is infinite exactly when that of an isogenous abelian variety
is. -/
theorem IsIsogeny.infinite_classicalSha_iff (hφ : IsIsogeny φ) :
    Infinite A.classicalSha ↔ Infinite B.classicalSha := by
  rw [← not_finite_iff_infinite, ← not_finite_iff_infinite, hφ.finite_classicalSha_iff]

/-- If `φ ≫ ψ = [n]` with `n ≠ 0` and `B.sha` is finite, so is `A.sha`. -/
theorem finite_sha_of_comp_eq_mulBy {n : ℤ} (hn : n ≠ 0) (h : φ ≫ ψ = mulBy A n)
    [Finite B.sha] : Finite A.sha :=
  (shaMap φ).finite_iff_finite_ker_range.2
    ⟨finite_ker_shaMap_of_comp_eq_mulBy hn h, inferInstance⟩

/-- **Finiteness of `A.sha` is invariant under isogeny.** -/
theorem IsIsogeny.finite_sha_iff (hφ : IsIsogeny φ) : Finite A.sha ↔ Finite B.sha := by
  obtain ⟨ψ, hA, hB⟩ := hφ.exists_comp_eq_mulBy_deg
  have hn : ((deg φ : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.2 (deg_pos hφ).ne'
  exact ⟨fun _ ↦ finite_sha_of_comp_eq_mulBy hn hB, fun _ ↦ finite_sha_of_comp_eq_mulBy hn hA⟩

/-- `A.sha` is infinite exactly when the group of an isogenous abelian variety is. -/
theorem IsIsogeny.infinite_sha_iff (hφ : IsIsogeny φ) : Infinite A.sha ↔ Infinite B.sha := by
  rw [← not_finite_iff_infinite, ← not_finite_iff_infinite, hφ.finite_sha_iff]

end TauCeti.AlgebraicGeometry.AbelianVariety
