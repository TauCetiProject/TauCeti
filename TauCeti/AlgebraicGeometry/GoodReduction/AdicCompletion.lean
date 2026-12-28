/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.BaseChange
public import TauCeti.AlgebraicGeometry.GoodReduction.AbelianVariety
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.AlgebraicGeometry.AbelianScheme.SpreadingOut
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Good reduction over the completions of a Dedekind domain

Let `R` be a Dedekind domain with fraction field `K`, and `A` an abelian variety over `K`. For all
but finitely many height-one primes `v` of `R`, the base change of `A` to the completion `K_v` has
good reduction over the ring of integers of `K_v`.

`A` extends to an abelian scheme over `R[1/f]` for some `f ≠ 0`
(`AbelianVariety.exists_abelianScheme_localizationAway`). If `f ∉ v`, then `f` is a unit in the ring
of integers of `K_v`, and the base change of this abelian scheme along `R[1/f] → 𝒪[K_v]` is a good
model.

## Main results

* `AbelianVariety.hasGoodModel_adicCompletion_of_baseChange_iso`: good reduction over `K_v` when `A`
  is the generic fibre of an abelian scheme over `R[1/f]` and `f ∉ v`.
* `AbelianVariety.finite_setOf_not_hasGoodModel_adicCompletion`: good reduction over the completions
  at all but finitely many primes.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §1.4, Theorem 3.
-/

public section

open CategoryTheory AlgebraicGeometry IsDedekindDomain ValuativeRel

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- **Good reduction at the primes of an explicit model.** If `A` is the generic fibre of an abelian
scheme over `R[1/f]` and `f ∉ v`, the base change of `A` to `K_v` has good reduction. -/
theorem hasGoodModel_adicCompletion_of_baseChange_iso {A : AbelianVariety K} {f : R}
    {B : AbelianScheme (Spec (.of (Localization.Away f)))}
    {k : Spec (.of K) ⟶ Spec (.of (Localization.Away f))}
    (hk : k ≫ Spec.algebraMap R (Localization.Away f) = Spec.algebraMap R K)
    (e : B.baseChange k ≅ AbelianScheme.ofAbelianVariety A) {v : HeightOneSpectrum R}
    (hv : f ∉ v.asIdeal) :
    (A.baseChange (v.adicCompletion K)).HasGoodModel 𝒪[v.adicCompletion K] := by
  let g : R →+* 𝒪[v.adicCompletion K] := (algebraMap R (v.adicCompletion K)).codRestrict _
    v.algebraMap_mem_integer_adicCompletion
  -- `g` is the corestriction of `R → K_v` to the ring of integers, so this holds elementwise
  have hg' : (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K)).comp g =
      algebraMap R (v.adicCompletion K) := RingHom.ext fun _ ↦ rfl
  -- `f` is a unit in the ring of integers of `K_v`
  have hg : IsUnit (g f) := by
    have hf := ((v.isUnit_algebraMap_adicCompletionIntegers_iff (K := K) f).2 hv).map
      (v.integerEquivAdicCompletionIntegers (K := K)).symm
    -- both elements of `𝒪[K_v]` have the image of `f` as underlying element of `K_v`
    have hgf : (v.integerEquivAdicCompletionIntegers (K := K)).symm
        (algebraMap R (v.adicCompletionIntegers K) f) = g f := Subtype.ext <| by
      rw [HeightOneSpectrum.coe_integerEquivAdicCompletionIntegers_symm,
        HeightOneSpectrum.algebraMap_adicCompletionIntegers_apply]
      exact (RingHom.congr_fun hg' f).symm
    rwa [hgf] at hf
  let j : Spec (.of 𝒪[v.adicCompletion K]) ⟶ Spec (.of (Localization.Away f)) :=
    Spec.map (CommRingCat.ofHom (IsLocalization.Away.lift f hg))
  let s : Spec (.of (v.adicCompletion K)) ⟶ Spec (.of 𝒪[v.adicCompletion K]) :=
    Spec.map (CommRingCat.ofHom (algebraMap 𝒪[v.adicCompletion K] (v.adicCompletion K)))
  let t : Spec (.of (v.adicCompletion K)) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K (v.adicCompletion K)))
  -- the two maps `Spec K_v → Spec R[1/f]` agree, since they agree after composing with the open
  -- immersion into `Spec R`
  have hcomm : s ≫ j = t ≫ k := by
    rw [← cancel_mono (Spec.algebraMap R (Localization.Away f)), Category.assoc, Category.assoc, hk,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, IsLocalization.Away.lift_comp,
      ← IsScalarTower.algebraMap_eq, hg']
  exact (hasGoodModel_def _ _).2 ⟨B.baseChange j, ⟨AbelianScheme.toOverFunctor.mapIso
    (B.baseChangeCompIsoOfEq s hcomm ≪≫ (B.baseChangeCompIsoOfEq t rfl).symm ≪≫
      (AbelianScheme.baseChangeFunctor t).mapIso e ≪≫
        eqToIso (AbelianScheme.ofAbelianVariety_baseChange A _).symm)⟩⟩

variable (R) in
/-- **Good reduction at almost all primes.** Let `R` be a Dedekind domain with fraction field `K`
and `A` an abelian variety over `K`. For all but finitely many height-one primes `v` of `R`, the
base change of `A` to the completion `K_v` has good reduction. -/
theorem finite_setOf_not_hasGoodModel_adicCompletion (A : AbelianVariety K) :
    {v : HeightOneSpectrum R |
      ¬ (A.baseChange (v.adicCompletion K)).HasGoodModel 𝒪[v.adicCompletion K]}.Finite := by
  obtain ⟨f, hf, B, k, hk, ⟨e⟩⟩ := A.exists_abelianScheme_localizationAway R
  exact (finite_setOf_mem_asIdeal hf).subset fun v hv ↦ by_contra fun hfv ↦
    hv (hasGoodModel_adicCompletion_of_baseChange_iso hk e hfv)

end TauCeti.AlgebraicGeometry.AbelianVariety
