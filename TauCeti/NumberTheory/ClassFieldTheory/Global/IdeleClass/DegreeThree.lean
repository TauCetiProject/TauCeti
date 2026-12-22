/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.LocalDegrees
public import TauCeti.NumberTheory.ClassFieldTheory.UnitsLayer
import TauCeti.LinearAlgebra.LinearMap.Cardinality
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Archimedean.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Formation.Tate.DegreeThree
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation

/-!
# The third cohomology of the multiplicative group of a number field

For a finite Galois extension `K/F` of number fields with group `G`, the exact sequence
`0 → Kˣ → I_K → C_K → 0` gives the exact sequence

```text
H²(G, I_K) → H²(G, C_K) → H³(G, Kˣ) → H³(G, I_K).
```

This file shows that `H³(G, I_K)` vanishes, because the local `H³` vanish at every place. So
`H³(G, Kˣ)` is the cokernel of `H²(G, I_K) → H²(G, C_K)`, which measures the obstruction to
lifting a class of `H²(G, C_K)` to the ideles. With the order of the image of the ideles, the least
common multiple of the local degrees (`natCard_range_map_idelesToIdeleClass_dvd_iff`), this gives
the order of `H³(G, Kˣ)` and a criterion for its vanishing.

## Main results

* `TauCeti.ClassFieldTheory.ClassFormation.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits`:
  if the units formation of `K` is a class formation, `H³(Gal(L/K), Lˣ)` vanishes.
* `IsDedekindDomain.HeightOneSpectrum.subsingleton_groupCohomology_three_semilocalUnitsRep`,
  `NumberField.InfinitePlace.subsingleton_groupCohomology_three_infiniteSemilocalUnitsRep`: `H³` of
  the semi-local units at a finite or an infinite place vanishes.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_idelesRep`: `H³(G, I_K)` vanishes.
* `TauCeti.ClassFieldTheory.surjective_δ_principalIdeleShortComplex_two`: the connecting map
  `H²(G, C_K) → H³(G, Kˣ)` is surjective.
* `TauCeti.ClassFieldTheory.isAddCyclic_groupCohomology_three_ofAlgebraAutOnUnits`: `H³(G, Kˣ)` is
  cyclic.
* `TauCeti.ClassFieldTheory.natCard_range_map_idelesToIdeleClass_mul_natCard_groupCohomology_three`:
  the order of the image of `H²(G, I_K)` in `H²(G, C_K)` times the order of `H³(G, Kˣ)` is
  `[K : F]`.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff`:
  `H³(G, Kˣ)` vanishes exactly when the least common multiple of the local degrees is `[K : F]`.

## References

* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VII, §11.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter VII.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField groupCohomology TauCeti.GlobalNumberFields
open scoped AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

/-- If the units formation of `K` is a class formation, then for a finite Galois extension `L/K`
the third cohomology `H³(Gal(L/K), Lˣ)` vanishes. -/
theorem ClassFormation.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits
    (cf : ClassFormation (unitsFormation K)) :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits K L) 3) := by
  have := cf.subsingleton_H3 (NormalLayer.ofOpenNormal (fixingOpenNormalSubgroup K L))
  exact (layerCohomologyEquiv (IsSepClosed.lift : L →ₐ[K] SeparableClosure K) 3).symm.subsingleton

end TauCeti.ClassFieldTheory

namespace IsDedekindDomain.HeightOneSpectrum

open TauCeti TauCeti.ClassFieldTheory

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At a finite place `v` of `F`, the third Tate cohomology of the semi-local units of a finite
Galois extension `K/F` vanishes. -/
theorem subsingleton_tateCohomology_three_semilocalUnitsRep (v : HeightOneSpectrum (𝓞 F)) :
    Subsingleton (tateCohomology (semilocalUnitsRep K v) 3) := by
  obtain ⟨w, rfl⟩ := HeightOneSpectrum.under_surjective (𝓞 F) (𝓞 K) v
  have := isGalois_adicCompletion (w.under (𝓞 F)) w
  have := finite_of_valuativeExtension ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K)
  have := (localClassFormation ((w.under (𝓞 F)).adicCompletion F)
    ).subsingleton_groupCohomology_three_ofAlgebraAutOnUnits (L := w.adicCompletion K)
  let e : tateCohomology (semilocalUnitsRep K (w.under (𝓞 F))) 3 ≃+ groupCohomology
      (Rep.ofAlgebraAutOnUnits ((w.under (𝓞 F)).adicCompletion F) (w.adicCompletion K)) 3 :=
    (semilocalUnitsTateCohomologyIsoPos _ w 3 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app _).toLinearEquiv.toAddEquiv
  exact e.toEquiv.subsingleton

/-- At a finite place `v` of `F`, the third cohomology of the semi-local units of a finite Galois
extension `K/F` vanishes. -/
theorem subsingleton_groupCohomology_three_semilocalUnitsRep (v : HeightOneSpectrum (𝓞 F)) :
    Subsingleton (groupCohomology (semilocalUnitsRep K v) 3) := by
  have := subsingleton_tateCohomology_three_semilocalUnitsRep (K := K) v
  exact ((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app
    (semilocalUnitsRep K v)).symm.toLinearEquiv.toEquiv.subsingleton

end IsDedekindDomain.HeightOneSpectrum

namespace NumberField.InfinitePlace

open TauCeti TauCeti.ClassFieldTheory

attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- At an infinite place `v` of `F`, the third Tate cohomology of the semi-local units of a finite
Galois extension `K/F` vanishes. -/
theorem subsingleton_tateCohomology_three_infiniteSemilocalUnitsRep (v : InfinitePlace F) :
    Subsingleton (tateCohomology (infiniteSemilocalUnitsRep K v) 3) := by
  obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := K) v
  have := isGalois_completion (w.comap (algebraMap F K)) w
  have := (infiniteClassFormation (w.comap (algebraMap F K))
    ).subsingleton_groupCohomology_three_ofAlgebraAutOnUnits (L := w.Completion)
  let e : tateCohomology (infiniteSemilocalUnitsRep K (w.comap (algebraMap F K))) 3 ≃+
      groupCohomology (Rep.ofAlgebraAutOnUnits (w.comap (algebraMap F K)).Completion
        w.Completion) 3 :=
    (infiniteSemilocalUnitsTateCohomologyIsoPos _ w 3 ≪≫
      (_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app _).toLinearEquiv.toAddEquiv
  exact e.toEquiv.subsingleton

/-- At an infinite place `v` of `F`, the third cohomology of the semi-local units of a finite
Galois extension `K/F` vanishes. -/
theorem subsingleton_groupCohomology_three_infiniteSemilocalUnitsRep (v : InfinitePlace F) :
    Subsingleton (groupCohomology (infiniteSemilocalUnitsRep K v) 3) := by
  have := subsingleton_tateCohomology_three_infiniteSemilocalUnitsRep (K := K) v
  exact ((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app
    (infiniteSemilocalUnitsRep K v)).symm.toLinearEquiv.toEquiv.subsingleton

end NumberField.InfinitePlace

namespace TauCeti.ClassFieldTheory

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- For a finite Galois extension `K/F` of number fields with group `G`, the third cohomology
`H³(G, I_K)` of the ideles vanishes. -/
theorem subsingleton_groupCohomology_three_idelesRep :
    Subsingleton (groupCohomology (idelesRep F K) 3) := by
  have : Subsingleton (tateCohomology (idelesRep F K) 3) := ⟨fun x y ↦ by
    have h (z : tateCohomology (idelesRep F K) 3) : z = 0 :=
      eq_zero_of_forall_map_semilocal_eq_zero K 3
        (fun v ↦ (HeightOneSpectrum.subsingleton_tateCohomology_three_semilocalUnitsRep v).elim _ _)
        (fun w ↦ (InfinitePlace.subsingleton_tateCohomology_three_infiniteSemilocalUnitsRep w
          ).elim _ _)
    rw [h x, h y]⟩
  exact ((_root_.TateCohomology.isoGroupCohomology (R := ℤ) 3).app
    (idelesRep F K)).symm.toLinearEquiv.toEquiv.subsingleton

/-- For a finite Galois extension `K/F` of number fields with group `G`, the connecting map
`H²(G, C_K) → H³(G, Kˣ)` of the sequence `0 → Kˣ → I_K → C_K → 0` is surjective. -/
theorem surjective_δ_principalIdeleShortComplex_two :
    Function.Surjective (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl) := by
  have := subsingleton_groupCohomology_three_idelesRep F K
  intro x
  exact (ShortComplex.moduleCat_exact_iff _).1
    (mapShortComplex₁_exact (principalIdeleShortComplex_shortExact F K) (i := 2) rfl) x
    (Subsingleton.elim (α := groupCohomology (idelesRep F K) 3) _ _)

/-- For a finite Galois extension `K/F` of number fields with group `G`, the third cohomology
`H³(G, Kˣ)` is cyclic. -/
theorem isAddCyclic_groupCohomology_three_ofAlgebraAutOnUnits :
    IsAddCyclic (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) := by
  have : IsAddCyclic (groupCohomology (principalIdeleShortComplex F K).X₃ 2) :=
    isAddCyclic_groupCohomology_two_ideleClassRep F K
  exact isAddCyclic_of_surjective (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl).hom
    (surjective_δ_principalIdeleShortComplex_two F K)

omit [NumberField F] [IsGalois F K] in
/-- The image of `H²(G, I_K) → H²(G, C_K)` is the kernel of the connecting map
`H²(G, C_K) → H³(G, Kˣ)`. -/
private theorem range_map_idelesToIdeleClass_eq_ker_δ :
    LinearMap.range (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom =
      LinearMap.ker (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (mapShortComplex₃_exact (principalIdeleShortComplex_shortExact F K) (i := 2) rfl)

/-- **The order of `H³(G, Kˣ)`.** For a finite Galois extension `K/F` of number fields with group
`G`, the order of the image of `H²(G, I_K) → H²(G, C_K)` times the order of `H³(G, Kˣ)` is
`[K : F]`. With `natCard_range_map_idelesToIdeleClass_dvd_iff`, the order of `H³(G, Kˣ)` is
`[K : F]` divided by the least common multiple of the local degrees. -/
theorem natCard_range_map_idelesToIdeleClass_mul_natCard_groupCohomology_three :
    Nat.card (LinearMap.range
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) *
      Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) = Module.finrank F K := by
  let δ₂ := δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl
  have hn : Nat.card (groupCohomology (principalIdeleShortComplex F K).X₃ 2) =
      Module.finrank F K := natCard_groupCohomology_two_ideleClassRep F K
  rw [range_map_idelesToIdeleClass_eq_ker_δ, ← hn,
    LinearMap.card_eq_card_range_mul_card_ker δ₂.hom,
    LinearMap.range_eq_top.2 (surjective_δ_principalIdeleShortComplex_two F K),
    Nat.card_congr Submodule.topEquiv.toEquiv]
  exact mul_comm _ _

/-- **When `H³(G, Kˣ)` vanishes.** For a finite Galois extension `K/F` of number fields with group
`G`, `H³(G, Kˣ)` is zero exactly when every natural number divisible by the orders of the
decomposition groups of all finite and all infinite places of `K` is divisible by `[K : F]`, that
is, when the least common multiple of the local degrees is `[K : F]`. -/
theorem subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) ↔
      ∀ n : ℕ, (∀ w : HeightOneSpectrum (𝓞 K),
          Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ n) →
        (∀ w : InfinitePlace K, Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ n) →
        Module.finrank F K ∣ n := by
  have h := range_map_idelesToIdeleClass_eq_ker_δ F K
  rw [← surjective_map_idelesToIdeleClass_iff]
  refine ⟨fun _ x ↦ ?_, fun hs ↦ ⟨fun a b ↦ ?_⟩⟩
  · have hx : x ∈ LinearMap.ker (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl).hom :=
      Subsingleton.elim (α := groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) _ _
    rw [← h] at hx
    exact LinearMap.mem_range.1 hx
  · have h0 (c : groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) : c = 0 := by
      obtain ⟨y, rfl⟩ := surjective_δ_principalIdeleShortComplex_two F K c
      obtain ⟨z, rfl⟩ := hs y
      exact h.le ⟨z, rfl⟩
    rw [h0 a, h0 b]

end TauCeti.ClassFieldTheory
