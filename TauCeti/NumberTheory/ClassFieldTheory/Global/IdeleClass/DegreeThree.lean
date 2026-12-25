/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.LocalDegrees
import TauCeti.NumberTheory.ClassFieldTheory.Global.ClassFormation
import TauCeti.NumberTheory.ClassFieldTheory.Global.Ideles.DegreeThree

/-!
# The third cohomology of the multiplicative group of a number field

For a finite Galois extension `K/F` of number fields with group `G`, the exact sequence
`0 → Kˣ → I_K → C_K → 0` gives the exact sequence

```text
H²(G, I_K) → H²(G, C_K) → H³(G, Kˣ) → H³(G, I_K).
```

`H³(G, I_K)` vanishes (`subsingleton_groupCohomology_three_idelesRep`). So `H³(G, Kˣ)` is the
cokernel of `H²(G, I_K) → H²(G, C_K)`, which measures the obstruction to lifting a class of
`H²(G, C_K)` to the ideles. With the order of the image of the ideles, the least common multiple of
the local degrees (`natCard_range_map_idelesToIdeleClass_dvd_iff`), this gives the order of
`H³(G, Kˣ)` and a criterion for its vanishing.

## Main results

* `TauCeti.ClassFieldTheory.surjective_δ_principalIdeleShortComplex_two`: the connecting map
  `H²(G, C_K) → H³(G, Kˣ)` is surjective.
* `TauCeti.ClassFieldTheory.range_map_idelesToIdeleClass_eq_ker_δ`: a class of `H²(G, C_K)` lifts
  to the ideles exactly when its image in `H³(G, Kˣ)` is zero.
* `TauCeti.ClassFieldTheory.quotientRangeMapIdelesToIdeleClassEquiv`: `H³(G, Kˣ)` is the quotient
  of `H²(G, C_K)` by the image of `H²(G, I_K)`.
* `TauCeti.ClassFieldTheory.isAddCyclic_groupCohomology_three_ofAlgebraAutOnUnits`: `H³(G, Kˣ)` is
  cyclic.
* `natCard_range_map_idelesToIdeleClass_mul_natCard_groupCohomology_three_ofAlgebraAutOnUnits`:
  the order of the image of `H²(G, I_K)` in `H²(G, C_K)` times the order of `H³(G, Kˣ)` is
  `[K : F]`.
* `TauCeti.ClassFieldTheory.subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff_surjective`:
  `H³(G, Kˣ)` vanishes exactly when `H²(G, I_K) → H²(G, C_K)` is surjective.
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
open scoped Pointwise

namespace TauCeti.ClassFieldTheory

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  [IsGalois F K]

/-- For a finite Galois extension `K/F` of number fields with group `G`, the connecting map
`H²(G, C_K) → H³(G, Kˣ)` of the sequence `0 → Kˣ → I_K → C_K → 0` is surjective. -/
theorem surjective_δ_principalIdeleShortComplex_two :
    Function.Surjective (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl) := by
  have := subsingleton_groupCohomology_three_idelesRep F K
  exact (ModuleCat.epi_iff_surjective _).1 (epi_δ_of_isZero
    (principalIdeleShortComplex_shortExact F K) 2
    (ModuleCat.isZero_of_subsingleton (groupCohomology (idelesRep F K) 3)))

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
`H²(G, C_K) → H³(G, Kˣ)`: a class of `H²(G, C_K)` lifts to the ideles exactly when its image in
`H³(G, Kˣ)` is zero. -/
theorem range_map_idelesToIdeleClass_eq_ker_δ :
    LinearMap.range (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom =
      LinearMap.ker (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl).hom :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).1
    (mapShortComplex₃_exact (principalIdeleShortComplex_shortExact F K) (i := 2) rfl)

/-- For a finite Galois extension `K/F` of number fields with group `G`, the connecting map
induces a linear equivalence from the quotient of `H²(G, C_K)` by the image of `H²(G, I_K)` to
`H³(G, Kˣ)` (`quotientRangeMapIdelesToIdeleClassEquiv_mk`). -/
def quotientRangeMapIdelesToIdeleClassEquiv :
    (groupCohomology (principalIdeleShortComplex F K).X₃ 2 ⧸ LinearMap.range
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) ≃ₗ[ℤ]
      groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3 :=
  -- The quotient module structure of `Function.Exact.linearEquivOfSurjective` is not reducibly
  -- the `ℤ`-module structure of the additive group, so we pass through `AddEquiv`.
  let e := Function.Exact.linearEquivOfSurjective
    (LinearMap.exact_iff.2 (range_map_idelesToIdeleClass_eq_ker_δ F K).symm)
    (surjective_δ_principalIdeleShortComplex_two F K)
  (AddEquiv.mk' e.toEquiv (map_add e)).toIntLinearEquiv

/-- The inverse of `quotientRangeMapIdelesToIdeleClassEquiv` sends the image of a class of
`H²(G, C_K)` under the connecting map to the class of its coset. -/
theorem quotientRangeMapIdelesToIdeleClassEquiv_symm_δ
    (x : groupCohomology (principalIdeleShortComplex F K).X₃ 2) :
    (quotientRangeMapIdelesToIdeleClassEquiv F K).symm
        (δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl x) =
      Submodule.Quotient.mk x :=
  Function.Exact.linearEquivOfSurjective_symm_apply
    (LinearMap.exact_iff.2 (range_map_idelesToIdeleClass_eq_ker_δ F K).symm)
    (surjective_δ_principalIdeleShortComplex_two F K) x

/-- `quotientRangeMapIdelesToIdeleClassEquiv` sends the coset of a class of `H²(G, C_K)` to its
image under the connecting map `H²(G, C_K) → H³(G, Kˣ)`. -/
theorem quotientRangeMapIdelesToIdeleClassEquiv_mk
    (x : groupCohomology (principalIdeleShortComplex F K).X₃ 2) :
    quotientRangeMapIdelesToIdeleClassEquiv F K (Submodule.Quotient.mk x) =
      δ (principalIdeleShortComplex_shortExact F K) 2 3 rfl x :=
  ((LinearEquiv.symm_apply_eq _).1 (quotientRangeMapIdelesToIdeleClassEquiv_symm_δ F K x)).symm

/-- **The order of `H³(G, Kˣ)`.** For a finite Galois extension `K/F` of number fields with group
`G`, the order of the image of `H²(G, I_K) → H²(G, C_K)` times the order of `H³(G, Kˣ)` is
`[K : F]`. With `natCard_range_map_idelesToIdeleClass_dvd_iff`, the order of `H³(G, Kˣ)` is
`[K : F]` divided by the least common multiple of the local degrees. -/
theorem natCard_range_map_idelesToIdeleClass_mul_natCard_groupCohomology_three_ofAlgebraAutOnUnits :
    Nat.card (LinearMap.range
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2).hom) *
      Nat.card (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) = Module.finrank F K := by
  rw [← Nat.card_congr (quotientRangeMapIdelesToIdeleClassEquiv F K).toEquiv]
  exact (Submodule.card_eq_card_quotient_mul_card _).symm.trans
    (natCard_groupCohomology_two_ideleClassRep F K)

/-- For a finite Galois extension `K/F` of number fields with group `G`, `H³(G, Kˣ)` is zero
exactly when every class of `H²(G, C_K)` lifts to the ideles. -/
theorem subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff_surjective :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) ↔
      Function.Surjective
        (map (A := idelesRep F K) (MonoidHom.id _) (idelesToIdeleClass F K) 2) :=
  ((quotientRangeMapIdelesToIdeleClassEquiv F K).toEquiv.subsingleton_congr.symm.trans
    Submodule.Quotient.subsingleton_iff).trans LinearMap.range_eq_top

/-- **When `H³(G, Kˣ)` vanishes.** For a finite Galois extension `K/F` of number fields with group
`G`, `H³(G, Kˣ)` is zero exactly when every natural number divisible by the orders of the
decomposition groups of all finite and all infinite places of `K` is divisible by `[K : F]`, that
is, when the least common multiple of the local degrees is `[K : F]`. -/
theorem subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff :
    Subsingleton (groupCohomology (Rep.ofAlgebraAutOnUnits F K) 3) ↔
      ∀ n : ℕ, (∀ w : HeightOneSpectrum (𝓞 K),
          Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w.asIdeal) ∣ n) →
        (∀ w : InfinitePlace K, Nat.card (MulAction.stabilizer (K ≃ₐ[F] K) w) ∣ n) →
        Module.finrank F K ∣ n :=
  (subsingleton_groupCohomology_three_ofAlgebraAutOnUnits_iff_surjective F K).trans
    (surjective_map_idelesToIdeleClass_iff F K)

end TauCeti.ClassFieldTheory
