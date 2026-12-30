/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Over
import TauCeti.NumberTheory.Cyclotomic.Place.Decomposition
import TauCeti.RingTheory.Valuation.InfiniteGalois

/-!
# Places of a cyclotomic field below the translates of a place

Let `K` be a number field, `ζ` a primitive `M`-th root of unity in `AlgebraicClosure K` and `A` a
place of `AlgebraicClosure K`, read as a valuation subring. The group `Gal(AlgebraicClosure K/K)`
is transitive on the places with the same restriction to `K` as `A`, and an element with trivial
cyclotomic character mod `M` fixes `K(ζ)`. So the place of `K(ζ)` below a translate `g • A` depends
only on the cyclotomic character of `g` mod `M`, and every place of `K(ζ)` above that of `K` below
`A` arises in this way. If `A` lies above a prime `q ≡ 1 mod M`, its decomposition group has trivial
cyclotomic character mod `M`, and the places below `g • A` and `h • A` are equal only if `g` and
`h` have the same character.

## Main results

* `ValuationSubring.LiesOver.eq_of_localModularCyclotomicCharacter_eq`: the places of `K(ζ)` below
  `g • A` and `h • A` are equal if `g` and `h` have the same cyclotomic character mod `M`.
* `ValuationSubring.LiesOver.eq_iff_localModularCyclotomicCharacter_eq`: the converse holds as well
  if `A` lies above a prime `q` with `M ∣ q - 1`.
* `ValuationSubring.LiesOver.mem_range_iff_comap_eq`: if the `s i` represent all values of the
  cyclotomic character mod `M`, the places below the `s i • A` are the places of `K(ζ)` above the
  place of `K` below `A`.
-/

public section

open IsDedekindDomain NumberField IntermediateField TauCeti
open scoped Pointwise

namespace ValuationSubring

variable {K : Type*} [Field K] [NumberField K] {M : ℕ} [NeZero M] {ζ : AlgebraicClosure K}
  (hζ : IsPrimitiveRoot ζ M) {A : ValuationSubring (AlgebraicClosure K)}
  {v w : HeightOneSpectrum (𝓞 K⟮ζ⟯)} {g h : Gal(AlgebraicClosure K/K)}
include hζ

/-- **The place of `K(ζ)` below a translate depends only on the cyclotomic character.** If `g` and
`h` have the same cyclotomic character mod `M`, then `g • A` and `h • A` lie over the same place of
`K(ζ)`, for a primitive `M`-th root of unity `ζ`. -/
theorem LiesOver.eq_of_localModularCyclotomicCharacter_eq (hv : (g • A).LiesOver v)
    (hw : (h • A).LiesOver w)
    (hgh : localModularCyclotomicCharacter K M g = localModularCyclotomicCharacter K M h) :
    v = w := by
  -- `h * g⁻¹` fixes `ζ`, and carries `g • A` to `h • A`
  obtain ⟨f, hf⟩ := exists_restrictScalars_eq_of_localModularCyclotomicCharacter_eq_one hζ
    (g := h * g⁻¹) (by rw [localModularCyclotomicCharacter_mul,
      localModularCyclotomicCharacter_inv, hgh, mul_inv_cancel])
  have hfA : f • g • A = h • A := by
    rw [← restrictScalars_smul (R := K), hf, mul_smul h g⁻¹ (g • A), inv_smul_smul g A]
  exact LiesOver.unique _ (hfA ▸ LiesOver.smul_algEquiv _ hv f) hw

/-- **Translates of a place above a split prime.** Let `A` lie above a prime `q` with `M ∣ q - 1`.
Then `g • A` and `h • A` lie over the same place of `K(ζ)`, for a primitive `M`-th root of unity
`ζ`, exactly when `g` and `h` have the same cyclotomic character mod `M`. -/
theorem LiesOver.eq_iff_localModularCyclotomicCharacter_eq {q : ℕ} (hq : q.Prime)
    (hqA : A.valuation (q : AlgebraicClosure K) < 1) (hqM : M ∣ q - 1) (hv : (g • A).LiesOver v)
    (hw : (h • A).LiesOver w) :
    v = w ↔ localModularCyclotomicCharacter K M g = localModularCyclotomicCharacter K M h := by
  refine ⟨?_, LiesOver.eq_of_localModularCyclotomicCharacter_eq hζ hv hw⟩
  rintro rfl
  have : IsCyclotomicExtension {M} K K⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension K
  have : NumberField K⟮ζ⟯ := IsCyclotomicExtension.numberField {M} K _
  -- an automorphism `f` over `K(ζ)` carries `g • A` to `h • A`
  obtain ⟨f, hf⟩ := exists_algEquiv_smul_eq_of_comap_eq_of_isGalois
    (hv.comap_eq.trans hw.comap_eq.symm)
  have hD : (h⁻¹ * f.restrictScalars K * g) • A = A := by
    rw [mul_smul (h⁻¹ * f.restrictScalars K) g A, mul_smul h⁻¹ (f.restrictScalars K) (g • A),
      restrictScalars_smul, hf, inv_smul_smul h A]
  have h1 : localModularCyclotomicCharacter K M (h⁻¹ * f.restrictScalars K * g) = 1 :=
    (localModularCyclotomicCharacter_apply K _ _).trans
      (modularCyclotomicCharacter_eq_one_of_mem_decompositionGroup hq hqA hqM _
        ((A.mem_decompositionGroup_iff _).mpr hD))
  rw [localModularCyclotomicCharacter_mul, localModularCyclotomicCharacter_mul,
    localModularCyclotomicCharacter_inv, localModularCyclotomicCharacter_restrictScalars_eq_one hζ,
    mul_one, inv_mul_eq_one] at h1
  exact h1.symm

/-- **The places below the translates of a place.** Let the `s i` represent all values of the
cyclotomic character mod `M` of `K`, and let `w i` be the place of `K(ζ)` below `s i • A`, for a
primitive `M`-th root of unity `ζ`. A place of `K(ζ)`, below a place `B` of the algebraic closure,
is one of the `w i` exactly when `A` and `B` have the same restriction to `K`. -/
theorem LiesOver.mem_range_iff_comap_eq {ι : Type*} {s : ι → Gal(AlgebraicClosure K/K)}
    (hs : ∀ g, ∃ i, localModularCyclotomicCharacter K M (s i) =
      localModularCyclotomicCharacter K M g)
    {w : ι → HeightOneSpectrum (𝓞 K⟮ζ⟯)} (hw : ∀ i, (s i • A).LiesOver (w i))
    {B : ValuationSubring (AlgebraicClosure K)} (hB : B.LiesOver v) :
    v ∈ Set.range w ↔ B.comap (algebraMap K (AlgebraicClosure K)) =
      A.comap (algebraMap K (AlgebraicClosure K)) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨i, rfl⟩
    have : IsCyclotomicExtension {M} K K⟮ζ⟯ := hζ.intermediateField_adjoin_isCyclotomicExtension K
    have : NumberField K⟮ζ⟯ := IsCyclotomicExtension.numberField {M} K _
    have h := congrArg (comap · (algebraMap K K⟮ζ⟯)) (hB.comap_eq.trans (hw i).comap_eq.symm)
    simpa only [comap_comap, ← IsScalarTower.algebraMap_eq, comap_algebraMap_pointwise_smul] using h
  · -- `B` is a translate of `A`
    obtain ⟨g, rfl⟩ := exists_algEquiv_smul_eq_of_comap_eq_of_isGalois h.symm
    obtain ⟨i, hi⟩ := hs g
    exact ⟨i, LiesOver.eq_of_localModularCyclotomicCharacter_eq hζ (hw i) hB hi⟩

end ValuationSubring
