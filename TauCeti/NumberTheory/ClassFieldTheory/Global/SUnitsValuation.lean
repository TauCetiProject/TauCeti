/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.SIdeles
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
public import TauCeti.NumberTheory.ClassFieldTheory.Global.PlacePermutation.Basic
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.RingTheory.DedekindDomain.SInteger.Rank

/-!
# The Galois-equivariant valuation of S-units

For an extension of number fields `L/K`, valuation sends an `S`-unit of `L` to an
integer-valued function on the primes of `L` above `S`. This file constructs that map as a
morphism of integral Galois representations. The equivariance is the local identity that the
valuation of a Galois translate at the translated prime equals the original valuation.
The map is the finite-place input to the comparison between the `S`-units and the place
permutation lattice in the Herbrand-quotient calculation for idele classes.

The underlying valuation and its finite-index image are `Set.unitValuation` and
`TauCeti.finiteIndex_range_unitValuation`. See J. S. Milne, *Class Field Theory*, Chapter VII, §3.

## Main definitions and results

* `TauCeti.ClassFieldTheory.sUnitsValuation`: the valuation map from the `S`-units to the free
  module on the primes above `S`, as a morphism of Galois representations.
* `TauCeti.ClassFieldTheory.sUnitsValuation_hom_apply_eq_zero_iff`: an `S`-unit has zero
  valuation vector exactly when it is a unit at every prime of `L`.
* `TauCeti.ClassFieldTheory.exists_sUnitsValuation_hom_apply_eq_nsmul`: every vector of the free
  module has a nonzero multiple which is the valuation vector of an `S`-unit.
* `TauCeti.ClassFieldTheory.baseChange_sUnitsValuation_surjective`: after tensoring with any
  `ℚ`-algebra, the valuation map is surjective.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField MonoidAlgebra
open scoped NumberField Pointwise

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

/-- The valuation of a Galois translate at the translated prime is the original valuation. -/
theorem valuationOfNeZero_smul_primesAbove (S : Set (HeightOneSpectrum (𝓞 K)))
    (σ : L ≃ₐ[K] L) (w : ↥(primesAbove (𝓞 K) (𝓞 L) S)) (u : Lˣ) :
    (σ • w).val.valuationOfNeZero (σ • u) = w.val.valuationOfNeZero u := by
  apply WithZero.coe_injective
  rw [valuationOfNeZero_eq, valuationOfNeZero_eq]
  simpa only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass] using
    valuation_apply_eq_of_asIdeal_eq_smul σ
      (asIdeal_smul_primesAbove_ringOfIntegers K L S σ w) (u : L)

/-- The valuation tuple of an `S`-unit, written additively as a vector in the free module on
the primes above `S`. -/
def sUnitsValuation (S : Finset (HeightOneSpectrum (𝓞 K))) :
    sUnitsRep L (↑S : Set _) ⟶
      Rep.ofMulAction ℤ (L ≃ₐ[K] L) ↥(primesAbove (𝓞 K) (𝓞 L) ↑S) := by
  classical
  letI := (primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).to_subtype
  let e : Additive (↥(primesAbove (𝓞 K) (𝓞 L) ↑S) → Multiplicative ℤ) ≃ₗ[ℤ]
      (↥(primesAbove (𝓞 K) (𝓞 L) ↑S) → ℤ) :=
    (MulEquiv.funMultiplicative _ ℤ).symm.toAdditiveLeft.toIntLinearEquiv
  let v := (Set.unitValuation (primesAbove (𝓞 K) (𝓞 L) ↑S) L).toAdditive.toIntLinearMap
  let q := (Finsupp.linearEquivFunOnFinite ℤ ℤ
    ↥(primesAbove (𝓞 K) (𝓞 L) ↑S)).symm.toLinearMap
  let r : (↥(primesAbove (𝓞 K) (𝓞 L) ↑S) →₀ ℤ) →ₗ[ℤ]
      MonoidAlgebra ℤ ↥(primesAbove (𝓞 K) (𝓞 L) ↑S) :=
    (MonoidAlgebra.coeffLinearEquiv ℤ).symm.toLinearMap
  let f := r ∘ₗ q ∘ₗ e.toLinearMap ∘ₗ v
  exact Rep.ofHom ⟨f, by
    intro σ
    ext u w
    simp only [LinearMap.comp_apply, Representation.coeff_ofMulAction]
    -- The four linear equivalences defining `f` reduce its coefficients to `unitValuation`.
    change Multiplicative.toAdd
        (Set.unitValuation (primesAbove (𝓞 K) (𝓞 L) ↑S) L (σ • u.toMul) w) =
      Multiplicative.toAdd
        (Set.unitValuation (primesAbove (𝓞 K) (𝓞 L) ↑S) L u.toMul (σ⁻¹ • w))
    have h := valuationOfNeZero_smul_primesAbove (↑S : Set _) σ (σ⁻¹ • w) u.toMul
    simpa only [Set.unitValuation_apply, smul_inv_smul,
      GlobalNumberFields.coe_smul_unit_primesAbove] using congrArg Multiplicative.toAdd h⟩

/-- The coefficient of the `S`-unit valuation vector at a prime is its additive valuation. -/
@[simp]
theorem coeff_sUnitsValuation (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : Additive ((primesAbove (𝓞 K) (𝓞 L) ↑S).unit L))
    (w : ↥(primesAbove (𝓞 K) (𝓞 L) ↑S)) :
    (dsimp% only ((sUnitsValuation (K := K) (L := L) S).hom u)).coeff w =
      Multiplicative.toAdd (Set.unitValuation (primesAbove (𝓞 K) (𝓞 L) ↑S) L u.toMul w) :=
  (rfl)

/-- An `S`-unit has zero valuation vector exactly when it is a unit at every prime of `L`, that is,
when it lies in the `∅`-units. -/
theorem sUnitsValuation_hom_apply_eq_zero_iff (S : Finset (HeightOneSpectrum (𝓞 K)))
    (u : Additive ((primesAbove (𝓞 K) (𝓞 L) ↑S).unit L)) :
    (sUnitsValuation S).hom u = 0 ↔
      ((u.toMul : _) : Lˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L := by
  rw [← Subgroup.mem_subgroupOf, ← Set.unitValuation_ker, MonoidHom.mem_ker,
    MonoidAlgebra.ext_iff, Finsupp.ext_iff, funext_iff]
  refine forall_congr' fun w ↦ ?_
  rw [coeff_sUnitsValuation]
  simp only [Set.unitValuation_apply, toAdd_valuationOfNeZero_eq_log, coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply, Pi.one_apply, valuationOfNeZero_eq_iff, WithZero.coe_one]
  have hx : valuation L (w : HeightOneSpectrum (𝓞 L)) ((u.toMul : Lˣ) : L) ≠ 0 := by simp
  exact ⟨fun h ↦ by rw [← WithZero.exp_log hx, h, WithZero.exp_zero],
    fun h ↦ by rw [h, WithZero.log_one]⟩

/-- **The valuation of `S`-units has finite cokernel**: every vector of the free module on the
primes above `S` has a nonzero multiple which is the valuation vector of an `S`-unit. -/
theorem exists_sUnitsValuation_hom_apply_eq_nsmul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : MonoidAlgebra ℤ (primesAbove (𝓞 K) (𝓞 L) ↑S)) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ u : Additive ((primesAbove (𝓞 K) (𝓞 L) ↑S).unit L),
      (sUnitsValuation S).hom u = n • y := by
  have := (primesAbove_finite (𝓞 K) (𝓞 L) S.finite_toSet).to_subtype
  have hfin := TauCeti.finiteIndex_range_unitValuation (𝓞 L) L (primesAbove (𝓞 K) (𝓞 L) ↑S)
  let t : primesAbove (𝓞 K) (𝓞 L) ↑S → Multiplicative ℤ := fun w ↦ .ofAdd (y.coeff w)
  obtain ⟨u, hu⟩ := (Set.unitValuation (primesAbove (𝓞 K) (𝓞 L) ↑S) L).range.pow_index_mem t
  refine ⟨_, hfin.index_ne_zero, Additive.ofMul u, MonoidAlgebra.ext <| Finsupp.ext fun w ↦ ?_⟩
  rw [coeff_sUnitsValuation, toMul_ofMul, hu]
  simp [t]

/-- After tensoring with a `ℚ`-algebra `R`, the valuation of `S`-units is surjective. -/
theorem baseChange_sUnitsValuation_surjective (S : Finset (HeightOneSpectrum (𝓞 K)))
    (R : Type*) [CommRing R] [Algebra ℚ R] :
    Function.Surjective ((sUnitsValuation (L := L) S).hom.toLinearMap.baseChange R) := by
  refine LinearMap.baseChange_surjective_of_isTorsion'_coker _ (S := nonZeroDivisors ℤ)
    (fun _ hs ↦ TauCeti.isUnit_algebraMap_int_of_mem_nonZeroDivisors hs) ?_
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨n, hn, u, hu⟩ := exists_sUnitsValuation_hom_apply_eq_nsmul S y
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩, ?_⟩
    rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨u, by simpa using hu⟩

end TauCeti.ClassFieldTheory
