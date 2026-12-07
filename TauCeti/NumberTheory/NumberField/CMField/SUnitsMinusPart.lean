/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.CMField
public import TauCeti.NumberTheory.ClassFieldTheory.Global.SUnitsValuation
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Flat.Domain
import Mathlib.RingTheory.Flat.Stability
import TauCeti.Algebra.Module.Torsion.Localization
import TauCeti.LinearAlgebra.End.AntiInvariant
import TauCeti.RingTheory.DedekindDomain.SInteger.Rank

/-!
# The valuation of S-units of a CM field on minus parts

Let `L/K` be an extension of number fields with `L` a CM field, `S` a finite set of primes of `K`,
`U` the `S`-units of `L` (the units at every prime of `L` not above `S`) and `X` the free abelian
group on the primes of `L` above `S`. The valuation map `o : U → X`,
`TauCeti.ClassFieldTheory.sUnitsValuation`, records the valuations of an `S`-unit at the primes
above `S`; it is equivariant for `Aut(L/K)`. Suppose that some `c ∈ Aut(L/K)` acts on `L` as its
complex conjugation, as it does when `K` is totally real.

The main result is that after tensoring with any `ℚ`-algebra `R` (such as `ℚ` itself, or a
`p`-adic field containing the values of a character), `o` restricts to an isomorphism between the
minus parts, the `-1`-eigenspaces of `c`:

`(R ⊗ U)⁻ ≃ (R ⊗ X)⁻`.

This is the valuation isomorphism `U⁻ ⊗ ℚ ≅ X⁻ ⊗ ℚ` that makes Gross's `p`-adic regulator
well defined: it identifies the `χ`-components of the `p`-units and of the divisors above `p`
for a totally odd character `χ`. The proof has three inputs:

* `o` has finite cokernel, because the class number of `L` kills the class group
  (`TauCeti.finiteIndex_range_unitValuation`), so `R ⊗ o` is surjective;
* the kernel of `o` is the group of units of `𝓞 L` (`Set.unitValuation_ker`), and a unit `u` of a
  CM field satisfies `u / c(u) ∈ μ(L)` (Mathlib's `IsCMField.unitsMulComplexConjInv`), so after
  tensoring with `R`, which is flat over `ℤ`, the kernel of `R ⊗ o` is fixed by `c`;
* a surjection, intertwining an involution, whose kernel lies in the plus part restricts to an
  isomorphism of minus parts when `2` is invertible (`TauCeti.End.bijective_restrict_ker_one_add`).

## Main definitions and results

* `TauCeti.ClassFieldTheory.sUnitsValuation_hom_apply_eq_zero_iff`: an `S`-unit has zero
  valuation vector exactly when it is a unit at every prime of `L`.
* `TauCeti.ClassFieldTheory.exists_nsmul_eq_sUnitsValuation_hom_apply`: every vector of `X` has
  a nonzero multiple which is the valuation vector of an `S`-unit.
* `TauCeti.ClassFieldTheory.exists_pow_smul_eq_pow_of_mem_unit_empty`: an `S`-unit which is a
  unit of `𝓞 L` has a nonzero power fixed by the complex conjugation.
* `TauCeti.ClassFieldTheory.surjective_baseChange_sUnitsValuation`: `R ⊗ o` is surjective.
* `TauCeti.ClassFieldTheory.ker_baseChange_sUnitsValuation_le`: the kernel of `R ⊗ o` is fixed by
  the complex conjugation.
* `TauCeti.ClassFieldTheory.sUnitsValuationMinusEquiv`: the isomorphism `(R ⊗ U)⁻ ≃ (R ⊗ X)⁻`
  induced by `R ⊗ o`.

## References

* S. Dasgupta, M. Kakde and K. Ventullo, *On the Gross–Stark conjecture*, Ann. of Math. 188
  (2018), 833–870, §1, (5)–(6), and §1.1.
* B. H. Gross, *p-adic L-series at s = 0*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. 28 (1981),
  979–994, §1.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField LinearMap
open scoped NumberField TensorProduct

namespace TauCeti.ClassFieldTheory

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))

/-- An `S`-unit has zero valuation vector exactly when it is a unit at every prime of `L`, that is,
when it lies in the `∅`-units. -/
theorem sUnitsValuation_hom_apply_eq_zero_iff
    (u : Additive ((primesAbove (𝓞 K) (𝓞 L) ↑S).unit L)) :
    (sUnitsValuation S).hom u = 0 ↔
      ((u.toMul : _) : Lˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L := by
  rw [← Subgroup.mem_subgroupOf, ← Set.unitValuation_ker, MonoidHom.mem_ker,
    MonoidAlgebra.ext_iff, Finsupp.ext_iff, funext_iff]
  refine forall_congr' fun w ↦ ?_
  rw [coeff_sUnitsValuation]
  simp

/-- **The valuation of `S`-units has finite cokernel**: every vector of the free module on the
primes above `S` has a nonzero multiple which is the valuation vector of an `S`-unit. -/
theorem exists_nsmul_eq_sUnitsValuation_hom_apply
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

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- In a `ℚ`-algebra every nonzero integer is a unit. -/
private theorem isUnit_algebraMap_int {s : ℤ} (hs : s ∈ nonZeroDivisors ℤ) :
    IsUnit (algebraMap ℤ R s) := by
  rw [eq_intCast, ← map_intCast (algebraMap ℚ R)]
  exact (IsUnit.mk0 _ (Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hs))).map _

/-- After tensoring with a `ℚ`-algebra `R`, the valuation of `S`-units is surjective. -/
theorem surjective_baseChange_sUnitsValuation :
    Function.Surjective ((sUnitsValuation (L := L) S).hom.toLinearMap.baseChange R) := by
  refine baseChange_surjective_of_isTorsion'_coker _ (S := nonZeroDivisors ℤ)
    (fun s hs ↦ isUnit_algebraMap_int R hs) ?_
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H y =>
    obtain ⟨n, hn, u, hu⟩ := exists_nsmul_eq_sUnitsValuation_hom_apply S y
    refine ⟨⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn)⟩, ?_⟩
    rw [Submonoid.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨u, by simpa using hu⟩

variable [IsCMField L] {c : L ≃ₐ[K] L}

omit [NumberField K] in
/-- **The complex conjugation fixes the units modulo torsion**: if `c` acts on the CM field `L` as
its complex conjugation, then an `S`-unit `u` which is a unit at every prime of `L` has a nonzero
power fixed by `c`. Indeed `u / c(u)` is a root of unity. -/
theorem exists_pow_smul_eq_pow_of_mem_unit_empty (hc : ∀ x, c x = IsCMField.complexConj L x)
    {u : (primesAbove (𝓞 K) (𝓞 L) ↑S).unit L}
    (hu : (u : Lˣ) ∈ (∅ : Set (HeightOneSpectrum (𝓞 L))).unit L) :
    ∃ n : ℕ, 0 < n ∧ (c • u) ^ n = u ^ n := by
  obtain ⟨e, he⟩ := (Set.mem_unit_empty_iff L).1 hu
  obtain ⟨n, hn, hpow⟩ :=
    (isOfFinOrder_of_finite (IsCMField.unitsMulComplexConjInv L e)).exists_pow_eq_one
  have hpow : (IsCMField.unitsComplexConj L e) ^ n = e ^ n := by
    have := congrArg Subtype.val hpow
    simp only [IsCMField.unitsMulComplexConjInv_apply, mul_pow, inv_pow, SubmonoidClass.coe_pow,
      OneMemClass.coe_one, mul_inv_eq_one] at this
    exact this.symm
  refine ⟨n, hn, Subtype.ext (Units.ext ?_)⟩
  have hval := congrArg (fun z : (𝓞 L)ˣ ↦ algebraMap (𝓞 L) L (z : 𝓞 L)) hpow
  simp only [Units.val_pow_eq_pow_val, map_pow] at hval
  simpa [AlgEquiv.smul_units_def, hc, ← he] using hval

/-- After tensoring with a `ℚ`-algebra `R`, the complex conjugation fixes every vector killed by
the valuation of `S`-units. -/
theorem ker_baseChange_sUnitsValuation_le (hc : ∀ x, c x = IsCMField.complexConj L x) :
    ker ((sUnitsValuation (L := L) S).hom.toLinearMap.baseChange R) ≤
      ker (1 - ((sUnitsRep (K := K) L ↑S).ρ c).baseChange R) := by
  have : Module.Flat ℤ R := Module.Flat.trans ℤ ℚ R
  rw [← baseChange_one, ← baseChange_sub]
  refine ker_baseChange_le_ker_baseChange _ (S := nonZeroDivisors ℤ)
    (fun s hs ↦ isUnit_algebraMap_int R hs) fun u hu ↦ ?_
  obtain ⟨n, hn, hpow⟩ :=
    exists_pow_smul_eq_pow_of_mem_unit_empty S hc ((sUnitsValuation_hom_apply_eq_zero_iff S u).1 hu)
  refine ⟨n, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne'), ?_⟩
  have hpow := congrArg Additive.ofMul hpow
  rw [ofMul_pow, ofMul_pow] at hpow
  rw [LinearMap.sub_apply, one_apply_eq_self, smul_sub, sub_eq_zero]
  -- `(sUnitsRep L S).ρ c u` is `Additive.ofMul (c • u.toMul)`
  -- (`Representation.ofMulDistribMulAction_apply_apply`) and `u` is `Additive.ofMul u.toMul`, so
  -- this is `hpow` with integer scalars.
  exact_mod_cast hpow.symm

/-- **The valuation isomorphism on minus parts.** Let `L` be a CM field and `c ∈ Aut(L/K)` its
complex conjugation. After tensoring with a `ℚ`-algebra `R`, the valuation of `S`-units restricts
to an isomorphism from the `-1`-eigenspace of `c` on `R ⊗ U` onto the `-1`-eigenspace of `c` on the
free `R`-module `R ⊗ X` on the primes of `L` above `S`. It is the restriction of the
`Aut(L/K)`-equivariant map `R ⊗ o` (`TauCeti.ClassFieldTheory.coe_sUnitsValuationMinusEquiv_apply`).
-/
def sUnitsValuationMinusEquiv (hc : ∀ x, c x = IsCMField.complexConj L x) :
    ker (1 + ((sUnitsRep (K := K) L ↑S).ρ c).baseChange R) ≃ₗ[R]
      ker (1 + ((Rep.ofMulAction ℤ (L ≃ₐ[K] L) (primesAbove (𝓞 K) (𝓞 L) ↑S)).ρ c).baseChange R) :=
  letI : Invertible (2 : R) := (Invertible.map (algebraMap ℚ R) 2).copy 2 (map_ofNat _ 2).symm
  LinearEquiv.ofBijective _ <| TauCeti.End.bijective_restrict_ker_one_add
    (f := (sUnitsValuation S).hom.toLinearMap.baseChange R)
    (by
      -- `c` is an involution, since it acts on `L` as the complex conjugation.
      have hcc : c * c = 1 := AlgEquiv.ext fun x ↦ by
        rw [AlgEquiv.mul_apply, hc, hc, IsCMField.complexConj_apply_apply, AlgEquiv.one_apply]
      rw [sq, Module.End.mul_eq_comp, ← baseChange_comp, ← Module.End.mul_eq_comp, ← map_mul, hcc,
        map_one, baseChange_one])
    (by rw [← baseChange_comp, ← baseChange_comp, (sUnitsValuation S).hom.isIntertwining' c])
    (surjective_baseChange_sUnitsValuation S R) (ker_baseChange_sUnitsValuation_le S R hc)

/-- The isomorphism of minus parts is the restriction of the rationalized valuation map. -/
@[simp]
theorem coe_sUnitsValuationMinusEquiv_apply (hc : ∀ x, c x = IsCMField.complexConj L x)
    (x : ker (1 + ((sUnitsRep (K := K) L ↑S).ρ c).baseChange R)) :
    (sUnitsValuationMinusEquiv S R hc x : R ⊗[ℤ] MonoidAlgebra ℤ (primesAbove (𝓞 K) (𝓞 L) ↑S)) =
      (sUnitsValuation S).hom.toLinearMap.baseChange R x :=
  (rfl)

end TauCeti.ClassFieldTheory
