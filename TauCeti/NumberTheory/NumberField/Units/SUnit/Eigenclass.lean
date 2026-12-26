/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.AutomorphismAction
public import TauCeti.NumberTheory.NumberField.Cyclotomic.IrreducibleOfUnramified
public import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisAction
public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.LinearCharacter.Eigenspace
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit.ClassGroup
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.NumberTheory.Cyclotomic.Aut
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.PrimeIdeal

/-!
# Eigenclasses of units and of `S`-units

Let `L / K` be an extension of number fields, `S` a set of primes of `𝓞 K`, and `S_L` the set of
primes of `𝓞 L` above `S`. The Galois group `G = Aut(L / K)` acts on the units `(𝓞 L)ˣ` and on
the `S_L`-units `𝒪_{S_L}ˣ`, and the inclusion `(𝓞 L)ˣ → 𝒪_{S_L}ˣ` is equivariant
(`TauCeti.SUnit.galoisUnitOfUnits`). For a commutative ring `k` and a linear character
`χ : G →* kˣ`, write `(k ⊗ M)^χ` for the `χ`-eigensubmodule of `k ⊗[ℤ] M`.

The main result, `TauCeti.SUnit.charEigenspaceMap_galoisUnitOfUnits_bijective`, says that
`(k ⊗ (𝓞 L)ˣ)^χ → (k ⊗ 𝒪_{S_L}ˣ)^χ` is bijective as soon as some `σ ∈ G` fixes every prime of
`S_L` and `χ(σ) - 1` is not a zero divisor in `k`, for instance because it is a unit. The argument
runs through the lattice `D` of valuations of `S_L`-units, the image of the positive-order map
`Set.unitOrd`:

* the sequence `0 → (𝓞 L)ˣ → 𝒪_{S_L}ˣ → D → 0` is exact, and `D` is torsion-free, so it stays
  exact on the left after `k ⊗ -` (`Set.lTensor_unitOfUnits_injective`,
  `Set.exact_lTensor_unitOfUnits_unitOrd`);
* `σ` fixes every prime of `S_L`, so it does not change valuations at those primes
  (`Set.unitOrd_smul`), and acts trivially on `k ⊗ D`;
* `k ⊗ D` is flat over `k`, so `χ(σ) - 1` acts injectively on it;
* so the `χ`-part of `k ⊗ D` vanishes and every eigenclass of `S_L`-units comes from a unique
  eigenclass of units (`Representation.IntertwiningMap.charEigenspaceMap_bijective`).

Working through `D` rather than the full lattice `⨁_{w ∈ S_L} ℤ` is essential: `k ⊗ D → k ⊗ ⨁ ℤ`
need not be injective.

The cyclotomic case supplies `σ`. Let `p` be a prime unramified in `K` and `L` a `p^(n+1)`-th
cyclotomic extension of `K`. Every automorphism of `L / K` fixes every prime above `p`
(`IsCyclotomicExtension.smul_eq_of_unramified`), so for `S` the primes above `p` the bijection
holds whenever `χ(σ) - 1` is not a zero divisor for some `σ`
(`TauCeti.SUnit.charEigenspaceMap_galoisUnitOfUnits_bijective_of_unramified`). For `p` odd and `k`
a `ZMod (p^(n+1))`-algebra, the automorphism inverting `ζ_{p^(n+1)}` does this for the inverse `ω⁻¹`
of the cyclotomic character: `ω⁻¹(σ) - 1 = -2`
(`TauCeti.SUnit.charEigenspaceMap_galoisUnitOfUnits_inv_autToPow_bijective_of_unramified`).
Eigenclasses of `p`-units for `ω⁻¹` modulo `p^(n+1)` are thus eigenclasses of units.

## Main definitions

* `TauCeti.SUnit.galoisUnitOfUnits`: the inclusion `(𝓞 L)ˣ → 𝒪_{S_L}ˣ` as a `G`-equivariant
  homomorphism.
* `TauCeti.SUnit.charEigenspaceUnitsEquiv`: the resulting linear equivalence
  `(k ⊗ (𝓞 L)ˣ)^χ ≃ (k ⊗ 𝒪_{S_L}ˣ)^χ`.

## Main results

* `TauCeti.SUnit.unitOfUnits_smul`: the inclusion of units in `S_L`-units is equivariant.
* `Set.unitOrd_smul`: an automorphism fixing every prime of `S_L` preserves the positive orders of
  `S_L`-units.
* `TauCeti.SUnit.charEigenspaceMap_galoisUnitOfUnits_bijective`: the eigenclass bijection.
* `TauCeti.SUnit.charEigenspaceMap_galoisUnitOfUnits_bijective_of_unramified` and
  `TauCeti.SUnit.charEigenspaceMap_galoisUnitOfUnits_inv_autToPow_bijective_of_unramified`: its
  cyclotomic cases.

## References

* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, arXiv:1712.04887v3 (2021), Lemma 3.5, p. 20, and §§3.4–3.5, pp. 20–21: the
  lifting of `χ⁻¹`-eigenclasses of `p`-units to units through the valuation lattice, here with the
  exactness argument made explicit.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField TauCeti.GlobalNumberFields
open scoped Pointwise TensorProduct

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L]
  (S : Set (HeightOneSpectrum (𝓞 K)))

namespace TauCeti.SUnit

/-- **The inclusion of units in `S`-units is Galois-equivariant**: for `σ ∈ Aut(L / K)` and a unit
`u` of `𝓞 L`, the `S_L`-unit of `σ • u` is `σ` applied to the `S_L`-unit of `u`. -/
@[simp]
theorem unitOfUnits_smul (σ : L ≃ₐ[K] L) (u : (𝓞 L)ˣ) :
    unitOfUnits (primesAbove (𝓞 K) (𝓞 L) S) L (σ • u) =
      σ • unitOfUnits (primesAbove (𝓞 K) (𝓞 L) S) L u := by
  apply Subtype.ext
  apply Units.ext
  simp [coe_unitOfUnits, coe_smul_unit_primesAbove]

end TauCeti.SUnit

/-- **An automorphism fixing the primes of `S_L` preserves orders there.** If `σ ∈ Aut(L / K)`
fixes every prime of `𝓞 L` above `S`, then `σ • u` and `u` have the same positive orders at those
primes, for every `S_L`-unit `u`. -/
theorem Set.unitOrd_smul {σ : L ≃ₐ[K] L}
    (hσ : ∀ w ∈ primesAbove (𝓞 K) (𝓞 L) S, σ • w.asIdeal = w.asIdeal)
    (u : (primesAbove (𝓞 K) (𝓞 L) S).unit L) :
    (primesAbove (𝓞 K) (𝓞 L) S).unitOrd L (.ofMul (σ • u)) =
      (primesAbove (𝓞 K) (𝓞 L) S).unitOrd L (.ofMul u) := by
  refine Finsupp.ext fun w => ?_
  rw [Set.unitOrd_apply_eq_neg_toAdd_unitValuation, Set.unitOrd_apply_eq_neg_toAdd_unitValuation,
    toMul_ofMul, toMul_ofMul, Set.unitValuation_apply, Set.unitValuation_apply]
  congr 2
  apply WithZero.coe_injective
  rw [valuationOfNeZero_eq, valuationOfNeZero_eq, coe_smul_unit_primesAbove]
  exact valuation_apply_eq_of_asIdeal_eq_smul σ (hσ w w.property).symm _

namespace TauCeti.SUnit

/-- The inclusion `(𝓞 L)ˣ → 𝒪_{S_L}ˣ` of the units of `𝓞 L` in the `S_L`-units, for `S_L` the
primes of `𝓞 L` above `S`, as a homomorphism equivariant for `Aut(L / K)`. -/
noncomputable def galoisUnitOfUnits :
    (𝓞 L)ˣ →*[L ≃ₐ[K] L] (primesAbove (𝓞 K) (𝓞 L) S).unit L where
  __ := unitOfUnits (primesAbove (𝓞 K) (𝓞 L) S) L
  map_smul' := unitOfUnits_smul S

/-- `TauCeti.SUnit.galoisUnitOfUnits` is the inclusion `TauCeti.SUnit.unitOfUnits`. -/
@[simp]
theorem coe_galoisUnitOfUnits :
    ⇑(galoisUnitOfUnits (L := L) S) = unitOfUnits (primesAbove (𝓞 K) (𝓞 L) S) L :=
  (rfl)

/-- The homomorphism underlying `TauCeti.SUnit.galoisUnitOfUnits` is
`TauCeti.SUnit.unitOfUnits`. -/
@[simp]
theorem toMonoidHom_galoisUnitOfUnits :
    (galoisUnitOfUnits (L := L) S : (𝓞 L)ˣ →* (primesAbove (𝓞 K) (𝓞 L) S).unit L) =
      unitOfUnits (primesAbove (𝓞 K) (𝓞 L) S) L :=
  (rfl)

variable {k : Type*} [CommRing k] (χ : (L ≃ₐ[K] L) →* kˣ)

/-- **Eigenclasses of `S`-units are eigenclasses of units.** Let `σ ∈ Aut(L / K)` fix every prime
of `𝓞 L` above `S`, and let `χ(σ) - 1` be a non-zero-divisor of `k`, for instance a unit.
Then the inclusion of units in `S_L`-units restricts to a bijection
`(k ⊗ (𝓞 L)ˣ)^χ → (k ⊗ 𝒪_{S_L}ˣ)^χ`.

The cokernel of `k ⊗ (𝓞 L)ˣ → k ⊗ 𝒪_{S_L}ˣ` is `k ⊗ D`, for `D` the lattice of positive orders of
`S_L`-units, and the map is injective because `D` is torsion-free. The element `σ` acts trivially
on `D` (`Set.unitOrd_smul`), and `χ(σ) - 1` acts injectively on the flat `k`-module `k ⊗ D`, so the
`χ`-part of `k ⊗ D` vanishes. No finiteness of `S` is needed, and `L / K` need not be Galois. -/
theorem charEigenspaceMap_galoisUnitOfUnits_bijective {σ : L ≃ₐ[K] L}
    (hσ : ∀ w ∈ primesAbove (𝓞 K) (𝓞 L) S, σ • w.asIdeal = w.asIdeal)
    (hχ : (χ σ : k) - 1 ∈ nonZeroDivisors k) :
    Function.Bijective
      (((galoisUnitOfUnits (L := L) S).toIntertwiningMap.baseChange k).charEigenspaceMap χ) := by
  refine Representation.IntertwiningMap.charEigenspaceMap_bijective χ ?_
    (g := ((primesAbove (𝓞 K) (𝓞 L) S).unitOrd L).toIntLinearMap.rangeRestrict.baseChange k)
    ?_ (s := σ) ?_ (Module.Flat.isSMulRegular_of_nonZeroDivisors hχ)
  · rw [Representation.IntertwiningMap.coe_baseChange,
      MulDistribMulActionHom.toLinearMap_toIntertwiningMap, toMonoidHom_galoisUnitOfUnits,
      LinearMap.baseChange_eq_lTensor]
    exact Set.lTensor_unitOfUnits_injective _ L k
  · rw [Representation.IntertwiningMap.coe_baseChange,
      MulDistribMulActionHom.toLinearMap_toIntertwiningMap, toMonoidHom_galoisUnitOfUnits,
      LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
    exact Set.exact_lTensor_unitOfUnits_unitOrd _ L k
  · rw [Representation.baseChange_apply, ← LinearMap.baseChange_comp]
    congr 1
    refine LinearMap.ext fun u => Subtype.ext ?_
    rw [LinearMap.comp_apply, Representation.ofMulDistribMulAction_apply_apply,
      LinearMap.codRestrict_apply, LinearMap.codRestrict_apply, AddMonoidHom.coe_toIntLinearMap,
      Set.unitOrd_smul S hσ, ofMul_toMul]

/-- **The eigenclass isomorphism** `(k ⊗ (𝓞 L)ˣ)^χ ≃ (k ⊗ 𝒪_{S_L}ˣ)^χ`, for `σ ∈ Aut(L / K)` fixing
every prime of `𝓞 L` above `S` with `χ(σ) - 1` a non-zero-divisor of `k`; it is the restriction of
the inclusion of units in `S_L`-units (`TauCeti.SUnit.coe_charEigenspaceUnitsEquiv_apply`). -/
noncomputable def charEigenspaceUnitsEquiv {σ : L ≃ₐ[K] L}
    (hσ : ∀ w ∈ primesAbove (𝓞 K) (𝓞 L) S, σ • w.asIdeal = w.asIdeal)
    (hχ : (χ σ : k) - 1 ∈ nonZeroDivisors k) :
    ((Representation.ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace χ ≃ₗ[k]
      ((Representation.ofMulDistribMulAction (L ≃ₐ[K] L)
        ((primesAbove (𝓞 K) (𝓞 L) S).unit L)).baseChange k).charEigenspace χ :=
  LinearEquiv.ofBijective _ (charEigenspaceMap_galoisUnitOfUnits_bijective S χ hσ hχ)

/-- `TauCeti.SUnit.charEigenspaceUnitsEquiv` acts as the base change of the inclusion of units in
`S_L`-units. -/
@[simp]
theorem coe_charEigenspaceUnitsEquiv_apply {σ : L ≃ₐ[K] L}
    (hσ : ∀ w ∈ primesAbove (𝓞 K) (𝓞 L) S, σ • w.asIdeal = w.asIdeal)
    (hχ : (χ σ : k) - 1 ∈ nonZeroDivisors k)
    (x : ((Representation.ofMulDistribMulAction (L ≃ₐ[K] L) (𝓞 L)ˣ).baseChange k).charEigenspace
      χ) :
    (charEigenspaceUnitsEquiv S χ hσ hχ x : k ⊗[ℤ] Additive ((primesAbove (𝓞 K) (𝓞 L) S).unit L)) =
      (galoisUnitOfUnits (L := L) S).toIntertwiningMap.baseChange k x := by
  rw [charEigenspaceUnitsEquiv, LinearEquiv.ofBijective_apply,
    Representation.IntertwiningMap.coe_charEigenspaceMap_apply]

/-- **The lift of an eigenclass of `S_L`-units.** The inclusion of units in `S_L`-units sends the
eigenclass of units `(TauCeti.SUnit.charEigenspaceUnitsEquiv S χ hσ hχ).symm y` to the eigenclass
`y`. -/
@[simp]
theorem baseChange_charEigenspaceUnitsEquiv_symm_apply {σ : L ≃ₐ[K] L}
    (hσ : ∀ w ∈ primesAbove (𝓞 K) (𝓞 L) S, σ • w.asIdeal = w.asIdeal)
    (hχ : (χ σ : k) - 1 ∈ nonZeroDivisors k)
    (y : ((Representation.ofMulDistribMulAction (L ≃ₐ[K] L)
      ((primesAbove (𝓞 K) (𝓞 L) S).unit L)).baseChange k).charEigenspace χ) :
    (galoisUnitOfUnits (L := L) S).toIntertwiningMap.baseChange k
      ((charEigenspaceUnitsEquiv S χ hσ hχ).symm y) = y := by
  rw [← coe_charEigenspaceUnitsEquiv_apply S χ hσ hχ, LinearEquiv.apply_symm_apply]

section Cyclotomic

variable (p : ℕ) [Fact p.Prime]

/-- **Eigenclasses of `p`-units in a cyclotomic extension.** Let `p` be unramified in `K`, `L` a
`p^(n+1)`-th cyclotomic extension of `K`, and `S` the primes of `𝓞 K` above `p`. If `χ(σ) - 1` is
not a zero divisor in `k` for some `σ ∈ Gal(L / K)`, every `χ`-eigenclass of `k ⊗ 𝒪_L[1/p]ˣ` comes
from a unique `χ`-eigenclass of `k ⊗ (𝓞 L)ˣ`: every automorphism fixes every prime above `p`
(`IsCyclotomicExtension.smul_eq_of_unramified`). -/
theorem charEigenspaceMap_galoisUnitOfUnits_bijective_of_unramified (n : ℕ)
    [IsCyclotomicExtension {p ^ (n + 1)} K L]
    (hur : ∀ (𝔮 : Ideal (𝓞 K)) [𝔮.IsPrime] [𝔮.LiesOver (Ideal.span {(p : ℤ)})],
      Algebra.IsUnramifiedAt ℤ 𝔮) {σ : L ≃ₐ[K] L} (hχ : (χ σ : k) - 1 ∈ nonZeroDivisors k) :
    Function.Bijective
      (((galoisUnitOfUnits (L := L) {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}
        ).toIntertwiningMap.baseChange k).charEigenspaceMap χ) := by
  refine charEigenspaceMap_galoisUnitOfUnits_bijective _ χ (fun w hw => ?_) hχ
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := .of_tower ℚ L K
  have hp : (p : 𝓞 L) ∈ w.asIdeal := by
    simpa [under_asIdeal] using hw
  have := (TauCeti.NumberField.liesOver_span_natCast_iff w.isPrime.ne_top).mpr hp
  exact IsCyclotomicExtension.smul_eq_of_unramified p n hur σ w.asIdeal

/-- **Eigenclasses of `p`-units for the inverse cyclotomic character.** Let `p` be an odd prime
unramified in `K`, `L` a `p^(n+1)`-th cyclotomic extension of `K` with primitive root `ζ`, and `k`
a `ZMod (p^(n+1))`-algebra. For the inverse `ω⁻¹` of the cyclotomic character `ω`, by which
`Gal(L / K)` acts on `ζ`, every `ω⁻¹`-eigenclass of `k ⊗ 𝒪_L[1/p]ˣ` comes from a unique
`ω⁻¹`-eigenclass of `k ⊗ (𝓞 L)ˣ`.

The cyclotomic character is onto `(ZMod (p^(n+1)))ˣ`, as `Φ_{p^(n+1)}` is irreducible over `K`;
the automorphism `σ` with `ω(σ) = -1` has `ω⁻¹(σ) - 1 = -2`, a unit since `p` is odd. -/
theorem charEigenspaceMap_galoisUnitOfUnits_inv_autToPow_bijective_of_unramified (hp : p ≠ 2)
    (n : ℕ) [IsCyclotomicExtension {p ^ (n + 1)} K L]
    (hur : ∀ (𝔮 : Ideal (𝓞 K)) [𝔮.IsPrime] [𝔮.LiesOver (Ideal.span {(p : ℤ)})],
      Algebra.IsUnramifiedAt ℤ 𝔮) {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1)))
    [Algebra (ZMod (p ^ (n + 1))) k] :
    Function.Bijective
      (((galoisUnitOfUnits (L := L) {v : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ v.asIdeal}
        ).toIntertwiningMap.baseChange k).charEigenspaceMap
          ((Units.map (algebraMap (ZMod (p ^ (n + 1))) k : ZMod (p ^ (n + 1)) →* k)).comp
            (hζ.autToPow K))⁻¹) := by
  have : CharZero K := (algebraMap K L).charZero
  have : NumberField K := .of_tower ℚ L K
  have : FiniteDimensional K L := IsCyclotomicExtension.finiteDimensional {p ^ (n + 1)} K L
  have : IsGalois K L := IsCyclotomicExtension.isGalois {p ^ (n + 1)} K L
  obtain ⟨σ, hσ⟩ := hζ.autToPow_surjective
    (IsCyclotomicExtension.irreducible_cyclotomic_prime_pow_of_unramified K p n hur) (-1)
  refine charEigenspaceMap_galoisUnitOfUnits_bijective_of_unramified _ p n hur (σ := σ) ?_
  have h2 : IsUnit (2 : ZMod (p ^ (n + 1))) :=
    (ZMod.isUnit_iff_coprime 2 _).mpr <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes Nat.prime_two Fact.out).mpr (Ne.symm hp)
  have h2k := h2.map (algebraMap (ZMod (p ^ (n + 1))) k)
  rw [map_ofNat] at h2k
  -- `ω⁻¹(σ) = -1`, so `ω⁻¹(σ) - 1 = -2`
  have hχ : (((Units.map (algebraMap (ZMod (p ^ (n + 1))) k : ZMod (p ^ (n + 1)) →* k)).comp
      (hζ.autToPow K))⁻¹ σ : k) - 1 = -2 := by
    norm_num [hσ]
  rw [hχ]
  exact h2k.neg.mem_nonZeroDivisors

end Cyclotomic

end TauCeti.SUnit
