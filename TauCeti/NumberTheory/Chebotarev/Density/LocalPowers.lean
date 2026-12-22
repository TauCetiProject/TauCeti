/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.AbelRuffini
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.FieldTheory.PowerDescent
import TauCeti.NumberTheory.Chebotarev.Density.ResidueDegree
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Local non-`p`-th power places via Chebotarev density

Let `K` be a number field, `p` a prime, `T` a finite set of finite places of `K`, and `x ∈ Kˣ` an
element that is not a `p`-th power in `Kˣ`. This file shows that there is a finite place `w ∉ T`
of prime absolute norm (residue degree one) such that `x` is not a `p`-th power in `K_wˣ`.

## Proof

Work inside the splitting field `M` of `X ^ p - x` over `K`, which also splits `X ^ p - 1`
(`splits_X_pow_sub_one_of_X_pow_sub_C`). Adjoining a primitive `p`-th root of unity `ζ ∈ M` gives a
cyclotomic subextension `L = K(ζ)` with `[L : K] ≤ φ(p) = p - 1 < p`
(`IsCyclotomicExtension.finrank_le_totient`), hence coprime to `p` (`Nat.coprime_of_lt_prime`), so
`x` remains a non-`p`-th power in `L` (`TauCeti.exists_pow_eq_of_coprime_finrank`). Consequently a
`p`-th root `r ∈ M` of `x` (`Units.exists_pow_eq_of_splits`) lies outside `L`, so some
`τ ∈ Gal(M/L)` moves `r` (`IsGalois.mem_range_algebraMap_iff_fixed`). By Chebotarev density for
degree-one primes (`NumberField.Chebotarev.exists_notMem_prime_absNorm_mem_frobeniusPrimeSet`),
there is a prime `w ∉ T` of prime absolute norm whose Frobenius class in `Gal(M/K)` is that of
`τ`. At a prime `Q` of `M` over `w` where `τ` is Frobenius, `τ` lies in the decomposition group of
`Q` over `L`, so
`IsDedekindDomain.HeightOneSpectrum.forall_pow_ne_algebraMap_adicCompletion_of_apply_ne` rules out
`x` being a `p`-th power in `K_wˣ`.

## Main results

* `exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom` (in
  `NumberField.Chebotarev`): a unit `x ∈ Kˣ` that is not a `p`-th power in `Kˣ` fails to be a
  `p`-th power in `K_wˣ` for some finite place `w` outside any given finite set `T` and having
  prime absolute norm.

## References

* E. Artin and J. Tate, *Class Field Theory* (1968), Chapter X.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
-/

public noncomputable section

open IsDedekindDomain NumberField Polynomial
open scoped AdicCompletionExtension Pointwise

namespace NumberField.Chebotarev

variable {K : Type*} [Field K] [NumberField K]

/-- **A non-`p`-th power in `Kˣ` fails to be a local `p`-th power at a degree-one prime outside
any finite set.** Let `p` be prime, `T` a finite set of finite places of a number field `K`, and
`x ∈ Kˣ` not a `p`-th power in `Kˣ`. Then there is a finite place `w ∉ T` of prime absolute norm
such that the image of `x` in `K_wˣ` is not a `p`-th power. -/
theorem exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom
    {p : ℕ} (hp : p.Prime)
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) {x : Kˣ}
    (hx : x ∉ (powMonoidHom p : Kˣ →* Kˣ).range) :
    ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom x ∉
        (powMonoidHom p : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let f : K[X] := X ^ p - C (x : K)
  let M := f.SplittingField
  have : NumberField M := .of_module_finite K M; have : IsGalois K M := {}
  obtain ⟨ζ, hζ_prim⟩ := IsPrimitiveRoot.exists_iff_splits_X_pow_sub_one.mpr <| by
    simpa using splits_X_pow_sub_one_of_X_pow_sub_C _ p x.ne_zero (SplittingField.splits f)
  let L : IntermediateField K M := IntermediateField.adjoin K {ζ}
  have : IsCyclotomicExtension {p} K L := hζ_prim.intermediateField_adjoin_isCyclotomicExtension K
  have : IsGalois L M := {}
  have : HasEnoughRootsOfUnity L p :=
    .of_card_le (IsCyclotomicExtension.zeta_spec p K L).card_rootsOfUnity.ge
  have hcop : (Module.finrank K L).Coprime p :=
    (Nat.coprime_of_lt_prime Module.finrank_pos.ne'
      ((IsCyclotomicExtension.finrank_le_totient (n := p) K L).trans_lt
        (Nat.totient_lt p hp.one_lt)) hp).symm
  obtain ⟨r, hr⟩ := Units.exists_pow_eq_of_splits hp.ne_zero
    (a := Units.map (algebraMap K M).toMonoidHom x) (by simpa [f] using SplittingField.splits f)
  have hr_val : (r : M) ^ p = algebraMap K M (x : K) := by simpa using congrArg Units.val hr
  have hr_notMem : (r : M) ∉ L := fun hrL ↦ by
    obtain ⟨z, hz⟩ := TauCeti.exists_pow_eq_of_coprime_finrank hcop.symm
      (y := (⟨r, hrL⟩ : L)) (Subtype.ext hr_val)
    exact hx ⟨Units.mk0 z (by rintro rfl; rw [zero_pow hp.ne_zero] at hz; exact x.ne_zero hz.symm),
      Units.ext hz⟩
  obtain ⟨τ, hτ_ne⟩ := not_forall.mp <|
    mt (IsGalois.mem_range_algebraMap_iff_fixed (F := L) (r : M)).mpr
      fun ⟨y, hy⟩ ↦ hr_notMem (hy ▸ y.property)
  obtain ⟨w, hwT, hw_prime, hw_frob⟩ :=
    exists_notMem_prime_absNorm_mem_frobeniusPrimeSet hT (ConjClasses.mk (τ.restrictScalars K))
  obtain ⟨⟨Qideal, hQ_prime, hQ_over⟩, hg_frob⟩ :=
    exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  let Q : HeightOneSpectrum (𝓞 M) :=
    ⟨Qideal, hQ_prime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Qideal⟩
  let QL : HeightOneSpectrum (𝓞 L) := Q.under (𝓞 L)
  have : Q.asIdeal.LiesOver QL.asIdeal := Ideal.over_under Q.asIdeal
  have : QL.asIdeal.LiesOver w.asIdeal := Ideal.under_liesOver_of_liesOver (𝓞 L) Q.asIdeal w.asIdeal
  have hτ_stab : τ ∈ MulAction.stabilizer (M ≃ₐ[L] M) Q.asIdeal := by
    rw [MulAction.mem_stabilizer_iff, ← AlgEquiv.restrictScalars_smul_ideal (R := K) τ Q.asIdeal]
    exact IsArithFrobAt.mem_stabilizer hg_frob
  refine ⟨w, hwT, hw_prime, fun ⟨c, hc⟩ ↦ ?_⟩
  have hc_val : (c : w.adicCompletion K) ^ p = algebraMap K (w.adicCompletion K) (x : K) := by
    simpa using congrArg Units.val hc
  refine HeightOneSpectrum.forall_pow_ne_algebraMap_adicCompletion_of_apply_ne (v := QL) (w := Q)
    ⟨τ, hτ_stab⟩ (hr_val.trans (IsScalarTower.algebraMap_apply K L M (x : K))) hτ_ne
    (algebraMap (w.adicCompletion K) (QL.adicCompletion L) (c : w.adicCompletion K)) ?_
  rw [← map_pow, hc_val,
    ← IsScalarTower.algebraMap_apply K (w.adicCompletion K) (QL.adicCompletion L),
    IsScalarTower.algebraMap_apply K L (QL.adicCompletion L)]

end NumberField.Chebotarev
