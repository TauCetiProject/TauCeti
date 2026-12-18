/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.FieldTheory.SplittingField.Construction
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.PowerDescent
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup

/-!
# Local non-`p`-th power places via Chebotarev density

Let `K` be a number field, `p` a prime, `T` a finite set of finite places of `K`, and `x ∈ Kˣ` an
element that is not a `p`-th power in `Kˣ`. This file shows that there is a finite place `w ∉ T`
of prime absolute norm (residue degree one) such that `x` is not a `p`-th power in `K_wˣ`.

## Proof

Work inside the splitting field `M` of `(X ^ p - 1) * (X ^ p - x)` over `K`. Adjoining a primitive
`p`-th root of unity `ζ ∈ M` gives a cyclotomic subextension `L = K(ζ)` with
`[L : K] ≤ φ(p) = p - 1 < p` (`IsCyclotomicExtension.finrank_le_totient`), hence coprime to `p`
(`Nat.coprime_of_lt_prime`), so `x` remains a non-`p`-th power in `L`
(`TauCeti.exists_pow_eq_of_coprime_finrank`). Consequently a `p`-th root `r ∈ M` of `x` lies
outside `L`, so some `τ ∈ Gal(M/L)` moves `r` (`IsGalois.mem_range_algebraMap_iff_fixed`). By
Chebotarev density for degree-one primes
(`NumberField.Chebotarev.exists_notMem_prime_absNorm_mem_frobeniusPrimeSet`), there is a prime
`w ∉ T` of prime absolute norm whose Frobenius class in `Gal(M/K)` is that of `τ`. At a prime `Q`
of `M` over `w` where `τ` is Frobenius, `τ` lies in the decomposition group of `Q` over `L`, which
forces `r` to be fixed if `x` were a `p`-th power in `K_wˣ`
(`TauCeti.mem_range_algebraMap_of_pow_eq`,
`IsDedekindDomain.HeightOneSpectrum.apply_eq_self_of_algebraMap_mem_range`).

## Main results

* `NumberField.Chebotarev.exists_notMem_range_pow_adicCompletion_of_notMem_range_pow`: a unit
  `x ∈ Kˣ` that is not a `p`-th power in `Kˣ` fails to be a `p`-th power in `K_wˣ` for some finite
  place `w` outside any given finite set `T` and having prime absolute norm.

## References

* E. Artin and J. Tate, *Class Field Theory* (1968), Chapter X.
* J. Neukirch, *Algebraic Number Theory*, Chapter VII, §13.
-/

public noncomputable section

open IsDedekindDomain NumberField Polynomial
open scoped AdicCompletionExtension Pointwise

namespace NumberField.Chebotarev

variable {K : Type*} [Field K] [NumberField K]

/-- If `τ ∈ Gal(M/L)` moves a `p`-th root `r ∈ M` of `x ∈ Kˣ` (where `L` contains a primitive
`p`-th root of unity) and `τ.restrictScalars K` is an arithmetic Frobenius at a prime `Q` of `M`
over `w`, then `x` cannot be a `p`-th power in `K_wˣ`. -/
private theorem notMem_range_pow_adicCompletion_of_isArithFrobAt
    {L M : Type*} [Field L] [Field M] [NumberField L] [NumberField M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {p : ℕ} [NeZero p] [HasEnoughRootsOfUnity L p] {x : Kˣ} {r : M}
    (hr : r ^ p = algebraMap K M (x : K)) {τ : M ≃ₐ[L] M} (hτ_ne : τ r ≠ r)
    {w : HeightOneSpectrum (𝓞 K)} {Qideal : Ideal (𝓞 M)} [hQ_prime : Qideal.IsPrime]
    [hQ_over : Qideal.LiesOver w.asIdeal]
    (hg_frob : IsArithFrobAt (𝓞 K) (τ.restrictScalars K) Qideal) :
    Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom x ∉
      (powMonoidHom p : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range := by
  rintro ⟨c, hc⟩
  let Q : HeightOneSpectrum (𝓞 M) :=
    ⟨Qideal, hQ_prime, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Qideal⟩
  let QL : HeightOneSpectrum (𝓞 L) :=
    ⟨Qideal.under (𝓞 L), Ideal.IsPrime.under (𝓞 L) Qideal,
      Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot (Qideal.under (𝓞 L))⟩
  have : Q.asIdeal.LiesOver QL.asIdeal := ⟨rfl⟩
  have : QL.asIdeal.LiesOver w.asIdeal :=
    ⟨by simpa only [QL, Ideal.under_under (A := 𝓞 K) (B := 𝓞 L) Qideal] using hQ_over.over⟩
  have hτ_stab : τ ∈ MulAction.stabilizer (M ≃ₐ[L] M) Q.asIdeal := by
    rw [MulAction.mem_stabilizer_iff, ← AlgEquiv.restrictScalars_smul_ideal (R := K) τ Q.asIdeal]
    exact IsArithFrobAt.mem_stabilizer hg_frob
  let cL : QL.adicCompletion L :=
    algebraMap (w.adicCompletion K) (QL.adicCompletion L) (c : w.adicCompletion K)
  have hcL : cL ^ p = algebraMap L (QL.adicCompletion L) (algebraMap K L (x : K)) := by
    have hc_val : (c : w.adicCompletion K) ^ p = algebraMap K (w.adicCompletion K) (x : K) := by
      simpa using congrArg Units.val hc
    rw [← map_pow, hc_val,
      ← IsScalarTower.algebraMap_apply K (w.adicCompletion K) (QL.adicCompletion L),
      IsScalarTower.algebraMap_apply K L (QL.adicCompletion L)]
  have hr_range : algebraMap M (Q.adicCompletion M) r ∈
      (algebraMap (QL.adicCompletion L) (Q.adicCompletion M)).range :=
    TauCeti.mem_range_algebraMap_of_pow_eq (K := L) (R := QL.adicCompletion L)
      (M := Q.adicCompletion M) (a := algebraMap K L (x : K))
      (by rw [← map_pow, hr, IsScalarTower.algebraMap_apply K L M,
        ← IsScalarTower.algebraMap_apply L M (Q.adicCompletion M)]) hcL
  exact hτ_ne (HeightOneSpectrum.apply_eq_self_of_algebraMap_mem_range (v := QL) (w := Q)
    ⟨τ, hτ_stab⟩ hr_range)

/-- If `X ^ n - 1` splits over a field extension `M / K` in characteristic zero, then `M` contains
a primitive `n`-th root of unity. -/
private theorem exists_isPrimitiveRoot_of_splits_X_pow_sub_one
    {M : Type*} [Field M] [CharZero M] [Algebra K M] {n : ℕ} [NeZero n]
    (hsplits : ((X ^ n - 1 : K[X]).map (algebraMap K M)).Splits) :
    ∃ ζ : M, IsPrimitiveRoot ζ n := by
  have hcyc_deg : ((cyclotomic n K).map (algebraMap K M)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K M).injective]
    exact (Polynomial.degree_cyclotomic_pos n K (NeZero.pos n)).ne'
  obtain ⟨ζ, hζ⟩ := (hsplits.of_dvd
    (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero (NeZero.pos n) 1))
    ((Polynomial.map_dvd_map' (algebraMap K M)).mpr
      (Polynomial.cyclotomic.dvd_X_pow_sub_one n K))).exists_eval_eq_zero hcyc_deg
  rw [Polynomial.map_cyclotomic] at hζ
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff (n := n)).mp hζ⟩

/-- **A non-`p`-th power in `Kˣ` fails to be a local `p`-th power at a degree-one prime outside
any finite set.** Let `p` be prime, `T` a finite set of finite places of a number field `K`, and
`x ∈ Kˣ` not a `p`-th power in `Kˣ`. Then there is a finite place `w ∉ T` of prime absolute norm
such that the image of `x` in `K_wˣ` is not a `p`-th power. -/
theorem exists_notMem_range_pow_adicCompletion_of_notMem_range_pow {p : ℕ} (hp : p.Prime)
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) {x : Kˣ}
    (hx : x ∉ (powMonoidHom p : Kˣ →* Kˣ).range) :
    ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom x ∉
        (powMonoidHom p : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range := by
  classical
  have : Fact p.Prime := ⟨hp⟩; have : NeZero p := ⟨hp.ne_zero⟩
  let f₁ : K[X] := X ^ p - 1
  let f₂ : K[X] := X ^ p - C (x : K)
  let M := (f₁ * f₂).SplittingField
  have : NumberField M := .of_module_finite K M
  have : IsGalois K M := {}
  have hsplits : (f₁.map (algebraMap K M)).Splits ∧ (f₂.map (algebraMap K M)).Splits :=
    (Polynomial.splits_mul (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hp.pos 1))
      (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hp.pos (x : K)))).mp
      (Polynomial.map_mul (algebraMap K M) ▸ SplittingField.splits (f₁ * f₂))
  obtain ⟨ζ, hζ_prim⟩ := exists_isPrimitiveRoot_of_splits_X_pow_sub_one hsplits.1
  let L : IntermediateField K M := IntermediateField.adjoin K {ζ}
  have : IsCyclotomicExtension {p} K L := hζ_prim.intermediateField_adjoin_isCyclotomicExtension K
  have hζL_prim : IsPrimitiveRoot (⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩ : L) p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := algebraMap L M) Subtype.val_injective).mp hζ_prim
  have : HasEnoughRootsOfUnity L p := .of_card_le hζL_prim.card_rootsOfUnity.ge
  have hcop : (Module.finrank K L).Coprime p :=
    (Nat.coprime_of_lt_prime Module.finrank_pos.ne'
      ((IsCyclotomicExtension.finrank_le_totient (n := p) K L).trans_lt
        (Nat.totient_lt p hp.one_lt)) hp).symm
  have hf₂_deg : (f₂.map (algebraMap K M)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K M).injective]
    simp [f₂, Polynomial.degree_X_pow_sub_C hp.pos, hp.ne_zero]
  obtain ⟨r, hr_root⟩ := Polynomial.Splits.exists_eval_eq_zero hsplits.2 hf₂_deg
  have hr : r ^ p = algebraMap K M (x : K) := by simpa [f₂, sub_eq_zero] using hr_root
  have hr_notMem : r ∉ L := fun hrL ↦ by
    obtain ⟨z, hz⟩ := TauCeti.exists_pow_eq_of_coprime_finrank hcop.symm
      (y := (⟨r, hrL⟩ : L)) (Subtype.ext hr)
    exact hx ⟨Units.mk0 z (by rintro rfl; rw [zero_pow hp.ne_zero] at hz; exact x.ne_zero hz.symm),
      Units.ext hz⟩
  have : IsGalois L M := {}
  obtain ⟨τ, hτ_ne⟩ := not_forall.mp (mt (IsGalois.mem_range_algebraMap_iff_fixed (F := L) r).mpr
    fun ⟨y, hy⟩ ↦ hr_notMem (hy ▸ y.property))
  obtain ⟨w, hwT, hw_prime, hw_frob⟩ :=
    exists_notMem_prime_absNorm_mem_frobeniusPrimeSet hT (ConjClasses.mk (τ.restrictScalars K))
  obtain ⟨⟨Qideal, hQ_prime, hQ_over⟩, hg_frob⟩ :=
    exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  exact ⟨w, hwT, hw_prime, notMem_range_pow_adicCompletion_of_isArithFrobAt hr hτ_ne hg_frob⟩

end NumberField.Chebotarev
