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
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.FieldTheory.PowerDescent
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.Cyclotomic.Adjoin
import TauCeti.NumberTheory.Cyclotomic.Irreducible
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.ResidueDegree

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
Chebotarev density (`NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet`) and density
zero of higher-degree primes (`TauCeti.hasDirichletDensity_compl_higherDegreePrimes`), there is a
prime `w ∉ T` of prime absolute norm whose Frobenius class in `Gal(M/K)` is that of `τ`. At a
prime `Q` of `M` over `w` where `τ` is Frobenius, `τ` lies in the decomposition group of `Q` over
`L`, which forces `r` to be fixed if `x` were a `p`-th power in `K_wˣ`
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

/-- In a field of characteristic zero where `X ^ p - 1` splits for a prime `p`, there exists a
primitive `p`-th root of unity. -/
private theorem exists_isPrimitiveRoot_of_splits_X_pow_sub_one {M : Type*} [Field M] [CharZero M]
    {p : ℕ} (hp : p.Prime) (hsplits : ((X ^ p - 1 : M[X])).Splits) :
    ∃ ζ : M, IsPrimitiveRoot ζ p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hf_ne : (X ^ p - 1 : M[X]) ≠ 0 := by
    simpa using X_pow_sub_C_ne_zero hp.pos (1 : M)
  have hsep : (X ^ p - 1 : M[X]).Separable := by
    simpa using Polynomial.separable_X_pow_sub_C (1 : M)
      (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero
  have hcard : (X ^ p - 1 : M[X]).roots.toFinset.card = p := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← Polynomial.Splits.natDegree_eq_card_roots hsplits]
    simpa using Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : M))
  have hcard_lt : ({1} : Finset M).card < (X ^ p - 1 : M[X]).roots.toFinset.card := by
    rw [hcard, Finset.card_singleton]
    exact hp.one_lt
  obtain ⟨ζ, hζ_mem, hζ_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  have hζ_pow : ζ ^ p = 1 := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne] at hζ_mem
    simpa [sub_eq_zero] using hζ_mem
  exact ⟨ζ, IsPrimitiveRoot.iff_orderOf.mpr
    (orderOf_eq_prime hζ_pow fun h ↦ hζ_ne (Finset.mem_singleton.mpr h))⟩

omit [NumberField K] in
/-- Restricting scalars of a Galois automorphism `τ : Gal(M/L)` to `Gal(M/K)` acts identically on
ideals of `𝓞 M`. -/
private theorem restrictScalars_smul_ideal {L M : Type*} [Field L] [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    (τ : M ≃ₐ[L] M) (I : Ideal (𝓞 M)) :
    (τ.restrictScalars K : M ≃ₐ[K] M) • I = τ • I := by
  ext y
  simp only [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hinv : ((τ.restrictScalars K)⁻¹ • y : 𝓞 M) = τ⁻¹ • y := Subtype.ext rfl
  rw [hinv]

/-- For a finite Galois extension `M / K`, a conjugacy class `[g]` in `Gal(M/K)`, and a finite set
`T` of finite places of `K`, there exists a prime `w ∉ T` of prime absolute norm whose Frobenius
class is `[g]`. -/
private theorem exists_notMem_prime_absNorm_frobenius {M : Type*} [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite)
    (g : M ≃ₐ[K] M) :
    ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      w ∈ frobeniusPrimeSet K M (ConjClasses.mk g) := by
  have hT_dens : NumberField.Set.HasDirichletDensity Tᶜ 1 :=
    NumberField.Set.hasDirichletDensity_one_of_finite_compl (by simpa using hT)
  have hCheb := (hasDirichletDensity_frobeniusPrimeSet K M (ConjClasses.mk g))
    |>.inter_of_hasDirichletDensity_one
      (TauCeti.hasDirichletDensity_compl_higherDegreePrimes.inter_of_hasDirichletDensity_one
        hT_dens)
  have hdens_ne : ((Nat.card (ConjClasses.mk g).carrier : ℝ) /
      (Nat.card (M ≃ₐ[K] M) : ℝ)) ≠ 0 :=
    (ConjClasses.mk g).card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨w, hw_frob, hw_deg, hwT⟩ := (hCheb.infinite hdens_ne).nonempty
  exact ⟨w, hwT, TauCeti.notMem_higherDegreePrimes_iff_prime_absNorm.mp hw_deg, hw_frob⟩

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
    rw [MulAction.mem_stabilizer_iff, ← restrictScalars_smul_ideal (K := K) τ Q.asIdeal]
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
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let f₁ : K[X] := X ^ p - 1
  let f₂ : K[X] := X ^ p - C (x : K)
  let M := (f₁ * f₂).SplittingField
  have : NumberField M :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap K M).injective
      to_finiteDimensional := Module.Finite.trans K M }
  have : IsGalois K M := {}
  have hsplits : (f₁.map (algebraMap K M)).Splits ∧ (f₂.map (algebraMap K M)).Splits :=
    (Polynomial.splits_mul (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hp.pos 1))
      (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hp.pos (x : K)))).mp
      (Polynomial.map_mul (algebraMap K M) ▸ SplittingField.splits (f₁ * f₂))
  obtain ⟨ζ, hζ_prim⟩ := exists_isPrimitiveRoot_of_splits_X_pow_sub_one hp
    (by simpa [f₁] using hsplits.1)
  let L : IntermediateField K M := IntermediateField.adjoin K {ζ}
  have : NumberField L :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap K L).injective
      to_finiteDimensional := Module.Finite.trans K L }
  have : IsCyclotomicExtension {p} K L := hζ_prim.intermediateField_adjoin_isCyclotomicExtension K
  have hζL_prim : IsPrimitiveRoot (⟨ζ, IntermediateField.mem_adjoin_simple_self K ζ⟩ : L) p :=
    (IsPrimitiveRoot.map_iff_of_injective (f := algebraMap L M) Subtype.val_injective).mp hζ_prim
  have : HasEnoughRootsOfUnity L p := .of_card_le hζL_prim.card_rootsOfUnity.ge
  have hfinrank_lt : Module.finrank K L < p :=
    (IsCyclotomicExtension.finrank_le_totient (n := p) K L).trans_lt
      (by simpa [Nat.totient_prime hp] using hp.pos)
  have hcop : (Module.finrank K L).Coprime p :=
    (Nat.coprime_of_lt_prime Module.finrank_pos.ne' hfinrank_lt hp).symm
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
    exists_notMem_prime_absNorm_frobenius hT (τ.restrictScalars K)
  obtain ⟨⟨Qideal, hQ_prime, hQ_over⟩, hg_frob⟩ :=
    exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  exact ⟨w, hwT, hw_prime, notMem_range_pow_adicCompletion_of_isArithFrobAt hr hτ_ne hg_frob⟩

end NumberField.Chebotarev
