/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.OpenSubgroupExistence
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.LocalPowers
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.Analysis.Normed.Field.Powers
import TauCeti.FieldTheory.Kummer.Degree
import TauCeti.NumberTheory.ArithmeticDirichletSeries.DirichletDensity.Negligible
import TauCeti.NumberTheory.Chebotarev.Density.Chebotarev
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.NumberTheory.NumberField.ResidueDegree
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.SInteger.Rank

/-!
# Grunwald's theorem in prime exponent with the unit clause

Let `K` be a number field, `p` a prime, `S` a finite set of finite places of `K`, and `C` a
divisible commutative group (such as `Multiplicative (ℚ ⧸ ℤ)`). Given a homomorphism
`ψ : 𝔸_{K,f}^× →* C` with open kernel and `ψ ^ p = 1`, which need not vanish on `K^×`, there is a
homomorphism `μ : G_K^ab →* C` with open kernel and `μ ^ p = 1` such that `μ ∘ Art_K` agrees with
`ψ` on:

* all local finite ideles `K_u^× ↪ 𝔸_{K,f}^×` for `u ∈ S`, and
* all local integral unit ideles `𝒪_u^× ↪ 𝔸_{K,f}^×` at every place `u` whose absolute norm is not
  prime (that is, residue degree greater than one).

## Proof

1. Enlarge `S` to a finite set `T` with `U^T · K^× = 𝔸_{K,f}^×`
   (`IsDedekindDomain.FiniteAdeleRing.exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top`).
2. The `p`-th powers of `K^×` cut out a finite-index subgroup `N` of the `T`-units `U_T`
   (`TauCeti.isFiniteRelIndex_range_powMonoidHom_sUnits`).
3. For every non-`p`-th-power `x ∈ Kˣ` (in particular, every representative of a class in `U_T ⧸ N`
   not killed by `ψ`), adjoining a primitive `p`-th root of unity `ζ` gives an extension `L = K(ζ)`
   of degree `< p`, hence coprime to `p`, over which `x` is still not a `p`-th power by the norm.
   In the splitting field `M` of `(X ^ p - 1)(X ^ p - x)`, some `τ ∈ Gal(M/L)` moves a `p`-th root
   `r` of `x`. By Chebotarev density
   (`NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet`) and density zero of
   higher-degree primes (`TauCeti.hasDirichletDensity_compl_higherDegreePrimes`), there is a prime
   `w ∉ T` of prime absolute norm whose Frobenius class in `Gal(M/K)` is that of `τ`. At a prime
   `Q` of `M` over `w` where `τ` is Frobenius, `τ` lies in the decomposition group of `Q` over `L`,
   so `x` cannot be a `p`-th power in `K_w` (by `TauCeti.mem_range_algebraMap_of_pow_eq` and
   `IsDedekindDomain.HeightOneSpectrum.apply_eq_self_of_algebraMap_mem_range`).
4. Let `W` be the finite set of places `w_q` chosen for the classes `q ∈ U_T ⧸ N` with `ψ(q) ≠ 1`,
   and set `U := U^T ∩ localPowerSubgroup K W p`. Then `U` is open (`isOpen_localPowerSubgroup`),
   contains `(U^T)^p`, contains all single-place ideles at `S` and all local unit ideles at
   non-prime-norm places, and `ψ` kills `K^× ∩ U`. Applying
   `TauCeti.ClassFieldTheory.exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one` yields `μ`.

## Main results

* `TauCeti.ClassFieldTheory.isOpen_localPowerSubgroup`: for a finite set `W` of finite places of a
  number field `K` and `n ≠ 0`, `localPowerSubgroup K W n` is open in `𝔸_{K,f}^×`.
* `TauCeti.ClassFieldTheory.exists_not_mem_range_pow_adicCompletion_of_not_mem_range_pow`: a unit
  `x ∈ Kˣ` that is not a `p`-th power in `Kˣ` fails to be a `p`-th power in `K_wˣ` for some finite
  place `w` outside any given finite set `T` and having prime absolute norm.
* `TauCeti.ClassFieldTheory.exists_eq_comp_finiteIdeleArtinMap_unitsOfAdicCompletion`: Grunwald's
  theorem in prime exponent with the unit clause at places of non-prime norm.

## Provenance

Follows `New.grunwald` in `src/Lib/ClassField/Grunwald.lean` of [lsernau/grh-lean][grh] at
`72fead1` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from totally complex fields and
target `ℚ ⧸ ℤ` to an arbitrary number field `K` and any divisible commutative group `C`, proved
directly via finite Galois splitting fields and Tau Ceti's Chebotarev density and open-subgroup
existence theorems.

[grh]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Grunwald.lean

## References

* E. Artin and J. Tate, *Class Field Theory* (1968), Chapter X.
* S. Wang, *On Grunwald's theorem*, Ann. of Math. (2) 51 (1950), 471–484.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Polynomial
open scoped AdicCompletionExtension Pointwise

namespace TauCeti.ClassFieldTheory

section LocalPowerOpen

variable {K : Type*} [Field K] [NumberField K]

/-- For a finite set `W` of finite places of a number field `K` and `n ≠ 0`, the finite ideles
that are `n`-th powers at every place of `W` form an open subgroup of `𝔸_{K,f}^×`. -/
theorem isOpen_localPowerSubgroup {W : Set (HeightOneSpectrum (𝓞 K))} (hW : W.Finite)
    {n : ℕ} (hn : n ≠ 0) :
    IsOpen (localPowerSubgroup K W n : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  have hcoe : (localPowerSubgroup K W n : Set (FiniteAdeleRing (𝓞 K) K)ˣ) =
      ⋂ v ∈ W, unitsProj K v ⁻¹'
        ((powMonoidHom n : (v.adicCompletion K)ˣ →* _).range : Set (v.adicCompletion K)ˣ) := by
    ext x
    simp [mem_localPowerSubgroup_iff]
  rw [hcoe]
  refine hW.isOpen_biInter fun v _ ↦ ?_
  refine (TauCeti.isOpen_range_powMonoidHom_units (K := v.adicCompletion K) ?_).preimage
    (continuous_unitsProj v)
  rw [← map_natCast (algebraMap K (v.adicCompletion K))]
  exact (_root_.map_ne_zero _).mpr (Nat.cast_ne_zero.mpr hn)

end LocalPowerOpen

section NonPowerPlace

variable {K : Type*} [Field K] [NumberField K]

/-- If `x ∈ Kˣ` is not a `p`-th power in `Kˣ`, then `x` remains a non-`p`-th power in any
finite extension `L / K` of degree coprime to `p`. -/
private theorem not_exists_pow_eq_of_coprime_finrank {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] {p : ℕ} (hp : p ≠ 0) {x : Kˣ}
    (hx : x ∉ (powMonoidHom p : Kˣ →* Kˣ).range)
    (hcop : (Module.finrank K L).Coprime p) :
    ∀ y : L, y ^ p ≠ algebraMap K L x := by
  intro y hy
  have hnorm : Algebra.norm K y ^ p = (x : K) ^ Module.finrank K L := by
    rw [← map_pow, hy, Algebra.norm_algebraMap]
  have hy0 : Algebra.norm K y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hp] at hnorm
    exact pow_ne_zero _ x.ne_zero hnorm.symm
  let n : Kˣ := Units.mk0 (Algebra.norm K y) hy0
  have hn : n ^ p = x ^ Module.finrank K L := Units.ext (by simpa [n] using hnorm)
  let a : ℤ := Nat.gcdA (Module.finrank K L) p
  let b : ℤ := Nat.gcdB (Module.finrank K L) p
  have hab : (Module.finrank K L : ℤ) * a + (p : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab (Module.finrank K L) p
    rw [hcop.gcd_eq_one] at h
    exact h.symm
  refine hx ⟨n ^ a * x ^ b, ?_⟩
  rw [powMonoidHom_apply, mul_pow, ← zpow_natCast (n ^ a), ← zpow_mul, mul_comm a, zpow_mul,
    zpow_natCast, hn, ← zpow_natCast x, ← zpow_mul, ← zpow_natCast (x ^ b), ← zpow_mul,
    mul_comm b, ← zpow_add, hab, zpow_one]

/-- **A non-`p`-th power in `Kˣ` fails to be a local `p`-th power at a degree-one prime outside
any finite set.** Let `p` be prime, `T` a finite set of finite places of a number field `K`, and
`x ∈ Kˣ` not a `p`-th power in `Kˣ`. Then there is a finite place `w ∉ T` of prime absolute norm
such that the image of `x` in `K_wˣ` is not a `p`-th power. -/
theorem exists_not_mem_range_pow_adicCompletion_of_not_mem_range_pow {p : ℕ} (hp : p.Prime)
    {T : Set (HeightOneSpectrum (𝓞 K))} (hT : T.Finite) {x : Kˣ}
    (hx : x ∉ (powMonoidHom p : Kˣ →* Kˣ).range) :
    ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom x ∉
        (powMonoidHom p : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Work inside the splitting field `M` of `(X ^ p - 1) * (X ^ p - x)` over `K`.
  let f₁ : K[X] := X ^ p - 1
  let f₂ : K[X] := X ^ p - C (x : K)
  let M := (f₁ * f₂).SplittingField
  have : NumberField M :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap K M).injective
      to_finiteDimensional := Module.Finite.trans K M }
  have : IsGalois K M := {}
  have hsplits : ((f₁ * f₂).map (algebraMap K M)).Splits := SplittingField.splits (f₁ * f₂)
  rw [Polynomial.map_mul] at hsplits
  have hf₁_ne : f₁.map (algebraMap K M) ≠ 0 :=
    Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hp.pos 1)
  have hf₂_ne : f₂.map (algebraMap K M) ≠ 0 :=
    Polynomial.map_ne_zero (X_pow_sub_C_ne_zero hp.pos (x : K))
  have hf₁_splits : (f₁.map (algebraMap K M)).Splits :=
    (Polynomial.splits_mul hf₁_ne hf₂_ne).mp hsplits |>.1
  have hf₂_splits : (f₂.map (algebraMap K M)).Splits :=
    (Polynomial.splits_mul hf₁_ne hf₂_ne).mp hsplits |>.2
  -- Extract a primitive `p`-th root of unity `ζ ∈ M` and a `p`-th root `r ∈ M` of `x`.
  have hsep : (f₁.map (algebraMap K M)).Separable := by
    simpa [f₁] using Polynomial.separable_X_pow_sub_C (1 : M)
      (Nat.cast_ne_zero.mpr hp.ne_zero) one_ne_zero
  have hcard_roots : (f₁.map (algebraMap K M)).roots.toFinset.card = p := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← Polynomial.Splits.natDegree_eq_card_roots hf₁_splits]
    simpa [f₁] using Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : M))
  have hmem_roots : ∀ z ∈ (f₁.map (algebraMap K M)).roots.toFinset, z ^ p = 1 := by
    intro z hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf₁_ne] at hz
    simpa [f₁, sub_eq_zero] using hz
  have hcard_one : ({1} : Finset M).card < (f₁.map (algebraMap K M)).roots.toFinset.card := by
    rw [hcard_roots, Finset.card_singleton]
    exact hp.one_lt
  obtain ⟨ζ, hζ_mem, hζ_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_one
  have hζ_prim : IsPrimitiveRoot ζ p := by
    refine (IsPrimitiveRoot.iff_def ζ p).mpr ⟨hmem_roots ζ hζ_mem, fun l hl ↦ ?_⟩
    by_contra hndvd
    have hcop : Nat.Coprime l p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
    let u : ℤ := Nat.gcdA l p
    let v : ℤ := Nat.gcdB l p
    have huv : (l : ℤ) * u + (p : ℤ) * v = 1 := by
      have h := Nat.gcd_eq_gcd_ab l p
      rw [hcop.gcd_eq_one] at h
      exact h.symm
    -- `ζ = ζ ^ (gcd l p) = 1`, contradicting `ζ ≠ 1`.
    have hζ_unit : IsUnit ζ := isUnit_iff_ne_zero.mpr fun h0 ↦
      one_ne_zero (by rw [← hmem_roots ζ hζ_mem, h0, zero_pow hp.ne_zero])
    let ζu : Mˣ := hζ_unit.unit
    have hζu_p : ζu ^ p = 1 := Units.ext (by simpa [ζu] using hmem_roots ζ hζ_mem)
    have hζu_l : ζu ^ l = 1 := Units.ext (by simpa [ζu] using hl)
    have hζu_one : ζu = 1 := by
      calc ζu = ζu ^ (1 : ℤ) := (zpow_one ζu).symm
        _ = ζu ^ ((l : ℤ) * u + (p : ℤ) * v) := by rw [huv]
        _ = (ζu ^ l) ^ u * (ζu ^ p) ^ v := by
          rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        _ = 1 := by rw [hζu_l, hζu_p, one_zpow, one_zpow, one_mul]
    exact hζ_ne (Finset.mem_singleton.mpr (congrArg Units.val hζu_one))
  -- Adjoin `ζ` to obtain `L = K(ζ)` with `HasEnoughRootsOfUnity L p` and `[L : K] < p`.
  let L : IntermediateField K M := IntermediateField.adjoin K {ζ}
  have : NumberField L :=
    { to_charZero := charZero_of_injective_algebraMap (algebraMap K L).injective
      to_finiteDimensional := Module.Finite.trans K L }
  have hζL : ζ ∈ L := IntermediateField.mem_adjoin_simple_self K ζ
  let ζL : L := ⟨ζ, hζL⟩
  have hζL_prim : IsPrimitiveRoot ζL p := by
    have hinj : Function.Injective (algebraMap L M) := Subtype.val_injective
    exact (IsPrimitiveRoot.map_iff_of_injective hinj).mp hζ_prim
  have : HasEnoughRootsOfUnity L p := .of_card_le hζL_prim.card_rootsOfUnity.ge
  have hfinrank_lt : Module.finrank K L < p := by
    have h_int : IsIntegral K ζ := Algebra.IsIntegral.isIntegral ζ
    have h_aeval : Polynomial.aeval ζ (Polynomial.cyclotomic p K) = 0 := by
      rw [← Polynomial.eval_map_algebraMap, Polynomial.map_cyclotomic]
      exact hζ_prim.isRoot_cyclotomic hp.pos
    have hdvd : minpoly K ζ ∣ Polynomial.cyclotomic p K := minpoly.dvd K ζ h_aeval
    have hcyc_ne : Polynomial.cyclotomic p K ≠ 0 := Polynomial.cyclotomic_ne_zero p K
    calc Module.finrank K L
      _ = (minpoly K ζ).natDegree := IntermediateField.adjoin.finrank h_int
      _ ≤ (Polynomial.cyclotomic p K).natDegree := Polynomial.natDegree_le_of_dvd hdvd hcyc_ne
      _ = p.totient := Polynomial.natDegree_cyclotomic p K
      _ = p - 1 := Nat.totient_prime hp
      _ < p := Nat.sub_lt hp.pos Nat.one_pos
  have hcop : (Module.finrank K L).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt Module.finrank_pos hfinrank_lt)).symm
  -- Pick a `p`-th root `r ∈ M` of `x`; by the norm criterion, `r ∉ L`.
  have hf₂_deg : (f₂.map (algebraMap K M)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap K M).injective]
    simp [f₂, Polynomial.degree_X_pow_sub_C hp.pos, hp.ne_zero]
  obtain ⟨r, hr_root⟩ := Polynomial.Splits.exists_eval_eq_zero hf₂_splits hf₂_deg
  have hr : r ^ p = algebraMap K M (x : K) := by
    simpa [f₂, sub_eq_zero] using hr_root
  have hr_notMem : r ∉ L := fun hrL ↦
    not_exists_pow_eq_of_coprime_finrank hp.ne_zero hx hcop ⟨r, hrL⟩ (Subtype.ext hr)
  -- Since `M / L` is Galois and `r ∉ L`, some `τ ∈ Gal(M/L)` moves `r`.
  have : IsGalois L M := {}
  have hnot_fix : ¬ ∀ τ : M ≃ₐ[L] M, τ r = r := by
    intro hfix
    have hmem : r ∈ IntermediateField.fixedField (⊤ : Subgroup (M ≃ₐ[L] M)) :=
      fun ⟨τ, _⟩ ↦ hfix τ
    rw [IsGalois.fixedField_top] at hmem
    obtain ⟨y, rfl⟩ := hmem
    exact hr_notMem y.property
  push Not at hnot_fix
  obtain ⟨τ, hτ_ne⟩ := hnot_fix
  let g : M ≃ₐ[K] M := τ.restrictScalars K
  -- By Chebotarev, pick `w ∉ T` of prime absolute norm with Frobenius class `[g]` in `Gal(M/K)`.
  have hT_dens : NumberField.Set.HasDirichletDensity Tᶜ 1 :=
    NumberField.Set.hasDirichletDensity_one_of_finite_compl (by simpa using hT)
  have hPl_dens : NumberField.Set.HasDirichletDensity ((TauCeti.higherDegreePrimes K)ᶜ ∩ Tᶜ) 1 :=
    TauCeti.hasDirichletDensity_compl_higherDegreePrimes.inter_of_hasDirichletDensity_one hT_dens
  have hCheb := (NumberField.Chebotarev.hasDirichletDensity_frobeniusPrimeSet K M
    (ConjClasses.mk g)).inter_of_hasDirichletDensity_one hPl_dens
  have hdens_ne : ((Nat.card (ConjClasses.mk g).carrier : ℝ) /
      (Nat.card (M ≃ₐ[K] M) : ℝ)) ≠ 0 :=
    (ConjClasses.mk g).card_carrier_div_card_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨w, hw_frob, hw_deg, hwT⟩ := (hCheb.infinite hdens_ne).nonempty
  refine ⟨w, hwT, TauCeti.notMem_higherDegreePrimes_iff_prime_absNorm.mp hw_deg, ?_⟩
  -- At a prime `Q` of `M` over `w` where `g` is Frobenius, `τ` stabilizes `Q`, so `x` cannot be a
  -- `p`-th power in `K_w`.
  rintro ⟨c, hc⟩
  obtain ⟨⟨Qideal, hQ_prime, hQ_over⟩, hg_frob⟩ :=
    NumberField.Chebotarev.exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk hw_frob
  have hQ_ne_bot : Qideal ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Qideal
  let Q : HeightOneSpectrum (𝓞 M) := ⟨Qideal, hQ_prime, hQ_ne_bot⟩
  let QL : HeightOneSpectrum (𝓞 L) :=
    ⟨Qideal.under (𝓞 L), Ideal.IsPrime.under (𝓞 L) Qideal,
      Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot (Qideal.under (𝓞 L))⟩
  have : Q.asIdeal.LiesOver QL.asIdeal := ⟨rfl⟩
  have : QL.asIdeal.LiesOver w.asIdeal := by
    refine ⟨?_⟩
    change w.asIdeal = (Qideal.under (𝓞 L)).comap (algebraMap (𝓞 K) (𝓞 L))
    rw [Ideal.under_def, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq (𝓞 K) (𝓞 L) (𝓞 M)]
    exact hQ_over.over
  have hg_stab : g ∈ MulAction.stabilizer (M ≃ₐ[K] M) Q.asIdeal :=
    IsArithFrobAt.mem_stabilizer hg_frob
  have hτ_stab : τ ∈ MulAction.stabilizer (M ≃ₐ[L] M) Q.asIdeal := by
    change τ • Q.asIdeal = Q.asIdeal
    exact hg_stab
  -- Map the local `p`-th root `c ∈ K_w` into `L_{QL}` and deduce `r ∈ range (L_{QL} → M_Q)`.
  let cL : QL.adicCompletion L :=
    algebraMap (w.adicCompletion K) (QL.adicCompletion L) (c : w.adicCompletion K)
  have hcL : cL ^ p = algebraMap L (QL.adicCompletion L) (algebraMap K L (x : K)) := by
    have hc_val : (c : w.adicCompletion K) ^ p = algebraMap K (w.adicCompletion K) (x : K) := by
      simpa using congrArg Units.val hc
    rw [show cL ^ p = algebraMap (w.adicCompletion K) (QL.adicCompletion L)
      ((c : w.adicCompletion K) ^ p) from (map_pow _ _ _).symm, hc_val,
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

end NonPowerPlace

section Grunwald

variable {K : Type} [Field K] [NumberField K] {C : Type*} [CommGroup C] [IsRootableBy C ℕ]

/-- **Grunwald's theorem in prime exponent with the unit clause.** Let `K` be a number field, `p` a
prime, `S` a finite set of finite places of `K`, and `C` a divisible commutative group. Let
`ψ : 𝔸_{K,f}^× →* C` be a homomorphism with open kernel and `ψ ^ p = 1` (not necessarily trivial on
`K^×`). Then there exists a homomorphism `μ : G_K^ab →* C` with open kernel and `μ ^ p = 1` such
that `μ ∘ Art_K` agrees with `ψ` on the single-place ideles `unitsOfAdicCompletion K u x` for all
`x ∈ K_uˣ` when `u ∈ S`, and for all local integral units `x` (`Valued.v x = 1`) when `u` has
non-prime absolute norm. -/
theorem exists_eq_comp_finiteIdeleArtinMap_unitsOfAdicCompletion {p : ℕ} (hp : p.Prime)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C)
    (hψ_open : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) (hψ_pow : ∀ a, ψ a ^ p = 1) :
    ∃ μ : Field.absoluteGaloisGroupAbelianization K →* C,
      IsOpen (μ.ker : Set (Field.absoluteGaloisGroupAbelianization K)) ∧
        (∀ g, μ g ^ p = 1) ∧
        ∀ (u : HeightOneSpectrum (𝓞 K)) (x : (u.adicCompletion K)ˣ),
          (u ∈ S ∨ (¬ (Ideal.absNorm u.asIdeal).Prime ∧ Valued.v (x : u.adicCompletion K) = 1)) →
          μ (finiteIdeleArtinMap K (unitsOfAdicCompletion K u x)) =
            ψ (unitsOfAdicCompletion K u x) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  -- Step 1: enlarge `S` to a finite set `T` such that `U^T · K^× = 𝔸_{K,f}^×`.
  obtain ⟨T, hT_fin, hST, -, hT_sup⟩ :=
    exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top (R := 𝓞 K) K hS Set.finite_empty
  have : Finite T := hT_fin.to_subtype
  -- Step 2: `U_T ⧸ (U_T ∩ (K^×)^p)` is finite.
  let N : Subgroup (T.unit K) := (powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf (T.unit K)
  have : N.FiniteIndex :=
    ⟨(TauCeti.isFiniteRelIndex_range_powMonoidHom_sUnits (𝓞 K) K T p).relIndex_ne_zero⟩
  have : Finite (T.unit K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  -- Step 3: for each class `q ∈ U_T ⧸ N` not killed by `ψ`, pick a degree-one prime `w q ∉ T`
  -- where the representative `q.out` is not a local `p`-th power.
  let Q := {q : T.unit K ⧸ N // ψ (unitEmbedding (𝓞 K) K (q.out : Kˣ)) ≠ 1}
  have hchoose (q : Q) : ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom (q.val.out : Kˣ) ∉
        (powMonoidHom p : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range := by
    refine exists_not_mem_range_pow_adicCompletion_of_not_mem_range_pow hp hT_fin ?_
    rintro ⟨z, hz⟩
    exact q.property (by rw [← hz, powMonoidHom_apply, map_pow, map_pow, hψ_pow])
  choose w hwT hw_prime hw_not_pow using hchoose
  -- Step 4: form the open subgroup `U = U^T ∩ localPowerSubgroup K (range w) p`.
  let W : Set (HeightOneSpectrum (𝓞 K)) := Set.range w
  have hW_fin : W.Finite := Set.finite_range w
  let U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ :=
    sIntegralUnits (𝓞 K) K T ⊓ localPowerSubgroup K W p
  have hU_open : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    (TauCeti.isOpen_sIntegralUnits (𝓞 K) K T).inter (isOpen_localPowerSubgroup hW_fin hp.ne_zero)
  have hU_pow : ∀ b ∈ sIntegralUnits (𝓞 K) K T, b ^ p ∈ U := fun b hb ↦
    ⟨pow_mem hb p, range_powMonoidHom_le_localPowerSubgroup W p ⟨b, rfl⟩⟩
  have hψU : ∀ x : Kˣ, unitEmbedding (𝓞 K) K x ∈ U → ψ (unitEmbedding (𝓞 K) K x) = 1 := by
    intro x ⟨hxT, hxW⟩
    by_contra hx_ne
    have hx_unit : x ∈ T.unit K := by
      rwa [← comap_unitEmbedding_sIntegralUnits (𝓞 K) K T]
    let xT : T.unit K := ⟨x, hx_unit⟩
    obtain ⟨⟨y, hyN⟩, hout⟩ := QuotientGroup.mk_out_eq_mul N xT
    obtain ⟨z, hz⟩ := hyN
    have hout_val : ((QuotientGroup.mk (s := N) xT).out : Kˣ) = x * z ^ p := by
      have h1 : ((QuotientGroup.mk (s := N) xT).out : Kˣ) = x * (y : Kˣ) :=
        congrArg (fun u : T.unit K ↦ (u : Kˣ)) hout
      have hyz : (y : Kˣ) = z ^ p := hz.symm
      rw [h1, hyz]
    have hq_ne : ψ (unitEmbedding (𝓞 K) K ((QuotientGroup.mk (s := N) xT).out : Kˣ)) ≠ 1 := by
      rwa [hout_val, map_mul, map_pow, map_mul, map_pow, hψ_pow, mul_one]
    let q : Q := ⟨QuotientGroup.mk xT, hq_ne⟩
    have hx_wq : unitsProj K (w q) (unitEmbedding (𝓞 K) K x) ∈
        (powMonoidHom p : ((w q).adicCompletion K)ˣ →* _).range :=
      mem_localPowerSubgroup_iff.mp hxW (w q) ⟨q, rfl⟩
    have hq_pow : Units.map (algebraMap K ((w q).adicCompletion K)).toMonoidHom (q.val.out : Kˣ) ∈
        (powMonoidHom p : ((w q).adicCompletion K)ˣ →* _).range := by
      rw [← unitsProj_unitEmbedding, hout_val, map_mul, map_pow, map_mul, map_pow]
      exact mul_mem hx_wq ⟨unitsProj K (w q) (unitEmbedding (𝓞 K) K z), rfl⟩
    exact hw_not_pow q hq_pow
  -- Step 5: apply open-subgroup existence to `U`.
  obtain ⟨μ, hμ_open, hμ_pow, hμ_eq⟩ :=
    exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one ψ hψ_open hψ_pow hT_sup hU_open hU_pow hψU
  refine ⟨μ, hμ_open, hμ_pow, fun u x hu ↦ hμ_eq ?_⟩
  -- Every single-place idele from `S`, or local unit idele at a non-prime-norm place, lies in `U`.
  have hne (q : Q) : w q ≠ u := by
    rintro rfl
    rcases hu with huS | ⟨hu_not_prime, -⟩
    · exact hwT q (hST huS)
    · exact hu_not_prime (hw_prime q)
  refine ⟨?_, mem_localPowerSubgroup_iff.mpr ?_⟩
  · rcases hu with huS | ⟨-, hx_unit⟩
    · exact unitsOfAdicCompletion_mem_sIntegralUnits (hST huS) x
    · exact sIntegralUnits_mono (𝓞 K) K (Set.empty_subset T)
        (sIntegralUnits_empty (𝓞 K) K ▸ unitsOfAdicCompletion_mem_integralUnits_iff.mpr hx_unit)
  · rintro _ ⟨q, rfl⟩
    rw [unitsProj_unitsOfAdicCompletion_of_ne (hne q) x]
    exact one_mem _

end Grunwald

end TauCeti.ClassFieldTheory
