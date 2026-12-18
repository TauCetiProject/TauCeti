/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.OpenSubgroupExistence
import TauCeti.NumberTheory.Chebotarev.Density.LocalPowers
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalPowers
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
3. For every class `q ∈ U_T ⧸ N` whose representative is not killed by `ψ`, that representative is
   not a `p`-th power in `Kˣ`, so
   `Chebotarev.exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom`
   supplies a degree-one prime `w_q ∉ T` where it is not a local `p`-th power.
4. Let `W` be the finite set of chosen places `w_q`, and set `U := U^T ∩ localPowerSubgroup K W p`.
   Then `U` is open (`IsDedekindDomain.FiniteAdeleRing.isOpen_localPowerSubgroup`), contains
   `(U^T)^p`, contains all single-place ideles at `S` and all local unit ideles at non-prime-norm
   places, and `ψ` kills `K^× ∩ U`. Applying
   `TauCeti.ClassFieldTheory.exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one` yields `μ`.

## Main results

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

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField

namespace TauCeti.ClassFieldTheory

section Grunwald

variable {K : Type} [Field K] [NumberField K] {C : Type*} [CommGroup C] [IsRootableBy C ℕ]

/-- For `N = U_T ∩ (Kˣ)^p`, a representative `(QuotientGroup.mk xT).out` of a `T`-unit `x` differs
from `x` by a `p`-th power `z ^ p` in `Kˣ`. -/
private theorem out_mk_sUnit_eq_mul_pow {T : Set (HeightOneSpectrum (𝓞 K))} {p : ℕ}
    (xT : T.unit K) :
    ∃ z : Kˣ,
      ((QuotientGroup.mk (s := (powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf (T.unit K)) xT).out :
        Kˣ) = (xT : Kˣ) * z ^ p := by
  let N := (powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf (T.unit K)
  obtain ⟨⟨y, hyN⟩, hout⟩ := QuotientGroup.mk_out_eq_mul N xT
  obtain ⟨z, hz⟩ := hyN
  have hyz : (y : Kˣ) = z ^ p := hz.symm
  exact ⟨z, (congrArg (fun u : T.unit K ↦ (u : Kˣ)) hout).trans (by rw [Subgroup.coe_mul, hyz])⟩

omit [IsRootableBy C ℕ] in
/-- If `ψ : 𝔸_{K,f}^× →* C` satisfies `ψ ^ p = 1` and each nontrivial class `q ∈ U_T ⧸ N` has a
witness place `w q` where `q.out` is not a local `p`-th power, then `ψ` vanishes on every principal
idele in `U^T ∩ localPowerSubgroup K (range w) p`. -/
private theorem apply_unitEmbedding_eq_one_of_mem_sIntegralUnits_inf_localPowerSubgroup
    {p : ℕ} {T : Set (HeightOneSpectrum (𝓞 K))} (ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C)
    (hψ_pow : ∀ a, ψ a ^ p = 1)
    {w : {q : T.unit K ⧸ (powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf (T.unit K) //
        ψ (unitEmbedding (𝓞 K) K (q.out : Kˣ)) ≠ 1} → HeightOneSpectrum (𝓞 K)}
    (hw_not_pow : ∀ q, Units.map (algebraMap K ((w q).adicCompletion K)).toMonoidHom
        (q.val.out : Kˣ) ∉
      (powMonoidHom p : ((w q).adicCompletion K)ˣ →* ((w q).adicCompletion K)ˣ).range)
    {x : Kˣ} (hx : unitEmbedding (𝓞 K) K x ∈
      sIntegralUnits (𝓞 K) K T ⊓ localPowerSubgroup K (Set.range w) p) :
    ψ (unitEmbedding (𝓞 K) K x) = 1 := by
  rcases hx with ⟨hxT, hxW⟩
  by_contra hx_ne
  let N := (powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf (T.unit K)
  let xT : T.unit K := ⟨x, (comap_unitEmbedding_sIntegralUnits (𝓞 K) K T).symm ▸ hxT⟩
  obtain ⟨z, hout_val⟩ := out_mk_sUnit_eq_mul_pow (p := p) xT
  have hq_ne : ψ (unitEmbedding (𝓞 K) K ((QuotientGroup.mk (s := N) xT).out : Kˣ)) ≠ 1 := by
    rw [hout_val]
    simpa only [map_mul, map_pow, hψ_pow, mul_one] using hx_ne
  let q : {q : T.unit K ⧸ N // ψ (unitEmbedding (𝓞 K) K (q.out : Kˣ)) ≠ 1} :=
    ⟨QuotientGroup.mk xT, hq_ne⟩
  have hx_wq : unitsProj K (w q) (unitEmbedding (𝓞 K) K x) ∈
      (powMonoidHom p : ((w q).adicCompletion K)ˣ →* _).range :=
    mem_localPowerSubgroup_iff.mp hxW (w q) ⟨q, rfl⟩
  refine hw_not_pow q ?_
  rw [← unitsProj_unitEmbedding, hout_val]
  simp only [map_mul, map_pow]
  exact mul_mem hx_wq ⟨unitsProj K (w q) (unitEmbedding (𝓞 K) K z), rfl⟩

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
  obtain ⟨T, hT_fin, hST, -, hT_sup⟩ :=
    exists_finite_sIntegralUnits_sup_range_unitEmbedding_eq_top (R := 𝓞 K) K hS Set.finite_empty
  have : Finite T := hT_fin.to_subtype
  let N : Subgroup (T.unit K) := (powMonoidHom p : Kˣ →* Kˣ).range.subgroupOf (T.unit K)
  have : N.FiniteIndex :=
    ⟨(TauCeti.isFiniteRelIndex_range_powMonoidHom_sUnits (𝓞 K) K T p).relIndex_ne_zero⟩
  have : Finite (T.unit K ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let Q := {q : T.unit K ⧸ N // ψ (unitEmbedding (𝓞 K) K (q.out : Kˣ)) ≠ 1}
  have hchoose (q : Q) : ∃ w : HeightOneSpectrum (𝓞 K), w ∉ T ∧ (Ideal.absNorm w.asIdeal).Prime ∧
      Units.map (algebraMap K (w.adicCompletion K)).toMonoidHom (q.val.out : Kˣ) ∉
        (powMonoidHom p : (w.adicCompletion K)ˣ →* (w.adicCompletion K)ˣ).range := by
    refine Chebotarev.exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom
      hp hT_fin ?_
    rintro ⟨z, hz⟩
    exact q.property (by rw [← hz, powMonoidHom_apply, map_pow, map_pow, hψ_pow])
  choose w hwT hw_prime hw_not_pow using hchoose
  let U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ :=
    sIntegralUnits (𝓞 K) K T ⊓ localPowerSubgroup K (Set.range w) p
  have hU_open : IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    (TauCeti.isOpen_sIntegralUnits (𝓞 K) K T).inter
      (isOpen_localPowerSubgroup (Set.finite_range w) hp.ne_zero)
  have hU_pow : ∀ b ∈ sIntegralUnits (𝓞 K) K T, b ^ p ∈ U := fun b hb ↦
    ⟨pow_mem hb p, range_powMonoidHom_le_localPowerSubgroup (Set.range w) p ⟨b, rfl⟩⟩
  have hψU : ∀ x : Kˣ, unitEmbedding (𝓞 K) K x ∈ U → ψ (unitEmbedding (𝓞 K) K x) = 1 :=
    fun _ hx ↦ apply_unitEmbedding_eq_one_of_mem_sIntegralUnits_inf_localPowerSubgroup
      ψ hψ_pow hw_not_pow hx
  obtain ⟨μ, hμ_open, hμ_pow, hμ_eq⟩ :=
    exists_eqOn_comp_finiteIdeleArtinMap_of_pow_eq_one ψ hψ_open hψ_pow hT_sup hU_open hU_pow hψU
  refine ⟨μ, hμ_open, hμ_pow, fun u x hu ↦ hμ_eq ?_⟩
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
