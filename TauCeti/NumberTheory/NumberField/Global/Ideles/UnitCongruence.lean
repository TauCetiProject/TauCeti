/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.NumberTheory.Chebotarev.Density.LocalPowers
import TauCeti.NumberTheory.Cyclotomic.PowerDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalPowers
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.SInteger.Power

/-!
# Chevalley's theorem on congruence subgroups of units

Let `K` be a number field with `w` roots of unity. Every subgroup of finite index in the unit group
`(𝓞 K)ˣ` contains the units that satisfy a suitable congruence condition, that is, the units whose
finite principal idele lies in a suitable open subgroup of the finite ideles
(`NumberField.Units.exists_isOpen_levelUnits_le`). This theorem gives the unit relations that are
needed to extend characters of idelic roots of unity to finite-order Hecke characters.

## Proof

1. If `μ_n ⊆ K`, an element of `Kˣ` that is an `n`-th power in every completion `K_vˣ` is an `n`-th
   power in `Kˣ`. This follows from the case of a prime exponent, one prime factor of `n` at a time:
   the local roots of unity that appear are powers of elements of `μ_n ⊆ K`.
2. For a general number field `K`, let `x ∈ Kˣ` be an `n`-th power in every completion. By step 1 it
   is an `n`-th power in `K(μ_n)`, and `TauCeti.exists_pow_eq_pow_of_isCyclotomicExtension` shows
   that `x ^ w` is an `n`-th power in `Kˣ`. The exponent `w` does not depend on `n`. It cannot be
   dropped: `16` is an eighth power in `ℚ_p` for every odd `p`.
3. Let `H` have finite index. Choose an open subgroup `U₀` that contains no root of unity of `K`
   except `1`, and `m ≥ 1` such that every `m`-th power of a unit lies in `H` and in `U₀`. The
   quotient of `(𝓞 K)ˣ` by the `w m`-th powers is finite. So finitely many places detect the units
   that are `w m`-th powers in every completion. Let `U` be the set of ideles in `U₀` that are
   `w m`-th powers at these places. If a unit `u` lies in `U`, then `u ^ w = e ^ (w m)` for a unit
   `e`. Hence `u / e ^ m` is a root of unity in `U₀`, so `u = e ^ m` lies in `H`.

## Main results

* `NumberField.mem_range_powMonoidHom_of_isPrimitiveRoot`: if `μ_n ⊆ K`, an element of `Kˣ` that is
  an `n`-th power in every completion at a finite place is an `n`-th power.
* `NumberField.pow_torsionOrder_mem_range_powMonoidHom`: if `x ∈ Kˣ` is an `n`-th power in every
  completion at a finite place, then `x ^ w` is an `n`-th power in `Kˣ`.
* `NumberField.Units.exists_isOpen_levelUnits_le`: Chevalley's theorem.

## References

* C. Chevalley, *Deux théorèmes d'arithmétique*, J. Math. Soc. Japan 3 (1951), 36–44.
* S. Patrikis, *Variations on a theorem of Tate*, Mem. Amer. Math. Soc. 258 (2019), Lemma 2.3.6.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields Topology
open scoped NumberField AdicCompletionExtension

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Local `n`-th powers are global if `μ_n ⊆ K`.** Let `K` be a number field that contains a
primitive `n`-th root of unity. If `x ∈ Kˣ` is an `n`-th power in `K_vˣ` for every finite place `v`,
then `x` is an `n`-th power in `Kˣ`. -/
theorem mem_range_powMonoidHom_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) {x : Kˣ}
    (hx : ∀ v : HeightOneSpectrum (𝓞 K),
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    x ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
  suffices h : ∀ m, m ∣ n → x ∈ (powMonoidHom m : Kˣ →* Kˣ).range from h n dvd_rfl
  intro m
  induction m using induction_on_primes with
  | zero => exact fun h ↦ absurd (zero_dvd_iff.1 h) (NeZero.ne n)
  | one => exact fun _ ↦ ⟨x, pow_one x⟩
  | prime_mul p m hp ih =>
    rintro ⟨k, hn⟩
    obtain ⟨y, hy⟩ := ih ⟨p * k, by rw [hn]; ring⟩
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact NeZero.ne n (by simp [hn]))
    by_contra hxp
    -- `y` is not a `p`-th power, so it is not a local `p`-th power at some place `v`
    have hyp : y ∉ (powMonoidHom p : Kˣ →* Kˣ).range := by
      rintro ⟨z, rfl⟩
      exact hxp ⟨z, by rw [← hy]; exact pow_mul z p m⟩
    obtain ⟨v, -, -, hv⟩ :=
      Chebotarev.exists_notMem_range_powMonoidHom_adicCompletion_of_notMem_range_powMonoidHom
        hp Set.finite_empty hyp
    obtain ⟨c, hc⟩ := hx v
    have hc' : (c : v.adicCompletion K) ^ n = algebraMap K _ (y : K) ^ m := by
      rw [← hy] at hc
      simpa using congrArg Units.val hc
    have hck : (c : v.adicCompletion K) ^ k ≠ 0 := pow_ne_zero _ c.ne_zero
    -- `y` differs from a local `p`-th power by an `m`-th root of unity
    have hη : (algebraMap K _ (y : K) / ((c : v.adicCompletion K) ^ k) ^ p) ^ m = 1 := by
      have h : (((c : v.adicCompletion K) ^ k) ^ p) ^ m = (c : v.adicCompletion K) ^ n := by
        rw [hn]
        ring
      rw [div_pow, ← hc', h, div_self (pow_ne_zero _ c.ne_zero)]
    -- which is a `p`-th power, because `K` contains the `p * m`-th roots of unity
    have hξ : IsPrimitiveRoot (algebraMap K (v.adicCompletion K) ζ ^ k) (p * m) :=
      (hζ.map_of_injective (algebraMap K (v.adicCompletion K)).injective).pow (NeZero.pos n)
        (by rw [hn, mul_comm])
    have : NeZero (p * m) := ⟨mul_ne_zero hp.ne_zero hm.ne'⟩
    obtain ⟨i, -, hi⟩ := hξ.eq_pow_of_pow_eq_one
      (ξ := algebraMap K _ (y : K) / ((c : v.adicCompletion K) ^ k) ^ p)
      (by rw [mul_comm p m, pow_mul, hη, one_pow])
    obtain ⟨j, rfl⟩ : p ∣ i := Nat.dvd_of_mul_dvd_mul_right hm
      (hξ.dvd_of_pow_eq_one _ (by rw [pow_mul, hi, hη]))
    have hξ0 := hξ.ne_zero (NeZero.ne (p * m))
    refine hv ⟨Units.mk0 _ hξ0 ^ j * c ^ k, Units.ext ?_⟩
    have h := (eq_div_iff (pow_ne_zero p hck)).1 hi
    simpa [mul_pow, ← pow_mul, mul_comm j p] using h

/-- **Everywhere local `n`-th powers of a number field.** Let `w` be the number of roots of unity
of `K`. If `x ∈ Kˣ` is an `n`-th power in `K_vˣ` for every finite place `v`, then `x ^ w` is an
`n`-th power in `Kˣ`. -/
theorem pow_torsionOrder_mem_range_powMonoidHom {n : ℕ} [NeZero n] {x : Kˣ}
    (hx : ∀ v : HeightOneSpectrum (𝓞 K),
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    x ^ NumberField.Units.torsionOrder K ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
  let L := CyclotomicField n K
  have : NumberField L := IsCyclotomicExtension.numberField {n} K L
  -- `x` is an `n`-th power in every completion of `L = K(μ_n)`, hence in `L`
  obtain ⟨y, hy⟩ := mem_range_powMonoidHom_of_isPrimitiveRoot
    (IsCyclotomicExtension.zeta_spec n K L) (x := Units.map (algebraMap K L).toMonoidHom x)
    fun w ↦ by
      let v : HeightOneSpectrum (𝓞 K) := w.under (𝓞 K)
      have : w.asIdeal.LiesOver v.asIdeal := Ideal.over_under w.asIdeal
      obtain ⟨c, hc⟩ := hx v
      have hc' : (c : v.adicCompletion K) ^ n = algebraMap K (v.adicCompletion K) (x : K) := by
        simpa using congrArg Units.val hc
      have h : algebraMap (v.adicCompletion K) (w.adicCompletion L) c ^ n =
          algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
        rw [← map_pow, hc', ← IsScalarTower.algebraMap_apply K (v.adicCompletion K),
          ← IsScalarTower.algebraMap_apply K L]
      exact ⟨Units.map (algebraMap (v.adicCompletion K) (w.adicCompletion L)).toMonoidHom c,
        Units.ext (by simpa using h)⟩
  obtain ⟨d, hd, ⟨ζ, hζ⟩, z, hz⟩ := TauCeti.exists_pow_eq_pow_of_isCyclotomicExtension
    (n := n) (L := L) (x := (x : K)) (y := (y : L)) (by simpa using congrArg Units.val hy)
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne n) hd⟩
  obtain ⟨k, hk⟩ := NumberField.Units.dvd_torsionOrder_of_isPrimitiveRoot hζ
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne n)] at hz
    exact pow_ne_zero d x.ne_zero hz.symm
  refine ⟨Units.mk0 z hz0 ^ k, Units.ext ?_⟩
  rw [powMonoidHom_apply, hk, pow_right_comm, pow_mul]
  simp [hz]

namespace Units

/-- An element of `Kˣ` is a unit of `𝓞 K` if a power of its principal finite idele with nonzero
exponent is integral at every finite place. -/
theorem exists_map_algebraMap_eq_of_unitEmbedding_pow_mem {x : Kˣ} {m : ℕ} (hm : m ≠ 0)
    (hx : unitEmbedding (𝓞 K) K x ^ m ∈ integralUnits (𝓞 K) K) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K) u = x := by
  rw [← map_pow, ← Subgroup.mem_comap, comap_unitEmbedding_integralUnits] at hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨e, he⟩ := (Set.mem_unit_empty_iff K).1 <| (Set.pow_mem_unit_iff _ K hm).1 <|
    (Set.mem_unit_empty_iff K).2 ⟨u, congrArg Units.val hu⟩
  exact ⟨e, Units.ext he⟩

/-- Some open subgroup of the finite ideles contains no root of unity of `K` except `1`. -/
private theorem exists_isOpen_forall_mem_torsion_eq_one :
    ∃ U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ, IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ∧
      ∀ u ∈ U.levelUnits, u ∈ torsion K → u = 1 := by
  let j : (𝓞 K)ˣ →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
    (unitEmbedding (𝓞 K) K).comp (Units.map (algebraMap (𝓞 K) K))
  have hj : Function.Injective j :=
    (Units.map_injective (algebraMap_injective (R := 𝓞 K) K (RingOfIntegers.not_isField K))).comp
      (Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K))
  let F : Set (FiniteAdeleRing (𝓞 K) K)ˣ := j '' {u | u ∈ torsion K ∧ u ≠ 1}
  have htorsion : (torsion K : Set (𝓞 K)ˣ).Finite :=
    Set.finite_coe_iff.1 (inferInstanceAs (Finite (torsion K)))
  have hsub : {u | u ∈ torsion K ∧ u ≠ 1} ⊆ (torsion K : Set (𝓞 K)ˣ) := fun u hu ↦ hu.1
  have hF : F.Finite := (htorsion.subset hsub).image j
  have hN : IdeleGroup.toFiniteIdele (𝓞 K) K ⁻¹' Fᶜ ∈ 𝓝 1 :=
    (hF.isClosed.isOpen_compl.preimage (IdeleGroup.continuous_toFiniteIdele (𝓞 K) K)).mem_nhds
      (by
        rintro ⟨u, ⟨-, hu⟩, h⟩
        exact hu (hj (by simpa using h)))
  obtain ⟨𝔪, h𝔪⟩ := exists_ideleCongruenceSubgroup_ofFiniteIdele_mem_of_mem_nhds hN
  refine ⟨(ideleCongruenceSubgroup 𝔪).comap (IdeleGroup.ofFiniteIdele (𝓞 K) K),
    (isOpen_ideleCongruenceSubgroup 𝔪).preimage (IdeleGroup.continuous_ofFiniteIdele (𝓞 K) K),
    fun u hu ht ↦ ?_⟩
  by_contra hne
  have h := h𝔪 (IdeleGroup.ofFiniteIdele (𝓞 K) K (j u)) ((Subgroup.mem_levelUnits _).1 hu)
  rw [Set.mem_preimage, IdeleGroup.toFiniteIdele_ofFiniteIdele,
    IdeleGroup.toFiniteIdele_ofFiniteIdele] at h
  exact h ⟨u, ⟨ht, hne⟩, rfl⟩

/-- For `M ≠ 0`, finitely many finite places detect whether a unit of `𝓞 K` is an `M`-th power in
every completion of `K` at a finite place. -/
private theorem exists_finite_forall_mem_range_powMonoidHom {M : ℕ} (hM : M ≠ 0) :
    ∃ W : Set (HeightOneSpectrum (𝓞 K)), W.Finite ∧ ∀ u : (𝓞 K)ˣ,
      unitEmbedding (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u) ∈ localPowerSubgroup K W M →
      ∀ v : HeightOneSpectrum (𝓞 K),
        Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom
          (Units.map (algebraMap (𝓞 K) K) u) ∈
            (powMonoidHom M : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range := by
  let P : Subgroup (𝓞 K)ˣ := (powMonoidHom M : (𝓞 K)ˣ →* (𝓞 K)ˣ).range
  have : P.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hM
  have : Finite ((𝓞 K)ˣ ⧸ P) := Subgroup.finite_quotient_of_finiteIndex
  -- being a local `M`-th power at `v` depends only on the class modulo `M`-th powers
  let loc (v : HeightOneSpectrum (𝓞 K)) : Subgroup (𝓞 K)ˣ :=
    (powMonoidHom M : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range.comap
      ((Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom).comp
        (Units.map (algebraMap (𝓞 K) K)))
  have hloc (v : HeightOneSpectrum (𝓞 K)) (u : (𝓞 K)ˣ) :
      (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ P).out ∈ loc v ↔ u ∈ loc v := by
    obtain ⟨⟨_, b, rfl⟩, hb⟩ := QuotientGroup.mk_out_eq_mul P u
    rw [hb]
    exact Subgroup.mul_mem_cancel_right _ ⟨_, (map_pow _ b M).symm⟩
  -- choose one place for each class that is not an `M`-th power everywhere locally
  let B := {q : (𝓞 K)ˣ ⧸ P // ∃ v, q.out ∉ loc v}
  choose v hv using fun q : B ↦ q.property
  refine ⟨Set.range v, Set.finite_range v, fun u hu v' ↦ ?_⟩
  by_contra h
  let q : B := ⟨QuotientGroup.mk u, v', mt (hloc v' u).1 h⟩
  refine hv q ((hloc (v q) u).2 ?_)
  have h' := mem_localPowerSubgroup_iff.1 hu (v q) ⟨q, rfl⟩
  rw [unitsProj_unitEmbedding] at h'
  exact h'

/-- **Chevalley's theorem on units.** Let `H` be a subgroup of finite index in the unit group of the
ring of integers of a number field `K`. Then there is an open subgroup `U` of the finite ideles such
that `H` contains every unit whose principal finite idele lies in `U`. -/
theorem exists_isOpen_levelUnits_le (H : Subgroup (𝓞 K)ˣ) [H.FiniteIndex] :
    ∃ U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ, IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ∧
      U.levelUnits ≤ H := by
  obtain ⟨U₀, hU₀, hU₀_torsion⟩ := exists_isOpen_forall_mem_torsion_eq_one (K := K)
  have : U₀.levelUnits.FiniteIndex := U₀.finiteIndex_levelUnits hU₀
  let m := H.index * U₀.levelUnits.index
  have hm : m ≠ 0 := mul_ne_zero Subgroup.FiniteIndex.index_ne_zero
    Subgroup.FiniteIndex.index_ne_zero
  have hM : torsionOrder K * m ≠ 0 := mul_ne_zero (torsionOrder_ne_zero K) hm
  have : NeZero (torsionOrder K * m) := ⟨hM⟩
  obtain ⟨W, hW, hW_loc⟩ := exists_finite_forall_mem_range_powMonoidHom (K := K) hM
  refine ⟨U₀ ⊓ localPowerSubgroup K W (torsionOrder K * m),
    hU₀.inter (isOpen_localPowerSubgroup hW hM), fun u hu ↦ ?_⟩
  obtain ⟨hu₀, huM⟩ := Subgroup.mem_inf.1 ((Subgroup.mem_levelUnits _).1 hu)
  -- `u ^ w = e ^ (w * m)` for a unit `e`, where `w` is the number of roots of unity
  obtain ⟨z, hz⟩ := pow_torsionOrder_mem_range_powMonoidHom (hW_loc u huM)
  rw [powMonoidHom_apply] at hz
  obtain ⟨e, rfl⟩ := exists_map_algebraMap_eq_of_unitEmbedding_pow_mem hM (x := z) (by
    rw [← map_pow, hz, ← map_pow, ← Subgroup.mem_comap, comap_unitEmbedding_integralUnits]
    exact ⟨_, rfl⟩)
  have he : (e ^ m) ^ torsionOrder K = u ^ torsionOrder K := by
    refine Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K) ?_
    rw [← pow_mul, mul_comm m, map_pow, map_pow]
    exact hz
  have he₀ : e ^ m ∈ U₀.levelUnits := by
    rw [pow_mul]
    exact Subgroup.pow_index_mem _ _
  -- so `u / e ^ m` is a root of unity in `U₀`
  have htors : u / e ^ m = 1 := hU₀_torsion _ (div_mem ((Subgroup.mem_levelUnits _).2 hu₀) he₀)
    ((CommGroup.mem_torsion _).2 (isOfFinOrder_iff_pow_eq_one.2
      ⟨torsionOrder K, torsionOrder_pos K, by rw [div_pow, he, div_self']⟩))
  rw [div_eq_one.1 htors, pow_mul']
  exact Subgroup.pow_index_mem H _

end Units

end NumberField
