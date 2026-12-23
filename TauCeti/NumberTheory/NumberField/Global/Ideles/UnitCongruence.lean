/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import TauCeti.NumberTheory.NumberField.Global.Ideles.LocalPowers
import TauCeti.NumberTheory.NumberField.Global.Ideles.Ray.OpenSubgroup
import TauCeti.NumberTheory.NumberField.LocalGlobal.Powers
import TauCeti.RingTheory.DedekindDomain.SInteger.Power

/-!
# Chevalley's theorem on congruence subgroups of units

Let `K` be a number field with `w` roots of unity. Every subgroup of finite index in the unit group
`(𝓞 K)ˣ` contains the units that satisfy a suitable congruence condition, that is, the units whose
finite principal idele lies in a suitable open subgroup of the finite ideles
(`NumberField.Units.exists_isOpen_levelUnits_le`). This theorem gives the unit relations that are
needed to extend characters of idelic roots of unity to finite-order Hecke characters.

## Proof

1. Let `x ∈ Kˣ` be an `n`-th power in every completion at a finite place. Then `x ^ w` is an `n`-th
   power in `Kˣ` (`NumberField.pow_torsionOrder_mem_range_powMonoidHom`). The exponent `w` does not
   depend on `n`.
2. Let `H` have finite index. Choose an open subgroup `U₀` that contains no root of unity of `K`
   except `1`, and `m ≥ 1` such that every `m`-th power of a unit lies in `H` and in `U₀`. The
   quotient of `(𝓞 K)ˣ` by the `w m`-th powers is finite. So finitely many places detect the units
   that are `w m`-th powers in every completion. Let `U` be the set of ideles in `U₀` that are
   `w m`-th powers at these places. If a unit `u` lies in `U`, then `u ^ w = e ^ (w m)` for a unit
   `e`. Hence `u / e ^ m` is a root of unity in `U₀`, so `u = e ^ m` lies in `H`.

## Main results

* `NumberField.Units.exists_map_algebraMap_eq_of_unitEmbedding_pow_mem`: an element of `Kˣ` is a
  unit of `𝓞 K` if a power of its principal finite idele is integral.
* `NumberField.Units.exists_isOpen_levelUnits_le`: Chevalley's theorem.

## References

* C. Chevalley, *Deux théorèmes d'arithmétique*, J. Math. Soc. Japan 3 (1951), 36–44.
* S. Patrikis, *Variations on a theorem of Tate*, Mem. Amer. Math. Soc. 258 (2019), Lemma 2.3.6.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti.GlobalNumberFields Topology
open scoped NumberField

namespace NumberField

namespace Units

variable {K : Type*} [Field K] [NumberField K]

/-- An element of `Kˣ` is a unit of `𝓞 K` if a power of its principal finite idele with nonzero
exponent is integral at every finite place. -/
theorem exists_map_algebraMap_eq_of_unitEmbedding_pow_mem {x : Kˣ} {m : ℕ} (hm : m ≠ 0)
    (hx : unitEmbedding (𝓞 K) K x ^ m ∈ integralUnits (𝓞 K) K) :
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K) u = x := by
  rw [← map_pow, ← Subgroup.mem_comap, comap_unitEmbedding_integralUnits] at hx
  obtain ⟨u, hu⟩ := hx
  obtain ⟨e, he⟩ := (Set.mem_unit_empty_iff K).1 <| (Set.pow_mem_unit_iff _ K hm).1 <|
    (Set.mem_unit_empty_iff K).2 ⟨u, by simpa using congrArg Units.val hu⟩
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
  obtain ⟨z, hz⟩ := pow_torsionOrder_mem_range_powMonoidHom Set.finite_empty
    fun v _ ↦ hW_loc u huM v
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
