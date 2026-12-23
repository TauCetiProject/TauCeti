/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.TotallyPositive
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.LocalUnits
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# Open subgroups of the finite ideles of a number field

Let `K` be a number field, `𝔸_{K,f}ˣ` its finite ideles, and `Kˣ ⊂ 𝔸_{K,f}ˣ` the principal finite
ideles. An open subgroup `H` of `𝔸_{K,f}ˣ` that contains the principal finite ideles of the totally
positive elements of `K` has finite index. Total positivity stands in for the archimedean
components, which the finite ideles do not see.

The proof climbs from `H` to `𝔸_{K,f}ˣ` in three steps of finite index. The first,
`H ≤ H · Kˣ`, has index at most that of the totally positive elements in `Kˣ`, which is finite
(`NumberField.finiteIndex_totallyPositiveUnits`, the sign group at the real places). The second,
`H · Kˣ ≤ H · Kˣ · 𝒪̂ˣ`, has index at most that of the open subgroup `H ∩ 𝒪̂ˣ` of the compact
group `𝒪̂ˣ` of everywhere-integral units. The last is above `Kˣ · 𝒪̂ˣ`, whose quotient is the
finite class group
(`IsDedekindDomain.FiniteAdeleRing.finiteIndex_integralUnits_sup_range_unitEmbedding`).

Together with the facts already in the library this gives the standard facts about open subgroups
of the finite ideles: the group `U^S` of finite ideles that are local units outside `S` is open
(`TauCeti.isOpen_sIntegralUnits`) and compact for `S = ∅` (`TauCeti.isCompact_integralUnits`),
and a character with open kernel is trivial on `𝒪_vˣ` for almost every `v`
(`IsDedekindDomain.FiniteAdeleRing.eventually_unitsOfAdicCompletion_mem_of_isOpen`).

## Main results

* `NumberField.finiteIndex_of_isOpen_of_totallyPositiveUnits_le`: an open subgroup of the finite
  ideles containing the totally positive principal finite ideles has finite index.
* `NumberField.exists_isTotallyPositive_unitsProj_mem`: totally positive weak approximation for
  finite ideles at finitely many finite places.
* `NumberField.eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer`: an open subgroup of the
  finite ideles containing the totally positive principal finite ideles and a local uniformizer at
  every place outside a finite set of places equals `⊤`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC), file `src/Lib/ClassField/Places/Ideles.lean`, `New.finiteIndex_idele_subgroup_of_isOpen`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- **Open subgroups of the finite ideles containing the totally positive principal ideles have
finite index.** If `H` is an open subgroup of `𝔸_{K,f}ˣ` and the principal finite idele of every
totally positive `x ∈ Kˣ` lies in `H`, then `H` has finite index. -/
theorem finiteIndex_of_isOpen_of_totallyPositiveUnits_le
    {H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ} (hH : IsOpen (H : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hpos : totallyPositiveUnits ≤ H.comap (unitEmbedding (𝓞 K) K)) : H.FiniteIndex := by
  set P := (unitEmbedding (𝓞 K) K).range
  set U := integralUnits (𝓞 K) K
  -- `[H ⊔ P : H] = [P : H ⊓ P]`, the index of the preimage of `H` in `Kˣ`.
  have h₁ : H.relIndex (H ⊔ P) ≠ 0 := by
    rw [Subgroup.relIndex_sup_left, ← Subgroup.index_comap]
    exact (Subgroup.finiteIndex_of_le hpos).index_ne_zero
  -- `[H ⊔ P ⊔ U : H ⊔ P] = [U : (H ⊔ P) ⊓ U]`, finite as `U` is compact and `H ⊔ P` open.
  have h₂ : (H ⊔ P).relIndex (H ⊔ P ⊔ U) ≠ 0 := by
    rw [Subgroup.relIndex_sup_left]
    exact Subgroup.relIndex_ne_zero_of_isOpen_of_isCompact
      (Subgroup.isOpen_mono le_sup_left hH) (TauCeti.isCompact_integralUnits (𝓞 K) K)
  -- `H ⊔ P ⊔ U` contains `U ⊔ P`, the kernel of the map to the finite class group.
  have h₃ : (H ⊔ P ⊔ U).FiniteIndex :=
    have := finiteIndex_integralUnits_sup_range_unitEmbedding (𝓞 K) K
    Subgroup.finiteIndex_of_le (sup_le le_sup_right (le_sup_right.trans le_sup_left))
  rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index (le_sup_left : H ≤ H ⊔ P),
    ← Subgroup.relIndex_mul_index (le_sup_left : H ⊔ P ≤ H ⊔ P ⊔ U)]
  exact mul_ne_zero h₁ (mul_ne_zero h₂ h₃.index_ne_zero)

/-- **Totally positive weak approximation for finite ideles.** Given a finite set `T` of finite
places, open neighbourhoods `U v` of `1` in `K_vˣ` for `v ∈ T`, and any `a ∈ 𝔸_{K,f}^×`, there is a
totally positive `γ ∈ Kˣ` such that `(γ⁻¹ * a)_v ∈ U v` for every `v ∈ T`. -/
theorem exists_isTotallyPositive_unitsProj_mem
    (T : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ)
    (hU_open : ∀ v ∈ T, IsOpen (U v)) (hU_one : ∀ v ∈ T, (1 : (v.adicCompletion K)ˣ) ∈ U v)
    (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ∃ γ : Kˣ, IsTotallyPositive (γ : K) ∧
      ∀ v ∈ T, unitsProj K v ((unitEmbedding (𝓞 K) K γ)⁻¹ * a) ∈ U v := by
  classical
  by_cases hT : T.Nonempty
  · let W : ∀ v : T, Set (v.val.adicCompletion K) := fun v ↦
      Units.val '' ((fun u : (v.val.adicCompletion K)ˣ ↦ unitsProj K v.val a * u⁻¹) '' U v.val)
    have hW_open (v : T) : IsOpen (W v) := by
      have hhomeo : IsOpenMap (fun u : (v.val.adicCompletion K)ˣ ↦ unitsProj K v.val a * u⁻¹) :=
        (Homeomorph.mulLeft (unitsProj K v.val a)).isOpenMap.comp (Homeomorph.inv _).isOpenMap
      exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (hhomeo _ (hU_open v.val v.property))
    have hW_mem (v : T) : (unitsProj K v.val a : v.val.adicCompletion K) ∈ W v :=
      ⟨unitsProj K v.val a, ⟨1, hU_one v.val v.property, by simp⟩, rfl⟩
    let Sreal : Finset {w : InfinitePlace K // w.IsReal} := Finset.univ
    let Vopen : Set ((∀ v : T, v.val.adicCompletion K) × (∀ _ : Sreal, ℝ)) :=
      (Set.univ.pi W) ×ˢ (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ))
    have hV_open : IsOpen Vopen :=
      (isOpen_set_pi Set.finite_univ fun v _ ↦ hW_open v).prod
        (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi)
    have hV_ne : Vopen.Nonempty :=
      ⟨⟨fun v ↦ (unitsProj K v.val a : v.val.adicCompletion K), fun _ ↦ 1⟩,
        fun v _ ↦ hW_mem v, fun _ _ ↦ zero_lt_one⟩
    obtain ⟨x, hxW, hxR⟩ :=
      (denseRange_algebraMap_embedding_of_isReal T Sreal).exists_mem_open hV_open hV_ne
    obtain ⟨v₀, hv₀⟩ := hT
    obtain ⟨u₀, -, hu₀⟩ := hxW ⟨v₀, hv₀⟩ trivial
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hu₀
      exact u₀.ne_zero hu₀
    refine ⟨Units.mk0 x hx0, isTotallyPositive_iff.mpr fun w hw ↦ ?_, fun v hv ↦ ?_⟩
    · exact hxR ⟨⟨w, hw⟩, Finset.mem_univ _⟩ trivial
    · obtain ⟨u, ⟨w, hwU, rfl⟩, hu⟩ := hxW ⟨v, hv⟩ trivial
      have hproj : unitsProj K v (unitEmbedding (𝓞 K) K (Units.mk0 x hx0)) =
          unitsProj K v a * w⁻¹ := by
        apply Units.ext
        rw [unitsProj_unitEmbedding, Units.coe_map, Units.val_mk0]
        exact hu.symm
      rw [map_mul, map_inv, hproj]
      simpa [mul_inv_rev, mul_assoc] using hwU
  · exact ⟨1, isTotallyPositive_one, fun v hv ↦ (hT ⟨v, hv⟩).elim⟩

/-- **Generation of finite ideles modulo an open subgroup and totally positive principal ideles.**
Let `H` be an open subgroup of `𝔸_{K,f}^×` containing the principal finite ideles of all totally
positive elements of `Kˣ`, and let `S` be a finite set of finite places of `K`. If for every
`v ∉ S` there is a uniformizer `π` of `K_v` with `unitsOfAdicCompletion K v π ∈ H`, then
`H = ⊤`. -/
theorem eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer
    {H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hH : IsOpen (H : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hpos : totallyPositiveUnits ≤ H.comap (unitEmbedding (𝓞 K) K))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hπ : ∀ v ∉ S, ∃ π : (v.adicCompletion K)ˣ,
      TauCeti.IsUniformizer (v.adicCompletion K) π ∧ unitsOfAdicCompletion K v π ∈ H) :
    H = ⊤ := by
  classical
  obtain ⟨I, t, ht, hIH⟩ := exists_finset_forall_unitsProj_mem_imp_mem_of_isOpen hH
  let T : Finset (HeightOneSpectrum (𝓞 K)) := S ∪ I
  let U : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ := fun v ↦
    {u | Valued.v (u : v.adicCompletion K) = 1} ∩ (if v ∈ I then t v else Set.univ)
  have hU_open (v : HeightOneSpectrum (𝓞 K)) (_ : v ∈ T) : IsOpen (U v) := by
    have hval : IsOpen {x : v.adicCompletion K | Valued.v x = 1} := by
      simpa only [Valuation.restrict_eq_one_iff] using
        Valued.isOpen_sphere (v.adicCompletion K) (r := 1) one_ne_zero
    refine (hval.preimage Units.continuous_val).inter ?_
    split_ifs with hv <;> [exact (ht v hv).1; exact isOpen_univ]
  have hU_one (v : HeightOneSpectrum (𝓞 K)) (_ : v ∈ T) : (1 : (v.adicCompletion K)ˣ) ∈ U v :=
    ⟨by simp, by split_ifs with hv <;> [exact (ht v hv).2; trivial]⟩
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨γ, hγ_pos, hγ_U⟩ := exists_isTotallyPositive_unitsProj_mem T U hU_open hU_one a
  set b : (FiniteAdeleRing (𝓞 K) K)ˣ := (unitEmbedding (𝓞 K) K γ)⁻¹ * a
  have hfinR := Filter.eventually_cofinite.mp (eventually_valued_coe_units_apply_eq_one b)
  let R : Finset (HeightOneSpectrum (𝓞 K)) := hfinR.toFinset
  have hR_disj : ∀ v ∈ R, v ∉ T := fun v hv hvT ↦
    (hfinR.mem_toFinset.mp hv) ((coe_unitsProj_apply v b).symm ▸ Set.mem_ofPred.mp (hγ_U v hvT).1)
  let p : (FiniteAdeleRing (𝓞 K) K)ˣ := ∏ v ∈ R, unitsOfAdicCompletion K v (unitsProj K v b)
  set b₀ : (FiniteAdeleRing (𝓞 K) K)ˣ := p⁻¹ * b
  have hb₀_int : b₀ ∈ integralUnits (𝓞 K) K :=
    prod_unitsOfAdicCompletion_inv_mul_mem_integralUnits <|
      mem_sIntegralUnits_iff.mpr fun w hw ↦ not_not.mp fun hne ↦ hw (hfinR.mem_toFinset.mpr hne)
  have hb₀_H : b₀ ∈ H := hIH b₀ hb₀_int fun v hv ↦ by
    have hvR : v ∉ R := fun h ↦ hR_disj v h (Finset.mem_union_right S hv)
    rw [map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion,
      ite_eq_right_iff.mpr fun h ↦ (hvR h).elim, inv_one, one_mul]
    simpa only [hv, ite_true] using (hγ_U v (Finset.mem_union_right S hv)).2
  have hp_H : p ∈ H := Subgroup.prod_mem H fun v hv ↦ by
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    obtain ⟨π₀, hπ₀, hπ₀_H⟩ := hπ v fun hvS ↦ hR_disj v hv (Finset.mem_union_left I hvS)
    have hπ₀_val := (isUniformizer_iff_valued_eq_exp_neg_one v).mp hπ₀
    set x := unitsProj K v b
    let n : ℤ := -WithZero.log (Valued.v (x : v.adicCompletion K))
    have hu_val : Valued.v ((x * π₀⁻¹ ^ n : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
      have hx_val : Valued.v (x : v.adicCompletion K) = WithZero.exp (-n) := by
        simp [n, WithZero.exp_log (Valued.v.zero_iff.not.mpr x.ne_zero)]
      simp [hx_val, hπ₀_val, map_zpow₀, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    have hu_H : unitsOfAdicCompletion K v (x * π₀⁻¹ ^ n) ∈ H :=
      hIH _ (unitsOfAdicCompletion_mem_integralUnits_iff.mpr hu_val) fun w hw ↦ by
        rw [unitsProj_unitsOfAdicCompletion_of_ne
          (ne_of_mem_of_not_mem hw fun hvI ↦ hR_disj v hv (Finset.mem_union_right S hvI))]
        exact (ht w hw).2
    simpa [mul_assoc] using H.mul_mem hu_H (H.zpow_mem hπ₀_H n)
  have ha_eq : a = unitEmbedding (𝓞 K) K γ * (p * b₀) := by simp [b₀, b]
  exact ha_eq ▸ H.mul_mem (hpos (mem_totallyPositiveUnits.mpr hγ_pos)) (H.mul_mem hp_H hb₀_H)

end NumberField
