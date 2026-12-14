/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteExistence
import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteOpenSubgroup
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.UnitFiltration

/-!
# Continuous existence theorem on the finite ideles

For a number field `K` and a continuous homomorphism `θ : 𝔸_{K,f}^× →* C` into a `T₁` space `C`
with a group structure that vanishes on the principal finite ideles `K^×`, there exists a unique
continuous homomorphism `μ : G_K^ab →* C` such that `μ ∘ Art_K = θ`
(`TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`).

This lifts the open-kernel existence theorem
(`TauCeti.ClassFieldTheory.exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker`) from discrete
targets to arbitrary `T₁` targets, and requires neither `[IsTopologicalGroup C]` nor that `K` be
totally complex.

## Proof

1. **Open-subgroup basis at `1` in `𝔸_{K,f}^×`**: the everywhere-integral units `Ô^×` form an open
   subgroup carrying the product topology (`isEmbedding_coe_sIntegralUnits`), and each local unit
   group `K_v^×` has the unit filtration as a neighbourhood basis of `1`
   (`hasBasis_nhds_one_unitFiltration`), so every neighbourhood of `1` in `𝔸_{K,f}^×` contains a
   finite intersection of open subgroups `unitFiltrationBox K v n`.
2. **Kernel containment** (`ker_finiteIdeleArtinMap_le_closure_range_unitEmbedding`): for any open
   subgroup `U` of `𝔸_{K,f}^×`, applying `exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker` to the
   quotient by `K^× · U` places `ker Art_K` inside `K^× · U`. Varying `U` over the open-subgroup
   basis yields `ker Art_K ⊆ closure K^×`. Since `C` is `T₁`, `ker θ = θ⁻¹({1})` is closed and
   contains `K^×`, hence contains `ker Art_K`.
3. **Compact slice and continuity**: `Ô^× · K_+^×` has finite index in `𝔸_{K,f}^×`
   (`NumberField.finiteIndex_of_isOpen_of_totallyPositiveUnits_le`) and `Art_K` kills `K_+^×`
   (`finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive`), so `Art_K` takes a finite union `S`
   of translates of the compact subgroup `Ô^×` onto `range Art_K`. Since `range Art_K` is dense
   (`ClassFormation.denseRange_absoluteArtinMap`, `range_finiteIdeleArtinMap`) and `G_K^ab` is
   Hausdorff, `Art_K` maps the compact space `S` continuously onto `G_K^ab`. A continuous
   surjection from a compact space to a Hausdorff space is a closed map, hence a quotient map,
   which transfers continuity of `θ` on `S` to the unique factor `μ` on `G_K^ab`.

## Main results

* `TauCeti.ClassFieldTheory.ker_finiteIdeleArtinMap_le_closure_range_unitEmbedding`:
  the kernel of `finiteIdeleArtinMap K` lies in the closure of the principal finite ideles.
* `TauCeti.ClassFieldTheory.existsUnique_continuous_comp_finiteIdeleArtinMap_eq`:
  every continuous homomorphism `θ : 𝔸_{K,f}^× →* C` into a `T₁` space with group structure,
  trivial on `K^×`, factors uniquely through `finiteIdeleArtinMap K` via a continuous homomorphism
  `μ : G_K^ab →* C`.

## Provenance

Follows `New.exists_comp_artinMap` in `src/Lib/ClassField/Global/ExistenceTheorem.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026
Anthropic, PBC), advancing `ShortGRH/IdelicReciprocityCountsAndCyclotomicClassGroups/README.md`
§2.3 (c), generalized to arbitrary number fields `K` (dropping the totally-complex assumption) and
to arbitrary `[Group C] [TopologicalSpace C] [T1Space C]` (dropping `[IsTopologicalGroup C]`),
proved directly on Tau Ceti's global class formation and open-kernel existence theorem.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public noncomputable section

open Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Topology
open scoped RestrictedProduct

namespace TauCeti.ClassFieldTheory

variable {K : Type} [Field K] [NumberField K]

/-- Every neighbourhood of `1` in the finite ideles of a number field contains an open subgroup. -/
private theorem exists_isOpen_subgroup_subset_nhds_one
    {W : Set (FiniteAdeleRing (𝓞 K) K)ˣ} (hW : W ∈ 𝓝 (1 : (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    ∃ U : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ,
      IsOpen (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ∧ (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ⊆ W := by
  classical
  let e := isEmbedding_coe_sIntegralUnits (R := 𝓞 K) (K := K) Set.finite_empty
  have hW_sub : ((↑) : sIntegralUnits (𝓞 K) K ∅ → (FiniteAdeleRing (𝓞 K) K)ˣ) ⁻¹' W ∈
      𝓝 (1 : sIntegralUnits (𝓞 K) K ∅) :=
    continuous_subtypeVal.continuousAt.preimage_mem_nhds hW
  rw [e.isInducing.nhds_eq_comap, Filter.mem_comap] at hW_sub
  obtain ⟨t, ht, hts⟩ := hW_sub
  have he1 : ⇑(unitsContinuousMulEquiv (𝓞 K) K (1 : sIntegralUnits (𝓞 K) K ∅)) = 1 := by
    ext v
    simp only [OneMemClass.coe_one, map_one, RestrictedProduct.one_apply, Pi.one_apply]
  rw [he1, nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, s, hs, hst⟩ := ht
  have hU_local (v : HeightOneSpectrum (𝓞 K)) :
      ∃ n : ℕ, (unitFiltration (v.adicCompletion K) n : Set (v.adicCompletion K)ˣ) ⊆ s v := by
    obtain ⟨n, -, hn⟩ := (hasBasis_nhds_one_unitFiltration (K := v.adicCompletion K)).mem_iff.mp
      (hs v)
    exact ⟨n, hn⟩
  choose n hn using hU_local
  refine ⟨integralUnits (𝓞 K) K ⊓ ⨅ v ∈ hI.toFinset, unitFiltrationBox K v (n v), ?_, ?_⟩
  · have hfin : IsOpen ((⨅ v ∈ hI.toFinset, unitFiltrationBox K v (n v) :
        Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ) : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
      simp only [Subgroup.coe_iInf]
      exact isOpen_biInter_finset fun v _ ↦ isOpen_unitFiltrationBox v (n v)
    exact (TauCeti.isOpen_integralUnits (𝓞 K) K).inter hfin
  · intro x hx
    have hx_int : x ∈ sIntegralUnits (𝓞 K) K ∅ := by
      rw [sIntegralUnits_empty]
      exact hx.1
    exact hts (a := ⟨x, hx_int⟩) (hst fun v hv ↦ by
      have hxv : x ∈ unitFiltrationBox K v (n v) := by
        have hmem : x ∈ ⨅ w ∈ hI.toFinset, unitFiltrationBox K w (n w) := hx.2
        rw [Subgroup.mem_iInf] at hmem
        have hmem' := hmem v
        rw [Subgroup.mem_iInf] at hmem'
        exact hmem' (hI.mem_toFinset.mpr hv)
      exact hn v (mem_unitFiltrationBox_iff.mp hxv).1)

/-- **Kernel of the finite-idele Artin map.** Every finite idele killed by `finiteIdeleArtinMap K`
lies in the closure of the principal finite ideles `K^×`. -/
theorem ker_finiteIdeleArtinMap_le_closure_range_unitEmbedding :
    ((finiteIdeleArtinMap K).ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) ⊆
      closure ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range :
        Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
  intro a ha
  rw [mem_closure_iff_nhds]
  intro W hW
  have hW1 : (a * ·) ⁻¹' W ∈ 𝓝 (1 : (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    have hcont : Tendsto (fun u : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ a * u) (𝓝 1) (𝓝 a) := by
      simpa only [mul_one] using ((continuous_const_mul a).continuousAt (x := 1)).tendsto
    exact hcont hW
  obtain ⟨U, hU_open, hU_sub⟩ := exists_isOpen_subgroup_subset_nhds_one hW1
  set P := (FiniteAdeleRing.unitEmbedding (𝓞 K) K).range
  set H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ := P ⊔ U
  have hH_open : IsOpen (H : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Subgroup.isOpen_mono le_sup_right hU_open
  let q := QuotientGroup.mk' H
  have hq_ker : IsOpen (q.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    rw [QuotientGroup.ker_mk']
    exact hH_open
  have hq_triv (x : Kˣ) : q (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left ⟨x, rfl⟩)
  obtain ⟨μ, -, hμ⟩ := exists_comp_finiteIdeleArtinMap_eq_of_isOpen_ker q hq_triv hq_ker
  have haH : a ∈ H := by
    rw [← QuotientGroup.eq_one_iff]
    change q a = 1
    rw [← hμ, MonoidHom.comp_apply, SetLike.mem_coe.mp ha, map_one]
  obtain ⟨p, hp, u, hu, hpu⟩ := Subgroup.mem_sup.mp haH
  refine ⟨p, ?_, hp⟩
  have hpu_inv : p = a * u⁻¹ := eq_mul_inv_of_mul_eq hpu
  rw [hpu_inv]
  exact hU_sub (U.inv_mem hu)

/-- The finite-idele Artin map has dense image in `G_K^ab`. -/
private theorem denseRange_finiteIdeleArtinMap : DenseRange (finiteIdeleArtinMap K) := by
  have h1 : DenseRange (fun c : IdeleClassGroup (𝓞 K) K ↦
      (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))) := by
    have hsurj : Function.Surjective (fun c : IdeleClassGroup (𝓞 K) K ↦
        globalGroundEquiv K (.ofMul c)) :=
      (globalGroundEquiv K).surjective.comp Additive.ofMul.surjective
    have hcomp : (fun c : IdeleClassGroup (𝓞 K) K ↦
        (globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))) =
        (globalClassFormation K).absoluteArtinMap ∘ (fun c ↦ globalGroundEquiv K (.ofMul c)) := rfl
    rw [DenseRange, hcomp, Set.range_comp, hsurj.range_eq, Set.image_univ]
    exact (globalClassFormation K).denseRange_absoluteArtinMap
  have hdense_abs : DenseRange (absoluteGlobalArtinMap K) := by
    have h2 : DenseRange (fun c : IdeleClassGroup (𝓞 K) K ↦
        (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
          ((globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))).toMul) := by
      let φ := (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
      exact φ.surjective.denseRange.comp h1 φ.continuous
    have hfun : (fun c : IdeleClassGroup (𝓞 K) K ↦
        (absoluteGaloisGroupRestrictEquiv K).symm.topologicalAbelianizationCongr
          ((globalClassFormation K).absoluteArtinMap (globalGroundEquiv K (.ofMul c))).toMul) =
        absoluteGlobalArtinMap K :=
      funext fun c ↦ (absoluteGlobalArtinMap_apply K c).symm
    rwa [hfun] at h2
  have hrange : Set.range (finiteIdeleArtinMap K) = Set.range (absoluteGlobalArtinMap K) :=
    Set.ext fun g ↦ by
      simpa only [Set.mem_range, ← MonoidHom.mem_range] using
        SetLike.ext_iff.mp (range_finiteIdeleArtinMap K) g
  simpa only [DenseRange, hrange] using hdense_abs

/-- There is a compact subset `S ⊆ 𝔸_{K,f}^×` that `finiteIdeleArtinMap K` maps onto `G_K^ab`. -/
private theorem exists_isCompact_surjOn_finiteIdeleArtinMap :
    ∃ S : Set (FiniteAdeleRing (𝓞 K) K)ˣ,
      IsCompact S ∧ Set.SurjOn (finiteIdeleArtinMap K) S Set.univ := by
  set U := integralUnits (𝓞 K) K
  set Ppos := totallyPositiveUnits.map (FiniteAdeleRing.unitEmbedding (𝓞 K) K)
  set H₀ : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ := U ⊔ Ppos
  have hH₀_open : IsOpen (H₀ : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :=
    Subgroup.isOpen_mono le_sup_left (TauCeti.isOpen_integralUnits (𝓞 K) K)
  have hH₀_fin : H₀.FiniteIndex :=
    finiteIndex_of_isOpen_of_totallyPositiveUnits_le hH₀_open fun x hx ↦
      Subgroup.mem_sup_right ⟨x, hx, rfl⟩
  have : Finite ((FiniteAdeleRing (𝓞 K) K)ˣ ⧸ H₀) := Subgroup.finite_quotient_of_finiteIndex
  let S : Set (FiniteAdeleRing (𝓞 K) K)ˣ :=
    ⋃ q : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ H₀, (q.out * ·) '' (U : Set (FiniteAdeleRing (𝓞 K) K)ˣ)
  have hS_compact : IsCompact S :=
    isCompact_iUnion fun q ↦
      (TauCeti.isCompact_integralUnits (𝓞 K) K).image (continuous_const_mul q.out)
  have hS_range : finiteIdeleArtinMap K '' S = Set.range (finiteIdeleArtinMap K) := by
    refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
    rintro _ ⟨a, rfl⟩
    let q : (FiniteAdeleRing (𝓞 K) K)ˣ ⧸ H₀ := a
    have hq : q.out⁻¹ * a ∈ H₀ := (QuotientGroup.eq).mp (QuotientGroup.out_eq' q)
    obtain ⟨u, hu, p, hp, hup⟩ := Subgroup.mem_sup.mp hq
    obtain ⟨x, hx_pos, rfl⟩ := hp
    have ha_eq : a = q.out * u * FiniteAdeleRing.unitEmbedding (𝓞 K) K x := by
      rw [mul_assoc, hup, mul_inv_cancel_left]
    refine ⟨q.out * u, Set.mem_iUnion.mpr ⟨q, u, hu, rfl⟩, ?_⟩
    rw [ha_eq, map_mul (finiteIdeleArtinMap K) (q.out * u),
      finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive (mem_totallyPositiveUnits.mp hx_pos),
      mul_one]
  have hclosed : IsClosed (finiteIdeleArtinMap K '' S) :=
    (hS_compact.image (continuous_finiteIdeleArtinMap K)).isClosed
  have huniv : finiteIdeleArtinMap K '' S = Set.univ := by
    rw [← hclosed.closure_eq, hS_range, denseRange_finiteIdeleArtinMap.closure_eq]
  exact ⟨S, hS_compact, huniv.ge⟩

/-- **Continuous existence theorem on the finite ideles.** For any number field `K`, any group `C`
equipped with a `T₁` topology, and any continuous homomorphism `θ : 𝔸_{K,f}^× →* C` trivial on
`K^×`, there exists a unique continuous homomorphism `μ : G_K^ab →* C` satisfying
`μ ∘ Art_K = θ`. -/
theorem existsUnique_continuous_comp_finiteIdeleArtinMap_eq
    {C : Type*} [Group C] [TopologicalSpace C] [T1Space C]
    (θ : (FiniteAdeleRing (𝓞 K) K)ˣ →* C) (hθ_cont : Continuous θ)
    (hθ : ∀ x : Kˣ, θ (FiniteAdeleRing.unitEmbedding (𝓞 K) K x) = 1) :
    ∃! μ : Field.absoluteGaloisGroupAbelianization K →* C,
      Continuous μ ∧ μ.comp (finiteIdeleArtinMap K) = θ := by
  obtain ⟨S, hS_compact, hS_surj⟩ := exists_isCompact_surjOn_finiteIdeleArtinMap (K := K)
  have hsurj : Function.Surjective (finiteIdeleArtinMap K) := fun g ↦ by
    obtain ⟨a, -, ha⟩ := hS_surj (Set.mem_univ g)
    exact ⟨a, ha⟩
  have hker_closed : IsClosed (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    change IsClosed (θ ⁻¹' {1})
    exact isClosed_singleton.preimage hθ_cont
  have hker : (finiteIdeleArtinMap K).ker ≤ θ.ker := by
    intro a ha
    have hP : ((FiniteAdeleRing.unitEmbedding (𝓞 K) K).range :
        Set (FiniteAdeleRing (𝓞 K) K)ˣ) ⊆ (θ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
      rintro _ ⟨x, rfl⟩
      exact hθ x
    exact closure_minimal hP hker_closed (ker_finiteIdeleArtinMap_le_closure_range_unitEmbedding ha)
  let μ : Field.absoluteGaloisGroupAbelianization K →* C :=
    (finiteIdeleArtinMap K).liftOfSurjective hsurj ⟨θ, hker⟩
  have hμ_comp : μ.comp (finiteIdeleArtinMap K) = θ :=
    MonoidHom.liftOfRightInverse_comp _ _ _ _
  have hμ_cont : Continuous μ := by
    have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
    let f : S → Field.absoluteGaloisGroupAbelianization K := fun x ↦ finiteIdeleArtinMap K x.val
    have hf_cont : Continuous f := (continuous_finiteIdeleArtinMap K).comp continuous_subtypeVal
    have hf_surj : Function.Surjective f := fun g ↦ by
      obtain ⟨a, haS, hag⟩ := hS_surj (Set.mem_univ g)
      exact ⟨⟨a, haS⟩, hag⟩
    have hf_quot : Topology.IsQuotientMap f := hf_cont.isClosedMap.isQuotientMap hf_cont hf_surj
    rw [hf_quot.continuous_iff]
    have hcomp : μ ∘ f = θ ∘ Subtype.val := funext fun x ↦ by
      simpa only [Function.comp_apply, MonoidHom.comp_apply, f] using
        DFunLike.congr_fun hμ_comp x.val
    rw [hcomp]
    exact hθ_cont.comp continuous_subtypeVal
  refine ⟨μ, ⟨hμ_cont, hμ_comp⟩, fun μ' ⟨_, hμ'⟩ ↦ ?_⟩
  refine MonoidHom.ext fun g ↦ ?_
  obtain ⟨a, rfl⟩ := hsurj g
  exact (DFunLike.congr_fun hμ' a).trans (DFunLike.congr_fun hμ_comp a).symm

end TauCeti.ClassFieldTheory
