/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.KrullTopology
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteArtinMap
public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.GaloisAction
import TauCeti.FieldTheory.Galois.Abelian.Equiv
import TauCeti.NumberTheory.Chebotarev.RamifiedPrimes
import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.FiniteLocal
import TauCeti.NumberTheory.ClassFieldTheory.Global.LocalArtin.Frobenius
import TauCeti.NumberTheory.NumberField.AlgEquiv
import TauCeti.NumberTheory.NumberField.Frobenius
import TauCeti.NumberTheory.NumberField.Global.Approximation.Weak
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology
import TauCeti.Topology.Algebra.IsOpenUnits

/-!
# Conjugation equivariance of the global Artin map on finite ideles

Let `K` be a number field, `σ : K ≃+* K` a ring automorphism of `K`, and
`ρ : AlgebraicClosure K ≃+* AlgebraicClosure K` a ring automorphism extending `σ`. Conjugation
`g ↦ ρ ∘ g ∘ ρ⁻¹` (`RingEquiv.algAutCongr σ ρ hρ`) is a continuous group automorphism of
`Field.absoluteGaloisGroup K` (`RingEquiv.algAutCongrContinuous σ ρ hρ`), hence induces a
continuous automorphism `(RingEquiv.algAutCongrContinuous σ ρ hρ).topologicalAbelianizationCongr`
of `G_K^ab = Field.absoluteGaloisGroupAbelianization K`. Meanwhile `σ` transports the finite adeles
via `TauCeti.GlobalNumberFields.finiteAdeleEquiv K K σ`, acting on the finite ideles by `Units.map`.

This file proves that the global Artin map on finite ideles `Art_K = finiteIdeleArtinMap K` is
equivariant for these two actions (`finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv`):

```text
Art_K(σ(a)) = (Art_K(a))^ρ   for every finite idele a ∈ 𝔸_{K,f}^×.
```

In particular, for a CM field `E` and any ring automorphism `c` of `AlgebraicClosure E` extending
`complexConj E`, `Art_E(star a) = (Art_E(a))^c` (`finiteIdeleArtinMap_star`), so if `g ∈ G_E`
represents `Art_E(a)`, then `g^c` represents `Art_E(star a)` (`finiteIdeleArtinMap_star_of_mk_eq`).

## Proof

1. **Generation of finite ideles** (`eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer`):
   an open subgroup `H ≤ 𝔸_{K,f}^×` that contains the principal finite ideles of all totally
   positive elements of `Kˣ` and every uniformizer concentrated at a place outside a finite set
   `S` equals `⊤`. Indeed, every local unit at `v ∉ S` lies in `H`
   (`unitsOfAdicCompletion_mem_of_forall_valued_eq_exp_neg_one`); given `a ∈ 𝔸_{K,f}^×`, weak
   approximation (`denseRange_algebraMap_embedding_of_isReal`) supplies a totally positive
   `γ ∈ Kˣ` so close to `a` on `S` and on the finite support `I` of a basic open neighbourhood of
   `1` in `𝒪̂_K^×` that `b = γ⁻¹ · a` is a local integral unit on `S ∪ I` and lies in the
   neighbourhood on `I`. Splitting off the finitely many places `R` outside `S ∪ I` where `b` is
   not a local integral unit writes `a` as a product of `γ ∈ K_+^×`, single-place ideles outside
   `S`, and an element of the basic open neighbourhood inside `H`.
2. **Layerwise equivariance**: by `eq_of_forall_decompositionRestrict_eq` it suffices to check that
   both sides have the same restriction to every finite abelian Galois extension `L/K`. Pulling
   `L` back along `ρ⁻¹` gives a finite abelian Galois extension `L₀/K` with a compatible
   isomorphism `eL : L₀ ≃+* L`. Both sides yield continuous homomorphisms
   `𝔸_{K,f}^× →* Gal(L/K)^ab` killing `K_+^×` (since `σ` preserves total positivity) and agreeing
   on every uniformizer at every finite place `v` unramified in `L₀` whose `σ`-image is unramified
   in `L`: on such uniformizers `Art_K` restricts to the inverse of arithmetic Frobenius, and
   `RingEquiv.isArithFrobAt_algAutCongr` transports Frobenius along `(σ, eL)`. Applying (1) to the
   kernel of their quotient closes the layer.

## Main results

* `TauCeti.ClassFieldTheory.eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer`:
  generation of `𝔸_{K,f}^×` modulo an open subgroup and `K_+^×` by uniformizers outside any finite
  set of places.
* `TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv`: equivariance of
  `finiteIdeleArtinMap K` under any ring automorphism of `K`.
* `TauCeti.ClassFieldTheory.finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq`: representative
  form of equivariance.
* `TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star` and
  `TauCeti.ClassFieldTheory.finiteIdeleArtinMap_star_of_mk_eq`: specialization to complex
  conjugation on a CM field.

## Provenance

The CM specialization `finiteIdeleArtinMap_star` and `finiteIdeleArtinMap_star_of_mk_eq` adapts
`New.artinMap_star` in `grh/src/Lib/ClassField/Global/CMSplittingCharacters.lean` of `grh-lean`
(<https://github.com/lsernau/grh-lean>, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The general-`σ` equivariance theorem
(`finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv`) and the generation theorem
(`eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer`) go further than that source.

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.InfinitePlace NumberField.IsCMField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

/-! ### Generation of finite ideles by uniformizers outside a finite set -/

section Generation

variable {K : Type*} [Field K] [NumberField K]

/-- Every open subgroup of `𝔸_{K,f}^×` contains a basic open neighbourhood of `1` in `𝒪̂_K^×`
cut out by open neighbourhoods of `1` at a finite set `I` of finite places. -/
private theorem exists_basicOpen_nhds_one_subset {H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hH : IsOpen (H : Set (FiniteAdeleRing (𝓞 K) K)ˣ)) :
    ∃ (I : Finset (HeightOneSpectrum (𝓞 K)))
      (t : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ),
      (∀ v ∈ I, IsOpen (t v) ∧ (1 : (v.adicCompletion K)ˣ) ∈ t v) ∧
      ∀ b₀ ∈ sIntegralUnits (𝓞 K) K ∅, (∀ v ∈ I, unitsProj K v b₀ ∈ t v) → b₀ ∈ H := by
  let f (x : sIntegralUnits (𝓞 K) K ∅) : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
    unitsContinuousMulEquiv (𝓞 K) K x
  obtain ⟨O, hO, hOH⟩ := (isEmbedding_coe_sIntegralUnits (R := 𝓞 K) (K := K)
    Set.finite_empty).isOpen_iff.mp (hH.preimage continuous_subtypeVal)
  have hf (x : sIntegralUnits (𝓞 K) K ∅) :
      f x ∈ O ↔ (x : (FiniteAdeleRing (𝓞 K) K)ˣ) ∈ H :=
    Set.ext_iff.mp hOH x
  obtain ⟨I, t, ht, hIO⟩ := isOpen_pi_iff.mp hO _ ((hf 1).mpr H.one_mem)
  refine ⟨I, t, fun v hv ↦ ⟨(ht v hv).1, by simpa [f] using (ht v hv).2⟩, fun b₀ hb₀ hb₀t ↦ ?_⟩
  refine (hf ⟨b₀, hb₀⟩).mp (hIO fun v hv ↦ ?_)
  have hfv : f ⟨b₀, hb₀⟩ v = unitsProj K v b₀ :=
    Units.ext ((coe_unitsContinuousMulEquiv_apply b₀ v).trans (coe_unitsProj_apply v b₀).symm)
  rw [hfv]
  exact hb₀t v hv

/-- **Totally positive weak approximation for finite ideles.** Given a finite set `T` of finite
places, open neighbourhoods `U v` of `1` in `K_vˣ`, and any `a ∈ 𝔸_{K,f}^×`, there is a totally
positive `γ ∈ Kˣ` such that `(γ⁻¹ * a)_v ∈ U v` for every `v ∈ T`. -/
private theorem exists_isTotallyPositive_unitsProj_mem
    (T : Finset (HeightOneSpectrum (𝓞 K)))
    (U : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ)
    (hU_open : ∀ v, IsOpen (U v)) (hU_one : ∀ v, (1 : (v.adicCompletion K)ˣ) ∈ U v)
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
      exact IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap _ (hhomeo _ (hU_open v.val))
    have hW_mem (v : T) : (unitsProj K v.val a : v.val.adicCompletion K) ∈ W v :=
      ⟨unitsProj K v.val a, ⟨1, hU_one v.val, by simp⟩, rfl⟩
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
positive elements of `Kˣ`, and let `S` be a finite set of finite places of `K`. If `H` contains
`unitsOfAdicCompletion K v π` for every `v ∉ S` and every uniformizer `π` of `K_v`, then `H = ⊤`. -/
theorem eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer
    {H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ}
    (hH : IsOpen (H : Set (FiniteAdeleRing (𝓞 K) K)ˣ))
    (hpos : totallyPositiveUnits ≤ H.comap (unitEmbedding (𝓞 K) K))
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hπ : ∀ v ∉ S, ∀ π : (v.adicCompletion K)ˣ, IsUniformizer (v.adicCompletion K) π →
      unitsOfAdicCompletion K v π ∈ H) :
    H = ⊤ := by
  classical
  obtain ⟨I, t, ht, hIH⟩ := exists_basicOpen_nhds_one_subset hH
  let T : Finset (HeightOneSpectrum (𝓞 K)) := S ∪ I
  let U : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ := fun v ↦
    {u | Valued.v (u : v.adicCompletion K) = 1} ∩ (if v ∈ I then t v else Set.univ)
  have hU_open (v : HeightOneSpectrum (𝓞 K)) : IsOpen (U v) := by
    have hval : IsOpen {x : v.adicCompletion K | Valued.v x = 1} := by
      simpa only [Valuation.restrict_eq_one_iff] using
        Valued.isOpen_sphere (v.adicCompletion K) (r := 1) one_ne_zero
    refine (hval.preimage Units.continuous_val).inter ?_
    split_ifs with hv <;> [exact (ht v hv).1; exact isOpen_univ]
  have hU_one (v : HeightOneSpectrum (𝓞 K)) : (1 : (v.adicCompletion K)ˣ) ∈ U v := by
    refine ⟨by simp, ?_⟩
    split_ifs with hv <;> [exact (ht v hv).2; trivial]
  refine eq_top_iff.mpr fun a _ ↦ ?_
  obtain ⟨γ, hγ_pos, hγ_U⟩ := exists_isTotallyPositive_unitsProj_mem T U hU_open hU_one a
  set b : (FiniteAdeleRing (𝓞 K) K)ˣ := (unitEmbedding (𝓞 K) K γ)⁻¹ * a
  have hfinR := Filter.eventually_cofinite.mp (eventually_valued_coe_units_apply_eq_one b)
  let R : Finset (HeightOneSpectrum (𝓞 K)) := hfinR.toFinset
  have hR_disj : ∀ v ∈ R, v ∉ T := fun v hv hvT ↦
    (hfinR.mem_toFinset.mp hv) ((coe_unitsProj_apply v b).symm ▸ Set.mem_ofPred.mp (hγ_U v hvT).1)
  let p : (FiniteAdeleRing (𝓞 K) K)ˣ := ∏ v ∈ R, unitsOfAdicCompletion K v (unitsProj K v b)
  set b₀ : (FiniteAdeleRing (𝓞 K) K)ˣ := p⁻¹ * b
  have hb₀_int : b₀ ∈ sIntegralUnits (𝓞 K) K ∅ := by
    rw [sIntegralUnits_empty, mem_integralUnits_iff]
    intro w
    rw [← coe_unitsProj_apply, map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion]
    split_ifs with hw
    · rw [inv_mul_cancel, Units.val_one, map_one]
    · rw [inv_one, one_mul, coe_unitsProj_apply]
      exact not_not.mp fun hne ↦ hw (hfinR.mem_toFinset.mpr hne)
  have hb₀_H : b₀ ∈ H := hIH b₀ hb₀_int fun v hv ↦ by
    have hvR : v ∉ R := fun h ↦ hR_disj v h (Finset.mem_union_right S hv)
    rw [map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion,
      ite_eq_right_iff.mpr fun h ↦ (hvR h).elim, inv_one, one_mul]
    simpa only [hv, ite_true] using (hγ_U v (Finset.mem_union_right S hv)).2
  have hp_H : p ∈ H := Subgroup.prod_mem H fun v hv ↦ by
    let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    exact unitsOfAdicCompletion_mem_of_forall_valued_eq_exp_neg_one
      (fun π hπv ↦ hπ v (fun hvS ↦ hR_disj v hv (Finset.mem_union_left I hvS)) π
        ((isUniformizer_iff_valued_eq_exp_neg_one v).mpr hπv)) (unitsProj K v b)
  have ha_eq : a = unitEmbedding (𝓞 K) K γ * (p * b₀) := by simp [b₀, b]
  exact ha_eq ▸ H.mul_mem (hpos (mem_totallyPositiveUnits.mpr hγ_pos)) (H.mul_mem hp_H hb₀_H)

end Generation

/-! ### Equivariance of `finiteIdeleArtinMap` under field automorphisms -/

section Equivariance

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- `decompositionRestrict` intertwines `algAutCongr` on `G_K^ab` with `algAutCongr` on a finite
normal layer transported along `ρ`. -/
private theorem decompositionRestrict_topologicalAbelianizationCongr_algAutCongr
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    (L₀ L : Type) [Field L₀] [Field L] [Algebra K L₀] [Algebra K L]
    [FiniteDimensional K L₀] [FiniteDimensional K L] [Normal K L₀] [Normal K L]
    (j₀ : L₀ →ₐ[K] AlgebraicClosure K) (j : L →ₐ[K] AlgebraicClosure K)
    (eL : L₀ ≃+* L) (heL : ∀ c : K, eL (algebraMap K L₀ c) = algebraMap K L (σ c))
    (hj : ∀ x : L₀, j (eL x) = ρ (j₀ x))
    (z : Field.absoluteGaloisGroupAbelianization K) :
    decompositionRestrict K K L
        ((RingEquiv.algAutCongrContinuous σ ρ hρ).topologicalAbelianizationCongr z) =
      (RingEquiv.algAutCongr σ eL heL).abelianizationCongr (decompositionRestrict K K L₀ z) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  have hmk : (RingEquiv.algAutCongrContinuous σ ρ hρ).topologicalAbelianizationCongr
      (g : Field.absoluteGaloisGroupAbelianization K) =
      (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) :=
    (ContinuousMulEquiv.topologicalAbelianizationCongr_mk
      (RingEquiv.algAutCongrContinuous σ ρ hρ) g).trans
      (congrArg QuotientGroup.mk (RingEquiv.algAutCongrContinuous_apply σ ρ hρ g))
  rw [hmk]
  let g' : Gal(AlgebraicClosure K/K) := g
  let τ₀ : Gal(L₀/K) := j₀.restrictNormalHom g'
  have hτ₀ : ∀ y : L₀, j₀ (τ₀ y) = g'.toRingEquiv (j₀ y) := fun y ↦
    j₀.restrictNormalHom_commutes g' y
  have hL₀ : decompositionRestrict K K L₀ (g : Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of τ₀ :=
    decompositionRestrict_mk j₀ g τ₀ hτ₀
  have hL : decompositionRestrict K K L
      (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of (RingEquiv.algAutCongr σ eL heL τ₀) := by
    refine decompositionRestrict_mk j (RingEquiv.algAutCongr σ ρ hρ g')
      (RingEquiv.algAutCongr σ eL heL τ₀) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := eL.surjective y
    rw [RingEquiv.algAutCongr_apply, RingEquiv.symm_apply_apply, hj, hτ₀,
      AlgEquiv.coe_toRingEquiv, AlgEquiv.coe_toRingEquiv, hj, RingEquiv.algAutCongr_apply,
      RingEquiv.symm_apply_apply]
  rw [hL, hL₀, Group.abelianizationCongr_of]

/-- Pulling a finite abelian Galois extension `L/K` back along `ρ⁻¹` yields a finite abelian Galois
subextension `L₀ ⊆ AlgebraicClosure K` together with a ring isomorphism `eL : L₀ ≃+* L` compatible
with `σ` and `ρ`. -/
private theorem exists_pullback_abelian_layer
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    (j : L →ₐ[K] AlgebraicClosure K) :
    ∃ (L₀ : IntermediateField K (AlgebraicClosure K)) (eL : L₀ ≃+* L),
      NumberField L₀ ∧ IsAbelianGalois K L₀ ∧ FiniteDimensional K L₀ ∧
      (∀ c : K, eL (algebraMap K L₀ c) = algebraMap K L (σ c)) ∧
      (∀ x : L₀, j (eL x) = ρ x.val) := by
  have : NumberField L := NumberField.of_module_finite K L
  have hρ' (c : K) : ρ.symm (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K (AlgebraicClosure K) (σ.symm c) :=
    ρ.symm_apply_eq.2 (by rw [hρ, σ.apply_symm_apply])
  let L₀ : IntermediateField K (AlgebraicClosure K) :=
    { (j.fieldRange).toSubfield.map (ρ.symm : AlgebraicClosure K →+* AlgebraicClosure K) with
      algebraMap_mem' := fun c ↦
        ⟨algebraMap K (AlgebraicClosure K) (σ c), ⟨algebraMap K L (σ c), j.commutes _⟩, by
          rw [RingHom.coe_coe, hρ', σ.symm_apply_apply]⟩ }
  let e₁ : L₀ ≃+* j.fieldRange :=
    ρ.restrict L₀ j.fieldRange fun x ↦ by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨y, hy, hxy⟩ := hx
        simpa [← hxy] using hy
      · exact ⟨ρ x, hx, ρ.symm_apply_apply x⟩
  let eL : L₀ ≃+* L := e₁.trans (AlgEquiv.ofInjectiveField j).symm.toRingEquiv
  have hj (x : L₀) : j (eL x) = ρ x.val := by
    simp only [eL]
    exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply (e₁ x))
  have heL (c : K) : eL (algebraMap K L₀ c) = algebraMap K L (σ c) :=
    j.injective ((hj (algebraMap K L₀ c)).trans ((hρ c).trans (j.commutes (σ c)).symm))
  have hNF : NumberField L₀ := NumberField.of_ringEquiv L L₀ eL.symm
  have hAb : IsAbelianGalois K L₀ :=
    IsAbelianGalois.of_equiv_equiv σ.symm eL.symm (RingHom.ext fun c ↦ by
      apply eL.injective
      simp only [RingHom.comp_apply, RingHom.coe_coe, heL, σ.apply_symm_apply, eL.apply_symm_apply])
  have hFD : FiniteDimensional K L₀ := Module.Finite.of_restrictScalars_finite ℚ K L₀
  exact ⟨L₀, eL, hNF, hAb, hFD, heL, hj⟩

/-- On any finite normal layer `L/K` equipped with any topology on `Gal(L/K)^ab`, the composite
`decompositionRestrict K K L ∘ finiteIdeleArtinMap K` is continuous. -/
private theorem continuous_decompositionRestrict_comp_finiteIdeleArtinMap
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] [Normal K L]
    [TopologicalSpace (Group.Abelianization Gal(L/K))] :
    Continuous ((decompositionRestrict K K L).comp (finiteIdeleArtinMap K)) :=
  ((decompositionRestrict K K L).continuous_of_isOpen_ker
    (isOpen_ker_decompositionRestrict (K := K) (F := K) (L := L))).comp
    (continuous_finiteIdeleArtinMap K)

/-- At a finite place `v` unramified in `L₀` whose `σ`-image is unramified in `L`, the two
restrictions of the Artin map agree on every uniformizer `π` concentrated at `v`. -/
private theorem decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion_equiv
    (σ : K ≃+* K) (L₀ L : Type) [Field L₀] [Field L] [Algebra K L₀] [Algebra K L]
    [NumberField L₀] [NumberField L] [FiniteDimensional K L₀] [FiniteDimensional K L]
    [IsGalois K L₀] [IsGalois K L]
    (eL : L₀ ≃+* L) (heL : ∀ c : K, eL (algebraMap K L₀ c) = algebraMap K L (σ c))
    (v : HeightOneSpectrum (𝓞 K))
    (hv₀ : ∀ Q₀ : {Q₀ : HeightOneSpectrum (𝓞 L₀) // Q₀.asIdeal.LiesOver v.asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K) Q₀.val.asIdeal)
    (hw₁ : ∀ Q : {Q : HeightOneSpectrum (𝓞 L) //
        Q.asIdeal.LiesOver (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v).asIdeal},
      Algebra.IsUnramifiedAt (𝓞 K) Q.val.asIdeal)
    {π : (v.adicCompletion K)ˣ} (hπ : IsUniformizer (v.adicCompletion K) π) :
    decompositionRestrict K K L
        (finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom
          (unitsOfAdicCompletion K v π))) =
      (RingEquiv.algAutCongr σ eL heL).abelianizationCongr
        (decompositionRestrict K K L₀ (finiteIdeleArtinMap K (unitsOfAdicCompletion K v π))) := by
  set w := equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v
  have := v.isMaximal
  obtain ⟨Q₀, _, _⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L₀)))
  let w₀ : HeightOneSpectrum (𝓞 L₀) :=
    ⟨Q₀, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q₀⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) w₀.asIdeal := hv₀ ⟨w₀, inferInstance⟩
  obtain ⟨τ₀, hτ₀⟩ := NumberField.exists_isArithFrobAt K w₀.asIdeal w₀.ne_bot
  let Q : Ideal (𝓞 L) :=
    Q₀.comap ((NumberField.RingOfIntegers.mapRingEquiv eL).symm : 𝓞 L →+* 𝓞 L₀)
  have hQ_over : Q.LiesOver w.asIdeal :=
    ⟨by rw [RingEquiv.under_comap_mapRingEquiv_symm σ eL heL, ← Ideal.over_def Q₀ v.asIdeal,
      ← asIdeal_equivOfRingEquiv]⟩
  let wL : HeightOneSpectrum (𝓞 L) :=
    ⟨Q, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot w.ne_bot Q⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) wL.asIdeal := hw₁ ⟨wL, hQ_over⟩
  have hτ : IsArithFrobAt (𝓞 K) (RingEquiv.algAutCongr σ eL heL τ₀) wL.asIdeal :=
    RingEquiv.isArithFrobAt_algAutCongr σ eL heL hτ₀
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  let _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have hπw : IsUniformizer (w.adicCompletion K)
      (Units.map (adicCompletionCongr v w σ (σ.valuation_equivOfRingEquiv v)).toMonoidHom π) :=
    (isUniformizer_unitsMap_adicCompletionCongr_iff v w σ (σ.valuation_equivOfRingEquiv v)).mpr hπ
  rw [unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion σ (σ.valuation_equivOfRingEquiv v),
    decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion,
    decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion,
    localArtinAt_eq_of_isArithFrobAt w wL hτ, localArtinAt_eq_of_isArithFrobAt v w₀ hτ₀,
    (isUniformizer_def _).mp hπw, (isUniformizer_def π).mp hπ,
    toAdd_ofAdd, zpow_one, zpow_one, map_inv, Group.abelianizationCongr_of]

/-- **Conjugation equivariance of `finiteIdeleArtinMap`.** Let `K` be a number field, `σ : K ≃+* K`
a ring automorphism, and `ρ : AlgebraicClosure K ≃+* AlgebraicClosure K` extending `σ`. Then
`finiteIdeleArtinMap K` intertwines the action of `σ` on finite ideles with conjugation by `ρ` on
`Field.absoluteGaloisGroupAbelianization K`. -/
theorem finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    (a : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom a) =
      (RingEquiv.algAutCongrContinuous σ ρ hρ).topologicalAbelianizationCongr
        (finiteIdeleArtinMap K a) := by
  classical
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have : NumberField L := NumberField.of_module_finite K L
  let j : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  obtain ⟨L₀, eL, _, _, _, heL, hj⟩ := exists_pullback_abelian_layer σ ρ hρ L j
  rw [decompositionRestrict_topologicalAbelianizationCongr_algAutCongr σ ρ hρ L₀ L L₀.val j eL heL
    hj]
  let φ₁ := ((decompositionRestrict K K L).comp (finiteIdeleArtinMap K)).comp
    (Units.map (finiteAdeleEquiv K K σ).toMonoidHom)
  let φ₂ := (RingEquiv.algAutCongr σ eL heL).abelianizationCongr.toMonoidHom.comp
    ((decompositionRestrict K K L₀).comp (finiteIdeleArtinMap K))
  let ψ := φ₁ * φ₂⁻¹
  have hψ_open : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    let _ : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
    have _ : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
    let _ : TopologicalSpace (Group.Abelianization Gal(L₀/K)) := ⊥
    have _ : DiscreteTopology (Group.Abelianization Gal(L₀/K)) := ⟨rfl⟩
    exact (isOpen_discrete ({1} : Set (Group.Abelianization Gal(L/K)))).preimage <|
      ((continuous_decompositionRestrict_comp_finiteIdeleArtinMap L).comp
        (Continuous.units_map _ (continuous_finiteAdeleEquiv K K σ))).mul
      ((continuous_of_discreteTopology (α := Group.Abelianization Gal(L₀/K))).comp
        (continuous_decompositionRestrict_comp_finiteIdeleArtinMap L₀)).inv
  have hψ_pos : totallyPositiveUnits ≤ ψ.ker.comap (unitEmbedding (𝓞 K) K) := fun x hx ↦ by
    have hσx : IsTotallyPositive ((Units.map σ.toMonoidHom x : Kˣ) : K) := by
      simpa only [Units.coe_map, RingHom.toMonoidHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        MonoidHom.coe_ofClass, RingHom.coe_coe] using
        IsTotallyPositive.map σ.toRingHom (mem_totallyPositiveUnits.mp hx)
    simp only [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply,
      ψ, φ₁, φ₂, MonoidHom.comp_apply, unitsMap_finiteAdeleEquiv_unitEmbedding,
      finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive hσx,
      finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive (mem_totallyPositiveUnits.mp hx),
      map_one, inv_one, mul_one]
  have hfin₀ := Filter.eventually_cofinite.mp (eventually_isUnramifiedAt_liesOver K L₀)
  have hfin₁ := Filter.eventually_cofinite.mp (eventually_isUnramifiedAt_liesOver K L)
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    hfin₀.toFinset ∪ hfin₁.toFinset.image (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).symm
  have hψ_top : ψ.ker = ⊤ :=
    eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer hψ_open hψ_pos S
      fun v hv π hπ ↦ by
        simp only [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one,
          ψ, φ₁, φ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
        exact decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion_equiv σ L₀ L eL heL v
          (by simpa using fun h ↦ hv (Finset.mem_union_left _ h))
          (by simpa using fun h ↦ hv (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨_, h, Equiv.symm_apply_apply _ v⟩))) hπ
  have ha_ker : a ∈ ψ.ker := hψ_top.symm ▸ Subgroup.mem_top a
  simpa only [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one,
    ψ, φ₁, φ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using ha_ker

/-- **Representative form of conjugation equivariance for `finiteIdeleArtinMap`.** If `g ∈ G_K`
represents `Art_K(a)`, then `g^ρ = ρ ∘ g ∘ ρ⁻¹` represents `Art_K(σ(a))`. -/
theorem finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    {a : (FiniteAdeleRing (𝓞 K) K)ˣ} {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = finiteIdeleArtinMap K a) :
    (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) =
      finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom a) := by
  have hmk : (RingEquiv.algAutCongrContinuous σ ρ hρ).topologicalAbelianizationCongr
      (g : Field.absoluteGaloisGroupAbelianization K) =
      (QuotientGroup.mk (RingEquiv.algAutCongr σ ρ hρ g) :
        Field.absoluteGaloisGroupAbelianization K) :=
    (ContinuousMulEquiv.topologicalAbelianizationCongr_mk
      (RingEquiv.algAutCongrContinuous σ ρ hρ) g).trans
      (congrArg QuotientGroup.mk (RingEquiv.algAutCongrContinuous_apply σ ρ hρ g))
  rw [finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv σ ρ hρ a, ← hg, hmk]

end Equivariance

/-! ### Complex conjugation on a CM field -/

section CMField

open scoped NumberField.AdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- **Complex conjugation equivariance of `finiteIdeleArtinMap` for a CM field.** For any ring
automorphism `c` of `AlgebraicClosure E` restricting to `complexConj E` and every finite idele
`a ∈ 𝔸_{E,f}^×`, `Art_E(star a) = (Art_E(a))^c`. -/
theorem finiteIdeleArtinMap_star
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    (a : (𝔸ᶠ[E])ˣ) :
    finiteIdeleArtinMap E (star a) =
      ContinuousMulEquiv.topologicalAbelianizationCongr
        (RingEquiv.algAutCongrContinuous (complexConj E).toRingEquiv c hc)
        (finiteIdeleArtinMap E a) := by
  rw [FiniteAdeleRing.star_unit_eq_map]
  exact finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv (complexConj E).toRingEquiv c hc a

/-- **Representative form of `finiteIdeleArtinMap_star`.** If `g ∈ G_E` represents `Art_E(a)`,
then `g^c = c ∘ g ∘ c⁻¹` represents `Art_E(star a)`. -/
theorem finiteIdeleArtinMap_star_of_mk_eq
    {c : AlgebraicClosure E ≃+* AlgebraicClosure E}
    (hc : ∀ x : E, c (algebraMap E (AlgebraicClosure E) x) =
      algebraMap E (AlgebraicClosure E) (complexConj E x))
    {a : (𝔸ᶠ[E])ˣ} {g : Field.absoluteGaloisGroup E}
    (hg : (g : Field.absoluteGaloisGroupAbelianization E) = finiteIdeleArtinMap E a) :
    (QuotientGroup.mk (RingEquiv.algAutCongr (complexConj E).toRingEquiv c hc g) :
        Field.absoluteGaloisGroupAbelianization E) =
      finiteIdeleArtinMap E (star a) := by
  rw [FiniteAdeleRing.star_unit_eq_map]
  exact finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq (complexConj E).toRingEquiv c hc hg

end CMField

end TauCeti.ClassFieldTheory
