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
`Field.absoluteGaloisGroup K` (`RingEquiv.continuous_algAutCongr`), hence induces a continuous
automorphism `(RingEquiv.algAutCongrContinuous σ ρ hρ).topologicalAbelianizationCongr` of
`G_K^ab = Field.absoluteGaloisGroupAbelianization K`. Meanwhile `σ` transports the finite adeles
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
   `S` equals `⊤`. Indeed, every local unit at `v ∉ S` is a quotient of two uniformizers, so `H`
   contains all of `K_vˣ` for `v ∉ S`; given `a ∈ 𝔸_{K,f}^×`, weak approximation
   (`denseRange_algebraMap_embedding_of_isReal`) supplies a totally positive `γ ∈ Kˣ` so close to
   `a` on `S` and on the finite support `I` of a basic open neighbourhood of `1` in `𝒪̂_K^×` that
   `b = γ⁻¹ · a` is a local integral unit on `S ∪ I` and lies in the neighbourhood on `I`.
   Splitting off the finitely many places `R` outside `S ∪ I` where `b` is not a local integral
   unit writes `a` as a product of `γ ∈ K_+^×`, single-place ideles outside `S`, and an element of
   the basic open neighbourhood inside `H`.
2. **Layerwise equivariance**: by `eq_of_forall_decompositionRestrict_eq` it suffices to check that
   both sides have the same restriction to every finite abelian Galois extension `L/K`. Pulling
   `L` back along `ρ⁻¹` gives a finite abelian Galois extension `L₀/K` with a compatible
   isomorphism `eL : L₀ ≃+* L`. Both sides yield continuous homomorphisms
   `𝔸_{K,f}^× →* Gal(L/K)^ab` killing `K_+^×` (since `σ` preserves total positivity) and agreeing
   on every uniformizer at every finite place `v` unramified in `L₀` whose `σ`-image is unramified
   in `L`: on such uniformizers `Art_K` restricts to the inverse of arithmetic Frobenius, and
   `RingEquiv.isArithFrobAt_algAutCongr` transports Frobenius along `(σ, eL)`. Applying (1) to the
   kernel of their quotient closes the layer.

## Main definitions

* `TauCeti.ClassFieldTheory.algAutCongrContinuous`: `RingEquiv.algAutCongr` bundled as a
  `ContinuousMulEquiv` on Galois groups with their Krull topologies.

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

## References

* J. S. Milne, *Class Field Theory*, v4.03, Chapter V, §5.
* J. Tate, *Global class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic
  Number Theory*, Chapter VII, §5.
-/

public noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
open NumberField NumberField.InfinitePlace NumberField.IsCMField TauCeti.GlobalNumberFields

namespace TauCeti.ClassFieldTheory

/-! ### Continuous conjugation on Galois groups -/

/-- Conjugation of Galois groups along compatible ring isomorphisms, bundled as a
`ContinuousMulEquiv` for the Krull topologies. -/
def algAutCongrContinuous {K L K' L' : Type*} [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) :
    (L ≃ₐ[K] L) ≃ₜ* (L' ≃ₐ[K'] L') where
  toMulEquiv := RingEquiv.algAutCongr e eL heL
  continuous_toFun := RingEquiv.continuous_algAutCongr e eL heL
  continuous_invFun := by
    change Continuous (RingEquiv.algAutCongr e eL heL).symm
    rw [RingEquiv.algAutCongr_symm]
    exact RingEquiv.continuous_algAutCongr e.symm eL.symm _

@[simp]
theorem algAutCongrContinuous_apply {K L K' L' : Type*} [Field K] [Field L] [Field K'] [Field L']
    [Algebra K L] [Algebra K' L'] (e : K ≃+* K') (eL : L ≃+* L')
    (heL : ∀ c : K, eL (algebraMap K L c) = algebraMap K' L' (e c)) (g : L ≃ₐ[K] L) :
    algAutCongrContinuous e eL heL g = RingEquiv.algAutCongr e eL heL g :=
  (rfl)

/-- Conjugation on `Field.absoluteGaloisGroup K` along compatible ring automorphisms of `K` and
`AlgebraicClosure K`, bundled as a `ContinuousMulEquiv`. -/
def absoluteGaloisGroupCongr {K : Type*} [Field K] (σ : K ≃+* K)
    (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x)) :
    Field.absoluteGaloisGroup K ≃ₜ* Field.absoluteGaloisGroup K :=
  algAutCongrContinuous σ ρ hρ

@[simp]
theorem absoluteGaloisGroupCongr_apply {K : Type*} [Field K] (σ : K ≃+* K)
    (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    (g : Field.absoluteGaloisGroup K) :
    absoluteGaloisGroupCongr σ ρ hρ g = RingEquiv.algAutCongr σ ρ hρ g :=
  (rfl)

/-! ### Generation of finite ideles by uniformizers outside a finite set -/

section Generation

variable {K : Type*} [Field K] [NumberField K]

/-- Every element of `K_vˣ` lies in any subgroup containing all uniformizers of `K_v`. -/
private theorem unitsOfAdicCompletion_mem_of_forall_isUniformizer
    {H : Subgroup (FiniteAdeleRing (𝓞 K) K)ˣ} {v : HeightOneSpectrum (𝓞 K)}
    (hπ : ∀ π : (v.adicCompletion K)ˣ, IsUniformizer (v.adicCompletion K) π →
      unitsOfAdicCompletion K v π ∈ H) (x : (v.adicCompletion K)ˣ) :
    unitsOfAdicCompletion K v x ∈ H := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  obtain ⟨π₀, hπ₀⟩ := exists_isUniformizer (v.adicCompletion K)
  set n : ℤ := (normalizedValuation (v.adicCompletion K) x).toAdd
  set u : (v.adicCompletion K)ˣ := x * π₀⁻¹ ^ n
  have huπ₀ : IsUniformizer (v.adicCompletion K) (u * π₀) := by
    rw [isUniformizer_def, map_mul, map_mul, map_zpow, map_inv,
      (isUniformizer_def π₀).mp hπ₀]
    change normalizedValuation (v.adicCompletion K) x *
        (Multiplicative.ofAdd (1 : ℤ))⁻¹ ^ n * Multiplicative.ofAdd (1 : ℤ) =
      Multiplicative.ofAdd (1 : ℤ)
    rw [inv_zpow, ← zpow_neg, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]
    change Multiplicative.ofAdd n * Multiplicative.ofAdd (-n) * Multiplicative.ofAdd (1 : ℤ) =
      Multiplicative.ofAdd (1 : ℤ)
    rw [← ofAdd_add, add_neg_cancel, ofAdd_zero, one_mul]
  have hu : unitsOfAdicCompletion K v u ∈ H := by
    have h1 := H.mul_mem (hπ (u * π₀) huπ₀) (H.inv_mem (hπ π₀ hπ₀))
    simpa only [map_mul, mul_inv_cancel_right] using h1
  have hx : x = u * π₀ ^ n := by simp [u, mul_assoc]
  rw [hx, map_mul, map_zpow]
  exact H.mul_mem hu (H.zpow_mem (hπ π₀ hπ₀) n)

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
  -- Extract a basic open neighbourhood of `1` in `𝒪̂_K^×` contained in `H`.
  let f (x : sIntegralUnits (𝓞 K) K ∅) : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
    unitsContinuousMulEquiv (𝓞 K) K x
  obtain ⟨O, hO, hOH⟩ := (isEmbedding_coe_sIntegralUnits (R := 𝓞 K) (K := K)
    Set.finite_empty).isOpen_iff.mp (hH.preimage continuous_subtypeVal)
  have hf (x : sIntegralUnits (𝓞 K) K ∅) : f x ∈ O ↔ (x : (FiniteAdeleRing (𝓞 K) K)ˣ) ∈ H :=
    Set.ext_iff.mp hOH x
  obtain ⟨I, t, ht, hIO⟩ := isOpen_pi_iff.mp hO _ ((hf 1).mpr H.one_mem)
  -- Refine on `T = S ∪ I` by intersecting with the open subgroup of local integral units.
  let T : Finset (HeightOneSpectrum (𝓞 K)) := S ∪ I
  let U : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ := fun v ↦
    {u | Valued.v (u : v.adicCompletion K) = 1} ∩ (if v ∈ I then t v else Set.univ)
  have hU_open (v : HeightOneSpectrum (𝓞 K)) : IsOpen (U v) := by
    refine IsOpen.inter ?_ ?_
    · have hval_open : IsOpen {x : v.adicCompletion K | Valued.v x = 1} := by
        -- `{x | Valued.v x = 1}` is open as a sphere in a nonarchimedean valued field.
        rw [isOpen_iff_mem_nhds]
        intro x hx
        rw [Valued.mem_nhds]
        refine ⟨1, fun y hy ↦ ?_⟩
        have hx' : Valued.v x = 1 := Set.mem_ofPred.mp hx
        have hlt : Valued.v (y - x) < Valued.v x := by simpa [hx'] using hy
        have hadd := Valuation.map_add_eq_of_lt_left (v := Valued.v (R := v.adicCompletion K)) hlt
        exact Set.mem_ofPred.mpr (by simpa only [add_sub_cancel, hx'] using hadd)
      exact hval_open.preimage Units.continuous_val
    · split_ifs with hv
      · exact (ht v hv).1
      · exact isOpen_univ
  have hU_one (v : HeightOneSpectrum (𝓞 K)) : (1 : (v.adicCompletion K)ˣ) ∈ U v := by
    refine ⟨by simp, ?_⟩
    split_ifs with hv
    · simpa [f] using (ht v hv).2
    · trivial
  -- Now prove an arbitrary `a : (FiniteAdeleRing (𝓞 K) K)ˣ` lies in `H`.
  refine eq_top_iff.mpr fun a _ ↦ ?_
  -- Find a totally positive `γ ∈ Kˣ` such that `(γ⁻¹ * a)_v ∈ U v` for every `v ∈ T`.
  have hex_γ : ∃ γ : Kˣ, IsTotallyPositive (γ : K) ∧
      ∀ v ∈ T, unitsProj K v ((unitEmbedding (𝓞 K) K γ)⁻¹ * a) ∈ U v := by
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
    · refine ⟨1, isTotallyPositive_one, fun v hv ↦ (hT ⟨v, hv⟩).elim⟩
  obtain ⟨γ, hγ_pos, hγ_U⟩ := hex_γ
  set b : (FiniteAdeleRing (𝓞 K) K)ˣ := (unitEmbedding (𝓞 K) K γ)⁻¹ * a
  -- Split off the finitely many places `R` where `b` is not a local integral unit.
  have hfinR :
      {v : HeightOneSpectrum (𝓞 K) | Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) ≠ 1}.Finite :=
    Filter.eventually_cofinite.mp (eventually_valued_coe_units_apply_eq_one b)
  let R : Finset (HeightOneSpectrum (𝓞 K)) := hfinR.toFinset
  have hR_disj : ∀ v ∈ R, v ∉ T := fun v hv hvT ↦ by
    have hne : Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) ≠ 1 := by simpa [R] using hv
    have heq : Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
      rw [← coe_unitsProj_apply]
      exact Set.mem_ofPred.mp (hγ_U v hvT).1
    exact hne heq
  let p : (FiniteAdeleRing (𝓞 K) K)ˣ := ∏ v ∈ R, unitsOfAdicCompletion K v (unitsProj K v b)
  set b₀ : (FiniteAdeleRing (𝓞 K) K)ˣ := p⁻¹ * b
  have hb₀_int : b₀ ∈ sIntegralUnits (𝓞 K) K ∅ := by
    rw [sIntegralUnits_empty]
    refine mem_integralUnits_iff.mpr fun w ↦ ?_
    rw [← coe_unitsProj_apply, map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion]
    split_ifs with hw
    · rw [inv_mul_cancel, Units.val_one, map_one]
    · rw [inv_one, one_mul, coe_unitsProj_apply]
      by_contra hne
      exact hw (hfinR.mem_toFinset.mpr hne)
  have hb₀_H : b₀ ∈ H := by
    refine (hf ⟨b₀, hb₀_int⟩).mp (hIO fun v hv ↦ ?_)
    have hvR : v ∉ R := fun h ↦ hR_disj v h (Finset.mem_union_right S hv)
    have hproj : unitsProj K v b₀ = unitsProj K v b := by
      rw [map_mul, map_inv, unitsProj_prod_unitsOfAdicCompletion,
        ite_eq_right_iff.mpr fun h ↦ (hvR h).elim, inv_one, one_mul]
    have hU' : unitsProj K v b ∈ t v := by
      have h2 := (hγ_U v (Finset.mem_union_right S hv)).2
      simpa only [Finset.mem_coe.mp hv, ite_true] using h2
    have hfv : f ⟨b₀, hb₀_int⟩ v = unitsProj K v b₀ :=
      Units.ext ((coe_unitsContinuousMulEquiv_apply b₀ v).trans (coe_unitsProj_apply v b₀).symm)
    rw [hfv, hproj]
    exact hU'
  have hp_H : p ∈ H := Subgroup.prod_mem H fun v hv ↦
    unitsOfAdicCompletion_mem_of_forall_isUniformizer
      (hπ v fun hvS ↦ hR_disj v hv (Finset.mem_union_left I hvS)) (unitsProj K v b)
  have hγ_H : unitEmbedding (𝓞 K) K γ ∈ H := hpos (mem_totallyPositiveUnits.mpr hγ_pos)
  have ha_eq : a = unitEmbedding (𝓞 K) K γ * (p * b₀) := by
    simp [b₀, b]
  rw [ha_eq]
  exact H.mul_mem hγ_H (H.mul_mem hp_H hb₀_H)

end Generation

/-! ### Equivariance of `finiteIdeleArtinMap` under field automorphisms -/

section Equivariance

variable {K : Type} [Field K] [NumberField K]

/-- Transport of `unitsOfAdicCompletion K v x` along `finiteAdeleEquiv K K σ`. -/
private theorem unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion (σ : K ≃+* K)
    (v : HeightOneSpectrum (𝓞 K)) (x : (v.adicCompletion K)ˣ) :
    Units.map (finiteAdeleEquiv K K σ).toMonoidHom (unitsOfAdicCompletion K v x) =
      unitsOfAdicCompletion K (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v)
        (Units.map (adicCompletionCongr v (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v) σ
          (σ.valuation_equivOfRingEquiv v)).toMonoidHom x) := by
  set w := equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v
  apply Units.ext
  refine FiniteAdeleRing.ext K fun w' ↦ ?_
  obtain ⟨v', rfl⟩ := (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).surjective w'
  change finiteAdeleEquiv K K σ (unitsOfAdicCompletion K v x)
      (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v') = _
  rw [finiteAdeleEquiv_apply_eq_adicCompletionCongr σ (σ.valuation_equivOfRingEquiv v')]
  rcases eq_or_ne v' v with rfl | hne
  · simp
  · have hne' : equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v' ≠ w :=
      (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).injective.ne hne
    rw [coe_unitsOfAdicCompletion_apply, coe_unitsOfAdicCompletion_apply,
      ofAdicCompletion_apply_of_ne K hne, ofAdicCompletion_apply_of_ne K hne', map_one]

/-- `adicCompletionCongr` preserves uniformizers. -/
private theorem isUniformizer_unitsMap_adicCompletionCongr (σ : K ≃+* K)
    (v : HeightOneSpectrum (𝓞 K)) {π : (v.adicCompletion K)ˣ}
    (hπ : IsUniformizer (v.adicCompletion K) π) :
    IsUniformizer ((equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v).adicCompletion K)
      (Units.map (adicCompletionCongr v (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v) σ
        (σ.valuation_equivOfRingEquiv v)).toMonoidHom π) := by
  let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  set w := equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v
  let _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  rw [isUniformizer_iff_valued_eq_exp_neg_one]
  change Valued.v (adicCompletionCongr v w σ (σ.valuation_equivOfRingEquiv v) π) = WithZero.exp (-1)
  rw [valued_adicCompletionCongr, ← isUniformizer_iff_valued_eq_exp_neg_one]
  exact hπ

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
        ((absoluteGaloisGroupCongr σ ρ hρ).topologicalAbelianizationCongr z) =
      (RingEquiv.algAutCongr σ eL heL).abelianizationCongr (decompositionRestrict K K L₀ z) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
  rw [ContinuousMulEquiv.topologicalAbelianizationCongr_mk]
  let τ₀ : Gal(L₀/K) := j₀.restrictNormalHom g
  have hτ₀ : ∀ y : L₀, j₀ (τ₀ y) = g.toRingEquiv (j₀ y) := fun y ↦
    j₀.restrictNormalHom_commutes g y
  have hL₀ : decompositionRestrict K K L₀ (g : Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of τ₀ :=
    decompositionRestrict_mk j₀ g τ₀ hτ₀
  have hL : decompositionRestrict K K L
      ((absoluteGaloisGroupCongr σ ρ hρ g : Field.absoluteGaloisGroup K) :
        Field.absoluteGaloisGroupAbelianization K) =
      Group.Abelianization.of (RingEquiv.algAutCongr σ eL heL τ₀) := by
    refine decompositionRestrict_mk j (absoluteGaloisGroupCongr σ ρ hρ g)
      (RingEquiv.algAutCongr σ eL heL τ₀) fun y ↦ ?_
    obtain ⟨x, rfl⟩ := eL.surjective y
    let g' : Gal(AlgebraicClosure K/K) := g
    rw [RingEquiv.algAutCongr_apply, RingEquiv.symm_apply_apply, hj, hτ₀]
    change ρ (g' (j₀ x)) = (RingEquiv.algAutCongr σ ρ hρ g') (j (eL x))
    rw [hj, RingEquiv.algAutCongr_apply, RingEquiv.symm_apply_apply]
  rw [hL, hL₀, Group.abelianizationCongr_of]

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
      (absoluteGaloisGroupCongr σ ρ hρ).topologicalAbelianizationCongr
        (finiteIdeleArtinMap K a) := by
  classical
  refine eq_of_forall_decompositionRestrict_eq fun L _ _ _ _ ↦ ?_
  have : NumberField L := NumberField.of_module_finite K L
  let j : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have hρ' (c : K) : ρ.symm (algebraMap K (AlgebraicClosure K) c) =
      algebraMap K (AlgebraicClosure K) (σ.symm c) :=
    ρ.symm_apply_eq.2 (by rw [hρ, σ.apply_symm_apply])
  -- Pull `L` back along `ρ⁻¹` to a finite abelian Galois subextension `L₀` of `AlgebraicClosure K`.
  let L₀ : IntermediateField K (AlgebraicClosure K) :=
    { (j.fieldRange).toSubfield.map (ρ.symm : AlgebraicClosure K →+* AlgebraicClosure K) with
      algebraMap_mem' := fun c ↦
        ⟨algebraMap K (AlgebraicClosure K) (σ c), ⟨algebraMap K L (σ c), j.commutes _⟩, by
          rw [RingHom.coe_coe, hρ', σ.symm_apply_apply]⟩ }
  let eL : L₀ ≃+* L :=
    (ρ.restrict L₀ j.fieldRange fun x ↦ by
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨y, hy, hxy⟩ := hx
        simpa [← hxy] using hy
      · exact ⟨ρ x, hx, ρ.symm_apply_apply x⟩).trans
      (AlgEquiv.ofInjectiveField j).symm.toRingEquiv
  have hj (x : L₀) : j (eL x) = ρ x.val := by
    change j ((AlgEquiv.ofInjectiveField j).symm ⟨ρ x.val, _⟩) = ρ x.val
    exact congrArg Subtype.val ((AlgEquiv.ofInjectiveField j).apply_symm_apply ⟨ρ x.val, _⟩)
  have heL (c : K) : eL (algebraMap K L₀ c) = algebraMap K L (σ c) := by
    apply j.injective
    exact (hj (algebraMap K L₀ c)).trans ((hρ c).trans (j.commutes (σ c)).symm)
  have : NumberField L₀ := NumberField.of_ringEquiv L L₀ eL.symm
  have : IsAbelianGalois K L₀ :=
    IsAbelianGalois.of_equiv_equiv σ.symm eL.symm (RingHom.ext fun c ↦ by
      apply eL.injective
      change eL (algebraMap K L₀ (σ.symm c)) = eL (eL.symm (algebraMap K L c))
      rw [heL, σ.apply_symm_apply, eL.apply_symm_apply])
  have : FiniteDimensional K L₀ := Module.Finite.of_restrictScalars_finite ℚ K L₀
  rw [decompositionRestrict_topologicalAbelianizationCongr_algAutCongr σ ρ hρ L₀ L L₀.val j eL heL
    hj]
  -- Compare the two homomorphisms `φ₁, φ₂ : 𝔸_{K,f}^× →* Gal(L/K)^ab`.
  let φ₁ : (FiniteAdeleRing (𝓞 K) K)ˣ →* Group.Abelianization Gal(L/K) :=
    (decompositionRestrict K K L).comp
      ((finiteIdeleArtinMap K).comp (Units.map (finiteAdeleEquiv K K σ).toMonoidHom))
  let φ₂ : (FiniteAdeleRing (𝓞 K) K)ˣ →* Group.Abelianization Gal(L/K) :=
    (RingEquiv.algAutCongr σ eL heL).abelianizationCongr.toMonoidHom.comp
      ((decompositionRestrict K K L₀).comp (finiteIdeleArtinMap K))
  change φ₁ a = φ₂ a
  -- Both `φ₁` and `φ₂` agree on `H := ker (φ₁ * φ₂⁻¹)`; show `H = ⊤`.
  let ψ : (FiniteAdeleRing (𝓞 K) K)ˣ →* Group.Abelianization Gal(L/K) := φ₁ * φ₂⁻¹
  have hψ_open : IsOpen (ψ.ker : Set (FiniteAdeleRing (𝓞 K) K)ˣ) := by
    let _ : TopologicalSpace (Group.Abelianization Gal(L/K)) := ⊥
    have _ : DiscreteTopology (Group.Abelianization Gal(L/K)) := ⟨rfl⟩
    let _ : TopologicalSpace (Group.Abelianization Gal(L₀/K)) := ⊥
    have _ : DiscreteTopology (Group.Abelianization Gal(L₀/K)) := ⟨rfl⟩
    have hcont₁ : Continuous φ₁ := by
      have hd : Continuous (decompositionRestrict K K L) :=
        (decompositionRestrict K K L).continuous_of_isOpen_ker
          (isOpen_ker_decompositionRestrict (K := K) (F := K) (L := L))
      exact hd.comp ((continuous_finiteIdeleArtinMap K).comp
        (Continuous.units_map _ (continuous_finiteAdeleEquiv K K σ)))
    have hcont₂ : Continuous φ₂ := by
      have hd : Continuous (decompositionRestrict K K L₀) :=
        (decompositionRestrict K K L₀).continuous_of_isOpen_ker
          (isOpen_ker_decompositionRestrict (K := K) (F := K) (L := L₀))
      have hdisc : Continuous ((RingEquiv.algAutCongr σ eL heL).abelianizationCongr :
          Group.Abelianization Gal(L₀/K) → Group.Abelianization Gal(L/K)) :=
        continuous_of_discreteTopology
      exact hdisc.comp (hd.comp (continuous_finiteIdeleArtinMap K))
    have hcont : Continuous ψ := hcont₁.mul hcont₂.inv
    exact (isOpen_discrete ({1} : Set (Group.Abelianization Gal(L/K)))).preimage hcont
  have hψ_pos : totallyPositiveUnits ≤ ψ.ker.comap (unitEmbedding (𝓞 K) K) := by
    intro x hx
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply]
    have h1 : φ₁ (unitEmbedding (𝓞 K) K x) = 1 := by
      have hmap : Units.map (finiteAdeleEquiv K K σ).toMonoidHom (unitEmbedding (𝓞 K) K x) =
          unitEmbedding (𝓞 K) K (Units.map σ.toMonoidHom x) := by
        apply Units.ext
        change finiteAdeleEquiv K K σ (unitEmbedding (𝓞 K) K x) =
          unitEmbedding (𝓞 K) K (Units.map σ.toMonoidHom x)
        rw [unitEmbedding_apply, unitEmbedding_apply, finiteAdeleEquiv_algebraMap]
        rfl
      rw [show φ₁ (unitEmbedding (𝓞 K) K x) =
          decompositionRestrict K K L (finiteIdeleArtinMap K
            (Units.map (finiteAdeleEquiv K K σ).toMonoidHom (unitEmbedding (𝓞 K) K x))) from rfl,
        hmap, finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive
          (IsTotallyPositive.map σ.toRingHom (mem_totallyPositiveUnits.mp hx)), map_one]
    have h2 : φ₂ (unitEmbedding (𝓞 K) K x) = 1 := by
      rw [show φ₂ (unitEmbedding (𝓞 K) K x) =
          (RingEquiv.algAutCongr σ eL heL).abelianizationCongr
            (decompositionRestrict K K L₀ (finiteIdeleArtinMap K (unitEmbedding (𝓞 K) K x)))
          from rfl,
        finiteIdeleArtinMap_unitEmbedding_of_isTotallyPositive (mem_totallyPositiveUnits.mp hx),
        map_one, map_one]
    rw [h1, h2, inv_one, mul_one]
  -- Avoid the finitely many primes ramified in `L₀` or whose `σ`-image is ramified in `L`.
  have hfin₀ := Filter.eventually_cofinite.mp (eventually_isUnramifiedAt_liesOver K L₀)
  have hfin₁ := Filter.eventually_cofinite.mp (eventually_isUnramifiedAt_liesOver K L)
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    hfin₀.toFinset ∪ hfin₁.toFinset.image (equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ)).symm
  have hψ_top : ψ.ker = ⊤ :=
    eq_top_of_isOpen_of_totallyPositiveUnits_le_of_uniformizer hψ_open hψ_pos S
      fun v hv π hπ ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one]
        set w := equivOfRingEquiv (RingOfIntegers.mapRingEquiv σ) v
        have hv₀ : ∀ Q₀ : {Q₀ : HeightOneSpectrum (𝓞 L₀) // Q₀.asIdeal.LiesOver v.asIdeal},
            Algebra.IsUnramifiedAt (𝓞 K) Q₀.val.asIdeal := by
          have : v ∉ hfin₀.toFinset := fun h ↦ hv (Finset.mem_union_left _ h)
          simpa using this
        have hw₁ : ∀ Q : {Q : HeightOneSpectrum (𝓞 L) // Q.asIdeal.LiesOver w.asIdeal},
            Algebra.IsUnramifiedAt (𝓞 K) Q.val.asIdeal := by
          have : w ∉ hfin₁.toFinset := fun h ↦ hv (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨w, h, Equiv.symm_apply_apply _ v⟩))
          simpa using this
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
        have hπw := isUniformizer_unitsMap_adicCompletionCongr σ v hπ
        let _ : Finite (𝓞 K ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
        let _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
        have hφ₁ : φ₁ (unitsOfAdicCompletion K v π) =
            (Group.Abelianization.of (RingEquiv.algAutCongr σ eL heL τ₀))⁻¹ := by
          simp only [φ₁, MonoidHom.comp_apply]
          rw [unitsMap_finiteAdeleEquiv_unitsOfAdicCompletion,
            decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion,
            localArtinAt_eq_of_isArithFrobAt w wL hτ, (isUniformizer_def _).mp hπw,
            toAdd_ofAdd, zpow_one]
        have hφ₂ : φ₂ (unitsOfAdicCompletion K v π) =
            (Group.Abelianization.of (RingEquiv.algAutCongr σ eL heL τ₀))⁻¹ := by
          simp only [φ₂, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
          rw [decompositionRestrict_finiteIdeleArtinMap_unitsOfAdicCompletion,
            localArtinAt_eq_of_isArithFrobAt v w₀ hτ₀, (isUniformizer_def π).mp hπ,
            toAdd_ofAdd, zpow_one, map_inv, Group.abelianizationCongr_of]
        rw [hφ₁, hφ₂]
  have ha_ker : a ∈ ψ.ker := hψ_top.symm ▸ Subgroup.mem_top a
  rw [MonoidHom.mem_ker, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_one] at ha_ker
  exact ha_ker

/-- **Representative form of conjugation equivariance for `finiteIdeleArtinMap`.** If `g ∈ G_K`
represents `Art_K(a)`, then `g^ρ = ρ ∘ g ∘ ρ⁻¹` represents `Art_K(σ(a))`. -/
theorem finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq
    (σ : K ≃+* K) (ρ : AlgebraicClosure K ≃+* AlgebraicClosure K)
    (hρ : ∀ x : K, ρ (algebraMap K (AlgebraicClosure K) x) =
      algebraMap K (AlgebraicClosure K) (σ x))
    {a : (FiniteAdeleRing (𝓞 K) K)ˣ} {g : Field.absoluteGaloisGroup K}
    (hg : (g : Field.absoluteGaloisGroupAbelianization K) = finiteIdeleArtinMap K a) :
    ((absoluteGaloisGroupCongr σ ρ hρ g : Field.absoluteGaloisGroup K) :
        Field.absoluteGaloisGroupAbelianization K) =
      finiteIdeleArtinMap K (Units.map (finiteAdeleEquiv K K σ).toMonoidHom a) := by
  rw [finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv σ ρ hρ a, ← hg,
    ContinuousMulEquiv.topologicalAbelianizationCongr_mk]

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
      (absoluteGaloisGroupCongr (complexConj E).toRingEquiv c hc).topologicalAbelianizationCongr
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
    ((absoluteGaloisGroupCongr (complexConj E).toRingEquiv c hc g :
        Field.absoluteGaloisGroup E) : Field.absoluteGaloisGroupAbelianization E) =
      finiteIdeleArtinMap E (star a) := by
  rw [FiniteAdeleRing.star_unit_eq_map]
  exact finiteIdeleArtinMap_unitsMap_finiteAdeleEquiv_of_mk_eq (complexConj E).toRingEquiv c hc hg

end CMField

end TauCeti.ClassFieldTheory
