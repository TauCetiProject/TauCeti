/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
public import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Basic
public import TauCeti.RingTheory.FormalGroup.LubinTate.TorsionField
import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
import TauCeti.RingTheory.FormalGroup.LubinTate.ChangeOfUniformizer
import TauCeti.RingTheory.FormalGroup.LubinTate.Character.Tower
import TauCeti.RingTheory.FormalGroup.LubinTate.Ramification
import TauCeti.Topology.Algebra.ValuativeRel.AdicTopology

/-!
# Lubin–Tate extensions and the local Artin map

Let `K` be a nonarchimedean local field, of any characteristic, `π` a uniformizer of `K` and `f` a
Lubin–Tate polynomial for `π`. This file computes the norm groups of the division fields of `f` and
draws consequences for the absolute local Artin map `Art : Kˣ → G_K^ab`.

* **Norm groups.** The norm group of the `m`-th division field `K_{π,m}` is `U(K,m) · π ^ ℤ`
  (`normGroup_divisionField`). It contains `π`, the norm of a primitive root. If
  `u ≡ 1 mod 𝔪 ^ m`, then `π u` is a uniformizer with the same `m`-th division field
  (`TauCeti.IsLubinTatePolynomial.divisionField_eq_divisionField_of_sub_mem`), so it is a norm too,
  and hence so is `u`. The two groups are equal because both have index `[K_{π,m} : K]`.
* **The Lubin–Tate character.** The character `χ_π` of `Gal(AlgebraicClosure K/K)` factors through
  `G_K^ab`, as `lubinTateCharacter hπ`. By the norm groups, `χ_π(Art(x))` is congruent to `1` modulo
  `𝔪 ^ m` exactly when `x ∈ U(K,m) · π ^ ℤ`. In particular `χ_π(Art(π)) = 1`.
* **Injectivity of the Artin map.** If `Art(x) = 1` then `x` is a unit, and it lies in every
  `U(K,m)`, so `x = 1` (`injective_artinMap`). This does not use local existence.

## Main definitions

* `TauCeti.ClassFieldTheory.lubinTateCharacter`: the Lubin–Tate character of `G_K^ab`.

## Main results

* `TauCeti.ClassFieldTheory.normGroup_divisionField`: the norm groups of the division fields.
* `TauCeti.ClassFieldTheory.lubinTateCharacter_mk_eq_one_iff`: the kernel of the character is cut
  out by the Lubin–Tate extension `K_π`.
* `TauCeti.ClassFieldTheory.lubinTateCharacter_artinMap_mem_unitFiltration_iff`: the character of an
  Artin symbol modulo `𝔪 ^ m`.
* `TauCeti.ClassFieldTheory.surjective_lubinTateCharacter_artinMap_unitsMap`: every unit is the
  character of the Artin symbol of a unit.
* `TauCeti.ClassFieldTheory.injective_artinMap` and
  `TauCeti.ClassFieldTheory.injective_geometricArtinMap`: the absolute local Artin map and its
  geometric normalization are injective.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, §3.
* J.-P. Serre, *Local class field theory*, in J. W. S. Cassels and A. Fröhlich (eds.),
  *Algebraic Number Theory*, Chapter VI, §3.
-/

public section

noncomputable section

open Polynomial IsLocalRing ValuativeRel

namespace TauCeti.ClassFieldTheory

open LubinTate

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {π : 𝒪[K]} {f : 𝒪[K][X]}

/-- The polynomial `X ^ q + π X` is a Lubin–Tate polynomial for `π`. -/
private theorem isLubinTatePolynomial_X_pow_add (hπ : Irreducible π) :
    IsLubinTatePolynomial π (Nat.card 𝓀[K]) (uniformizerPolynomial π (Nat.card 𝓀[K])) :=
  isLubinTatePolynomial_uniformizerPolynomial hπ.not_isUnit Finite.one_lt_card

/-! ### Norm groups of the division fields -/

/-- The `m`-th division field has degree `[U(K,0) : U(K,m)]` over `K`. -/
theorem finrank_divisionField_eq_relIndex (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) (m : ℕ) :
    Module.finrank K (divisionField K (AlgebraicClosure K) f m) =
      (unitFiltration K m).relIndex (unitFiltration K 0) := by
  obtain _ | m := m
  · rw [divisionField_zero, IntermediateField.finrank_bot, Subgroup.relIndex_self]
  · rw [hf.finrank_divisionField_succ K hπ (hf.splits_map_iterate_of_isSepClosed hπ _ _),
      relIndex_unitFiltration_succ_zero]

/-- **The norm groups of the Lubin–Tate division fields.** The norm group of the `m`-th division
field of a Lubin–Tate polynomial for `π` is `U(K,m) · π ^ ℤ`. -/
theorem normGroup_divisionField (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) {ϖ : Kˣ} (hϖ : (ϖ : K) = π) (m : ℕ) :
    normGroup K (divisionField K (AlgebraicClosure K) f m) =
      unitFiltration K m ⊔ Subgroup.zpowers ϖ := by
  have hv : normalizedValuation K ϖ = Multiplicative.ofAdd 1 := by
    obtain rfl : ϖ = Units.mk0 (π : K) fun h ↦ hπ.ne_zero (Subtype.ext h) := Units.ext hϖ
    exact normalizedValuation_irreducible hπ
  have hϖN := hf.mem_normGroup_divisionField (AlgebraicClosure K) hπ hϖ m
  have := hf.isAbelianGalois_divisionField K (L := AlgebraicClosure K) hπ m
  have := hf.finiteDimensional_divisionField K (AlgebraicClosure K) m
  have hle : unitFiltration K m ⊔ Subgroup.zpowers ϖ ≤
      normGroup K (divisionField K (AlgebraicClosure K) f m) := by
    refine sup_le (fun x hx ↦ ?_) (Subgroup.zpowers_le.mpr hϖN)
    obtain ⟨u, hu, hux⟩ := mem_unitFiltration_iff_exists.mp hx
    -- `π u` is a uniformizer congruent to `π` modulo `π ^ (m + 1)`, so it is a norm too.
    have hπu : Irreducible (π * u) := (irreducible_mul_units u).mpr hπ
    have hg := isLubinTatePolynomial_X_pow_add hπu
    have h : π * u - π ∈ 𝓂[K] ^ (m + 1) := by
      rw [show π * u - π = π * (u - 1) by ring, pow_succ']
      exact Ideal.mul_mem_mul ((mem_maximalIdeal π).mpr hπ.not_isUnit) hu
    have hϖx : ((ϖ * x : Kˣ) : K) = algebraMap 𝒪[K] K (π * u) := by
      rw [Units.val_mul, hϖ, ← hux, map_mul]
      -- The algebra map `𝒪[K] → K` is the inclusion.
      rfl
    refine (Subgroup.mul_mem_cancel_left _ hϖN).mp ?_
    rw [hf.divisionField_eq_divisionField_of_sub_mem K hπ hg h]
    exact hg.mem_normGroup_divisionField (AlgebraicClosure K) hπu hϖx m
  -- Both subgroups have index `[U(K,0) : U(K,m)]`.
  have hindex := index_normGroup_of_isMulCommutative K (divisionField K (AlgebraicClosure K) f m)
  rw [finrank_divisionField_eq_relIndex hπ hf, ← index_unitFiltration_sup_zpowers hv] at hindex
  have : (normGroup K (divisionField K (AlgebraicClosure K) f m)).FiniteIndex := ⟨by
    rw [hindex, index_unitFiltration_sup_zpowers hv]
    exact Subgroup.relIndex_ne_zero⟩
  exact (Subgroup.eq_of_index_dvd_index hle hindex.symm.dvd).symm

/-! ### The Lubin–Tate character of `G_K^ab` -/

/-- **The Lubin–Tate character of `G_K^ab`** attached to a uniformizer `π`: the continuous
homomorphism `G_K^ab → 𝒪[K]ˣ` through which `G_K` acts on the torsion points of the Lubin–Tate
formal modules for `π`. It is defined with the polynomial `X ^ q + π X`, and
`lubinTateCharacter_mk` computes it with any Lubin–Tate polynomial for `π`. -/
def lubinTateCharacter (hπ : Irreducible π) :
    Field.absoluteGaloisGroupAbelianization K →ₜ* 𝒪[K]ˣ :=
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have hf := isLubinTatePolynomial_X_pow_add hπ
  TopologicalAbelianization.lift
    ⟨hf.character K hπ (hf.splits_map_iterate_of_isSepClosed hπ (AlgebraicClosure K)),
      hf.continuous_character hπ _ (isAdic_maximalIdeal K)⟩

/-- On the class of `σ`, the character of `G_K^ab` is the Lubin–Tate character of `σ`, for every
Lubin–Tate polynomial for `π`. -/
theorem lubinTateCharacter_mk (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) (σ : Field.absoluteGaloisGroup K) :
    haveI : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
    lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) =
      hf.character K hπ (hf.splits_map_iterate_of_isSepClosed hπ (AlgebraicClosure K)) σ := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  rw [lubinTateCharacter, TopologicalAbelianization.lift_mk]
  -- The lifted homomorphism is by definition the character for `X ^ q + π X`.
  exact DFunLike.congr_fun (IsLubinTatePolynomial.character_eq_character hπ _ _ hf _) σ

/-- **The kernel of the Lubin–Tate character.** An automorphism has trivial Lubin–Tate character
exactly when it fixes the Lubin–Tate extension `K_π`. -/
theorem lubinTateCharacter_mk_eq_one_iff (hπ : Irreducible π)
    (hf : IsLubinTatePolynomial π (Nat.card 𝓀[K]) f) {σ : Field.absoluteGaloisGroup K} :
    lubinTateCharacter hπ (σ : Field.absoluteGaloisGroupAbelianization K) = 1 ↔
      σ ∈ (torsionField K (AlgebraicClosure K) f).fixingSubgroup := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  rw [lubinTateCharacter_mk hπ hf]
  -- `rw` cannot use these lemmas: the type of `σ` is `Gal(AlgebraicClosure K/K)` only by unfolding
  -- `Field.absoluteGaloisGroup`.
  exact MonoidHom.mem_ker.symm.trans (SetLike.ext_iff.mp (hf.ker_character K hπ _) σ)

section ArtinMap

variable (hπ : Irreducible π) {ϖ : Kˣ} (hϖ : (ϖ : K) = π)
include hϖ

/-- **The Lubin–Tate character of an Artin symbol modulo `𝔪 ^ m`.** The value `χ_π(Art(x))` is
congruent to `1` modulo `𝔪 ^ m` exactly when `x ∈ U(K,m) · π ^ ℤ`. -/
theorem lubinTateCharacter_artinMap_mem_unitFiltration_iff {x : Kˣ} {m : ℕ} :
    lubinTateCharacter hπ (artinMap K x) ∈ IsLocalRing.unitFiltration 𝒪[K] m ↔
      x ∈ unitFiltration K m ⊔ Subgroup.zpowers ϖ := by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have hf := isLubinTatePolynomial_X_pow_add hπ
  have := hf.isAbelianGalois_divisionField K (L := AlgebraicClosure K) hπ m
  have := hf.finiteDimensional_divisionField K (AlgebraicClosure K) m
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K x)
  rw [← hσ, lubinTateCharacter_mk hπ hf, ← normGroup_divisionField hπ hf hϖ,
    mem_normGroup_iff_mem_fixingSubgroup_of_mk_eq_artinMap K σ hσ]
  -- As in `lubinTateCharacter_mk_eq_one_iff`, `rw` cannot use these lemmas.
  exact Subgroup.mem_comap.symm.trans
    (SetLike.ext_iff.mp (hf.comap_character_unitFiltration K hπ _ m) σ)

/-- **The Artin symbol of `π` has trivial Lubin–Tate character**: `χ_π(Art(π)) = 1`. -/
theorem lubinTateCharacter_artinMap_uniformizer : lubinTateCharacter hπ (artinMap K ϖ) = 1 := by
  rw [← Subgroup.mem_bot, ← IsLocalRing.iInf_unitFiltration_eq_bot, Subgroup.mem_iInf]
  exact fun m ↦ (lubinTateCharacter_artinMap_mem_unitFiltration_iff hπ hϖ).mpr
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers ϖ))

end ArtinMap

/-- The Lubin–Tate character of the Artin symbol of `π ^ n u` is that of the Artin symbol of `u`.
-/
theorem lubinTateCharacter_artinMap_unitsProdHom (hπ : Irreducible π)
    (p : Multiplicative ℤ × 𝒪[K]ˣ) :
    lubinTateCharacter hπ (artinMap K (unitsProdHom hπ p)) =
      lubinTateCharacter hπ (artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) p.2)) := by
  simp [lubinTateCharacter_artinMap_uniformizer hπ (Units.val_mk0 _)]

/-- A unit of `𝒪[K]`, as an element of `Kˣ`, is `1` if the Lubin–Tate character is trivial on its
Artin symbol. -/
theorem eq_one_of_lubinTateCharacter_artinMap_eq_one (hπ : Irreducible π) {x : Kˣ}
    (hx : normalizedValuation K x = 1) (h : lubinTateCharacter hπ (artinMap K x) = 1) : x = 1 := by
  let ϖ : Kˣ := Units.mk0 π fun h ↦ hπ.ne_zero (Subtype.ext h)
  rw [← MonoidHom.mem_ker, ker_normalizedValuation] at hx
  rw [← Subgroup.mem_bot, ← iInf_unitFiltration, Subgroup.mem_iInf]
  intro m
  rw [← unitFiltration_sup_zpowers_inf_unitFiltration_zero (ϖ := ϖ)
    (by simp [ϖ, normalizedValuation_irreducible hπ])]
  exact ⟨(lubinTateCharacter_artinMap_mem_unitFiltration_iff hπ (Units.val_mk0 _)).mp
    (h ▸ one_mem _), hx⟩

variable (K) in
/-- **The absolute local Artin map is injective**, for every nonarchimedean local field. -/
theorem injective_artinMap : Function.Injective (artinMap K) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  refine (injective_iff_map_eq_one _).mpr fun x hx ↦
    eq_one_of_lubinTateCharacter_artinMap_eq_one hπ ?_ (by rw [hx, map_one])
  apply zHat.ofInt_injective
  rw [← unramifiedCoordinate_artinMap, hx, map_one, map_one]

variable (K) in
/-- The geometric local Artin map is injective, for every nonarchimedean local field. -/
theorem injective_geometricArtinMap : Function.Injective (geometricArtinMap K) :=
  fun x y h ↦ injective_artinMap K <| by simpa using h

/-- The Lubin–Tate character `G_K^ab → 𝒪[K]ˣ` is surjective. -/
theorem surjective_lubinTateCharacter (hπ : Irreducible π) :
    Function.Surjective (lubinTateCharacter hπ) := fun v ↦ by
  have : FaithfulSMul 𝒪[K] (AlgebraicClosure K) := .trans 𝒪[K] K _
  have hf := isLubinTatePolynomial_X_pow_add hπ
  obtain ⟨σ, hσ⟩ := hf.character_surjective K hπ
    (hf.splits_map_iterate_of_isSepClosed hπ (AlgebraicClosure K)) v
  exact ⟨QuotientGroup.mk σ, (lubinTateCharacter_mk hπ hf σ).trans hσ⟩

/-- **Every unit is the Lubin–Tate character of the Artin symbol of a unit**: the map
`u ↦ χ_π(Art(u))` on the units of `𝒪[K]` is surjective. -/
theorem surjective_lubinTateCharacter_artinMap_unitsMap (hπ : Irreducible π) :
    Function.Surjective fun u : 𝒪[K]ˣ ↦
      lubinTateCharacter hπ (artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u)) := by
  have hc : Continuous fun u : 𝒪[K]ˣ ↦
      lubinTateCharacter hπ (artinMap K (Units.map (Subring.subtype 𝒪[K] : 𝒪[K] →* K) u)) :=
    (map_continuous _).comp <|
      (continuous_artinMap K).comp (Units.continuous_map continuous_subtypeVal)
  -- The Artin symbols are dense and that of `π` is in the kernel, so the image is dense. It is
  -- also compact.
  rw [← Set.range_eq_univ, ← (isCompact_range hc).isClosed.closure_eq, ← dense_iff_closure_eq]
  refine ((surjective_lubinTateCharacter hπ).denseRange.comp (denseRange_artinMap K)
    (map_continuous _)).mono ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨⟨n, u⟩, rfl⟩ := (unitsEquivProd hπ).symm.surjective x
  exact ⟨u, by rw [Function.comp_apply, unitsEquivProd_symm_apply,
    lubinTateCharacter_artinMap_unitsProdHom]⟩

end TauCeti.ClassFieldTheory
