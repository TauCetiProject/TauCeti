/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.SymbolGroup
public import TauCeti.RingTheory.MilnorK.Grading
public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.RingTheory.MilnorK.UniqueDivisibility

/-!
# Divisibility of the norm-residue kernel away from the residue characteristic

Let `K` be a nonarchimedean local field with residue field `𝓀[K]` of cardinality `q`, and let `U(K)`
be the kernel of the full norm-residue map `h_K : K₂(K) → μ(K)`. This file proves that `U(K)` is
**uniquely `m`-divisible** for every natural number `m` that is invertible in `𝓀[K]`
(`TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel`). Since `h_K` is split surjective, it
follows that `h_K` identifies the `m`-torsion of `K₂(K)` with that of `μ(K)`, and `K₂(K) / m` with
`μ(K) / m`.

The proof compares `h_K` with the tame residue `∂ : K₂(K) → 𝓀[K]ˣ`, for which the corresponding
statement holds for every henselian discretely valued field with finite residue field
(`Valuation.bijective_nsmul_ker_serreMap`). The kernel of `∂` is divisible by `q - 1`, so it lies in
the kernel of the norm-residue map `K₂(K) → μ_{q-1}(K)`. Both kernels have index `q - 1`, hence they
agree (`TauCeti.SymbolGroup.normResidueHom_natCard_residueField_sub_one_eq_zero_iff`), and they
contain `U(K)`. So `U(K)` has no `m`-torsion. For the divisibility, let `x = m y` with
`x ∈ U(K)` and `∂ y = 0`. Multiplication by `m` maps the finite group `h_K(ker ∂)` onto itself, so
it is injective there, and `m h_K(y) = 0` gives `h_K(y) = 0`.

In degrees `n ≥ 3` the whole group `K_nᴹ(K)` is uniquely `m`-divisible
(`TauCeti.MilnorK.bijective_nsmul_degree_of_isNonarchimedeanLocalField`).

## Main results

* `TauCeti.SymbolGroup.normResidueHom_natCard_residueField_sub_one_eq_zero_iff`: the norm-residue
  map of degree `q - 1` and the tame residue have the same kernel on `K₂(K)`.
* `TauCeti.SymbolGroup.eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero`,
  `TauCeti.SymbolGroup.exists_mem_normResidueKernel_nsmul_eq` and
  `TauCeti.SymbolGroup.bijective_nsmul_normResidueKernel`: `U(K)` has no `m`-torsion, is
  `m`-divisible, and hence is uniquely `m`-divisible.
* `TauCeti.SymbolGroup.exists_nsmul_eq_normResidueHom_iff`: a class in `K₂(K)` is divisible by `m`
  exactly when its image in `μ(K)` is.
* `TauCeti.SymbolGroup.bijOn_normResidueHom_nsmul_eq_zero`: the full norm-residue map identifies the
  `m`-torsion of `K₂(K)` with the `m`-torsion of `μ(K)`.
* `TauCeti.MilnorK.bijective_nsmul_degree_of_isNonarchimedeanLocalField`: `K_nᴹ(K)` is uniquely
  `m`-divisible for `n ≥ 3`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter III, Theorem 6.2.4 (Moore), whose
  statement includes the unique divisibility of `U(K)`.
-/

public section

open IsLocalRing (ResidueField maximalIdeal)
open ValuativeRel

namespace TauCeti

section Setup

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The valuation ring of the `ℤᵐ⁰`-valued valuation of a local field is henselian. -/
private instance henselianRing_discreteNormalization :
    HenselianRing (valuation K).discreteNormalization.valuationSubring
      (maximalIdeal (valuation K).discreteNormalization.valuationSubring) := by
  rw [Valuation.valuationSubring_discreteNormalization]
  infer_instance

/-- The residue field of the `ℤᵐ⁰`-valued valuation of a local field is finite. -/
private instance finite_residueField_discreteNormalization :
    Finite (ResidueField (valuation K).discreteNormalization.valuationSubring) := by
  rw [Valuation.valuationSubring_discreteNormalization]
  exact inferInstanceAs (Finite 𝓀[K])

/-- Passing to the `ℤᵐ⁰`-valued valuation does not change the residue cardinality. -/
private theorem natCard_residueField_discreteNormalization :
    Nat.card (ResidueField (valuation K).discreteNormalization.valuationSubring) =
      Nat.card 𝓀[K] := by
  rw [Valuation.valuationSubring_discreteNormalization]
  -- `𝒪[K]` and the valuation subring of `valuation K` are the same subtype with the same structure.
  rfl

/-- Passing to the `ℤᵐ⁰`-valued valuation does not change which integers are invertible in the
residue field. -/
private theorem natCast_discreteNormalization_ne_zero {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    (m : ResidueField (valuation K).discreteNormalization.valuationSubring) ≠ 0 := by
  rw [Valuation.valuationSubring_discreteNormalization]
  exact hm

/-- A local field has an element of order one. -/
private theorem exists_ord_discreteNormalization_eq_one :
    ∃ t : Kˣ, (valuation K).discreteNormalization.ord (t : K) = 1 := by
  obtain ⟨π, hπ⟩ := (valuation K).exists_isUniformizer_of_isCyclic_of_nontrivial
  exact ⟨Units.mk0 π hπ.ne_zero, hπ.ord_discreteNormalization⟩

namespace MilnorK

/-- For a nonarchimedean local field `K` and `m` invertible in its residue field, multiplication by
`m` is bijective on `K_nᴹ(K)` for `n ≥ 3`. -/
theorem bijective_nsmul_degree_of_isNonarchimedeanLocalField {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) {n : ℕ}
    (hn : 3 ≤ n) : Function.Bijective fun x : degree K n ↦ m • x := by
  have : Finite (ResidueField (valuation K).valuationSubring) := inferInstanceAs (Finite 𝓀[K])
  exact (valuation K).bijective_nsmul_degree_of_three_le hm hn

end MilnorK

end Setup

namespace SymbolGroup

open MilnorK

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- If `m` is invertible in the residue field, every class in `K₂(K)` with trivial tame residue is
`m` times a class with trivial tame residue. -/
private theorem exists_nsmul_eq_of_milnorResidue_eq_zero {t : Kˣ}
    (ht : (valuation K).discreteNormalization.ord (t : K) = 1) {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0)
    {x : SymbolGroup K} (hx : (valuation K).discreteNormalization.milnorResidue t ht
      ((degreeTwoEquiv K).symm x) = 0) :
    ∃ y : SymbolGroup K, (valuation K).discreteNormalization.milnorResidue t ht
      ((degreeTwoEquiv K).symm y) = 0 ∧ m • y = x := by
  have hmem (y : SymbolGroup K) := ((degreeTwoEquiv K).symm y).property
  obtain ⟨y, hyn, hy, hyx⟩ := Valuation.exists_nsmul_eq_of_serreMap_eq_zero _ t ht
    (natCast_discreteNormalization_ne_zero hm) (hmem x)
    ((Valuation.serreMap_eq_zero_iff_milnorResidue_eq_zero _ t ht le_rfl (hmem x)).2 hx)
  refine ⟨degreeTwoEquiv K ⟨y, hyn⟩, ?_, ?_⟩
  · rw [LinearEquiv.symm_apply_apply]
    exact (Valuation.serreMap_eq_zero_iff_milnorResidue_eq_zero _ t ht le_rfl hyn).1 hy
  · rw [← map_nsmul, ← LinearEquiv.eq_symm_apply]
    exact Subtype.ext hyx

/-- **The tame part of the norm-residue map.** A class in `K₂(K)` is killed by the norm-residue map
`K₂(K) → μ_{q-1}(K)`, where `q` is the cardinality of the residue field, exactly when its residue
in `K_1ᴹ(𝓀[K]) = 𝓀[K]ˣ` vanishes. -/
theorem normResidueHom_natCard_residueField_sub_one_eq_zero_iff {t : Kˣ}
    (ht : (valuation K).discreteNormalization.ord (t : K) = 1) {x : SymbolGroup K} :
    normResidueHom K (Nat.card 𝓀[K] - 1) x = 0 ↔
      (valuation K).discreteNormalization.milnorResidue t ht ((degreeTwoEquiv K).symm x) = 0 := by
  let v := (valuation K).discreteNormalization
  let δ : SymbolGroup K →+ degree (ResidueField v.valuationSubring) 1 :=
    ((v.milnorResidue t ht).comp ((degree K 2).subtype.toAddMonoidHom.comp
      (degreeTwoEquiv K).symm.toLinearMap.toAddMonoidHom)).codRestrict _
      fun x ↦ v.milnorResidue_mem_degree t ht ((degreeTwoEquiv K).symm x).property
  have hδ (x : SymbolGroup K) :
      x ∈ δ.ker ↔ v.milnorResidue t ht ((degreeTwoEquiv K).symm x) = 0 := by
    rw [AddMonoidHom.mem_ker, Subtype.ext_iff]
    rfl
  have hcard : Nat.card (degree (ResidueField v.valuationSubring) 1) = Nat.card 𝓀[K] - 1 := by
    rw [← Nat.card_congr degreeOneEquiv.toEquiv, ← natCard_residueField_discreteNormalization,
      ← Nat.card_units]
    rfl
  have hq : ((Nat.card 𝓀[K] - 1 : ℕ) : 𝓀[K]) ≠ 0 := by
    simpa using ((isUnit_natCast_natCard_pow_sub_one K one_ne_zero).map
      (IsLocalRing.residue 𝒪[K])).ne_zero
  -- `ker ∂` is divisible by `q - 1`, so the norm-residue map of degree `q - 1` kills it.
  have hle : δ.ker ≤ (normResidueHom K (Nat.card 𝓀[K] - 1)).ker := fun x hx ↦ by
    obtain ⟨y, -, rfl⟩ := exists_nsmul_eq_of_milnorResidue_eq_zero ht (m := Nat.card 𝓀[K] - 1)
      hq ((hδ x).1 hx)
    rw [AddMonoidHom.mem_ker, map_nsmul, ← toMul_eq_one, toMul_nsmul]
    exact rootsOfUnity.pow_eq_one _
  suffices h : (normResidueHom K (Nat.card 𝓀[K] - 1)).ker ≤ δ.ker by
    rw [← AddMonoidHom.mem_ker, ← hδ]
    exact ⟨fun hx ↦ h hx, fun hx ↦ hle hx⟩
  -- Both kernels have index `q - 1`.
  have hJ : (normResidueHom K (Nat.card 𝓀[K] - 1)).ker.index = Nat.card 𝓀[K] - 1 := by
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 normResidueHom_surjective,
      AddSubgroup.card_top]
    exact HasEnoughRootsOfUnity.natCard_rootsOfUnity K _
  have : Finite (degree (ResidueField v.valuationSubring) 1) :=
    .of_equiv _ degreeOneEquiv.toEquiv
  have hI : δ.ker.index ≤ Nat.card 𝓀[K] - 1 := by
    rw [AddSubgroup.index_ker, ← hcard]
    exact Nat.card_le_card_of_injective _ Subtype.val_injective
  have hI0 : δ.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_pos.ne'
  have h := AddSubgroup.relIndex_mul_index hle
  rw [hJ] at h
  rw [← AddSubgroup.relIndex_eq_one]
  refine le_antisymm (Nat.le_of_mul_le_mul_right (c := Nat.card 𝓀[K] - 1) (by omega) ?_) ?_
  · exact Nat.pos_of_ne_zero (NeZero.ne _)
  · exact Nat.pos_of_ne_zero (left_ne_zero_of_mul (h ▸ hI0))

/-- A class of `K₂(K)` in the norm-residue kernel has trivial tame residue. -/
private theorem milnorResidue_eq_zero_of_mem_normResidueKernel {t : Kˣ}
    (ht : (valuation K).discreteNormalization.ord (t : K) = 1) {x : SymbolGroup K}
    (hx : x ∈ normResidueKernel K) :
    (valuation K).discreteNormalization.milnorResidue t ht ((degreeTwoEquiv K).symm x) = 0 :=
  (normResidueHom_natCard_residueField_sub_one_eq_zero_iff ht).1
    (normResidueKernel_le_ker_normResidueHom hx)

/-- **The norm-residue kernel has no `m`-torsion** for `m` invertible in the residue field. -/
theorem eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0)
    {x : SymbolGroup K} (hx : x ∈ normResidueKernel K) (hmx : m • x = 0) : x = 0 := by
  obtain ⟨t, ht⟩ := exists_ord_discreteNormalization_eq_one (K := K)
  have h : ((degreeTwoEquiv K).symm x : MilnorK K) = 0 :=
    Valuation.eq_zero_of_serreMap_eq_zero_of_nsmul_eq_zero _ t ht
      (natCast_discreteNormalization_ne_zero hm)
      ((Valuation.serreMap_eq_zero_iff_milnorResidue_eq_zero _ t ht le_rfl (Subtype.property _)).2
        (milnorResidue_eq_zero_of_mem_normResidueKernel ht hx))
      (by rw [← Submodule.coe_smul_of_tower, ← map_nsmul, hmx, map_zero, Submodule.coe_zero])
  simpa using h

/-- **The norm-residue kernel is `m`-divisible** for `m` invertible in the residue field. -/
theorem exists_mem_normResidueKernel_nsmul_eq {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0)
    {x : SymbolGroup K} (hx : x ∈ normResidueKernel K) : ∃ y ∈ normResidueKernel K, m • y = x := by
  obtain ⟨t, ht⟩ := exists_ord_discreteNormalization_eq_one (K := K)
  let S : Set (Additive (rootsOfUnity (Nat.card (CommGroup.torsion Kˣ)) K)) :=
    normResidueHom K _ '' {y | (valuation K).discreteNormalization.milnorResidue t ht
      ((degreeTwoEquiv K).symm y) = 0}
  -- Multiplication by `m` maps the finite set `S` onto itself, so it is injective on `S`.
  have hsurj : Set.SurjOn (m • ·) S S := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := exists_nsmul_eq_of_milnorResidue_eq_zero ht hm hy
    exact ⟨_, ⟨z, hz, rfl⟩, (map_nsmul _ m z).symm⟩
  have hinj : Set.InjOn (m • ·) S :=
    (Set.toFinite S).injOn_of_encard_image_eq <|
      (Set.encard_image_le _ S).antisymm (Set.encard_le_encard hsurj)
  obtain ⟨y, hy, rfl⟩ := exists_nsmul_eq_of_milnorResidue_eq_zero ht hm
    (milnorResidue_eq_zero_of_mem_normResidueKernel ht hx)
  refine ⟨y, mem_normResidueKernel_iff.2 (hinj ⟨y, hy, rfl⟩ ⟨0, by simp, map_zero _⟩ ?_), rfl⟩
  rw [mem_normResidueKernel_iff, map_nsmul] at hx
  simpa using hx

variable (K) in
/-- **The norm-residue kernel is uniquely divisible away from the residue characteristic**: if `m`
is invertible in the residue field of `K`, multiplication by `m` is bijective on `U(K)`. -/
theorem bijective_nsmul_normResidueKernel {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Function.Bijective fun x : normResidueKernel K ↦ m • x := by
  refine ⟨fun x y hxy ↦ sub_eq_zero.1 (Subtype.ext ?_), fun ⟨x, hx⟩ ↦ ?_⟩
  · refine eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero hm (x - y).property ?_
    exact congrArg Subtype.val ((smul_sub m x y).trans (sub_eq_zero.2 hxy))
  · obtain ⟨y, hy, hyx⟩ := exists_mem_normResidueKernel_nsmul_eq hm hx
    exact ⟨⟨y, hy⟩, Subtype.ext hyx⟩

/-- For `m` invertible in the residue field, a class in `K₂(K)` is divisible by `m` exactly when its
image under the full norm-residue map `K₂(K) → μ(K)` is. -/
theorem exists_nsmul_eq_normResidueHom_iff {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) {x : SymbolGroup K} :
    (∃ η, m • η = normResidueHom K (Nat.card (CommGroup.torsion Kˣ)) x) ↔ ∃ y, m • y = x := by
  refine ⟨fun ⟨η, hη⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨_, by rw [← hy, map_nsmul]⟩⟩
  obtain ⟨z, rfl⟩ := normResidueHom_surjective η
  obtain ⟨y, -, hy⟩ := exists_mem_normResidueKernel_nsmul_eq hm (x := x - m • z)
    (by rw [mem_normResidueKernel_iff, map_sub, map_nsmul, hη, sub_self])
  exact ⟨y + z, by rw [smul_add, hy, sub_add_cancel]⟩

variable (K) in
/-- For `m` invertible in the residue field, the full norm-residue map `K₂(K) → μ(K)` identifies the
`m`-torsion of `K₂(K)` with the `m`-torsion of `μ(K)`. -/
theorem bijOn_normResidueHom_nsmul_eq_zero {m : ℕ} (hm : (m : 𝓀[K]) ≠ 0) :
    Set.BijOn (normResidueHom K (Nat.card (CommGroup.torsion Kˣ))) {x | m • x = 0}
      {η | m • η = 0} := by
  refine ⟨fun x (hx : m • x = 0) ↦ ?_, fun x (hx : m • x = 0) y (hy : m • y = 0) hxy ↦ ?_,
    fun η (hη : m • η = 0) ↦ ?_⟩
  · exact (map_nsmul _ m x).symm.trans (by rw [hx, map_zero])
  · refine sub_eq_zero.1 (eq_zero_of_mem_normResidueKernel_of_nsmul_eq_zero hm ?_ ?_)
    · rw [mem_normResidueKernel_iff, map_sub, hxy, sub_self]
    · rw [smul_sub, hx, hy, sub_self]
  · obtain ⟨-, s, hs, -⟩ := exists_normResidueHom_comp_eq_id (K := K)
    exact ⟨s η, (map_nsmul s m η).symm.trans (by rw [hη, map_zero]), DFunLike.congr_fun hs η⟩

end SymbolGroup

end TauCeti
