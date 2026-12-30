/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Dominant
public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Isomorphism
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BigCell.Minor
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Points
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Weyl.Word
import TauCeti.Algebra.Algebra.Operations

/-!
# The Cartan decomposition of a split semisimple Chevalley group

Let `D` be a Chevalley datum with group scheme `𝒢` over `ℤ` and torus `T`, let `O` be a discrete
valuation ring with fraction field `K`, and let `π` be a uniformizer of `O`. This file proves the
Cartan decomposition

`𝒢(K) = ⨆ 𝒢(O) π^l 𝒢(O)`, a disjoint union over the dominant cocharacters `l ∈ X_*(T)⁺`.

Completeness of `O` and finiteness of the residue field are not needed.

The proof uses the leading weight-block minors `Δ_a`, the regular functions on `𝒢` that are units
exactly on the big cell `U⁻ T U`, and which have dominant weights `μ_a`.

* *Existence.* Let `F` be the product of the minors `Δ_a`, each taken once for every weight vector
  whose weight has number `a` (`Matrix.leadingBlockMinorProduct`). The values of `F` on the double
  coset `𝒢(O) g 𝒢(O)` have bounded denominators, and by the Iwasawa decomposition they are not all
  zero. Take a point where `F` has the least valuation. It lies in the big cell, so it is a product
  `v t u`. By minimality and the two Iwasawa decompositions, for `U` and `U⁻`, the factors `v` and
  `u` are integral. So `t` lies in the double coset, and minimality for the simple reflections makes
  `t⁻¹` dominant up to a unit.
* *Uniqueness.* Suppose `π^l' = k π^l k'`. Localize, so that `O` is local. A Weyl
  translate of the big cell of `𝒢(O)` contains `k'⁻¹`, and comparing the values of `Δ_a` gives
  `⟨l, μ_a⟩ ≤ ⟨l', w μ_a⟩ ≤ ⟨l', μ_a⟩` for a Weyl-group element `w`. By symmetry
  `⟨l, μ_a⟩ = ⟨l', μ_a⟩` for all `a`, and the weights `μ_a` separate cocharacters.

## Main definitions

* `TauCeti.DynkinType.ChevalleyDatum.dominantCocharactersEquivDoubleCosetQuotient`: the bijection
  `X_*(T)⁺ ≃ 𝒢(O) \ 𝒢(K) / 𝒢(O)`.

## Main results

* `TauCeti.DynkinType.ChevalleyDatum.exists_eq_map_mul_torusPoints_zpow_mul_map`: the decomposition
  `g = k π^l k'` of a point of `𝒢(K)`, with `k` and `k'` in `𝒢(O)`.
* `TauCeti.DynkinType.ChevalleyDatum.eq_of_map_mul_torusPoints_zpow_mul_map_eq`: the dominant
  cocharacter `l` is unique, for every domain `O` in `K` and every nonunit `π` of `O`.
* `TauCeti.DynkinType.ChevalleyDatum.existsUnique_dominantCocharacters_mem_doubleCoset`: every point
  of `𝒢(K)` lies in the double coset of exactly one dominant cocharacter.

## References

* F. Bruhat, J. Tits, *Groupes réductifs sur un corps local. I*, Publ. Math. IHÉS 41 (1972),
  Proposition 4.4.3, p. 80.
* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 8.
-/

public section

open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

universe v w

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-! ### The product of the leading weight-block minors -/

/-- The product of the leading weight-block minors of a point, one for each basis vector. -/
local notation "Δ(" g ")" => Matrix.leadingBlockMinorProduct
  (orderedWeightBlock (DynkinType.weightDegree t ht) (ChevalleyDatum.weight D))
  (Units.val (Subtype.val g))

section MinorProd

variable {A : Type v} [CommRing A]

/-- The weight of the product of the leading weight-block minors, as a character of the torus. -/
private noncomputable def minorChar (s : Fin t.rank → Aˣ) : Aˣ :=
  ∏ j, torusCharacter s (D.weightLatticeBasis.repr
    (D.leadingBlockWeight (orderedWeightBlock (t.weightDegree ht) D.weight j)))

private theorem minorChar_inv (s : Fin t.rank → Aˣ) : D.minorChar s⁻¹ = (D.minorChar s)⁻¹ := by
  simp [minorChar, torusCharacter_inv]

private theorem minorProd_negativePoints_mul {v : D.points A} (hv : v ∈ D.negativePoints A)
    (g : D.points A) : Δ(v * g) = Δ(g) := by
  simp only [leadingBlockMinorProduct_eq_prod_leadingBlockMinor,
    D.leadingBlockMinor_mul_of_mem_negativePoints _ hv]

private theorem minorProd_mul_positivePoints (g : D.points A) {u : D.points A}
    (hu : u ∈ D.positivePoints A) : Δ(g * u) = Δ(g) := by
  simp only [leadingBlockMinorProduct_eq_prod_leadingBlockMinor,
    D.leadingBlockMinor_mul_of_mem_positivePoints _ _ hu]

private theorem minorProd_torusPoints_mul (s : Fin t.rank → Aˣ) (g : D.points A) :
    Δ(D.torusPoints A s * g) = D.minorChar s * Δ(g) := by
  simp only [leadingBlockMinorProduct_eq_prod_leadingBlockMinor, minorChar,
    leadingBlockMinor_torusPoints_mul, Units.coe_prod, Finset.prod_mul_distrib]

private theorem minorProd_mul_torusPoints (g : D.points A) (s : Fin t.rank → Aˣ) :
    Δ(g * D.torusPoints A s) = Δ(g) * D.minorChar s := by
  simp only [leadingBlockMinorProduct_eq_prod_leadingBlockMinor, minorChar,
    leadingBlockMinor_mul_torusPoints, Units.coe_prod, Finset.prod_mul_distrib]

private theorem minorProd_torusPoints (s : Fin t.rank → Aˣ) :
    Δ(D.torusPoints A s) = D.minorChar s := by
  simp only [leadingBlockMinorProduct_eq_prod_leadingBlockMinor, minorChar,
    leadingBlockMinor_torusPoints, Units.coe_prod]

private theorem minorProd_of_mem_negativePoints {v : D.points A} (hv : v ∈ D.negativePoints A) :
    Δ(v) = 1 := by
  simp only [leadingBlockMinorProduct_eq_prod_leadingBlockMinor,
    D.leadingBlockMinor_of_mem_negativePoints _ hv, Finset.prod_const_one]

private theorem minorProd_of_mem_positivePoints {u : D.points A} (hu : u ∈ D.positivePoints A) :
    Δ(u) = 1 := by
  simp only [leadingBlockMinorProduct_eq_prod_leadingBlockMinor,
    D.leadingBlockMinor_of_mem_positivePoints _ hu, Finset.prod_const_one]

/-- Moving a torus point across a positive point. -/
private theorem exists_positivePoints_mul_torusPoints_eq {u : D.points A}
    (hu : u ∈ D.positivePoints A) (s : Fin t.rank → Aˣ) :
    ∃ u' ∈ D.positivePoints A, u * D.torusPoints A s = D.torusPoints A s * u' :=
  ⟨(D.torusPoints A s)⁻¹ * u * D.torusPoints A s, by
    simpa using (Subgroup.mem_normalizer_iff.mp (D.range_torusPoints_le_normalizer_positivePoints A
      (inv_mem ⟨s, rfl⟩)) u).mp hu, by group⟩

/-- Moving a torus point across a negative point. -/
private theorem exists_torusPoints_mul_negativePoints_eq {v : D.points A}
    (hv : v ∈ D.negativePoints A) (s : Fin t.rank → Aˣ) :
    ∃ v' ∈ D.negativePoints A, D.torusPoints A s * v = v' * D.torusPoints A s :=
  ⟨D.torusPoints A s * v * (D.torusPoints A s)⁻¹,
    (Subgroup.mem_normalizer_iff.mp (D.range_torusPoints_le_normalizer_negativePoints A
      ⟨s, rfl⟩) v).mp hv, by group⟩

end MinorProd

/-! ### Uniqueness -/

section Uniqueness

variable {O : Type w} {K : Type v} [CommRing O] [Field K] {f : O →+* K}

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "ψ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) f

/-- If `π^l'` lies in the double coset of `π^l`, with `l'` dominant, then `⟨l, μ_a⟩ ≤ ⟨l', μ_a⟩` for
the weights `μ_a` of the leading weight-block minors. -/
private theorem dotProduct_leadingBlockWeight_le [IsLocalRing O] (hf : Function.Injective f)
    {p : O} (hp : ¬IsUnit p) {π : Kˣ} (hπ : (π : K) = f p) {l l' : Fin t.rank → ℤ}
    (hl' : l' ∈ D.dominantCocharacters) {k k' : D.points O}
    (h : D.torusPoints K (fun i ↦ π ^ l' i) = ψ k * D.torusPoints K (fun i ↦ π ^ l i) * ψ k')
    (a : Fin (Nat.card (Set.range D.weight))) :
    l ⬝ᵥ D.weightLatticeBasis.repr (D.leadingBlockWeight a) ≤
      l' ⬝ᵥ D.weightLatticeBasis.repr (D.leadingBlockWeight a) := by
  -- Write `k'⁻¹ = n y` with `y` in the big cell and `n` a word in the simple Weyl representatives.
  choose r hr using t.simplyConnectedWeylWordProd_surjective ht
  obtain ⟨w, hw⟩ := D.exists_inv_mul_mem_range_bigCellMul O
    (fun w ↦ ((r w).map (D.simpleWeylLift O)).prod) (fun w ↦ by
      rw [D.list_prod_map_simpleWeylLift, ← D.weylQuotientLift_simplyConnectedWeylWordProd, hr,
        weylSubgroupQuotientMulEquiv_weylQuotientLift]) k'⁻¹
  rw [coe_list_prod_simpleWeylLift] at hw
  generalize r w = w at hw
  set n := (w.map fun i ↦ D.weylElement (t.simpleIndex ht i) O 1).prod
  have hn : ψ n = (w.map fun i ↦ D.weylElement (t.simpleIndex ht i) K 1).prod :=
    D.map_list_prod_weylElement f w
  have hconj := (D.isCharacterMap_conj_inv_weylWord w K).map_apply fun i ↦ π ^ l' i
  rw [← hn] at hconj
  -- Evaluate `Δ_a` on `n⁻¹ π^l' n y = n⁻¹ k π^l`.
  have hmul : D.torusPoints K (torusPointMap (w.map D.simpleReflectionCharacterMap).prod
      fun i ↦ π ^ l' i) * ψ (n⁻¹ * k'⁻¹) =
        ψ (n⁻¹ * k) * D.torusPoints K (fun i ↦ π ^ l i) := by
    rw [← hconj, h]
    simp [mul_assoc]
  have key := congrArg (D.leadingBlockMinor a) hmul
  rw [leadingBlockMinor_torusPoints_mul, leadingBlockMinor_mul_torusPoints, leadingBlockMinor_map,
    leadingBlockMinor_map, torusCharacter_torusPointMap, torusCharacter_zpow,
    torusCharacter_zpow, ← dotProduct, ← dotProduct, Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val] at key
  obtain ⟨u, hu⟩ := D.mem_range_bigCellMul_iff_forall_isUnit_leadingBlockMinor.mp hw a
  refine le_trans ?_
    (D.dotProduct_list_prod_simpleReflectionCharacterMap_le_of_mem_dominantCocharacters hl'
      (fun i ↦ ?_) w)
  · -- The difference `m` of the two sides has `f p ^ m = f (Δ_a (n⁻¹ k) u⁻¹)`, so `0 ≤ m`.
    let := f.toAlgebra
    have := (faithfulSMul_iff_algebraMap_injective O K).mpr hf
    have hp0 : p ≠ 0 := by rintro rfl; exact π.ne_zero (by rw [hπ, map_zero])
    rw [← sub_nonneg, ← Submodule.algebraMap_zpow_mem_one_iff (E := K) hp0 hp, Submodule.mem_one]
    refine ⟨D.leadingBlockMinor a (n⁻¹ * k) * ↑u⁻¹, ?_⟩
    have hu' : f u * f ↑u⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    rw [← hu] at key
    set m := l ⬝ᵥ D.weightLatticeBasis.repr (D.leadingBlockWeight a)
    set m' := l' ⬝ᵥ (w.map D.simpleReflectionCharacterMap).prod
      (D.weightLatticeBasis.repr (D.leadingBlockWeight a))
    rw [RingHom.algebraMap_toAlgebra, ← hπ, zpow_sub₀ π.ne_zero,
      eq_div_iff (zpow_ne_zero _ π.ne_zero), map_mul]
    linear_combination -f ↑u⁻¹ * key + (π : K) ^ m' * hu'
  · simpa only [weightLatticeEmbedding_repr, t.coroot'_simpleIndex_apply ht] using
      D.coroot'_leadingBlockWeight_nonneg a (simpleIndex_mem_posRoots i)

/-- **The Cartan decomposition: uniqueness.** Let `f : O →+* K` be an injective homomorphism to a
field and `π` the image of a nonunit of `O`. Dominant cocharacters `l` and `l'` with
`π^l' = k π^l k'`, for `k` and `k'` in the image of `𝒢(O)`, are equal. -/
theorem eq_of_map_mul_torusPoints_zpow_mul_map_eq (hf : Function.Injective f) {p : O}
    (hp : ¬IsUnit p) {π : Kˣ} (hπ : (π : K) = f p) {l l' : Fin t.rank → ℤ}
    (hl : l ∈ D.dominantCocharacters) (hl' : l' ∈ D.dominantCocharacters) {k k' : D.points O}
    (h : ψ k * D.torusPoints K (fun i ↦ π ^ l i) * ψ k' = D.torusPoints K (fun i ↦ π ^ l' i)) :
    l = l' := by
  have := hf.isDomain f
  -- Replace `O` by its localization at a maximal ideal containing `p`.
  obtain ⟨m, hm, hpm⟩ := exists_max_ideal_of_mem_nonunits hp
  let e := algebraMap O (Localization.AtPrime m)
  have hunit (y : m.primeCompl) : IsUnit (f y) :=
    ((map_ne_zero_iff f hf).mpr fun h0 ↦ y.property (by rw [h0]; exact m.zero_mem)).isUnit
  let F : Localization.AtPrime m →+* K := IsLocalization.lift hunit
  have hF : F.comp e = f := IsLocalization.lift_comp hunit
  have hFinj : Function.Injective F := (IsLocalization.lift_injective_iff hunit).mpr fun x y ↦ by
    rw [hf.eq_iff, (IsLocalization.injective _ m.primeCompl_le_nonZeroDivisors).eq_iff]
  have hpe : ¬IsUnit (e p) := by
    rwa [IsLocalization.AtPrime.isUnit_to_map_iff _ m, Ideal.mem_primeCompl_iff, not_not]
  have hπ' : (π : K) = F (e p) := by rw [hπ, ← hF, RingHom.comp_apply]
  have hcomp (g : D.points O) : ψ g = (D.pointsPresentation (Localization.AtPrime m)).map
      (D.pointsPresentation K) F ((D.pointsPresentation O).map (D.pointsPresentation _) e g) := by
    rw [← hF, (D.pointsPresentation O).map_comp (D.pointsPresentation _), MonoidHom.comp_apply]
  rw [hcomp, hcomp] at h
  refine D.eq_of_forall_dotProduct_leadingBlockWeight_eq fun a ↦ le_antisymm
    (D.dotProduct_leadingBlockWeight_le hFinj hpe hπ' hl' h.symm a) ?_
  exact D.dotProduct_leadingBlockWeight_le hFinj hpe hπ' hl
    (k := ((D.pointsPresentation O).map (D.pointsPresentation _) e k)⁻¹)
    (k' := ((D.pointsPresentation O).map (D.pointsPresentation _) e k')⁻¹)
    (by rw [← h, map_inv, map_inv]; group) a

end Uniqueness

variable {O : Type w} {K : Type v} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K]

/-- The map `𝒢(O) → 𝒢(K)`. -/
local notation "φ" => GeneralLinear.IntegralPointsPresentation.map (D.pointsPresentation O)
  (D.pointsPresentation K) (algebraMap O K)

/-! ### Existence -/

section Existence

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- If an integral point has big-cell factorization `v t u` over `K`, and the inverse of the
character of `t` is integral, then `v` and `u` are integral. -/
private theorem mem_range_of_map_eq_mul {k : D.points O} {v u : D.points K}
    (hv : v ∈ D.negativePoints K) (hu : u ∈ D.positivePoints K) {s : Fin t.rank → Kˣ}
    (hk : φ k = v * D.torusPoints K s * u) {c : O}
    (hc : algebraMap O K c = ((D.minorChar s)⁻¹ : Kˣ)) :
    v ∈ (φ).range ∧ u ∈ (φ).range := by
  have hF : Δ(φ k) = D.minorChar s := by
    rw [hk, D.minorProd_mul_positivePoints _ hu, D.minorProd_negativePoints_mul hv,
      minorProd_torusPoints]
  rw [GeneralLinear.IntegralPointsPresentation.coe_map, Matrix.GeneralLinearGroup.val_map_apply,
    Matrix.leadingBlockMinorProduct_map] at hF
  have hunit : IsUnit Δ(k) := .of_mul_eq_one c (IsFractionRing.injective O K (by
    rw [map_mul, hF, hc, Units.mul_inv, map_one]))
  obtain ⟨v₀, hv₀, r, u₀, hu₀, rfl⟩ := D.mem_range_bigCellMul_iff.mp
    (D.mem_range_bigCellMul_iff_isUnit_leadingBlockMinorProduct.mpr hunit)
  rw [map_mul, map_mul, map_torusPoints] at hk
  obtain ⟨rfl, -, rfl⟩ := D.eq_of_negativePoints_mul_torusPoints_mul_positivePoints_eq
    (D.map_negativePoints_le _ ⟨v₀, hv₀, rfl⟩) hv (D.map_positivePoints_le _ ⟨u₀, hu₀, rfl⟩) hu hk
  exact ⟨⟨v₀, rfl⟩, ⟨u₀, rfl⟩⟩

/-- The values of the product of the minors on `𝒢(O) g 𝒢(O)` have a common denominator. -/
private theorem exists_forall_algebraMap_eq_mul_minorProd (g : D.points K) :
    ∃ b : O, b ≠ 0 ∧ ∀ k k' : D.points O, ∃ c : O,
      algebraMap O K c = algebraMap O K b * Δ(φ k * g * φ k') := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun p : Fin D.dim × Fin D.dim ↦ g.val.val p.1 p.2
  choose M hM using hb
  let N : Matrix (Fin D.dim) (Fin D.dim) O := .of fun i j ↦ M (i, j)
  have hN : N.map (algebraMap O K) = algebraMap O K b • g.val.val := by
    ext i j
    simp only [N, Matrix.map_apply, Matrix.of_apply, hM, Matrix.smul_apply, algebraMap_smul]
  let q (j i : Fin D.dim) : Prop := orderedWeightBlock (t.weightDegree ht) D.weight i ≤
    orderedWeightBlock (t.weightDegree ht) D.weight j
  refine ⟨∏ j, (b : O) ^ Fintype.card {i // q j i},
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (nonZeroDivisors.coe_ne_zero b),
    fun k k' ↦ ⟨Matrix.leadingBlockMinorProduct (orderedWeightBlock (t.weightDegree ht) D.weight)
      (k.val.val * N * k'.val.val), ?_⟩⟩
  have hφ (k : D.points O) : (φ k).val.val = k.val.val.map (algebraMap O K) := by
    rw [GeneralLinear.IntegralPointsPresentation.coe_map, Matrix.GeneralLinearGroup.val_map_apply]
  have h : (k.val.val * N * k'.val.val).map (algebraMap O K) =
      algebraMap O K b • (φ k * g * φ k').val.val := by
    simp only [Matrix.map_mul, hN, Subgroup.coe_mul, Units.val_mul, hφ, Matrix.mul_smul,
      Matrix.smul_mul]
  rw [← Matrix.leadingBlockMinorProduct_map, h, Matrix.leadingBlockMinorProduct_def,
    Matrix.leadingBlockMinorProduct_def, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_pow, ← Matrix.det_smul]
  exact congrArg Matrix.det (Matrix.ext fun _ _ ↦ by
    simp only [Matrix.toBlock_apply, Matrix.smul_apply])

/-- In every double coset of `𝒢(O)` in `𝒢(K)` the product of the minors takes a nonzero value that
divides all its other values. -/
private theorem exists_minorProd_ne_zero_forall_dvd (g : D.points K) :
    ∃ k k' : D.points O, Δ(φ k * g * φ k') ≠ 0 ∧
      ∀ e e' : D.points O, ∃ c : O, Δ(φ e * (φ k * g * φ k') * φ e') =
        algebraMap O K c * Δ(φ k * g * φ k') := by
  obtain ⟨b, hb, hint⟩ := D.exists_forall_algebraMap_eq_mul_minorProd (O := O) g
  have hb' : algebraMap O K b ≠ 0 := by simpa using hb
  -- Take a value of least valuation.
  obtain ⟨c, ⟨k, k', hc⟩, hmin⟩ := exists_minimalFor_of_wellFoundedLT (fun c : O ↦
    ∃ k k' : D.points O, algebraMap O K c = algebraMap O K b * Δ(φ k * g * φ k'))
    (IsDiscreteValuationRing.addVal O) ((hint 1 1).imp fun c hc ↦ ⟨1, 1, hc⟩)
  have hmul (e e' : D.points O) : ∃ d : O, Δ(φ e * g * φ e') =
        algebraMap O K d * Δ(φ k * g * φ k') := by
    obtain ⟨c', hc'⟩ := hint e e'
    obtain ⟨d, rfl⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.mp
      ((le_total _ _).elim id (hmin ⟨e, e', hc'⟩))
    exact ⟨d, mul_left_cancel₀ hb' (by rw [← hc', map_mul, hc]; ring)⟩
  refine ⟨k, k', fun h0 ↦ ?_, fun e e' ↦ ?_⟩
  · -- By the Iwasawa decomposition the product of the minors is nonzero somewhere.
    obtain ⟨v, hv, s, e, -, hge⟩ := D.exists_mem_negativePoints_mul_torusPoints_mul_map_eq O g
    obtain ⟨d, hd⟩ := hmul 1 e⁻¹
    rw [h0, mul_zero, ← hge, map_one, one_mul, map_inv, mul_inv_cancel_right,
      D.minorProd_negativePoints_mul hv, minorProd_torusPoints] at hd
    exact Units.ne_zero _ hd
  · obtain ⟨d, hd⟩ := hmul (e * k) (k' * e')
    exact ⟨d, by rw [← hd, map_mul, map_mul]; simp only [mul_assoc]⟩

/-- Suppose that the product of the minors at a point `v t u` of the big cell divides all its values
on the double coset. Then `v` is integral, by the Iwasawa decomposition of `v⁻¹`. -/
private theorem negativePoints_mem_range_of_forall_dvd {v u : D.points K} {s : Fin t.rank → Kˣ}
    (hv : v ∈ D.negativePoints K) (hu : u ∈ D.positivePoints K)
    (hdvd : ∀ e e' : D.points O, ∃ c : O,
      Δ(φ e * (v * D.torusPoints K s * u) * φ e') = algebraMap O K c * D.minorChar s) :
    v ∈ (φ).range := by
  obtain ⟨b, hb, e, -, h⟩ := D.exists_mem_borelSubgroup_mul_map_eq O v⁻¹
  obtain ⟨u₁, hu₁, s₁, rfl⟩ := (D.mem_borelSubgroup_iff K).mp hb
  replace h : v = (φ e)⁻¹ * (D.torusPoints K s₁)⁻¹ * u₁⁻¹ := by
    rw [← inv_inv v, ← h]
    group
  obtain ⟨c, hc⟩ := hdvd e 1
  obtain ⟨u₂, hu₂, h₂⟩ := D.exists_positivePoints_mul_torusPoints_eq hu₁ s₁
  obtain ⟨u₃, hu₃, h₃⟩ := D.exists_positivePoints_mul_torusPoints_eq (inv_mem hu₁) s
  refine (D.mem_range_of_map_eq_mul (k := e⁻¹) (s := s₁) (c := c) hv hu₂ ?_ ?_).1
  · rw [mul_assoc, ← h₂, map_inv, h]
    group
  · have hev : φ e * (v * D.torusPoints K s * u) * φ 1 =
        D.torusPoints K s₁⁻¹ * (D.torusPoints K s * (u₃ * u)) := by
      rw [← mul_assoc (D.torusPoints K s), ← h₃, h]
      simp [mul_assoc]
    rw [hev, minorProd_torusPoints_mul, minorProd_torusPoints_mul,
      D.minorProd_of_mem_positivePoints (mul_mem hu₃ hu), mul_one, minorChar_inv] at hc
    exact (mul_right_cancel₀ (Units.ne_zero _) hc).symm

/-- Suppose that the product of the minors at a point `v t u` of the big cell divides all its values
on the double coset. Then `u` is integral, by the opposite Iwasawa decomposition of `u`. -/
private theorem positivePoints_mem_range_of_forall_dvd {v u : D.points K} {s : Fin t.rank → Kˣ}
    (hv : v ∈ D.negativePoints K) (hu : u ∈ D.positivePoints K)
    (hdvd : ∀ e e' : D.points O, ∃ c : O,
      Δ(φ e * (v * D.torusPoints K s * u) * φ e') = algebraMap O K c * D.minorChar s) :
    u ∈ (φ).range := by
  obtain ⟨v₁, hv₁, s₁, e, -, h⟩ := D.exists_mem_negativePoints_mul_torusPoints_mul_map_eq O u
  obtain ⟨c, hc⟩ := hdvd 1 e⁻¹
  obtain ⟨v₂, hv₂, h₂⟩ := D.exists_torusPoints_mul_negativePoints_eq (inv_mem hv₁) s₁⁻¹
  obtain ⟨v₃, hv₃, h₃⟩ := D.exists_torusPoints_mul_negativePoints_eq hv₁ s
  refine (D.mem_range_of_map_eq_mul (k := e) (s := s₁⁻¹) (c := c) hv₂ hu ?_ ?_).2
  · rw [← h₂, ← h, map_inv]
    group
  · have hue : φ 1 * (v * D.torusPoints K s * u) * φ e⁻¹ =
        v * v₃ * D.torusPoints K s * D.torusPoints K s₁ := by
      rw [mul_assoc v v₃, ← h₃, ← h]
      simp [mul_assoc]
    rw [hue, minorProd_mul_torusPoints, minorProd_mul_torusPoints,
      D.minorProd_of_mem_negativePoints (mul_mem hv hv₃), one_mul, mul_comm] at hc
    rw [minorChar_inv, inv_inv]
    exact (mul_right_cancel₀ (Units.ne_zero _) hc).symm

/-- Every double coset of `𝒢(O)` in `𝒢(K)` contains a torus point at which the product of the minors
divides all its other values on the double coset. -/
private theorem exists_eq_map_mul_torusPoints_mul_map_forall_dvd (g : D.points K) :
    ∃ s : Fin t.rank → Kˣ, (∃ k k' : D.points O, g = φ k * D.torusPoints K s * φ k') ∧
      ∀ e e' : D.points O, ∃ c : O,
        Δ(φ e * D.torusPoints K s * φ e') = algebraMap O K c * D.minorChar s := by
  obtain ⟨k, k', hne, hdvd⟩ := D.exists_minorProd_ne_zero_forall_dvd (O := O) g
  obtain ⟨v, hv, s, u, hu, hvu⟩ := D.mem_range_bigCellMul_iff.mp
    (D.mem_range_bigCellMul_iff_isUnit_leadingBlockMinorProduct.mpr hne.isUnit)
  have hF : Δ(v * D.torusPoints K s * u) = D.minorChar s := by
    rw [D.minorProd_mul_positivePoints _ hu, D.minorProd_negativePoints_mul hv,
      minorProd_torusPoints]
  rw [← hvu, hF] at hdvd
  obtain ⟨v₀, rfl⟩ := D.negativePoints_mem_range_of_forall_dvd hv hu hdvd
  obtain ⟨u₀, rfl⟩ := D.positivePoints_mem_range_of_forall_dvd hv hu hdvd
  refine ⟨s, ⟨k⁻¹ * v₀, u₀ * k'⁻¹, ?_⟩, fun e e' ↦ ?_⟩
  · have hg' : g = (φ k)⁻¹ * (φ k * g * φ k') * (φ k')⁻¹ := by group
    rw [hg', ← hvu]
    simp [mul_assoc]
  · obtain ⟨c, hc⟩ := hdvd (e * v₀⁻¹) (u₀⁻¹ * e')
    exact ⟨c, by rw [← hc]; simp [mul_assoc]⟩

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] in
/-- If the product of the minors at a torus point divides all its values on the double coset, then a
negative power of every simple root is integral at this torus point. -/
private theorem exists_algebraMap_eq_torusCharacter_simpleRoot_zpow_neg {s : Fin t.rank → Kˣ}
    (hdvd : ∀ e e' : D.points O, ∃ c : O,
      Δ(φ e * D.torusPoints K s * φ e') = algebraMap O K c * D.minorChar s)
    (i : Fin t.rank) : ∃ n : ℤ, 0 < n ∧ ∃ c : O, algebraMap O K c =
      (torusCharacter s (D.coordinateRoot (t.simpleIndex ht i)) ^ (-n) : Kˣ) := by
  have hchar : D.minorChar (D.simpleReflectionTorusParameter i K s) = D.minorChar s /
      torusCharacter s (D.coordinateRoot (t.simpleIndex ht i)) ^
        ∑ j, (D.leadingBlockWeight (orderedWeightBlock (t.weightDegree ht) D.weight j) :
          Fin t.rank → ℤ) i := by
    simp only [minorChar, torusCharacter_simpleReflectionTorusParameter, Finset.prod_div_distrib,
      Finset.prod_zpow_eq_zpow_sum]
  obtain ⟨c, hc⟩ := hdvd (D.weylElement (t.simpleIndex ht i) O 1)
    (D.weylElement (t.simpleIndex ht i) O 1)⁻¹
  rw [map_inv, D.pointsPresentation_map_weylElement, map_one, weylElement_conj_torusPoints,
    minorProd_torusPoints, hchar] at hc
  refine ⟨∑ j, (D.leadingBlockWeight (orderedWeightBlock (t.weightDegree ht) D.weight j) :
    Fin t.rank → ℤ) i, ?_, c, ?_⟩
  · -- All `μ_a` are nonnegative on the simple coroot, and one of them is positive.
    simp only [← t.coroot'_simpleIndex_apply ht i]
    obtain ⟨a, ha⟩ := D.exists_coroot'_leadingBlockWeight_pos (simpleIndex_mem_posRoots i)
    obtain ⟨j, rfl⟩ := orderedWeightBlock_surjective (t.weightDegree ht) D.weight a
    exact Finset.sum_pos' (fun j _ ↦ D.coroot'_leadingBlockWeight_nonneg _
      (simpleIndex_mem_posRoots i)) ⟨j, Finset.mem_univ j, ha⟩
  · refine (mul_right_cancel₀ (D.minorChar s).ne_zero ?_).symm
    simp [← hc, div_eq_mul_inv, mul_comm]

/-- **The Cartan decomposition: existence.** Let `π` be a uniformizer of a discrete valuation ring
`O` with fraction field `K`. Every point of `𝒢(K)` is a product `k π^l k'` with `l` a dominant
cocharacter and `k`, `k'` in the image of `𝒢(O)`. -/
theorem exists_eq_map_mul_torusPoints_zpow_mul_map {p : O} (hp : Irreducible p) {π : Kˣ}
    (hπ : (π : K) = algebraMap O K p) (g : D.points K) :
    ∃ l ∈ D.dominantCocharacters, ∃ k k' : D.points O,
      g = φ k * D.torusPoints K (fun i ↦ π ^ l i) * φ k' := by
  obtain ⟨s, ⟨k, k', hgs⟩, hdvd⟩ :=
    D.exists_eq_map_mul_torusPoints_mul_map_forall_dvd (O := O) g⁻¹
  -- Split `s` into a power of the uniformizer and units of `O`.
  have hs (i : Fin t.rank) : ∃ (n : ℤ) (u : Oˣ), s i = π ^ n * Units.map (algebraMap O K) u := by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hp
      (s i).ne_zero
    exact ⟨n, u, Units.ext (by simp [hu, hπ, Units.smul_def, Algebra.smul_def, mul_comm])⟩
  choose l r hr using hs
  obtain rfl : s = (fun i ↦ π ^ l i) * fun i ↦ Units.map (algebraMap O K) (r i) := funext hr
  refine ⟨-l, D.mem_dominantCocharacters_iff.mpr fun i ↦ ?_, k'⁻¹, D.torusPoints O r⁻¹ * k⁻¹, ?_⟩
  · obtain ⟨n, hn, c, hc⟩ := D.exists_algebraMap_eq_torusCharacter_simpleRoot_zpow_neg hdvd i
    have h : 0 ≤ (l ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i)) * -n := by
      rw [← Submodule.algebraMap_zpow_mem_one_iff (E := K) hp.ne_zero hp.not_isUnit,
        Submodule.mem_one]
      -- Cancel the unit part `u` of the character.
      set m := l ⬝ᵥ D.coordinateRoot (t.simpleIndex ht i)
      let u := torusCharacter r (D.coordinateRoot (t.simpleIndex ht i))
      let U : Kˣ := Units.map (algebraMap O K : O →* K) u
      have hχ : torusCharacter
          ((fun i ↦ π ^ l i) * fun i ↦ Units.map (algebraMap O K : O →* K) (r i))
          (D.coordinateRoot (t.simpleIndex ht i)) = π ^ m * U := by
        rw [torusCharacter_mul, torusCharacter_zpow, ← map_torusCharacter, ← dotProduct]
      have hU : algebraMap O K ↑(u ^ n) = (U ^ n : Kˣ) := by
        rw [← map_zpow, Units.coe_map, MonoidHom.coe_ofClass]
      have hcancel : (π ^ m * U) ^ (-n) * U ^ n = π ^ (m * -n) := by
        rw [mul_zpow, zpow_mul, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      refine ⟨c * ↑(u ^ n), ?_⟩
      rw [map_mul, hc, hχ, hU, ← hπ, ← Units.val_mul, hcancel, Units.val_zpow_eq_zpow_val]
    rw [neg_dotProduct]
    nlinarith
  · have hT : D.torusPoints K (fun i ↦ π ^ (-l) i) * φ (D.torusPoints O r⁻¹) =
        (D.torusPoints K ((fun i ↦ π ^ l i) * fun i ↦ Units.map (algebraMap O K) (r i)))⁻¹ := by
      rw [map_torusPoints, ← map_mul, ← map_inv]
      congr 1
      funext i
      simp [mul_comm]
    rw [map_mul φ, ← mul_assoc, mul_assoc (φ k'⁻¹), hT, ← inv_inv g, hgs]
    simp [mul_assoc]

end Existence

/-! ### Double cosets -/

section DoubleCoset

/-- **The Cartan decomposition of a split semisimple Chevalley group.** Let `π` be a uniformizer of
a discrete valuation ring `O` with fraction field `K`. Every point of `𝒢(K)` lies in the double
coset `𝒢(O) π^l 𝒢(O)` of exactly one dominant cocharacter `l`. -/
theorem existsUnique_dominantCocharacters_mem_doubleCoset {p : O} (hp : Irreducible p) {π : Kˣ}
    (hπ : (π : K) = algebraMap O K p) (g : D.points K) :
    ∃! l : D.dominantCocharacters, g ∈ DoubleCoset.doubleCoset
      (D.torusPoints K (fun i ↦ π ^ (l : Fin t.rank → ℤ) i)) (φ).range (φ).range := by
  obtain ⟨l, hl, k, k', hg⟩ := D.exists_eq_map_mul_torusPoints_zpow_mul_map hp hπ g
  refine ⟨⟨l, hl⟩, DoubleCoset.mem_doubleCoset.mpr ⟨_, ⟨k, rfl⟩, _, ⟨k', rfl⟩, hg⟩, ?_⟩
  rintro ⟨l', hl'⟩ h
  obtain ⟨_, ⟨m, rfl⟩, _, ⟨m', rfl⟩, h⟩ := DoubleCoset.mem_doubleCoset.mp h
  refine Subtype.ext (D.eq_of_map_mul_torusPoints_zpow_mul_map_eq (IsFractionRing.injective O K)
    hp.not_isUnit hπ hl' hl (k := k⁻¹ * m) (k' := m' * k'⁻¹) ?_)
  have hT : D.torusPoints K (fun i ↦ π ^ l i) = (φ k)⁻¹ * g * (φ k')⁻¹ := by
    rw [hg]
    group
  rw [hT, h]
  simp [mul_assoc]

/-- **The Cartan decomposition as a bijection** `X_*(T)⁺ ≃ 𝒢(O) \ 𝒢(K) / 𝒢(O)`, sending a dominant
cocharacter `l` to the double coset of `π^l`. -/
noncomputable def dominantCocharactersEquivDoubleCosetQuotient {p : O} (hp : Irreducible p)
    {π : Kˣ} (hπ : (π : K) = algebraMap O K p) :
    D.dominantCocharacters ≃
      DoubleCoset.Quotient ((φ).range : Set (D.points K)) ((φ).range : Set (D.points K)) :=
  .ofBijective
    (fun l ↦ DoubleCoset.mk _ _ (D.torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i)) <| by
    refine Function.bijective_iff_existsUnique _ |>.mpr fun q ↦ ?_
    obtain ⟨g, rfl⟩ : ∃ g, DoubleCoset.mk (φ).range (φ).range g = q :=
      ⟨q.out, DoubleCoset.out_eq' q⟩
    refine (existsUnique_congr fun l ↦ ?_).mp
      (D.existsUnique_dominantCocharacters_mem_doubleCoset hp hπ g)
    rw [DoubleCoset.eq]
    simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]

-- Not a `simp` lemma: the left-hand side is not in simp normal form, since `MonoidHom.coe_range`
-- rewrites the subgroups in its type.
/-- The bijection of the Cartan decomposition sends `l` to the double coset of `π^l`. -/
theorem dominantCocharactersEquivDoubleCosetQuotient_apply {p : O} (hp : Irreducible p)
    {π : Kˣ} (hπ : (π : K) = algebraMap O K p) (l : D.dominantCocharacters) :
    D.dominantCocharactersEquivDoubleCosetQuotient hp hπ l =
      DoubleCoset.mk (φ).range (φ).range
        (D.torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i) :=
  (rfl)

/-- The inverse of the bijection of the Cartan decomposition sends the double coset of `g` to the
dominant cocharacter `l` with `g ∈ 𝒢(O) π^l 𝒢(O)`. -/
theorem dominantCocharactersEquivDoubleCosetQuotient_symm_mk_eq_iff {p : O} (hp : Irreducible p)
    {π : Kˣ} (hπ : (π : K) = algebraMap O K p) {g : D.points K} {l : D.dominantCocharacters} :
    (D.dominantCocharactersEquivDoubleCosetQuotient hp hπ).symm
        (DoubleCoset.mk (φ).range (φ).range g) = l ↔
      g ∈ DoubleCoset.doubleCoset (D.torusPoints K fun i ↦ π ^ (l : Fin t.rank → ℤ) i)
        (φ).range (φ).range := by
  rw [Equiv.symm_apply_eq, dominantCocharactersEquivDoubleCosetQuotient_apply, eq_comm,
    DoubleCoset.eq]
  simp only [DoubleCoset.mem_doubleCoset, SetLike.mem_coe]

end DoubleCoset

end TauCeti.DynkinType.ChevalleyDatum
