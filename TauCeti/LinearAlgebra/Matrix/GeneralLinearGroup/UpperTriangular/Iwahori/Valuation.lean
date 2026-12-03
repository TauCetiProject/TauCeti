/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.Integers

/-!
# Valuation characterization and normaliser of pro-`p` Iwahori subgroups

Let `K` be a field with a valuation subring `A`, and let `I₁ ⊆ GL_m(K)` be the image of the
pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m A` of `GL_m(A)`. Call a diagonal matrix `diagGL t`
*dominant* when its entries have weakly increasing multiplicative valuations
(`i ≤ j → A.valuation (t i) ≤ A.valuation (t j)`). This file characterizes membership in `I₁`
through the valuation of `A` and establishes diagonal conjugation, splitting, normaliser, and
transvection membership properties:

* `TauCeti.mem_map_iwahoriOne_iff`: membership in `I₁` via entrywise valuation bounds.
* `TauCeti.diagGL_mem_map_iwahoriOne_iff`: membership of a diagonal matrix in `I₁`.
* `TauCeti.diagGL_mul_mul_inv_mem_map_iwahoriOne_of_isUpperTriangular`: for dominant `diagGL t`
  and upper-triangular `u ∈ I₁`, `diagGL t * u * (diagGL t)⁻¹ ∈ I₁`.
* `TauCeti.diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular`: for dominant `diagGL t`
  and lower-triangular `l ∈ I₁`, `(diagGL t)⁻¹ * l * diagGL t ∈ I₁`.
* `ValuationSubring.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul` and
  `ValuationSubring.exists_map_iwahoriOne_split`: Iwahori factorization and uniform dominant
  splitting of elements of `I₁`.
* `TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne` and
  `TauCeti.valuation_eq_one_of_diagGL_mem_map_iwahoriOne`: every diagonal entry of `g ∈ I₁`
  (in particular each entry `t i` of `diagGL t ∈ I₁`) has valuation `1`.
* `TauCeti.diagGL_mem_dominantDiagSubmonoid_of_mem_map_iwahoriOne`: every diagonal matrix in `I₁`
  lies in `A.valuation.dominantDiagSubmonoid m`.
* `TauCeti.transvectionUnit_mem_map_iwahoriOne_iff`: a transvection `1 + c E_{ij}`
  (`i ≠ j`) lies in `I₁` iff `v(c) ≤ 1` when `i < j`, and `v(c) < 1` when `j < i`.
* `TauCeti.transvectionUnit_mem_map_iwahoriOne`: the sufficient condition `v w < 1`, or
  `v w ≤ 1` with `i < j`, for a transvection `x_{ij}(w)` to lie in `I₁`.
* `TauCeti.monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne` and
  `TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff`: a diagonal matrix `diagGL t` normalising `I₁`
  has weakly increasing entry valuations, and in fact normalises `I₁` iff all of its diagonal
  entries share a common valuation.
* `ValuationSubring.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne`: for a uniformizer `ϖ` and
  `a : Fin N`, `permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` conjugates `I₁` into `I₁`.
* `TauCeti.mem_map_parahoricSubgroup_iff`: valuation criterion for membership in the image
  of `parahoricSubgroup τ (maximalIdeal A)` in `GL_m(K)`.
* `ValuationSubring.conj_diagGL_mulSingle_mem_map_parahoricSubgroup`: conjugating an element of the
  line-stabilizer parahoric subgroup at an index `b` whose `b`-row vanishes off `(b, b)` by
  `diagGL (Pi.mulSingle b ϖ)` (`v ϖ ≤ 1`) keeps it in the line-stabilizer parahoric subgroup.
* `ValuationSubring.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne`: over a field `K` with a
  multiplicatively Archimedean valuation subring `A` and `s : m → Kˣ` with strictly increasing
  entry valuations, conjugating an upper-triangular `u : GL m K` with diagonal entries congruent
  to `1` modulo the maximal ideal by `diagGL (s ^ k)` eventually lands in `I₁`.

## References

* Adapted from `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.v_diag_eq_one_of_mem_proIwahori`, `New.diagGL_conj_mem_proIwahori_of_v_eq_one`, and
  `New.transvectionGL_mem_proIwahori`.
* `ValuationSubring.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne` is adapted from
  `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.conj_finCycle_inv_mul_diagGL_mem_proIwahori`.
* `ValuationSubring.conj_diagGL_mulSingle_mem_map_parahoricSubgroup` is adapted from
  `New.Patching.conj_diagGL_mulSingle_zero_mem_blockParahoric` in
  `src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized to
  any valuation subring `A` of a field `K`, any finite index type `m` with a chosen index `b`, and
  any `ϖ : Kˣ` with `A.valuation ϖ ≤ 1`.
* `ValuationSubring.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne` is adapted from the
  pro-`p` Iwahori contraction step of `New.IsExponent.eventually_apply_diagGL_pow_eq_zero` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC), generalized to
  `[MulArchimedean A.ValueGroupˣ]`.
-/

public section

namespace TauCeti

open Matrix

variable {K : Type*} [Field K] (A : ValuationSubring K) {m : Type*} [Fintype m] [LinearOrder m]

/-- **Membership in the pro-`p` Iwahori subgroup of `GL_m(K)`.** An invertible matrix over `K`
comes from the pro-`p` Iwahori subgroup of `GL_m(𝒪)` exactly when all its entries are integral,
its entries below the diagonal lie in the maximal ideal, and its diagonal entries are congruent
to `1` modulo the maximal ideal, all measured by the valuation of `𝒪`. -/
theorem mem_map_iwahoriOne_iff {g : GL m K} :
    g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      (∀ i j, A.valuation (g i j) ≤ 1) ∧ (∀ ⦃i j⦄, j < i → A.valuation (g i j) < 1) ∧
        ∀ i, A.valuation (g i i - 1) < 1 := by
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨hklow, hkdiag⟩ := mem_upperUnitriangularCongruenceSubgroup_iff.mp hk
    refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · rw [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply]
      exact A.valuation_le_one _
    · rw [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply]
      exact (A.valuation_lt_one_iff _).mp (hklow hji)
    · rw [GeneralLinearGroup.map_apply, ← map_one (algebraMap A K), ← map_sub,
        ValuationSubring.algebraMap_apply]
      exact (A.valuation_lt_one_iff _).mp (hkdiag i)
  · rintro ⟨h1, hlow, hdiag⟩
    let M : Matrix m m A := of fun i j ↦ ⟨g i j, (A.valuation_le_one_iff _).mp (h1 i j)⟩
    have hM (i j : m) : ((M i j : A) : K) = g i j := rfl
    have hlowM : ∀ ⦃i j⦄, j < i → M i j ∈ IsLocalRing.maximalIdeal A := fun i j hji ↦
      (A.valuation_lt_one_iff _).mpr (by rw [hM]; exact hlow hji)
    have hdiagM : ∀ i, M i i - 1 ∈ IsLocalRing.maximalIdeal A := fun i ↦
      (A.valuation_lt_one_iff _).mpr (by
        rw [← ValuationSubring.algebraMap_apply, map_sub, map_one,
          ValuationSubring.algebraMap_apply, hM]
        exact hdiag i)
    obtain ⟨k, hk, hkM⟩ := exists_mem_upperUnitriangularCongruenceSubgroup_coe_eq
      (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge hlowM hdiagM
    refine ⟨k, hk, ?_⟩
    ext i j
    rw [GeneralLinearGroup.map_apply, ValuationSubring.algebraMap_apply, hkM, hM]

/-- A diagonal matrix lies in the pro-`p` Iwahori subgroup of `GL m K` exactly when every diagonal
entry satisfies `v (t i - 1) < 1`. -/
theorem diagGL_mem_map_iwahoriOne_iff {t : m → Kˣ} :
    diagGL t ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      ∀ i : m, A.valuation ((t i : K) - 1) < 1 := by
  rw [mem_map_iwahoriOne_iff]
  constructor
  · rintro ⟨-, -, hdiag⟩
    simpa [diagGL_coe] using hdiag
  · intro hdiag
    refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ by simpa [diagGL_coe] using hdiag i⟩
    · by_cases hij : i = j
      · subst hij
        simpa [diagGL_coe, add_sub_cancel] using (A.valuation.map_one_add_of_lt (hdiag i)).le
      · simp [hij]
    · simp [hji.ne']

/-- Conjugating an upper-triangular element of `I₁` by a dominant diagonal matrix keeps it in
`I₁`. -/
theorem diagGL_mul_mul_inv_mem_map_iwahoriOne_of_isUpperTriangular {t : m → Kˣ}
    (ht : Monotone fun i ↦ A.valuation (t i : K)) {u : GL m K}
    (hu : u ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
    (hutri : (u : Matrix m m K).IsUpperTriangular) :
    diagGL t * u * (diagGL t)⁻¹ ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨h1, -, hdiag⟩ := (mem_map_iwahoriOne_iff A).mp hu
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [diagGL_mul_mul_inv_apply]
    rcases lt_or_ge j i with hji | hij
    · simp [hutri hji]
    · rw [Units.val_inv_eq_inv_val]
      exact (A.valuation.map_mul_mul_inv_le (ht hij)).trans (h1 i j)
  · rw [diagGL_mul_mul_inv_apply, hutri hji]
    simp
  · rw [diagGL_mul_mul_inv_apply_self]
    exact hdiag i

/-- Conjugating a lower-triangular element of `I₁` by the inverse of a dominant diagonal matrix
keeps it in `I₁`. -/
theorem diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular {t : m → Kˣ}
    (ht : Monotone fun i ↦ A.valuation (t i : K)) {l : GL m K}
    (hl : l ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)))
    (hltri : (l : Matrix m m K).IsLowerTriangular) :
    (diagGL t)⁻¹ * l * diagGL t ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨h1, hlow, hdiag⟩ := (mem_map_iwahoriOne_iff A).mp hl
  have hinv : (diagGL t)⁻¹ = diagGL t⁻¹ := (map_inv diagGL t).symm
  have hinv_inv : diagGL t = (diagGL t⁻¹)⁻¹ := by rw [map_inv, inv_inv]
  rw [hinv, hinv_inv, mem_map_iwahoriOne_iff]
  have hstep (i j : m) (hji : j ≤ i) :
      A.valuation (((t⁻¹ i : Kˣ) : K) * l i j * ((t⁻¹ j)⁻¹ : Kˣ)) ≤ A.valuation (l i j) := by
    have heq : ((t⁻¹ i : Kˣ) : K) * l i j * ((t⁻¹ j)⁻¹ : Kˣ) = (t j : K) * l i j * (t i : K)⁻¹ := by
      simp [Pi.inv_apply, Units.val_inv_eq_inv_val]
      ring
    rw [heq]
    exact A.valuation.map_mul_mul_inv_le (ht hji)
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [diagGL_mul_mul_inv_apply]
    rcases lt_or_ge i j with hij | hji
    · simp [hltri hij]
    · exact (hstep i j hji).trans (h1 i j)
  · rw [diagGL_mul_mul_inv_apply]
    exact (hstep i j hji.le).trans_lt (hlow hji)
  · rw [diagGL_mul_mul_inv_apply_self]
    exact hdiag i

/-- **Iwahori factorization of `I₁` in `GL_m(K)`.** Every `g` in the image `I₁` of the pro-`p`
Iwahori subgroup of `GL_m(𝒪)` admits an upper-unitriangular factor `u ∈ I₁` such that `u⁻¹ * g`
is lower triangular (and lies in `I₁`). -/
theorem _root_.ValuationSubring.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul
    {g : GL m K} (hg : g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ u ∈ upperUnitriangularGroup m K,
      u ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ∧
      ((u⁻¹ * g : GL m K) : Matrix m m K).IsLowerTriangular := by
  obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
  obtain ⟨u', hu', hl⟩ := TauCeti.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul
    (IsLocalRing.ringJacobson_eq_maximalIdeal A).ge (iwahoriOne_le_iwahori hg')
  have hu'1 : u' ∈ iwahoriOne m A := by
    rw [← upperUnitriangularCongruenceSubgroup_bot] at hu'
    exact upperUnitriangularCongruenceSubgroup_mono bot_le hu'
  have hu : GeneralLinearGroup.map (algebraMap A K) u' ∈ upperUnitriangularGroup m K := by
    simpa only [UpperUnitriangularGroup.coe_map] using
      (UpperUnitriangularGroup.map (algebraMap A K) ⟨u', hu'⟩).property
  refine ⟨GeneralLinearGroup.map (algebraMap A K) u', hu, Subgroup.mem_map_of_mem _ hu'1, ?_⟩
  rw [← map_inv, ← map_mul]
  exact Matrix.BlockTriangular.map (algebraMap A K) hl

/-- The pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` admits a uniform splitting along all dominant
diagonal matrices: every `c ∈ I₁` factors as `c = a * b` with `diagGL t * a * (diagGL t)⁻¹ ∈ I₁`
and `(diagGL t')⁻¹ * b * diagGL t' ∈ I₁` for every `t, t' : m → Kˣ` with weakly increasing
multiplicative valuations (`i ≤ j → A.valuation (t i) ≤ A.valuation (t j)`). -/
theorem _root_.ValuationSubring.exists_map_iwahoriOne_split {c : GL m K}
    (hc : c ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    ∃ a b : GL m K, c = a * b ∧
      (∀ t : m → Kˣ, (Monotone fun i ↦ A.valuation (t i : K)) →
        diagGL t * a * (diagGL t)⁻¹ ∈
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) ∧
      (∀ t' : m → Kˣ, (Monotone fun i ↦ A.valuation (t' i : K)) →
        (diagGL t')⁻¹ * b * diagGL t' ∈
          (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) := by
  obtain ⟨u, hu_ut, hu_mem, hlow⟩ :=
    A.exists_mem_upperUnitriangularGroup_isLowerTriangular_inv_mul hc
  have hu_tri : (u : Matrix m m K).IsUpperTriangular :=
    (UpperUnitriangularGroup.mem_iff.mp hu_ut).isUpperTriangular
  refine ⟨u, u⁻¹ * c, (mul_inv_cancel_left u c).symm,
    fun t ht ↦ diagGL_mul_mul_inv_mem_map_iwahoriOne_of_isUpperTriangular A ht hu_mem hu_tri,
    fun t' ht' ↦ diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular A ht'
      (mul_mem (inv_mem hu_mem) hc) hlow⟩

section

variable {A : ValuationSubring K}

/-- Every diagonal entry of an element of the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` has
valuation `1`. -/
@[simp]
theorem valuation_diag_eq_one_of_mem_map_iwahoriOne {g : GL m K}
    (hg : g ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) (i : m) :
    A.valuation (g i i) = 1 := by
  obtain ⟨-, -, hdiag⟩ := (mem_map_iwahoriOne_iff A).mp hg
  simpa [add_sub_cancel] using A.valuation.map_one_add_of_lt (hdiag i)

/-- Every entry `t i` of a diagonal matrix `diagGL t` in the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)`
has valuation `1`. -/
theorem valuation_eq_one_of_diagGL_mem_map_iwahoriOne {t : m → Kˣ}
    (ht : diagGL t ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) (i : m) :
    A.valuation (t i : K) = 1 := by
  simpa [diagGL_coe] using valuation_diag_eq_one_of_mem_map_iwahoriOne ht i

/-- A diagonal matrix lying in the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` is dominant, since all
its diagonal entries have valuation `1`. -/
theorem diagGL_mem_dominantDiagSubmonoid_of_mem_map_iwahoriOne {t : m → Kˣ}
    (ht : diagGL t ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K))) :
    diagGL t ∈ A.valuation.dominantDiagSubmonoid m :=
  (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun i j _ ↦
    ((valuation_eq_one_of_diagGL_mem_map_iwahoriOne ht i).trans
      (valuation_eq_one_of_diagGL_mem_map_iwahoriOne ht j).symm).le

/-- A transvection `1 + c E_{ij}` (`i ≠ j`) lies in the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)`
iff `A.valuation c ≤ 1` when `i < j` and `A.valuation c < 1` when `j < i`. -/
theorem transvectionUnit_mem_map_iwahoriOne_iff {i j : m} (hij : i ≠ j)
    (c : K) :
    transvectionUnit hij c ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) ↔
      (i < j ∧ A.valuation c ≤ 1) ∨ (j < i ∧ A.valuation c < 1) := by
  constructor
  · intro hg
    obtain ⟨h1, hlow, -⟩ := (mem_map_iwahoriOne_iff A).mp hg
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl ⟨hlt, by simpa [coe_transvectionUnit_apply_same] using h1 i j⟩
    · exact Or.inr ⟨hgt, by simpa [coe_transvectionUnit_apply_same] using hlow hgt⟩
  · intro h
    have hc_le : A.valuation c ≤ 1 := h.elim (fun ⟨_, hle⟩ ↦ hle) (fun ⟨_, hlt⟩ ↦ hlt.le)
    let a : A := ⟨c, (A.valuation_le_one_iff c).mp hc_le⟩
    have ha_coe : (a : K) = c := rfl
    have ha_alg : algebraMap A K a = c := by rw [ValuationSubring.algebraMap_apply, ha_coe]
    rw [Subgroup.mem_map]
    refine ⟨transvectionUnit hij a, ?_, by rw [map_transvectionUnit, ha_alg]⟩
    rw [iwahoriOne, transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff]
    rcases h with ⟨hlt, -⟩ | ⟨-, hlt⟩
    · exact Or.inl hlt
    · exact Or.inr ((A.valuation_lt_one_iff a).mpr (by rw [ha_coe]; exact hlt))

/-- A transvection `x_{ij}(w)` lies in the image of the pro-`p` Iwahori subgroup `iwahoriOne m A`
inside `GL_m(K)` whenever either `A.valuation w < 1`, or `A.valuation w ≤ 1` and `i < j`. -/
theorem transvectionUnit_mem_map_iwahoriOne {i j : m} (hij : i ≠ j) {w : K}
    (hw : A.valuation w < 1 ∨ (A.valuation w ≤ 1 ∧ i < j)) :
    transvectionUnit hij w ∈ (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  rw [transvectionUnit_mem_map_iwahoriOne_iff]
  rcases hw with hw | ⟨hw, hlt⟩
  · exact (lt_or_gt_of_ne hij).imp (⟨·, hw.le⟩) (⟨·, hw⟩)
  · exact .inl ⟨hlt, hw⟩

/-- If a diagonal matrix `diagGL t` normalises the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)`,
then its diagonal entries have weakly increasing multiplicative valuations. -/
theorem monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne {t : m → Kˣ}
    (ht : diagGL t ∈ Subgroup.normalizer
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) : Set (GL m K))) :
    Monotone fun i ↦ A.valuation (t i : K) := by
  refine monotone_iff_forall_lt.mpr fun a b hab ↦ ?_
  have hx : transvectionUnit hab.ne (1 : K) ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
    rw [transvectionUnit_mem_map_iwahoriOne_iff]
    exact Or.inl ⟨hab, by simp⟩
  have hconj := (Subgroup.mem_normalizer_iff.mp ht _).mp hx
  rw [diagGL_mul_transvectionUnit_mul_inv, transvectionUnit_mem_map_iwahoriOne_iff] at hconj
  have hval : A.valuation ((t a : K) * 1 * ((t b)⁻¹ : Kˣ)) ≤ 1 :=
    hconj.elim (fun ⟨_, hle⟩ ↦ hle) (fun ⟨hba, _⟩ ↦ absurd hba hab.asymm)
  have hpos : 0 < A.valuation (t b : K) := pos_iff_ne_zero.mpr (by simp)
  simpa [Units.val_inv_eq_inv_val, mul_inv_le_iff₀ hpos] using hval

/-- A diagonal matrix normalises the pro-`p` Iwahori subgroup `I₁ ⊆ GL_m(K)` iff all of its
diagonal entries have the same valuation. -/
theorem diagGL_mem_normalizer_map_iwahoriOne_iff {t : m → Kˣ} :
    diagGL t ∈ Subgroup.normalizer
      ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) : Set (GL m K)) ↔
      ∀ i j : m, A.valuation (t i : K) = A.valuation (t j : K) := by
  have hpos (x : Kˣ) : 0 < A.valuation (x : K) := pos_iff_ne_zero.mpr (by simp)
  constructor
  · intro h
    have hmono := monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne h
    have hinv : diagGL t⁻¹ ∈ Subgroup.normalizer
        ((iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) : Set (GL m K)) := by
      rw [map_inv]
      exact inv_mem h
    have hanti : Antitone fun i ↦ A.valuation (t i : K) := fun a b hab ↦ by
      have h2 := monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne hinv hab
      simp only [Pi.inv_apply, Units.val_inv_eq_inv_val, map_inv₀] at h2
      exact (inv_le_inv₀ (hpos (t a)) (hpos (t b))).mp h2
    exact constant_of_monotone_antitone hmono hanti
  · intro ht
    rw [Subgroup.mem_normalizer_iff]
    intro g
    have hval (i j : m) :
        A.valuation (((diagGL t * g * (diagGL t)⁻¹ : GL m K) : Matrix m m K) i j) =
          A.valuation (g i j) := by
      rw [diagGL_mul_mul_inv_apply]
      simp [Units.val_inv_eq_inv_val, ht i j, mul_right_comm, (hpos (t j)).ne']
    simp only [mem_map_iwahoriOne_iff, hval, diagGL_mul_mul_inv_apply_self]

end

/-- For a uniformizer `ϖ : Kˣ` of a valuation subring `A` and any `a : Fin N`, the monomial matrix
`n = permutationGL (Equiv.addRight a)⁻¹ * diagGL (fun i ↦ if a ≤ i then ϖ⁻¹ else 1)` conjugates
the pro-`p` Iwahori subgroup `I₁` into itself. -/
theorem _root_.ValuationSubring.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne
    {K : Type*} [Field K] (A : ValuationSubring K) {N : ℕ} [NeZero N] {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K))
    (a : Fin N) {k : GL (Fin N) K}
    (hk : k ∈ (iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K))) :
    (permutationGL (Equiv.addRight a)⁻¹ *
        diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1))⁻¹ * k *
      (permutationGL (Equiv.addRight a)⁻¹ *
        diagGL (fun i : Fin N ↦ if a ≤ i then ϖ⁻¹ else 1)) ∈
      (iwahoriOne (Fin N) A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  let s : Fin N → Kˣ := fun i ↦ if a ≤ i then ϖ⁻¹ else 1
  let π : Equiv.Perm (Fin N) := Equiv.addRight a
  let n : GL (Fin N) K := permutationGL π⁻¹ * diagGL s
  have hpos : 0 < A.valuation (ϖ : K) := pos_iff_ne_zero.mpr (by simp)
  have hsub (x : Fin N) : (x - a).val = if a ≤ x then x.val - a.val else N + x.val - a.val := by
    by_cases h : a ≤ x
    · simpa [h] using Fin.coe_sub_iff_le.mpr h
    · simpa [h] using Fin.coe_sub_iff_lt.mpr (not_le.mp h)
  obtain ⟨hk1, hklow, hkdiag⟩ := (mem_map_iwahoriOne_iff (A := A)).mp hk
  have hentry (i j : Fin N) :
      ((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
        ((s i)⁻¹ : Kˣ) * (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) * (s j : Kˣ) := by
    have h1 : n⁻¹ * k * n = diagGL s⁻¹ * (permutationGL π * k * (permutationGL π)⁻¹) *
        (diagGL s⁻¹)⁻¹ := by simp [n, map_inv, mul_assoc]
    rw [h1, diagGL_mul_mul_inv_apply, permutationGL_mul_mul_inv, Equiv.coe_reindexGL,
      Matrix.submatrix_apply]; simp [π, sub_eq_add_neg]
  have hsame {i j : Fin N} (h : a ≤ i ↔ a ≤ j) :
      ((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
        (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) := by
    have hs : s i = s j := by simp only [s, if_congr h rfl rfl]
    rw [hentry, hs]; simp [mul_comm]
  have hsub_lt {i j : Fin N} (h : (¬ a ≤ i ∧ a ≤ j) ∨ ((a ≤ i ↔ a ≤ j) ∧ j < i)) :
      j - a < i - a := by
    rw [Fin.lt_def, hsub, hsub]
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j <;> simp [hi, hj] at h ⊢ <;> omega
  have hhi_nhj {i j : Fin N} (hi : a ≤ i) (hj : ¬ a ≤ j) :
      A.valuation (((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j) < 1 := by
    rw [hentry]; simp only [s, hi, hj, ↓reduceIte, inv_inv, Units.val_one, mul_one, map_mul]
    exact (mul_le_of_le_one_right hpos.le (hk1 _ _)).trans_lt hϖ
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ by rw [hsame .rfl]; exact hkdiag _⟩
  · by_cases h : a ≤ i ↔ a ≤ j
    · rw [hsame h]; exact hk1 _ _
    · by_cases hi : a ≤ i
      · exact (hhi_nhj hi (fun hj ↦ h ⟨fun _ ↦ hj, fun _ ↦ hi⟩)).le
      · have hj : a ≤ j := by tauto
        rw [hentry]; simp only [s, hi, hj, ↓reduceIte, inv_one, Units.val_one, one_mul, map_mul,
          Units.val_inv_eq_inv_val, map_inv₀]
        rw [mul_inv_le_iff₀ hpos, one_mul]; exact hϖ_max _ (hklow (hsub_lt (.inl ⟨hi, hj⟩)))
  · by_cases h : a ≤ i ↔ a ≤ j
    · rw [hsame h]; exact hklow (hsub_lt (.inr ⟨h, hji⟩))
    · have hi : a ≤ i := by by_contra hi; exact hji.not_gt ((not_le.mp hi).trans_le (by tauto))
      exact hhi_nhj hi (fun hj ↦ h ⟨fun _ ↦ hj, fun _ ↦ hi⟩)

/-- **Valuation criterion for membership in a parahoric subgroup of `GL_m(K)`.** An invertible
matrix `g : GL m K` lies in the image of `parahoricSubgroup τ (maximalIdeal A)` if and only if all
of its entries have valuation at most `1`, its entries `(i, j)` with `τ i < τ j` have valuation
strictly less than `1`, and its determinant has valuation `1`. -/
theorem mem_map_parahoricSubgroup_iff {m α : Type*} [Fintype m] [DecidableEq m]
    [LinearOrder α] {τ : m → α} {g : GL m K} :
    g ∈ (parahoricSubgroup τ (IsLocalRing.maximalIdeal A)).map
      (GeneralLinearGroup.map (algebraMap A K)) ↔
      (∀ i j : m, A.valuation ((g : Matrix m m K) i j) ≤ 1) ∧
      (∀ i j : m, τ i < τ j → A.valuation ((g : Matrix m m K) i j) < 1) ∧
      A.valuation (g : Matrix m m K).det = 1 := by
  refine ⟨?_, fun ⟨h1, hlow, hdet⟩ ↦ ?_⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨fun i j ↦ A.valuation_le_one _,
      fun i j hij ↦ (A.valuation_lt_one_iff _).mp ((mem_parahoricSubgroup _ _).mp hk i j hij), ?_⟩
    have hdet : ((GeneralLinearGroup.map (algebraMap A K) k : Matrix m m K)).det =
        algebraMap A K (k : Matrix m m A).det := by
      simp [RingHom.map_det]
    rw [hdet, ValuationSubring.algebraMap_apply]
    exact A.valuation_unit (GeneralLinearGroup.det k)
  · let M : Matrix m m A :=
      Matrix.of fun i j ↦ ⟨(g : Matrix m m K) i j, (A.valuation_le_one_iff _).mp (h1 i j)⟩
    have hM_map : (algebraMap A K).mapMatrix M = (g : Matrix m m K) := by ext i j; simp [M]
    have hdet_unit : IsUnit M.det :=
      (A.valuation_eq_one_iff _).mpr <| by
        rw [← ValuationSubring.algebraMap_apply, RingHom.map_det, hM_map, hdet]
    exact Subgroup.mem_map.mpr ⟨GeneralLinearGroup.mk'' M hdet_unit,
      (mem_parahoricSubgroup _ _).mpr fun i j hij ↦ (A.valuation_lt_one_iff _).mpr (hlow i j hij),
      by ext i j; simpa using congr_fun₂ hM_map i j⟩

/-- **Conjugation in the line-stabilizer parahoric.** Let `A` be a valuation subring of `K`, `m` a
finite index type with decidable equality, `b : m`, and `ϖ : Kˣ` with `A.valuation ϖ ≤ 1`. If `g`
lies in the image in `GL m K` of the line-stabilizer parahoric subgroup
`parahoricSubgroup (fun i ↦ decide (i = b)) (maximalIdeal A)` and its `b`-row vanishes off `(b, b)`,
then `(diagGL (Pi.mulSingle b ϖ))⁻¹ * g * diagGL (Pi.mulSingle b ϖ)` again lies in that parahoric
subgroup. -/
theorem _root_.ValuationSubring.conj_diagGL_mulSingle_mem_map_parahoricSubgroup
    {m : Type*} [Fintype m] [DecidableEq m] (b : m)
    {ϖ : Kˣ} (hϖ : A.valuation (ϖ : K) ≤ 1) {g : GL m K}
    (hg : g ∈ (parahoricSubgroup (fun i : m ↦ decide (i = b)) (IsLocalRing.maximalIdeal A)).map
      (GeneralLinearGroup.map (algebraMap A K)))
    (hrow : ∀ j ≠ b, (g : Matrix m m K) b j = 0) :
    (diagGL (Pi.mulSingle b ϖ))⁻¹ * g * diagGL (Pi.mulSingle b ϖ) ∈
      (parahoricSubgroup (fun i : m ↦ decide (i = b)) (IsLocalRing.maximalIdeal A)).map
        (GeneralLinearGroup.map (algebraMap A K)) := by
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
  rw [mem_parahoricSubgroup] at hk
  let d : m → Kˣ := Pi.mulSingle b ϖ
  let c : GL m K := (diagGL d)⁻¹ * GeneralLinearGroup.map (algebraMap A K) k * diagGL d
  have hc_entry (i j : m) : (c : Matrix m m K) i j =
      ((d i)⁻¹ : Kˣ) * ((k : Matrix m m A) i j : K) * (d j : Kˣ) := by
    simpa [c] using diagGL_inv_mul_mul_apply d (GeneralLinearGroup.map (algebraMap A K) k) i j
  have hc_mem (i j : m) : (c : Matrix m m K) i j ∈ A := by
    rw [hc_entry]
    rcases eq_or_ne b i with rfl | hi <;> rcases eq_or_ne b j with rfl | hj
    · simp [d, mul_comm]
    · have h0 : ((k : Matrix m m A) b j : K) = 0 := by simpa using hrow j hj.symm
      simp [h0]
    · have hval : A.valuation (((k : Matrix m m A) i b : K) * (ϖ : K)) ≤ 1 := by
        rw [map_mul]
        exact mul_le_one' ((A.valuation_lt_one_iff _).mp (hk i b (by simp [hi.symm]))).le hϖ
      simpa [d, hi.symm] using (A.valuation_le_one_iff _).mp hval
    · simp [d, hi.symm, hj.symm]
  have hdet_eq : (c : Matrix m m K).det = algebraMap A K (k : Matrix m m A).det := by
    have hdet : GeneralLinearGroup.det c =
        GeneralLinearGroup.det (GeneralLinearGroup.map (algebraMap A K) k) := by
      simp [c, mul_comm]
    simpa [RingHom.map_det] using congrArg Units.val hdet
  have hdet : A.valuation (c : Matrix m m K).det = 1 := by
    rw [hdet_eq, ValuationSubring.algebraMap_apply]
    exact A.valuation_unit (GeneralLinearGroup.det k)
  refine (mem_map_parahoricSubgroup_iff (g := c) A).mpr
    ⟨fun i j ↦ (A.valuation_le_one_iff _).mpr (hc_mem i j), fun i j hij ↦ ?_, hdet⟩
  have hi : i ≠ b := by contrapose! hij; simp [hij]
  have hj : j = b := by by_contra hne; simp [hi, hne] at hij
  subst j
  simpa [hc_entry, d, hi, map_mul] using
    (mul_le_of_le_one_right' hϖ).trans_lt ((A.valuation_lt_one_iff _).mp (hk i b hij))

/-- Conjugating an upper-triangular `u : GL m K` whose diagonal entries are congruent to `1` modulo
the maximal ideal of a valuation subring `A` with `[MulArchimedean A.ValueGroupˣ]` by powers
`diagGL (s ^ k)` of a strictly dominant diagonal matrix eventually lands in the pro-`p` Iwahori
subgroup `I₁`. -/
theorem _root_.ValuationSubring.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne
    [MulArchimedean A.ValueGroupˣ] {s : m → Kˣ}
    (hs : StrictMono fun i ↦ A.valuation (s i : K)) {u : GL m K}
    (hu_tri : (u : Matrix m m K).IsUpperTriangular)
    (hu_diag : ∀ i, A.valuation (u i i - 1) < 1) :
    ∀ᶠ k : ℕ in Filter.atTop,
      diagGL (s ^ k) * u * (diagGL (s ^ k))⁻¹ ∈
        (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) := by
  filter_upwards [A.valuation.eventually_map_mul_pow_le_one hs fun i j ↦ u i j] with k hk
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · rw [diagGL_mul_mul_inv_apply]
      simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val] using
        hk hij
    · rw [diagGL_mul_mul_inv_apply_self]
      simpa only [add_sub_cancel] using (A.valuation.map_one_add_of_lt (hu_diag i)).le
    · rw [diagGL_mul_mul_inv_apply, hu_tri hji, mul_zero, zero_mul, map_zero]
      exact zero_le_one
  · rw [diagGL_mul_mul_inv_apply, hu_tri hji, mul_zero, zero_mul, map_zero]
    exact zero_lt_one
  · rw [diagGL_mul_mul_inv_apply_self]
    exact hu_diag i

end TauCeti
