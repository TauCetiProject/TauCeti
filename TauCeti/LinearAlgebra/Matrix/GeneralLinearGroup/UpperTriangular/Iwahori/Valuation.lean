/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.LinearAlgebra.Matrix.Permutation

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection
import TauCeti.RingTheory.Valuation.Basic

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
* `TauCeti.valuation_diag_eq_one_of_mem_map_iwahoriOne`: every diagonal entry of `g ∈ I₁`
  has valuation `1`.
* `TauCeti.transvectionUnit_mem_map_iwahoriOne_iff`: a transvection `1 + c E_{ij}`
  (`i ≠ j`) lies in `I₁` iff `v(c) ≤ 1` when `i < j`, and `v(c) < 1` when `j < i`.
* `TauCeti.transvectionUnit_mem_map_iwahoriOne`: the sufficient condition `v w < 1`, or
  `v w ≤ 1` with `i < j`, for a transvection `x_{ij}(w)` to lie in `I₁`.
* `TauCeti.monotone_valuation_of_diagGL_mem_normalizer_map_iwahoriOne` and
  `TauCeti.diagGL_mem_normalizer_map_iwahoriOne_iff`: a diagonal matrix `diagGL t` normalising `I₁`
  has weakly increasing entry valuations, and in fact normalises `I₁` iff all of its diagonal
  entries share a common valuation.
* `TauCeti.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne`: for a uniformizer `ϖ` and `a : Fin N`,
  the monomial matrix `permutationGL (Equiv.addRight a)⁻¹ * diagGL s_a` conjugates `I₁` into `I₁`.

## References

* Adapted from `src/Lib/LocalGL/Iwahori/ParahoricStructure.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.v_diag_eq_one_of_mem_proIwahori`, `New.diagGL_conj_mem_proIwahori_of_v_eq_one`, and
  `New.transvectionGL_mem_proIwahori`.
* `TauCeti.conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne` is adapted from
  `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.conj_finCycle_inv_mul_diagGL_mem_proIwahori`.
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
theorem conj_addRight_inv_mul_diagGL_mem_map_iwahoriOne {K : Type*} [Field K]
    (A : ValuationSubring K) {N : ℕ} [NeZero N] {ϖ : Kˣ} (hϖ : A.valuation (ϖ : K) < 1)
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
    rw [Fin.val_sub]
    by_cases h : a ≤ x
    · have : N - a.val + x.val = N + (x.val - a.val) := by have : a.val ≤ x.val := h; omega
      rw [ite_eq_left h, this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    · have : x.val < a.val := not_le.mp h; rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]; omega
  obtain ⟨hk1, hklow, hkdiag⟩ := (mem_map_iwahoriOne_iff (A := A)).mp hk
  have hentry (i j : Fin N) :
      ((n⁻¹ * k * n : GL (Fin N) K) : Matrix (Fin N) (Fin N) K) i j =
        ((s i)⁻¹ : Kˣ) * (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) * (s j : Kˣ) := by
    have h1 : n⁻¹ * k * n = diagGL s⁻¹ * (permutationGL π * k * (permutationGL π)⁻¹) *
        (diagGL s⁻¹)⁻¹ := by simp [n, map_inv, mul_assoc]
    rw [h1, diagGL_mul_mul_inv_apply, permutationGL_mul_mul_inv, Equiv.coe_reindexGL,
      Matrix.submatrix_apply]; simp [π, sub_eq_add_neg]
  have hsame (i j : Fin N) (hs : s i = s j) :
      ((s i)⁻¹ : Kˣ) * (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) * (s j : Kˣ) =
        (k : Matrix (Fin N) (Fin N) K) (i - a) (j - a) := by
    rw [hs, mul_comm _ (k _ _), mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  rw [mem_map_iwahoriOne_iff]
  refine ⟨fun i j ↦ ?_, fun i j hji ↦ ?_, fun i ↦ by rw [hentry, hsame i i rfl]; exact hkdiag _⟩
  · rw [hentry]
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j
    · rw [hsame i j (by simp [s, hi, hj])]; exact hk1 _ _
    · dsimp only [s]; rw [ite_eq_left hi, ite_eq_right hj, inv_inv, Units.val_one, mul_one, map_mul]
      exact (mul_le_of_le_one_right hpos.le (hk1 _ _)).trans hϖ.le
    · dsimp only [s]; rw [ite_eq_right hi, ite_eq_left hj, inv_one, Units.val_one, one_mul, map_mul,
        Units.val_inv_eq_inv_val, map_inv₀, mul_inv_le_iff₀ hpos, one_mul]
      refine hϖ_max _ (hklow ?_)
      rw [Fin.lt_def, hsub j, hsub i, ite_eq_left hj, ite_eq_right hi]; omega
    · rw [hsame i j (by simp [s, hi, hj])]; exact hk1 _ _
  · rw [hentry]
    by_cases hi : a ≤ i <;> by_cases hj : a ≤ j
    · rw [hsame i j (by simp [s, hi, hj])]
      exact hklow (by rw [Fin.lt_def, hsub j, hsub i, ite_eq_left hj, ite_eq_left hi]; omega)
    · dsimp only [s]; rw [ite_eq_left hi, ite_eq_right hj, inv_inv, Units.val_one, mul_one, map_mul]
      exact (mul_le_of_le_one_right hpos.le (hk1 _ _)).trans_lt hϖ
    · exact absurd ((not_le.mp hi).trans_le hj) hji.not_gt
    · rw [hsame i j (by simp [s, hi, hj])]
      exact hklow (by rw [Fin.lt_def, hsub j, hsub i, ite_eq_right hj, ite_eq_right hi]; omega)

end TauCeti
