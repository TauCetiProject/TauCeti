/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.ResidueKernel

import TauCeti.GroupTheory.DoubleCoset.Basic
import TauCeti.GroupTheory.DoubleCoset.Identity
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Partial minuscule cosets for `GL_n` over a discrete valuation ring

Let `R` be a discrete valuation ring with fraction field `K`, uniformizer `ϖ` with image `π ∈ Kˣ`,
and `K₀ = GL_n(R)`. Inside the minuscule double coset `D_j = K₀ η_j K₀`
(`HeckeRing.GLn.minusculeDiag π n j`), `HeckeRing.GLn.partialMinusculeCosets R π n m j` is the
subset of those `g ∈ D_j` whose lattice `g Rⁿ` contains the first `m` standard basis vectors,
equivalently whose inverse `g⁻¹` has integral entries in its first `m` columns.

## Main definitions

* `HeckeRing.GLn.partialMinusculeCosets R π n m j`: elements `g ∈ K₀ η_j K₀` whose inverse has
  integral entries in columns `b < m`.

## Main results

* `HeckeRing.GLn.partialMinusculeCosets_zero_left`,
  `HeckeRing.GLn.partialMinusculeCosets_zero_right`,
  `HeckeRing.GLn.partialMinusculeCosets_eq_empty_of_le`: boundary cases `m = 0`, `j = 0`, and
  `0 < n ≤ m` with `0 < j`.
* `HeckeRing.GLn.mul_mem_partialMinusculeCosets_iff_right`,
  `HeckeRing.GLn.partialMinusculeCosets_indicator_mul_right`: right `GL_n(R)`-invariance of the
  partial minuscule coset set and its indicator function.
* `HeckeRing.GLn.mul_mem_partialMinusculeCosets_iff_left`: left invariance under the two-block
  parahoric subgroup `TauCeti.parahoricSubgroup (fun i ↦ OrderDual.toDual (if (i : ℕ) < m then 0
  else 1 : ℕ)) 𝔪`.
* `HeckeRing.GLn.mem_partialMinusculeCosets_iff_exists`,
  `HeckeRing.GLn.mem_partialMinusculeCosets_iff_of_map_eq`: for `j ≤ n`, membership through an
  integral representative `A` of `g` and the integral `B` with `A * B = ϖ • 1`, which represents
  `π g⁻¹`: the first `m` columns of `B` are divisible by `ϖ`.

## References

* Adapted from `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` (`New.partialCosets`,
  `New.mul_mem_partialCosets_iff`, `New.partialHecke_top_eq_zero`) in grh-lean
  (<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic PBC), generalized to
  any commutative ring (for the definition and right invariance) and any
  discrete valuation ring and field extension (for emptiness and left two-block parahoric
  invariance).
-/

public section

open Matrix IsLocalRing DoubleCoset TauCeti

namespace HeckeRing.GLn

/-- The subset of `GL_n(R) η_j GL_n(R)` consisting of those `g` whose lattice `g Rⁿ` contains the
first `m` standard basis vectors, equivalently whose inverse `g⁻¹` has integral entries in its
first `m` columns. -/
def partialMinusculeCosets (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]
    (π : Kˣ) (n m j : ℕ) : Set (GL (Fin n) K) :=
  {g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) |
    ∀ a b : Fin n, (b : ℕ) < m → g⁻¹.val a b ∈ Set.range (algebraMap R K)}

/-- Membership in `partialMinusculeCosets R π n m j`. -/
@[simp]
theorem mem_partialMinusculeCosets {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]
    {π : Kˣ} {n m j : ℕ} {g : GL (Fin n) K} :
    g ∈ partialMinusculeCosets R π n m j ↔
      g ∈ doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) ∧
        ∀ a b : Fin n, (b : ℕ) < m → g⁻¹.val a b ∈ Set.range (algebraMap R K) :=
  Iff.rfl

/-- For `m = 0`, `partialMinusculeCosets R π n 0 j` is the full minuscule double coset. -/
@[simp]
theorem partialMinusculeCosets_zero_left (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (π : Kˣ) (n j : ℕ) :
    partialMinusculeCosets R π n 0 j =
      doubleCoset (minusculeDiag π n j) (integralGL R K (Fin n)) (integralGL R K (Fin n)) := by
  ext g; simp

/-- For `j = 0`, `η_0 = 1`, so `partialMinusculeCosets R π n m 0` is `GL_n(R)`. -/
@[simp]
theorem partialMinusculeCosets_zero_right (R : Type*) [CommRing R] {K : Type*} [Field K]
    [Algebra R K] (π : Kˣ) (n m : ℕ) :
    partialMinusculeCosets R π n m 0 = (integralGL R K (Fin n) : Set (GL (Fin n) K)) := by
  ext g
  simp only [mem_partialMinusculeCosets, minusculeDiag_zero, TauCeti.doubleCoset_one_self,
    SetLike.mem_coe, and_iff_left_iff_imp]
  intro hg a b _
  obtain ⟨U, hU⟩ := inv_mem hg
  exact ⟨U.val a b, by rw [← hU, GeneralLinearGroup.map_apply]⟩

/-- `partialMinusculeCosets R π n m j` is invariant under right multiplication by `GL_n(R)`. -/
theorem mul_mem_partialMinusculeCosets_iff_right {R : Type*} [CommRing R] {K : Type*} [Field K]
    [Algebra R K] {π : Kˣ} {n m j : ℕ} {g l : GL (Fin n) K} (hl : l ∈ integralGL R K (Fin n)) :
    g * l ∈ partialMinusculeCosets R π n m j ↔ g ∈ partialMinusculeCosets R π n m j := by
  have hstep : ∀ (x y : GL (Fin n) K), y ∈ integralGL R K (Fin n) →
      x ∈ partialMinusculeCosets R π n m j → x * y ∈ partialMinusculeCosets R π n m j := by
    rintro x y ⟨U, rfl⟩ ⟨hxD, hxcols⟩
    have hU : GeneralLinearGroup.map (algebraMap R K) U ∈ integralGL R K (Fin n) := ⟨U, rfl⟩
    refine ⟨(DoubleCoset.mul_mem_doubleCoset_iff_right hU).mpr hxD, fun i c hc ↦
      GeneralLinearGroup.mul_inv_entry_mem (s := (algebraMap R K).range) fun k ↦
        Subring.mul_mem (algebraMap R K).range
          ⟨U⁻¹.val i k, by rw [← map_inv, GeneralLinearGroup.map_apply]⟩ (hxcols k c hc)⟩
  exact ⟨fun h ↦ by simpa using hstep (g * l) l⁻¹ (inv_mem hl) h, hstep g l hl⟩

/-- The indicator of `partialMinusculeCosets` is right-invariant under `integralGL R K (Fin n)`. -/
theorem partialMinusculeCosets_indicator_mul_right (R : Type*) [CommRing R] {K A : Type*}
    [Field K] [Algebra R K] [Zero A] [One A] {n : ℕ} (π : Kˣ) (m j : ℕ) {g k : GL (Fin n) K}
    (hk : k ∈ integralGL R K (Fin n)) :
    (partialMinusculeCosets R π n m j).indicator (1 : GL (Fin n) K → A) (g * k) =
      (partialMinusculeCosets R π n m j).indicator 1 g := by
  classical
  simp [Set.indicator_apply, mul_mem_partialMinusculeCosets_iff_right hk]

section DiscreteValuationRing

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {n m j : ℕ}

/-- No lattice of positive colength in positive dimension `n` contains all `n` standard basis
vectors, so `partialMinusculeCosets R π n m j` is empty whenever `0 < n ≤ m` and `0 < j`. -/
theorem partialMinusculeCosets_eq_empty_of_le (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hn : 0 < n) (hm : n ≤ m) (hj0 : 0 < j) :
    partialMinusculeCosets R π n m j = ∅ := by
  have hinj : Function.Injective (algebraMap R K) :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero _ hϖ (hπ ▸ π.ne_zero)
  ext g
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hgD, hgcols⟩
  rw [← minusculeDiag_min π n j] at hgD
  obtain ⟨A, -, hA, -, hdet⟩ :=
    (mem_doubleCoset_minusculeDiag_iff hϖ hπ (min_le_right j n) g).mp hgD
  choose C hC using fun a b ↦ hgcols a b (lt_of_lt_of_le b.isLt hm)
  have hAC : A * Matrix.of C = 1 := by
    apply Matrix.map_injective hinj
    have hCmap : (Matrix.of C).map (algebraMap R K) = g⁻¹.val := by ext a b; exact hC a b
    simp [Matrix.map_mul, hA, hCmap]
  have hunit : IsUnit A.det := Matrix.isUnit_det_of_right_inverse hAC
  have hmin : 0 < min j n := lt_min hj0 hn
  exact hϖ.not_isUnit (isUnit_of_dvd_unit ((dvd_pow_self ϖ hmin.ne').trans hdet.symm.dvd) hunit)

/-- `partialMinusculeCosets R π n m j` is invariant under left multiplication by the two-block
parahoric subgroup preserving the first `m` coordinates modulo the maximal ideal. -/
theorem mul_mem_partialMinusculeCosets_iff_left (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    {g : GL (Fin n) K} {k : GL (Fin n) R}
    (hk : k ∈ parahoricSubgroup
      (fun i : Fin n ↦ OrderDual.toDual (if (i : ℕ) < m then 0 else 1 : ℕ))
      (maximalIdeal R)) :
    GeneralLinearGroup.map (algebraMap R K) k * g ∈ partialMinusculeCosets R π n m j ↔
      g ∈ partialMinusculeCosets R π n m j := by
  have hstep : ∀ (x : GL (Fin n) K) (u : GL (Fin n) R),
      u ∈ parahoricSubgroup (fun i : Fin n ↦ OrderDual.toDual (if (i : ℕ) < m then 0 else 1 : ℕ))
        (maximalIdeal R) →
      x ∈ partialMinusculeCosets R π n m j →
      GeneralLinearGroup.map (algebraMap R K) u * x ∈ partialMinusculeCosets R π n m j := by
    intro x u hu ⟨hxD, hxcols⟩
    have hu' : GeneralLinearGroup.map (algebraMap R K) u ∈ integralGL R K (Fin n) := ⟨u, rfl⟩
    refine ⟨(DoubleCoset.mul_mem_doubleCoset_iff hu').mpr hxD, fun a b hb ↦ ?_⟩
    obtain ⟨B, hB⟩ := exists_map_eq_smul_inv_of_mem_doubleCoset_minusculeDiag hπ hxD
    refine GeneralLinearGroup.mul_inv_entry_mem (s := (algebraMap R K).range) fun c ↦ ?_
    by_cases hc : (c : ℕ) < m
    · exact Subring.mul_mem (algebraMap R K).range (hxcols a c hc)
        ⟨u⁻¹.val c b, by rw [← map_inv, GeneralLinearGroup.map_apply]⟩
    · have hmem : u⁻¹.val c b ∈ maximalIdeal R :=
        (mem_parahoricSubgroup _ _).mp (inv_mem hu) c b
          (OrderDual.toDual_lt_toDual.mpr (by simp [hb, hc]))
      obtain ⟨r, hr⟩ := (hϖ.maximalIdeal_eq ▸ hmem : u⁻¹.val c b ∈ Ideal.span {ϖ}) |>
        Ideal.mem_span_singleton.mp
      refine ⟨B a c * r, ?_⟩
      have hBac : x⁻¹.val a c * algebraMap R K ϖ = algebraMap R K (B a c) := by
        rw [mul_comm, ← Algebra.smul_def]; exact (congrFun (congrFun hB a) c).symm
      rw [map_mul, ← hBac, mul_assoc, ← map_mul, ← hr, ← map_inv, GeneralLinearGroup.map_apply]
  exact ⟨fun h ↦ by
    have h' := hstep (GeneralLinearGroup.map (algebraMap R K) k * g) k⁻¹ (inv_mem hk) h
    rwa [map_inv, inv_mul_cancel_left] at h', hstep g k hk⟩

/-- **Partial minuscule cosets through integral representatives.** For `j ≤ n`, `g` lies in
`partialMinusculeCosets R π n m j` exactly when it has an integral representative `A` and an
integral `B` with `A * B = ϖ • 1`, `det A` associated to `ϖ ^ j`, and the first `m` columns of `B`
divisible by `ϖ`: then `B` represents `π g⁻¹`. -/
theorem mem_partialMinusculeCosets_iff_exists (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (hj : j ≤ n) {g : GL (Fin n) K} :
    g ∈ partialMinusculeCosets R π n m j ↔ ∃ A B : Matrix (Fin n) (Fin n) R,
      A.map (algebraMap R K) = g ∧ A * B = ϖ • 1 ∧ Associated A.det (ϖ ^ j) ∧
        ∀ b : Fin n, (b : ℕ) < m → ∀ a, ϖ ∣ B a b := by
  have hinj :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero (algebraMap R K) hϖ (hπ ▸ π.ne_zero)
  rw [mem_partialMinusculeCosets, mem_doubleCoset_minusculeDiag_iff hϖ hπ hj]
  -- for a representative `A` of `g` with `A * B = ϖ • 1`, the image of `B` is `π g⁻¹`
  have hB {A B : Matrix (Fin n) (Fin n) R} (hA : A.map (algebraMap R K) = g) (h : A * B = ϖ • 1)
      (a b : Fin n) :
      algebraMap R K (B a b) = π * ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b := by
    have hgB : (g : Matrix (Fin n) (Fin n) K) * B.map (algebraMap R K) = (π : K) • 1 := by
      rw [← hA, ← Matrix.map_mul, h]
      ext a b
      by_cases hab : a = b <;> simp [hab, hπ]
    rw [← Matrix.map_apply (f := algebraMap R K), ← Units.inv_mul_cancel_left g (B.map _), hgB]
    simp
  constructor
  · rintro ⟨⟨A, B, hA, h, hdet⟩, hinv⟩
    refine ⟨A, B, hA, h, hdet, fun b hb a ↦ ?_⟩
    obtain ⟨c, hc⟩ := hinv a b hb
    exact ⟨c, hinj (by rw [hB hA h, ← hc, map_mul, hπ])⟩
  · rintro ⟨A, B, hA, h, hdet, hdvd⟩
    refine ⟨⟨A, B, hA, h, hdet⟩, fun a b hb ↦ ?_⟩
    obtain ⟨c, hc⟩ := hdvd b hb a
    refine ⟨c, mul_left_cancel₀ π.ne_zero ?_⟩
    rw [← hB hA h, hc, map_mul, hπ]

/-- Membership in `partialMinusculeCosets R π n m j`, for `j ≤ n`, read off from any integral
representative `A` of `g` and the integral `B` with `A * B = ϖ • 1`. -/
theorem mem_partialMinusculeCosets_iff_of_map_eq (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) (hj : j ≤ n) {g : GL (Fin n) K} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.map (algebraMap R K) = g) (h : A * B = ϖ • 1) :
    g ∈ partialMinusculeCosets R π n m j ↔
      Associated A.det (ϖ ^ j) ∧ ∀ b : Fin n, (b : ℕ) < m → ∀ a, ϖ ∣ B a b := by
  have hinj :=
    TauCeti.IsDiscreteValuationRing.injective_of_map_ne_zero (algebraMap R K) hϖ (hπ ▸ π.ne_zero)
  rw [mem_partialMinusculeCosets_iff_exists hϖ hπ hj]
  refine ⟨fun ⟨A', B', hA', h', hdet, hB⟩ ↦ ?_, fun ⟨hdet, hB⟩ ↦ ⟨A, B, hA, h, hdet, hB⟩⟩
  obtain rfl : A = A' := Matrix.map_injective hinj (hA.trans hA'.symm)
  -- `g B = g B'` over `K`, and `g` is invertible
  obtain rfl : B = B' := Matrix.map_injective hinj <| (Units.mul_right_inj g).mp <| by
    rw [← hA, ← Matrix.map_mul, ← Matrix.map_mul, h, h']
  exact ⟨hdet, hB⟩

end DiscreteValuationRing

end HeckeRing.GLn
