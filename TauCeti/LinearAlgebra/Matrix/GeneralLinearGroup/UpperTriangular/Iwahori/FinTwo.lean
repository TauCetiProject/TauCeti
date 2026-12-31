/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AtkinLehner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Bruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# The Iwahori subgroup of `GL₂`

Let `R` be a local ring and `K` a commutative `R`-algebra. Let `𝒦` be the image of `GL₂(R)` in
`GL₂(K)`, and let `I ≤ 𝒦` be the Iwahori subgroup, the image of the matrices that are upper
triangular modulo the maximal ideal. For `ϖ ∈ R` whose image in `K` is a unit, put

```text
s = (0 1; 1 0),   t = diag(ϖ, 1),   w = (0 1; ϖ 0),   s w = t,
```

so that `w` is the Atkin–Lehner element `TauCeti.atkinLehnerUnitGL ϖ`. This file proves the facts on
`I`, `𝒦`, `t` and `w` that the theory of the Iwahori-fixed vectors of a representation of `GL₂` over
a nonarchimedean local field rests on.

## Main results

* `Valuation.mem_map_iwahori_integer_fin_two_iff`: membership in `I` through the valuations of the
  entries, for the ring of integers of a valuation.
* `TauCeti.mem_map_iwahori_or_mem_doubleCoset`: `𝒦 = I ∪ I s I`.
* `TauCeti.exists_eq_mul_diagonal_conj_mem_map_iwahori`: every element of `I` is a product `a b`
  with `t a t⁻¹ ∈ I` and `t⁻ⁿ b tⁿ ∈ I` for all `n`.
* `TauCeti.atkinLehnerUnitGL_mem_normalizer_map_iwahori`: `w` normalizes `I`, if `ϖ` generates the
  maximal ideal.
* `TauCeti.exists_eq_mul_atkinLehnerUnitGL_zpow_mul_mem_map_iwahori`: if `R` is a discrete valuation
  ring with uniformizer `ϖ` and `K` its fraction field, every element of `GL₂(K)` lies in a double
  coset `I wⁱ tⁿ wʲ I` with `n ≥ 0`.
* `TauCeti.eq_top_of_range_map_algebraMap_le_of_atkinLehnerUnitGL_mem`: `𝒦` and `w` then generate
  `GL₂(K)`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), 5–48.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §17.
-/

public section

open IsLocalRing Matrix

namespace TauCeti

section Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  [IsLocalRing v.integer]

/-- **Membership in the Iwahori subgroup of `GL₂` over the ring of integers of a valuation**: the
diagonal entries have valuation `1`, the upper right entry has valuation at most `1`, and the lower
left entry has valuation less than `1`. -/
theorem _root_.Valuation.mem_map_iwahori_integer_fin_two_iff {g : GL (Fin 2) K} :
    g ∈ (iwahori (Fin 2) v.integer).map (GeneralLinearGroup.map (algebraMap v.integer K)) ↔
      v (g 0 0) = 1 ∧ v (g 0 1) ≤ 1 ∧ v (g 1 0) < 1 ∧ v (g 1 1) = 1 := by
  rw [v.mem_map_iwahori_integer_iff, det_fin_two]
  simp only [Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨⟨h00, h01⟩, _h10, h11⟩, ⟨-, h, -⟩, hdet⟩
    have h1 : v (g 0 1 * g 1 0) < 1 := by
      rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le (h Fin.zero_lt_one) h01
    have h2 : v (g 0 0) * v (g 1 1) = 1 := by
      rw [← map_mul, ← sub_add_cancel (g 0 0 * g 1 1) (g 0 1 * g 1 0),
        v.map_add_eq_of_lt_left (hdet.symm ▸ h1), hdet]
    exact ⟨h00.antisymm (h2.symm.trans_le (mul_le_of_le_one_right' h11)), h01, h Fin.zero_lt_one,
      h11.antisymm (h2.symm.trans_le (mul_le_of_le_one_left' h00))⟩
  · rintro ⟨h00, h01, h10, h11⟩
    have h1 : v (g 0 1 * g 1 0) < v (g 0 0 * g 1 1) := by
      rw [map_mul, map_mul, h00, h11, one_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le h10 h01
    refine ⟨⟨⟨h00.le, h01⟩, h10.le, h11.le⟩, by simp [h10], ?_⟩
    rw [v.map_sub_eq_of_lt_left h1, map_mul, h00, h11, one_mul]

/-- Conjugation by `diag(t, 1)` multiplies the upper right entry by `t` and the lower left entry by
`t⁻¹`, which gives the condition for the conjugate to lie in the Iwahori subgroup. -/
theorem _root_.Valuation.diagonal_vec2_one_mul_mul_inv_mem_map_iwahori_integer_iff {t : Kˣ}
    {g : GL (Fin 2) K} :
    GeneralLinearGroup.diagonal ![t, 1] * g * (GeneralLinearGroup.diagonal ![t, 1])⁻¹ ∈
        (iwahori (Fin 2) v.integer).map (GeneralLinearGroup.map (algebraMap v.integer K)) ↔
      v (g 0 0) = 1 ∧ v (t * g 0 1) ≤ 1 ∧ v (g 1 0 / t) < 1 ∧ v (g 1 1) = 1 := by
  simp only [v.mem_map_iwahori_integer_fin_two_iff, diagGL_mul_mul_inv_apply]
  simp [div_eq_mul_inv, mul_right_comm]

end Valuation

variable {R K : Type*} [CommRing R]

section LocalRing

variable [IsLocalRing R] [CommRing K] [Algebra R K]

/-- The Iwahori subgroup of `GL₂(R)`, as a subgroup of `GL₂(K)`. -/
local notation "𝓘" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap R K)) (iwahori (Fin 2) R)

omit [CommRing K] [Algebra R K] in
/-- The diagonal entries of an element of the Iwahori subgroup of `GL₂(R)` are units. -/
private theorem isUnit_apply_self_of_mem_iwahori {g : GL (Fin 2) R} (hg : g ∈ iwahori (Fin 2) R)
    (i : Fin 2) : IsUnit (g i i) :=
  (isUnit_map_iff (residue R) _).1 (iwahoriDiag_apply_val ⟨g, hg⟩ i ▸ Units.isUnit _)

/-- An element of `GL₂(K)` lies in the Iwahori subgroup if it is the image of a matrix over `R` with
units on the diagonal and lower left entry in the maximal ideal. -/
private theorem mem_map_iwahori_of_map_eq {M : Matrix (Fin 2) (Fin 2) R} (h0 : IsUnit (M 0 0))
    (h1 : IsUnit (M 1 1)) (h : M 1 0 ∈ maximalIdeal R) {g : GL (Fin 2) K}
    (hM : M.map (algebraMap R K) = g) : g ∈ 𝓘 := by
  have hdet : IsUnit M.det := isUnit_det_of_isUpperTriangular_map (f := residue R)
    (blockTriangular_id_iff.2 ((residue_eq_zero_iff _).2 h))
    (Fin.forall_fin_two.2 ⟨h0.map _, h1.map _⟩)
  refine ⟨GeneralLinearGroup.mk'' M hdet, mem_upperTriangularCongruenceSubgroup_iff.2 ?_,
    Units.ext hM⟩
  simpa [Fin.forall_fin_two] using h

/-- **The Bruhat decomposition of `GL₂(R)` modulo the Iwahori subgroup**: `GL₂(R) = I ∪ I s I`, for
the permutation matrix `s = (0 1; 1 0)`, as subsets of `GL₂(K)`. -/
theorem mem_map_iwahori_or_mem_doubleCoset {k : GL (Fin 2) K}
    (hk : k ∈ (GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)).range) :
    k ∈ 𝓘 ∨
      k ∈ DoubleCoset.doubleCoset (permutationGL (Equiv.swap 0 1)) (𝓘 : Set (GL (Fin 2) K)) 𝓘 := by
  have hle : GL2Borel R ≤ iwahori (Fin 2) R :=
    upperTriangularCongruenceSubgroup_bot.ge.trans
      (upperTriangularCongruenceSubgroup_mono bot_le)
  obtain ⟨k, rfl⟩ := hk
  by_cases h : IsUnit (k 1 0)
  · right
    obtain ⟨b, hb, b', hb', rfl⟩ :=
      DoubleCoset.mem_doubleCoset.1 (GL2Borel.mem_doubleCoset_weyl_iff.2 h)
    refine DoubleCoset.mem_doubleCoset.2 ⟨_, Subgroup.mem_map_of_mem _ (hle hb), _,
      Subgroup.mem_map_of_mem _ (hle hb'), ?_⟩
    rw [map_mul, map_mul, gl2WeylElement_eq_permutationGL_swap, map_permutationGL]
  · refine .inl (Subgroup.mem_map_of_mem _ (mem_upperTriangularCongruenceSubgroup_iff.2 ?_))
    simpa [Fin.forall_fin_two] using h

/-- **The Iwahori factorization along `diag(u, 1)`**, for `u ∈ Kˣ` the image of an element of `R`:
every `c ∈ I` is a product `a b` such that `diag(u, 1) a diag(u, 1)⁻¹` and all
`diag(u, 1)⁻ⁿ b diag(u, 1)ⁿ` lie in `I`. -/
theorem exists_eq_mul_diagonal_conj_mem_map_iwahori {r : R} {u : Kˣ}
    (hu : (u : K) = algebraMap R K r) {c : GL (Fin 2) K} (hc : c ∈ 𝓘) :
    ∃ a b, c = a * b ∧
      GeneralLinearGroup.diagonal ![u, 1] * a * (GeneralLinearGroup.diagonal ![u, 1])⁻¹ ∈ 𝓘 ∧
      ∀ n : ℕ, (GeneralLinearGroup.diagonal ![u, 1] ^ n)⁻¹ * b *
        GeneralLinearGroup.diagonal ![u, 1] ^ n ∈ 𝓘 := by
  obtain ⟨c, hc, rfl⟩ := hc
  obtain ⟨a, ha, b, hb, ha', hb', rfl⟩ := exists_eq_blockUnitriangular_mul_blockTriangular
    (ringJacobson_eq_maximalIdeal _).ge hc OrderDual.toDual
  have ha0 : a 1 0 = 0 := ha'.blockTriangular <|
    OrderDual.toDual_lt_toDual.2 (OrderDual.toDual_lt_toDual.2 Fin.zero_lt_one)
  have hb0 : b 0 1 = 0 := hb' (OrderDual.toDual_lt_toDual.2 Fin.zero_lt_one)
  have hb10 := mem_upperTriangularCongruenceSubgroup_iff.1 hb Fin.zero_lt_one
  have ha1 := isUnit_apply_self_of_mem_iwahori ha
  have hb1 := isUnit_apply_self_of_mem_iwahori hb
  refine ⟨_, _, map_mul _ _ _, ?_, fun n ↦ ?_⟩
  · refine mem_map_iwahori_of_map_eq (M := !![a 0 0, r * a 0 1; 0, a 1 1]) (ha1 0) (ha1 1)
      (zero_mem _) ?_
    ext i j
    rw [diagGL_mul_mul_inv_apply]
    fin_cases i <;> fin_cases j <;> simp [ha0, ← hu, mul_right_comm]
  · refine mem_map_iwahori_of_map_eq (M := !![b 0 0, 0; b 1 0 * r ^ n, b 1 1]) (hb1 0) (hb1 1)
      (Ideal.mul_mem_right _ _ hb10) ?_
    ext i j
    rw [← map_pow, diagGL_inv_mul_mul_apply]
    fin_cases i <;> fin_cases j <;> simp [hb0, ← hu, mul_right_comm, ← mul_pow]

/-- **The Atkin–Lehner element of a generator of the maximal ideal normalizes the Iwahori
subgroup.** -/
theorem atkinLehnerUnitGL_mem_normalizer_map_iwahori {ϖ : R}
    (hϖ : maximalIdeal R = Ideal.span {ϖ}) {u : Kˣ} (hu : (u : K) = algebraMap R K ϖ) :
    atkinLehnerUnitGL u ∈ Subgroup.normalizer (𝓘 : Set (GL (Fin 2) K)) := by
  -- The conjugate of `(a b; ϖ c d)` by `w` or by `w⁻¹` is `(d c; ϖ b a)`.
  have key {g h : GL (Fin 2) K} (hg : g ∈ 𝓘) (h' : (h : Matrix (Fin 2) (Fin 2) K) =
      !![g 1 1, ((u⁻¹ : Kˣ) : K) * g 1 0; u * g 0 1, g 0 0]) : h ∈ 𝓘 := by
    obtain ⟨g, hg, rfl⟩ := hg
    have hg1 := isUnit_apply_self_of_mem_iwahori hg
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 <|
      hϖ ▸ mem_upperTriangularCongruenceSubgroup_iff.1 hg Fin.zero_lt_one
    refine mem_map_iwahori_of_map_eq (M := !![g 1 1, c; ϖ * g 0 1, g 0 0]) (hg1 1) (hg1 0) ?_ ?_
    · exact hϖ ▸ Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self ϖ)
    · rw [h']
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← hc, ← hu, mul_comm _ (u : K)]
  refine Subgroup.mem_normalizer_iff.2 fun g ↦ ⟨fun hg ↦ key hg ?_, fun hg ↦ ?_⟩
  · rw [Units.val_mul, Units.val_mul, ← GeneralLinearGroup.innerAut_apply,
      innerAut_atkinLehnerUnitGL_apply]
  · have h := key (h := (atkinLehnerUnitGL u)⁻¹ * (atkinLehnerUnitGL u * g *
      (atkinLehnerUnitGL u)⁻¹) * atkinLehnerUnitGL u) hg (inv_mul_mul_atkinLehnerUnitGL u _)
    simpa [mul_assoc] using h

end LocalRing

section DiscreteValuationRing

variable [IsDomain R] [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {ϖ : R} {u : Kˣ}

/-- The Iwahori subgroup of `GL₂(R)`, as a subgroup of `GL₂(K)`. -/
local notation "𝓘" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap R K)) (iwahori (Fin 2) R)

/-- **Every element of `GL₂(K)` lies in a double coset `I wⁱ tⁿ wʲ I`** with `n ≥ 0`, for the
Atkin–Lehner element `w` of a uniformizer `ϖ` and `t = diag(ϖ, 1)`. This is the Iwahori–Bruhat
decomposition, with the representatives of the extended affine Weyl group written through `w` and
`t`. -/
theorem exists_eq_mul_atkinLehnerUnitGL_zpow_mul_mem_map_iwahori (hϖ : Irreducible ϖ)
    (hu : (u : K) = algebraMap R K ϖ) (g : GL (Fin 2) K) :
    ∃ x ∈ 𝓘, ∃ y ∈ 𝓘, ∃ (i j : ℤ) (n : ℕ), g = x * (atkinLehnerUnitGL u ^ i *
      GeneralLinearGroup.diagonal ![u, 1] ^ n * atkinLehnerUnitGL u ^ j) * y := by
  obtain ⟨m, hm⟩ := GeneralLinear.exists_mem_doubleCoset_iwahoriWeylLift hϖ hu g
  obtain ⟨x, hx, y, hy, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hm
  refine ⟨x, hx, y, hy, ?_⟩
  rw [GeneralLinear.iwahoriWeylLift_apply]
  generalize m.right = σ
  obtain ⟨e, he⟩ : ∃ e : Fin 2 → ℤ, ∀ i, -(m.left i).toAdd = e i := ⟨_, fun _ ↦ rfl⟩
  have he' : (fun i ↦ u ^ (-(m.left i).toAdd)) = ![u ^ e 0, u ^ e 1] :=
    funext (Fin.forall_fin_two.2 ⟨by simp [he], by simp [he]⟩)
  rw [he']
  suffices H : ∃ (i j : ℤ) (n : ℕ),
      GeneralLinearGroup.diagonal ![u ^ e 0, u ^ e 1] * permutationGL σ = atkinLehnerUnitGL u ^ i *
        GeneralLinearGroup.diagonal ![u, 1] ^ n * atkinLehnerUnitGL u ^ j by
    obtain ⟨i, j, n, h⟩ := H
    exact ⟨i, j, n, by rw [h]⟩
  rw [diagonal_vec2_zpow_eq_atkinLehnerUnitGL_zpow_mul]
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  rcases hσ with rfl | rfl
  · obtain ⟨i, j, n, h⟩ := exists_diagonal_vec2_one_zpow_eq u (e 0 - e 1)
    exact ⟨2 * e 1 + i, j, n, by rw [h, _root_.zpow_add]; simp [mul_assoc]⟩
  · obtain ⟨i, j, n, h⟩ := exists_diagonal_vec2_one_zpow_eq u (e 0 - e 1 + 1)
    refine ⟨2 * e 1 + i, j - 1, n, ?_⟩
    rw [_root_.zpow_add_one, ← eq_mul_inv_iff_mul_eq] at h
    rw [h, eq_mul_inv_of_mul_eq (permutationGL_swap_mul_atkinLehnerUnitGL u), _root_.zpow_add,
      _root_.zpow_sub_one]
    group

/-- **`GL₂(R)` and the Atkin–Lehner element of a uniformizer generate `GL₂(K)`.** -/
theorem eq_top_of_range_map_algebraMap_le_of_atkinLehnerUnitGL_mem (hϖ : Irreducible ϖ)
    (hu : (u : K) = algebraMap R K ϖ) {H : Subgroup (GL (Fin 2) K)}
    (hK : (GeneralLinearGroup.map (n := Fin 2) (algebraMap R K)).range ≤ H)
    (hw : atkinLehnerUnitGL u ∈ H) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨x, hx, y, hy, i, j, n, rfl⟩ :=
    exists_eq_mul_atkinLehnerUnitGL_zpow_mul_mem_map_iwahori hϖ hu g
  have ht : GeneralLinearGroup.diagonal ![u, 1] ∈ H := by
    rw [← permutationGL_swap_mul_atkinLehnerUnitGL]
    exact mul_mem (hK ⟨_, map_permutationGL _ _⟩) hw
  exact mul_mem (mul_mem (hK (Subgroup.map_le_range _ _ hx)) (mul_mem (mul_mem (zpow_mem hw i)
    (pow_mem ht n)) (zpow_mem hw j))) (hK (Subgroup.map_le_range _ _ hy))

end DiscreteValuationRing

end TauCeti
