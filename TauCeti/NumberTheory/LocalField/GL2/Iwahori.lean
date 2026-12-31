/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.AtkinLehner
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.FractionRing
public import TauCeti.NumberTheory.LocalField.Uniformizer
import Mathlib.Tactic.FieldSimp
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.MkOfDetNeZero
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# The Iwahori subgroup of `GL₂` of a local field

Let `F` be a nonarchimedean local field with ring of integers `𝒪[F]` and uniformizer `ϖ`. Let
`K = GL₂(𝒪[F])`, let `I ≤ K` be the Iwahori subgroup of the matrices that are upper triangular
modulo `ϖ`, and put

```text
s = (0 1; 1 0),   t = diag(ϖ, 1),   w = (0 1; ϖ 0),   s w = t,
```

so that `w` is the Atkin–Lehner element `TauCeti.atkinLehnerUnitGL ϖ`. This file proves the facts on
`I`, `K`, `t` and `w` that the theory of the Iwahori-fixed vectors of a representation of `GL₂(F)`
rests on.

## Main results

* `TauCeti.mem_map_iwahori_fin_two_iff`: membership in `I` through the valuations of the entries.
* `TauCeti.isOpen_map_iwahori_integer`, `TauCeti.isCompact_map_iwahori_integer`: `I` is open and
  compact in `GL_m(F)`, for every finite linear order `m`.
* `TauCeti.atkinLehnerUnitGL_mul_mul_inv_mem_map_iwahori_iff`: `w` normalizes `I`.
* `TauCeti.mem_map_iwahori_or_mem_doubleCoset`: `K = I ∪ I s I`.
* `TauCeti.exists_eq_mul_diagonal_conj_mem_map_iwahori`: every element of `I` is a product `a b`
  with `t a t⁻¹ ∈ I` and `t⁻ⁿ b tⁿ ∈ I` for all `n`.
* `TauCeti.exists_eq_mul_atkinLehnerUnitGL_zpow_mul_mem_map_iwahori`: every element of `GL₂(F)`
  lies in a double coset `I wⁱ tⁿ wʲ I` with `n ≥ 0`.
* `TauCeti.eq_top_of_integralGL_le_of_atkinLehnerUnitGL_mem`: `K` and `w` generate `GL₂(F)`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of `p`-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), 5–48.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §17.
-/

public section

open HeckeRing.GLn Matrix ValuativeRel

namespace TauCeti

section Diagonal

variable {F : Type*} [Field F]

/-- The inverse of `diag(t, 1)`. -/
private theorem diagonal_inv (t : Fˣ) :
    (GeneralLinearGroup.diagonal ![t, 1])⁻¹ = GeneralLinearGroup.diagonal ![t⁻¹, 1] := by
  rw [← map_inv]
  congr 1
  ext i; fin_cases i <;> simp

/-- The powers of `diag(t, 1)`. -/
private theorem diagonal_pow (t : Fˣ) (n : ℕ) :
    GeneralLinearGroup.diagonal ![t, 1] ^ n = GeneralLinearGroup.diagonal ![t ^ n, 1] := by
  rw [← map_pow]
  congr 1
  ext i; fin_cases i <;> simp

/-- Every integral power of `diag(ϖ, 1)` is `wⁱ diag(ϖ, 1)ⁿ wʲ` with `n ≥ 0`, for the Atkin–Lehner
element `w`: the negative powers are obtained from `w diag(ϖ, 1)ⁿ w⁻¹ = diag(1, ϖⁿ)`. -/
private theorem diagonal_zpow_eq (ϖ : Fˣ) (m : ℤ) : ∃ (i j : ℤ) (n : ℕ),
    GeneralLinearGroup.diagonal ![ϖ, 1] ^ m = atkinLehnerUnitGL ϖ ^ i *
      GeneralLinearGroup.diagonal ![ϖ, 1] ^ n * atkinLehnerUnitGL ϖ ^ j := by
  obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
  · exact ⟨0, 0, n, by simp⟩
  · refine ⟨-(2 * n) + 1, -1, n, ?_⟩
    have h1 := diagonal_zpow_eq_atkinLehnerUnitGL_zpow_mul ϖ 0 n
    have h2 := atkinLehnerUnitGL_mul_diagonal_mul_inv ϖ ![ϖ ^ n, 1]
    rw [← diagonal_pow] at h2
    simp only [zpow_zero, zero_sub, zpow_natCast, cons_val_zero, cons_val_one] at h1 h2
    rw [_root_.zpow_add, zpow_one, _root_.zpow_neg_one, mul_assoc _ _ (_ ^ n), mul_assoc, h2, h1,
      _root_.zpow_neg _ (2 * _), inv_mul_cancel_left]

end Diagonal

variable {F : Type*} [Field F] [ValuativeRel F]

/-- The Iwahori subgroup of `GL₂(F)`. -/
local notation "𝓘" =>
  Subgroup.map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) (iwahori (Fin 2) 𝒪[F])

/-- **Membership in the Iwahori subgroup of `GL₂`**: the diagonal entries are units, the upper right
entry is integral, and the lower left entry has valuation less than `1`. -/
theorem mem_map_iwahori_fin_two_iff {g : GL (Fin 2) F} :
    g ∈ 𝓘 ↔ valuation F (g 0 0) = 1 ∧ valuation F (g 0 1) ≤ 1 ∧ valuation F (g 1 0) < 1 ∧
      valuation F (g 1 1) = 1 := by
  rw [(valuation F).mem_map_iwahori_integer_iff, det_fin_two]
  simp only [Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨⟨h00, h01⟩, _h10, h11⟩, ⟨-, h, -⟩, hdet⟩
    have h1 : valuation F (g 0 1 * g 1 0) < 1 := by
      rw [map_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le (h Fin.zero_lt_one) h01
    have h2 : valuation F (g 0 0) * valuation F (g 1 1) = 1 := by
      rw [← map_mul, ← sub_add_cancel (g 0 0 * g 1 1) (g 0 1 * g 1 0),
        (valuation F).map_add_eq_of_lt_left (hdet.symm ▸ h1), hdet]
    exact ⟨h00.antisymm (h2.symm.trans_le (mul_le_of_le_one_right' h11)), h01, h Fin.zero_lt_one,
      h11.antisymm (h2.symm.trans_le (mul_le_of_le_one_left' h00))⟩
  · rintro ⟨h00, h01, h10, h11⟩
    have h1 : valuation F (g 0 1 * g 1 0) < valuation F (g 0 0 * g 1 1) := by
      rw [map_mul, map_mul, h00, h11, one_mul, mul_comm]
      exact mul_lt_one_of_lt_of_le h10 h01
    refine ⟨⟨⟨h00.le, h01⟩, h10.le, h11.le⟩, by simp [h10], ?_⟩
    rw [(valuation F).map_sub_eq_of_lt_left h1, map_mul, h00, h11, one_mul]

/-- A diagonal matrix lies in the Iwahori subgroup of `GL₂` if and only if its entries are units. -/
theorem diagonal_mem_map_iwahori_fin_two_iff {d : Fin 2 → Fˣ} :
    GeneralLinearGroup.diagonal d ∈ 𝓘 ↔ ∀ i, valuation F (d i : F) = 1 := by
  rw [mem_map_iwahori_fin_two_iff]
  simp [Fin.forall_fin_two]

/-- The Iwahori subgroup is contained in `GL_n(𝒪[F])`. -/
theorem map_iwahori_le_integralGL {n : Type*} [Fintype n] [LinearOrder n] :
    (iwahori n 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) ≤ integralGL 𝒪[F] F n :=
  Subgroup.map_le_range _ _

/-- **The Bruhat decomposition of `GL₂(𝒪[F])` modulo the Iwahori subgroup**: `K = I ∪ I s I`, for
the permutation matrix `s = (0 1; 1 0)`. -/
theorem mem_map_iwahori_or_mem_doubleCoset {k : GL (Fin 2) F} (hk : k ∈ integralGL 𝒪[F] F (Fin 2)) :
    k ∈ 𝓘 ∨
      k ∈ DoubleCoset.doubleCoset (permutationGL (Equiv.swap 0 1)) (𝓘 : Set (GL (Fin 2) F)) 𝓘 := by
  obtain ⟨hle, hdet⟩ := (valuation F).mem_integralGL_integer_iff.1 hk
  rcases (hle 1 0).lt_or_eq with h | h
  · exact .inl <| (valuation F).mem_map_iwahori_integer_iff.2
      ⟨hle, by simp [Fin.forall_fin_two, h], hdet⟩
  · right
    have h0 : k 1 0 ≠ 0 := fun h0 ↦ by simp [h0] at h
    have hd : k.val.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet
    refine DoubleCoset.mem_doubleCoset.2
      ⟨GeneralLinearGroup.mkOfDetNeZero !![1, k 0 0 / k 1 0; 0, 1] (by simp),
      mem_map_iwahori_fin_two_iff.2 ?_,
      GeneralLinearGroup.mkOfDetNeZero !![k 1 0, k 1 1; 0, -k.val.det / k 1 0] (by simp [h0, hd]),
      mem_map_iwahori_fin_two_iff.2 ?_, ?_⟩
    · simp [GeneralLinearGroup.mkOfDetNeZero, h, hle]
    · simp [GeneralLinearGroup.mkOfDetNeZero, h, hle, hdet]
    · have hs : (permutationGL (Equiv.swap 0 1) : GL (Fin 2) F).val = !![0, 1; 1, 0] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hs, Matrix.mul_apply, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]
      all_goals field_simp
      ring

/-- Conjugation by `diag(t, 1)` multiplies the upper right entry by `t` and the lower left entry by
`t⁻¹`, which gives the condition for the conjugate to lie in the Iwahori subgroup. -/
theorem diagonal_mul_mul_inv_mem_map_iwahori_fin_two_iff {t : Fˣ} {g : GL (Fin 2) F} :
    GeneralLinearGroup.diagonal ![t, 1] * g * (GeneralLinearGroup.diagonal ![t, 1])⁻¹ ∈ 𝓘 ↔
      valuation F (g 0 0) = 1 ∧ valuation F (t * g 0 1) ≤ 1 ∧ valuation F (g 1 0 / t) < 1 ∧
      valuation F (g 1 1) = 1 := by
  rw [mem_map_iwahori_fin_two_iff, diagonal_inv]
  simp [Matrix.mul_apply, div_eq_mul_inv, mul_right_comm]

/-- **The Iwahori factorization along `diag(t, 1)`**, for `t` integral: every `c ∈ I` is `a b` with
`a` upper triangular and `b` lower triangular, so that `diag(t, 1) a diag(t, 1)⁻¹` and `diag(t, 1)⁻ⁿ
b diag(t, 1)ⁿ` lie in `I`. -/
theorem exists_eq_mul_diagonal_conj_mem_map_iwahori {t : Fˣ} (ht : valuation F t ≤ 1)
    {c : GL (Fin 2) F} (hc : c ∈ 𝓘) :
    ∃ a b, c = a * b ∧
      GeneralLinearGroup.diagonal ![t, 1] * a * (GeneralLinearGroup.diagonal ![t, 1])⁻¹ ∈ 𝓘 ∧
      ∀ n : ℕ, (GeneralLinearGroup.diagonal ![t, 1] ^ n)⁻¹ * b *
        GeneralLinearGroup.diagonal ![t, 1] ^ n ∈ 𝓘 := by
  have hdet := ((valuation F).mem_map_iwahori_integer_iff.1 hc).2.2
  obtain ⟨_h00, h01, h10, h11⟩ := mem_map_iwahori_fin_two_iff.1 hc
  have h0 : c 1 1 ≠ 0 := fun h0 ↦ by simp [h0] at h11
  have hd : c.val.det ≠ 0 := fun h0 ↦ by simp [h0] at hdet
  refine ⟨GeneralLinearGroup.mkOfDetNeZero !![c.val.det / c 1 1, c 0 1; 0, c 1 1]
      (by simp [h0, hd]),
    GeneralLinearGroup.mkOfDetNeZero !![1, 0; c 1 0 / c 1 1, 1] (by simp), ?_, ?_, fun n ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, GeneralLinearGroup.mkOfDetNeZero, det_fin_two]
    all_goals field_simp
    ring
  · rw [diagonal_mul_mul_inv_mem_map_iwahori_fin_two_iff]
    simpa [GeneralLinearGroup.mkOfDetNeZero, hdet, h11] using
      (mul_le_of_le_one_left' ht).trans h01
  · rw [← inv_inv (GeneralLinearGroup.diagonal ![t, 1] ^ n), inv_inv (_ ^ n)⁻¹, diagonal_pow,
      diagonal_inv, diagonal_mul_mul_inv_mem_map_iwahori_fin_two_iff]
    simpa [GeneralLinearGroup.mkOfDetNeZero, h11] using
      mul_lt_one_of_lt_of_le h10 (pow_le_one₀ zero_le ht)

section LocalField

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

section Topology

variable (F) (m : Type*) [Fintype m] [LinearOrder m]

/-- The Iwahori subgroup of `GL_m(F)` is open. -/
theorem isOpen_map_iwahori_integer :
    IsOpen ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- For the uniform structure of `F` as a topological group, `Valued.v` is by definition the
  -- canonical valuation of `F`, and its valuation subring has the elements of `𝒪[F]`.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  exact isOpen_map_iwahori (K := F) (m := m)

/-- The Iwahori subgroup of `GL_m(F)` is compact. -/
theorem isCompact_map_iwahori_integer :
    IsCompact ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)) :
      Set (GL m F)) := by
  -- See `TauCeti.isOpen_map_iwahori_integer` for the uniform structure.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  have : CompactSpace (Valued.v (R := F)).valuationSubring :=
    inferInstanceAs (CompactSpace 𝒪[F])
  exact isCompact_map_iwahori (K := F) (m := m)

/-- The Iwahori subgroup of `GL_m(F)` is a compact space. -/
instance compactSpace_map_iwahori_integer :
    CompactSpace ((iwahori m 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F))) :=
  isCompact_iff_compactSpace.1 (isCompact_map_iwahori_integer F m)

end Topology

variable {ϖ : Fˣ}

/-- **The Atkin–Lehner element of a uniformizer normalizes the Iwahori subgroup.** -/
theorem atkinLehnerUnitGL_mul_mul_inv_mem_map_iwahori_iff (hϖ : IsUniformizer F ϖ)
    {g : GL (Fin 2) F} :
    atkinLehnerUnitGL ϖ * g * (atkinLehnerUnitGL ϖ)⁻¹ ∈ 𝓘 ↔ g ∈ 𝓘 := by
  have h := innerAut_atkinLehnerUnitGL_apply ϖ (g : Matrix (Fin 2) (Fin 2) F)
  rw [GeneralLinearGroup.innerAut_apply] at h
  have h' (i j) : (atkinLehnerUnitGL ϖ * g * (atkinLehnerUnitGL ϖ)⁻¹) i j =
      (!![g 1 1, ((ϖ⁻¹ : Fˣ) : F) * g 1 0; ϖ * g 0 1, g 0 0] : Matrix (Fin 2) (Fin 2) F) i j := by
    rw [← h, Units.val_mul, Units.val_mul]
  have hv : valuation F (ϖ : F) ≠ 0 := by simp
  have hlt (x : F) : valuation F x < 1 ↔ valuation F x ≤ valuation F (ϖ : F) := by
    rw [hϖ.valuation_eq, le_uniformizer_iff]
  simp only [mem_map_iwahori_fin_two_iff, h', hlt]
  simp [mul_comm, ← div_eq_mul_inv, div_le_one₀, pos_iff_ne_zero, hv]
  tauto

/-- The Atkin–Lehner element of a uniformizer lies in the normalizer of the Iwahori subgroup. -/
theorem atkinLehnerUnitGL_mem_normalizer_map_iwahori (hϖ : IsUniformizer F ϖ) :
    atkinLehnerUnitGL ϖ ∈ Subgroup.normalizer (𝓘 : Set (GL (Fin 2) F)) :=
  Subgroup.mem_normalizer_iff.2 fun _ ↦
    (atkinLehnerUnitGL_mul_mul_inv_mem_map_iwahori_iff hϖ).symm

/-- **Every element of `GL₂(F)` lies in a double coset `I wⁱ tⁿ wʲ I`** with `n ≥ 0`, for the
Atkin–Lehner element `w` of a uniformizer `ϖ` and `t = diag(ϖ, 1)`. This is the Iwahori–Bruhat
decomposition, with the representatives of the extended affine Weyl group written through `w` and
`t`. -/
theorem exists_eq_mul_atkinLehnerUnitGL_zpow_mul_mem_map_iwahori (hϖ : IsUniformizer F ϖ)
    (g : GL (Fin 2) F) :
    ∃ x ∈ 𝓘, ∃ y ∈ 𝓘, ∃ (i j : ℤ) (n : ℕ), g = x * (atkinLehnerUnitGL ϖ ^ i *
      GeneralLinearGroup.diagonal ![ϖ, 1] ^ n * atkinLehnerUnitGL ϖ ^ j) * y := by
  have hle : (iwahoriOne (Fin 2) (valuation F).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ F)) ≤ 𝓘 := by
    rw [(valuation F).map_iwahori_integer_eq]
    exact Subgroup.map_mono iwahoriOne_le_iwahori
  obtain ⟨x, hx, d, σ, y, hy, rfl⟩ :=
    exists_eq_mul_diagGL_mul_permutationGL_mul_mem_map_iwahoriOne (valuation F).valuationSubring g
  let e (i) : ℤ := (normalizedValuation F (d i)).toAdd
  have hd : GeneralLinearGroup.diagonal d =
      GeneralLinearGroup.diagonal (fun i ↦ d i * (ϖ ^ e i)⁻¹) *
        GeneralLinearGroup.diagonal ![ϖ ^ e 0, ϖ ^ e 1] := by
    rw [← map_mul]
    congr 1
    ext i; fin_cases i <;> simp
  have hd' : GeneralLinearGroup.diagonal (fun i ↦ d i * (ϖ ^ e i)⁻¹) ∈ 𝓘 :=
    diagonal_mem_map_iwahori_fin_two_iff.2 fun i ↦ by
      have : uniformizer F ^ e i ≠ 0 := zpow_ne_zero _ uniformizer_ne_zero
      simp [valuation_eq_uniformizer_zpow, hϖ.valuation_eq, e, this]
  refine ⟨_, mul_mem (hle hx) hd', y, hle hy, ?_⟩
  suffices H : ∃ (i j : ℤ) (n : ℕ),
      GeneralLinearGroup.diagonal ![ϖ ^ e 0, ϖ ^ e 1] * permutationGL σ = atkinLehnerUnitGL ϖ ^ i *
        GeneralLinearGroup.diagonal ![ϖ, 1] ^ n * atkinLehnerUnitGL ϖ ^ j by
    obtain ⟨i, j, n, h⟩ := H
    exact ⟨i, j, n, by rw [hd, ← h]; group⟩
  rw [diagonal_zpow_eq_atkinLehnerUnitGL_zpow_mul]
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
  rcases hσ with rfl | rfl
  · obtain ⟨i, j, n, h⟩ := diagonal_zpow_eq ϖ (e 0 - e 1)
    exact ⟨2 * e 1 + i, j, n, by rw [h, _root_.zpow_add]; simp [mul_assoc]⟩
  · obtain ⟨i, j, n, h⟩ := diagonal_zpow_eq ϖ (e 0 - e 1 + 1)
    refine ⟨2 * e 1 + i, j - 1, n, ?_⟩
    rw [_root_.zpow_add_one, ← eq_mul_inv_iff_mul_eq] at h
    rw [h, eq_mul_inv_of_mul_eq (permutationGL_swap_mul_atkinLehnerUnitGL ϖ), _root_.zpow_add,
      _root_.zpow_sub_one]
    group

/-- **`GL₂(𝒪[F])` and the Atkin–Lehner element of a uniformizer generate `GL₂(F)`.** -/
theorem eq_top_of_integralGL_le_of_atkinLehnerUnitGL_mem (hϖ : IsUniformizer F ϖ)
    {H : Subgroup (GL (Fin 2) F)} (hK : integralGL 𝒪[F] F (Fin 2) ≤ H)
    (hw : atkinLehnerUnitGL ϖ ∈ H) : H = ⊤ := by
  refine eq_top_iff.2 fun g _ ↦ ?_
  obtain ⟨x, hx, y, hy, i, j, n, rfl⟩ :=
    exists_eq_mul_atkinLehnerUnitGL_zpow_mul_mem_map_iwahori hϖ g
  have ht : GeneralLinearGroup.diagonal ![ϖ, 1] ∈ H := by
    rw [← permutationGL_swap_mul_atkinLehnerUnitGL]
    exact mul_mem (hK (permutationGL_mem_integralGL _)) hw
  exact mul_mem (mul_mem (hK (map_iwahori_le_integralGL hx)) (mul_mem (mul_mem (zpow_mem hw i)
    (pow_mem ht n)) (zpow_mem hw j))) (hK (map_iwahori_le_integralGL hy))

end LocalField

end TauCeti
