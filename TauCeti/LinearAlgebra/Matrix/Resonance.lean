/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Spectral resonances of matrix intertwiners

A nonzero intertwiner between a scalar multiple of the source and the target exists exactly
when their spectra meet (`Matrix.exists_ne_zero_smul_mul_eq_mul_iff`), and the signed scaled
Sylvester operator `X ↦ c • (X * B) - A * X` is bijective exactly when no scaled eigenvalue of
`B` lies in the spectrum of `A` (`Matrix.bijective_neg_sylvesterMap_smul_iff`). For a dilation of
infinite order, invertibility of the source restricts the integer powers at which this can occur to
a finite set. This bounds the degrees of horizontal maps between constant difference systems.

Over an algebraically closed normed field, if every eigenvalue of `C` lies in the annulus
`‖q‖ < ‖a‖ ≤ 1`, then no
positive power of `q` is resonant for `C`. The operators `X ↦ q ^ m • (X * C) - C * X` with
`m > 0` are bijective (`Matrix.bijective_smul_mul_sub_mul_of_spectrum_norm_mem_Ioc`).

## References

* J. Sauloy, *Galois theory of fuchsian q-difference equations*, Ann. Sci. Éc. Norm. Sup.
  **36** (2003), 925–968, Lemma 2.1.3.2.
-/

public section

open scoped Pointwise
open Set

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Over an algebraically closed field, the equation `c • (X * A) = B * X` admits a nonzero
solution exactly when a source eigenvalue scaled by `c` is a target eigenvalue. -/
theorem exists_ne_zero_smul_mul_eq_mul_iff [IsAlgClosed K] (c : Kˣ)
    (A : Matrix n n K) (B : Matrix m m K) :
    (∃ X : Matrix m n K, X ≠ 0 ∧ (c : K) • (X * A) = B * X) ↔
      ∃ a ∈ spectrum K A, (c : K) * a ∈ spectrum K B := by
  have hdisjoint : (∃ a ∈ spectrum K A, (c : K) * a ∈ spectrum K B) ↔
      ¬ Disjoint (spectrum K B) (spectrum K (c • A)) := by
    rw [Set.not_disjoint_iff, spectrum.unit_smul_eq_smul]
    constructor
    · rintro ⟨a, ha, hb⟩
      exact ⟨(c : K) * a, hb, Set.smul_mem_smul_set (a := c) ha⟩
    · rintro ⟨b, hb, ha⟩
      obtain ⟨a, haA, rfl⟩ := Set.mem_smul_set.mp ha
      exact ⟨a, haA, hb⟩
  have hinj : Function.Injective (sylvesterMap B (c • A)) ↔
      Function.Bijective (sylvesterMap B (c • A)) :=
    ⟨fun h ↦ ⟨h, LinearMap.surjective_of_injective h⟩,
      Function.Bijective.injective⟩
  have hkernel (X : Matrix m n K) :
      sylvesterMap B (c • A) X = 0 ↔ (c : K) • (X * A) = B * X := by
    rw [sylvesterMap_apply, Matrix.mul_smul, sub_eq_zero, eq_comm, Units.smul_def]
  rw [hdisjoint, ← bijective_sylvesterMap_iff, ← hinj, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot']
  push Not
  simp only [hkernel, and_comm]

/-- Over an algebraically closed field, the scaled signed Sylvester operator
`X ↦ c • (X * B) - A * X` (that is, `-Matrix.sylvesterMap A ((c : K) • B)`) is bijective if and
only if no eigenvalue of `B` scaled by `c` is an eigenvalue of `A`. -/
theorem bijective_neg_sylvesterMap_smul_iff [IsAlgClosed K] (c : Kˣ)
    (A : Matrix m m K) (B : Matrix n n K) :
    Function.Bijective (-sylvesterMap A ((c : K) • B)) ↔
      ∀ α ∈ spectrum K A, ∀ β ∈ spectrum K B, (c : K) * β ≠ α := by
  have hneg : ⇑(-sylvesterMap A ((c : K) • B)) =
      ⇑(Equiv.neg _) ∘ ⇑(sylvesterMap A ((c : K) • B)) :=
    funext fun X ↦ by simp only [Function.comp_apply, LinearMap.neg_apply, Equiv.neg_apply]
  have hinj : Function.Injective (sylvesterMap A ((c : K) • B)) ↔
      Function.Bijective (sylvesterMap A ((c : K) • B)) :=
    ⟨fun h ↦ ⟨h, LinearMap.surjective_of_injective h⟩, Function.Bijective.injective⟩
  have hkernel (X : Matrix m n K) :
      sylvesterMap A ((c : K) • B) X = 0 ↔ (c : K) • (X * B) = A * X := by
    rw [sylvesterMap_apply, Matrix.mul_smul, sub_eq_zero, eq_comm]
  rw [hneg, (Equiv.neg _).bijective.of_comp_iff', ← hinj, ← LinearMap.ker_eq_bot,
    LinearMap.ker_eq_bot', ← not_iff_not]
  push Not
  simp_rw [hkernel]
  rw [exists_congr fun _ ↦ and_comm, exists_ne_zero_smul_mul_eq_mul_iff c B A]
  exact ⟨fun ⟨β, hβ, hα⟩ ↦ ⟨_, hα, β, hβ, rfl⟩, fun ⟨_, hα, β, hβ, heq⟩ ↦ ⟨β, hβ, heq ▸ hα⟩⟩

/-- For an infinite-order dilation and an invertible source matrix, only finitely many
integer powers of the dilation can take a source eigenvalue to a target eigenvalue. -/
theorem finite_resonantExponents (q : Kˣ) (hq : ¬ IsOfFinOrder q)
    (A : Matrix n n K) (hA : IsUnit A) (B : Matrix m m K) :
    {k : ℤ | ∃ a ∈ spectrum K A, (q : K) ^ k * a ∈ spectrum K B}.Finite := by
  have hfin : (Set.image2 (fun (b a : K) ↦ b / a) (spectrum K B) (spectrum K A)).Finite :=
    B.finite_spectrum.image2 _ A.finite_spectrum
  have hinj : Function.Injective (fun k : ℤ ↦ (q : K) ^ k) := by
    intro i j h
    apply (injective_zpow_iff_not_isOfFinOrder.mpr hq)
    exact Units.ext (by simpa only [Units.val_zpow_eq_zpow_val] using h)
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro k ⟨a, ha, hb⟩
  have ha₀ : a ≠ 0 := fun h ↦ (spectrum.zero_notMem_iff K).mpr hA (h ▸ ha)
  exact ⟨(q : K) ^ k * a, hb, a, ha, mul_div_cancel_right₀ _ ha₀⟩

end Matrix

namespace Matrix

variable {K ι : Type*} [NormedField K] [IsAlgClosed K] [Fintype ι] [DecidableEq ι]

/-- If every eigenvalue of `C` lies in the annulus `‖q‖ < ‖a‖ ≤ 1`, then the operator
`X ↦ q ^ m • (X * C) - C * X` is bijective for every `m > 0`. -/
theorem bijective_smul_mul_sub_mul_of_spectrum_norm_mem_Ioc {q : Kˣ} {C : Matrix ι ι K}
    (hC : ∀ a ∈ spectrum K C, ‖a‖ ∈ Set.Ioc ‖(q : K)‖ 1)
    {m : ℕ} (hm : 0 < m) :
    Function.Bijective (fun X : Matrix ι ι K ↦ (q : K) ^ m • (X * C) - C * X) := by
  have heq : (fun X : Matrix ι ι K ↦ (q : K) ^ m • (X * C) - C * X) =
      ⇑(-sylvesterMap C (((q ^ m : Kˣ) : K) • C)) := by
    funext X
    simp only [LinearMap.neg_apply, sylvesterMap_apply, Matrix.mul_smul, neg_sub,
      Units.val_pow_eq_pow_val]
  rw [heq, bijective_neg_sylvesterMap_smul_iff]
  intro b hb a ha h
  have hq : ‖(q : K)‖ < 1 := (hC b hb).1.trans_le (hC b hb).2
  have hq₀ : 0 ≤ ‖(q : K)‖ := norm_nonneg _
  have hqm : ‖(q : K)‖ ^ m ≤ ‖(q : K)‖ := by
    simpa using pow_le_pow_of_le_one hq₀ hq.le hm
  apply (hC b hb).1.not_ge
  rw [← h, norm_mul, Units.val_pow_eq_pow_val, norm_pow]
  exact (mul_le_mul_of_nonneg_right hqm (norm_nonneg a)).trans
    (by simpa using mul_le_of_le_one_right hq₀ (hC a ha).2)

end Matrix
