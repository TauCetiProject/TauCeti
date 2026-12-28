/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Basic
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.TensorPositivePiece
import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.Rigidity
import TauCeti.RingTheory.MvPowerSeries.Semiconj

/-!
# Uniqueness and the inverse of the quasi-R-matrix

Let `U = QuantizedEnvelopingAlgebra D q` over a field, with `q ≠ 0` and no `qᵢ² = 1`. The file
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Basic` constructs two families in
`U⁻_(-ν) ⊗ U⁺_ν`: the components `Θ^L_ν` of Lusztig's quasi-R-matrix, with
`Δ(u) Θ^L = Θ^L Δ'(u)`, and the components `Θ_ν` with `Θ Δ(u) = Δ'(u) Θ`. This file proves that each
family is determined by its component `1` in degree zero and by its relation for the `Fᵢ`, and that
`Θ^L` and `Θ` are inverse to each other. As in that file, the sums are stated degree by degree.

All of this follows from a rigidity property, `eq_zero_of_forall_commute_one_tmul_f`: an element of
`U ⊗ U⁺_ν`, `ν ≠ 0`, that commutes with `1 ⊗ Fᵢ` for every `i` is zero. By induction on `ν`, a
family in `U ⊗ U⁺_ν` is determined by its term in degree zero and by relations that express the
commutator of its term in degree `ν + αᵢ` with `1 ⊗ Fᵢ` by its term in degree `ν`. The products
`∑_(α + β = ν) Θ^L_α Θ_β` satisfy the relations of a family that commutes with `Δ(Fᵢ)`. So does the
family that is `1` in degree zero and zero elsewhere, and the two are therefore equal.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.eq_lusztigQuasiRComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.eq_quasiRComponent`: uniqueness.
* `TauCeti.QuantizedEnvelopingAlgebra.sum_lusztigQuasiRComponent_mul_quasiRComponent`,
  `TauCeti.QuantizedEnvelopingAlgebra.sum_quasiRComponent_mul_lusztigQuasiRComponent`:
  `Θ^L Θ = 1` and `Θ Θ^L = 1`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Theorem 4.1.2 and Corollary 4.1.3.
-/

public section

open Finset TensorProduct

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "ℋ" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

/-! ### The components lie in `U ⊗ U⁺_ν` -/

/-- `S ⊗ T ⊆ U ⊗ U⁺_ν` for `T = U⁺_ν`. -/
private theorem mem_tensorPositivePiece_of_mem_range {ν : ι →₀ ℕ} {S : Submodule K U}
    {x : U ⊗[K] U} (hx : x ∈ LinearMap.range (TensorProduct.map S.subtype
      ((ℋ ν).map (positiveHalf D q).toLinearMap).subtype)) : x ∈ tensorPositivePiece D q ν := by
  rw [TensorProduct.range_map_eq_span_tmul] at hx
  refine Submodule.span_le.2 ?_ hx
  rintro _ ⟨u, ⟨_, y, hy, rfl⟩, rfl⟩
  exact tmul_positiveHalf_mem_tensorPositivePiece _ hy

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

/-- `Θ^L_ν ∈ U ⊗ U⁺_ν`, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem lusztigQuasiRComponent_mem_tensorPositivePiece (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν ∈ tensorPositivePiece D q ν := by
  rw [lusztigQuasiRComponent_def hq hq2 fun i => (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 i).neg]
  exact mem_tensorPositivePiece_of_mem_range (map_halfCanonicalElement_mem _ _ _ (S := ⊤)
    (fun _ _ => Submodule.mem_top) fun _ hz => Submodule.mem_map_of_mem hz)

/-- `Θ_ν ∈ U ⊗ U⁺_ν`, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem quasiRComponent_mem_tensorPositivePiece (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ tensorPositivePiece D q ν := by
  rw [quasiRComponent_def hq hq2 (isUnit_inv_pow_symmetrizer_sub_inv hq hq2)]
  refine mem_tensorPositivePiece_of_mem_range (map_halfCanonicalElement_mem _ _ _ (S := ⊤)
    (fun _ _ => Submodule.mem_top) fun z hz => ?_)
  rw [positiveHalfInv_apply]
  exact Submodule.mem_map_of_mem (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hz)

/-! ### Uniqueness -/

include hq2 in
/-- Two families in `U ⊗ U⁺_ν` with the same term in degree zero are equal if they satisfy the same
relations `(1 ⊗ Fᵢ) Z_(ν + αᵢ) + Aᵢ Z_ν = Z_(ν + αᵢ) (1 ⊗ Fᵢ) + Z_ν Bᵢ`, for no `qᵢ² = 1`. -/
private theorem eq_of_recurrence {A B : ι → U ⊗[K] U} {Z W : (ι →₀ ℕ) → U ⊗[K] U}
    (hZ : ∀ ν, Z ν ∈ tensorPositivePiece D q ν) (hW : ∀ ν, W ν ∈ tensorPositivePiece D q ν)
    (h0 : Z 0 = W 0)
    (hZs : ∀ ν i, (1 ⊗ₜ[K] f D q i) * Z (ν + Finsupp.single i 1) + A i * Z ν =
      Z (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) + Z ν * B i)
    (hWs : ∀ ν i, (1 ⊗ₜ[K] f D q i) * W (ν + Finsupp.single i 1) + A i * W ν =
      W (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) + W ν * B i)
    (ν : ι →₀ ℕ) : Z ν = W ν := by
  induction hn : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ n ih =>
    rcases eq_or_ne ν 0 with rfl | hν
    · exact h0
    refine sub_eq_zero.1
      (eq_zero_of_forall_commute_one_tmul_f hq2 hν (sub_mem (hZ ν) (hW ν)) fun i => ?_)
    by_cases hi : ν i = 0
    · exact commute_one_tmul_f_of_mem_tensorPositivePiece hi (sub_mem (hZ ν) (hW ν))
    · obtain ⟨μ, rfl⟩ : ∃ μ, ν = μ + Finsupp.single i 1 := ⟨ν - Finsupp.single i 1,
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))).symm⟩
      rw [map_add, Finsupp.degree_single] at hn
      have h := congrArg₂ (· - ·) (hZs μ i) (hWs μ i)
      simp only [ih _ (by omega) μ rfl, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub] at h
      exact h

/-- **Uniqueness of Lusztig's quasi-R-matrix.** If `q ≠ 0` and no `qᵢ² = 1`, then the components
`Θ^L_ν ∈ U ⊗ U⁺_ν` are determined by `Θ^L_0 = 1` and `Δ(Fᵢ) Θ^L = Θ^L Δ'(Fᵢ)`. Neither the relations
for the `Eᵢ` nor `Θ^L_ν ∈ U⁻ ⊗ U⁺_ν` is needed. -/
theorem eq_lusztigQuasiRComponent {Z : (ι →₀ ℕ) → U ⊗[K] U}
    (hZ : ∀ ν, Z ν ∈ tensorPositivePiece D q ν) (h0 : Z 0 = 1)
    (hs : ∀ ν i, (1 ⊗ₜ[K] f D q i) * Z (ν + Finsupp.single i 1) +
        (f D q i ⊗ₜ[K] simpleKInv D q i) * Z ν =
      Z (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) + Z ν * (f D q i ⊗ₜ[K] simpleK D q i))
    (ν : ι →₀ ℕ) : Z ν = lusztigQuasiRComponent hq hq2 ν :=
  eq_of_recurrence hq2 hZ (lusztigQuasiRComponent_mem_tensorPositivePiece hq hq2)
    (h0.trans (lusztigQuasiRComponent_zero hq hq2).symm) hs
    (one_tmul_f_mul_lusztigQuasiRComponent_add_single_add hq hq2) ν

/-- **Uniqueness of `Θ`.** If `q ≠ 0` and no `qᵢ² = 1`, then the components `Θ_ν ∈ U ⊗ U⁺_ν` are
determined by `Θ_0 = 1` and `Θ Δ(Fᵢ) = Δ'(Fᵢ) Θ`. Neither the relations for the `Eᵢ` nor
`Θ_ν ∈ U⁻ ⊗ U⁺_ν` is needed. -/
theorem eq_quasiRComponent {Z : (ι →₀ ℕ) → U ⊗[K] U}
    (hZ : ∀ ν, Z ν ∈ tensorPositivePiece D q ν) (h0 : Z 0 = 1)
    (hs : ∀ ν i, Z (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) +
        Z ν * (f D q i ⊗ₜ[K] simpleKInv D q i) =
      (1 ⊗ₜ[K] f D q i) * Z (ν + Finsupp.single i 1) + (f D q i ⊗ₜ[K] simpleK D q i) * Z ν)
    (ν : ι →₀ ℕ) : Z ν = quasiRComponent hq hq2 ν :=
  eq_of_recurrence hq2 hZ (quasiRComponent_mem_tensorPositivePiece hq hq2)
    (h0.trans (quasiRComponent_zero hq hq2).symm) (fun ν i => (hs ν i).symm)
    (fun ν i => (quasiRComponent_add_single_mul_one_tmul_f_add hq hq2 ν i).symm) ν

/-! ### The inverse -/

/-- **`Θ^L Θ = 1`**, in degree `ν` of the second factor, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem sum_lusztigQuasiRComponent_mul_quasiRComponent (ν : ι →₀ ℕ) :
    ∑ r ∈ antidiagonal ν, lusztigQuasiRComponent hq hq2 r.1 * quasiRComponent hq hq2 r.2 =
      if ν = 0 then 1 else 0 := by
  -- The generating series of the two families. A power series is the function of its coefficients.
  let A : MvPowerSeries ι (U ⊗[K] U) := lusztigQuasiRComponent hq hq2
  let B : MvPowerSeries ι (U ⊗[K] U) := quasiRComponent hq hq2
  have hA' (ν : ι →₀ ℕ) : MvPowerSeries.coeff ν A = lusztigQuasiRComponent hq hq2 ν := rfl
  have hB' (ν : ι →₀ ℕ) : MvPowerSeries.coeff ν B = quasiRComponent hq hq2 ν := rfl
  have hAB (ν : ι →₀ ℕ) : MvPowerSeries.coeff ν (A * B) = ∑ r ∈ antidiagonal ν,
      lusztigQuasiRComponent hq hq2 r.1 * quasiRComponent hq hq2 r.2 :=
    MvPowerSeries.coeff_mul ν A B
  have hA (i : ι) := (MvPowerSeries.semiconjBy_C_add_monomial_iff A (1 ⊗ₜ[K] f D q i)
    (f D q i ⊗ₜ[K] simpleK D q i) (f D q i ⊗ₜ[K] simpleKInv D q i) i).2
      ⟨fun ν hi => hA' ν ▸ commute_one_tmul_f_lusztigQuasiRComponent hq hq2 hi, fun ν => by
        rw [hA', hA']
        exact (one_tmul_f_mul_lusztigQuasiRComponent_add_single_add hq hq2 ν i).symm⟩
  have hB (i : ι) := (MvPowerSeries.semiconjBy_C_add_monomial_iff B (1 ⊗ₜ[K] f D q i)
    (f D q i ⊗ₜ[K] simpleKInv D q i) (f D q i ⊗ₜ[K] simpleK D q i) i).2
      ⟨fun ν hi => hB' ν ▸ commute_one_tmul_f_quasiRComponent hq hq2 hi, fun ν => by
        rw [hB', hB']
        exact quasiRComponent_add_single_mul_one_tmul_f_add hq hq2 ν i⟩
  have hZ (i : ι) := (MvPowerSeries.semiconjBy_C_add_monomial_iff (A * B) _ _ _ i).1
    ((hA i).mul_left (hB i))
  rw [← hAB]
  -- The coefficients of `A * B` and of `1` satisfy the same relations.
  refine eq_of_recurrence hq2 (A := fun i => f D q i ⊗ₜ[K] simpleKInv D q i)
    (B := fun i => f D q i ⊗ₜ[K] simpleKInv D q i) (Z := fun ν => MvPowerSeries.coeff ν (A * B))
    (W := fun ν => if ν = 0 then 1 else 0) (fun ν => ?_) (fun ν => ?_) (by simp [hAB])
    (fun ν i => ((hZ i).2 ν).symm) (fun ν i => ?_) ν
  · rw [hAB]
    refine sum_mem fun r hr => ?_
    rw [← mem_antidiagonal.1 hr]
    exact mul_mem_tensorPositivePiece (lusztigQuasiRComponent_mem_tensorPositivePiece hq hq2 _)
      (quasiRComponent_mem_tensorPositivePiece hq hq2 _)
  · split_ifs with hν
    · exact hν ▸ one_mem_tensorPositivePiece
    · exact zero_mem _
  · by_cases hν : ν = 0 <;> simp [hν]

/-- **`Θ Θ^L = 1`**, in degree `ν` of the second factor, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem sum_quasiRComponent_mul_lusztigQuasiRComponent (ν : ι →₀ ℕ) :
    ∑ r ∈ antidiagonal ν, quasiRComponent hq hq2 r.1 * lusztigQuasiRComponent hq hq2 r.2 =
      if ν = 0 then 1 else 0 := by
  -- The generating series of the two families. A power series is the function of its coefficients.
  let A : MvPowerSeries ι (U ⊗[K] U) := lusztigQuasiRComponent hq hq2
  let B : MvPowerSeries ι (U ⊗[K] U) := quasiRComponent hq hq2
  have hAB : A * B = 1 := by
    ext ν
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one]
    exact sum_lusztigQuasiRComponent_mul_quasiRComponent hq hq2 ν
  have h0 : MvPowerSeries.constantCoeff B = 1 := quasiRComponent_zero hq hq2
  -- `B` is invertible because its constant coefficient is `1`.
  obtain ⟨u, hu⟩ : IsUnit B := MvPowerSeries.isUnit_iff_constantCoeff.2 (h0 ▸ isUnit_one)
  have hA : A = ↑u⁻¹ := left_inv_eq_right_inv hAB (by rw [← hu, u.mul_inv])
  have hBA : B * A = 1 := by rw [hA, ← hu, u.mul_inv]
  have h := congrArg (MvPowerSeries.coeff ν) hBA
  rwa [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_one] at h

end TauCeti.QuantizedEnvelopingAlgebra
