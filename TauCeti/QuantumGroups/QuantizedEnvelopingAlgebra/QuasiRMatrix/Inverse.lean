/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.QuantumGroups.HalfAlgebra.Grading
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Triangular.VanishingCriterion
import TauCeti.RingTheory.MvPowerSeries.Semiconj

/-!
# Uniqueness and the inverse of the quasi-R-matrix

Let `U = QuantizedEnvelopingAlgebra D q` over a field, with `q ≠ 0` and no `qᵢ² = 1`. The file
`TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.QuasiRMatrix.Basic` constructs two families in
`U⁻_(-ν) ⊗ U⁺_ν`: the components `Θ^L_ν` of Lusztig's quasi-R-matrix, with
`Δ(u) Θ^L = Θ^L Δ'(u)`, and the components `Θ_ν` with `Θ Δ(u) = Δ'(u) Θ`. This file proves that each
family is determined by its component `1` in degree zero and by its relation for the `Fᵢ`, and that
`Θ^L` and `Θ` are inverse to each other. As in that file, the sums are stated degree by degree.

All of this follows from a rigidity property. An element of `U ⊗ U⁺_ν`, `ν ≠ 0`, that commutes
with `1 ⊗ Fᵢ` for every `i` is zero, because an element of `U⁺_ν` that commutes with every `Fᵢ` is.
The products `∑_(α + β = ν) Θ^L_α Θ_β` satisfy the relations of a family that commutes with
`Δ(Fᵢ)`, so they vanish for `ν ≠ 0` by induction on `ν`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.tensorPositivePiece`: the subspace `U ⊗ U⁺_ν` of `U ⊗ U`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.eq_zero_of_forall_commute_one_tmul_f`: rigidity.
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

/-! ### The subspaces `U ⊗ U⁺_ν` -/

variable (D q) in
/-- The subspace `U ⊗ U⁺_ν` of `U ⊗ U`. -/
noncomputable def tensorPositivePiece (ν : ι →₀ ℕ) : Submodule K (U ⊗[K] U) :=
  Submodule.span K {x | ∃ u : U, ∃ y ∈ ℋ ν, u ⊗ₜ[K] positiveHalf D q y = x}

/-- `U ⊗ U⁺_ν` is spanned by the `u ⊗ y⁺` for `y` of degree `ν` in the half algebra. -/
theorem tensorPositivePiece_eq_span (ν : ι →₀ ℕ) : tensorPositivePiece D q ν =
    Submodule.span K {x | ∃ u : U, ∃ y ∈ ℋ ν, u ⊗ₜ[K] positiveHalf D q y = x} := (rfl)

/-- `u ⊗ y⁺ ∈ U ⊗ U⁺_ν` for `y` of degree `ν` in the half algebra. -/
theorem tmul_positiveHalf_mem_tensorPositivePiece (u : U) {ν : ι →₀ ℕ}
    {y : Half (cartanBraiding D q) (cartanBraiding_symm D q)} (hy : y ∈ ℋ ν) :
    u ⊗ₜ[K] positiveHalf D q y ∈ tensorPositivePiece D q ν :=
  Submodule.subset_span ⟨u, y, hy, rfl⟩

/-- `(U ⊗ U⁺_α) (U ⊗ U⁺_β) ⊆ U ⊗ U⁺_(α + β)`. -/
theorem mul_mem_tensorPositivePiece {α β : ι →₀ ℕ} {x y : U ⊗[K] U}
    (hx : x ∈ tensorPositivePiece D q α) (hy : y ∈ tensorPositivePiece D q β) :
    x * y ∈ tensorPositivePiece D q (α + β) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [tensorPositivePiece, tensorPositivePiece, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨u, a, ha, rfl⟩, _, ⟨u', b, hb, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, Algebra.TensorProduct.tmul_mul_tmul, ← map_mul]
  exact tmul_positiveHalf_mem_tensorPositivePiece _ (SetLike.mul_mem_graded ha hb)

/-- `1 ⊗ Fᵢ` commutes with `U ⊗ U⁺_ν` if `αᵢ` does not occur in `ν`. -/
theorem commute_one_tmul_f_of_mem_tensorPositivePiece {ν : ι →₀ ℕ} {i : ι} (hν : ν i = 0)
    {x : U ⊗[K] U} (hx : x ∈ tensorPositivePiece D q ν) : Commute (1 ⊗ₜ[K] f D q i) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, y, hy, rfl⟩ := hx
    have h := positiveHalf_mul_f_sub_f_mul_positiveHalf (D := D) (q := q) i y
    rw [halfRemove_eq_zero_of_mem_halfGradedPiece hν hy,
      halfRemoveRight_eq_zero_of_mem_halfGradedPiece hν hy, map_zero, zero_mul, mul_zero, sub_zero,
      smul_zero, sub_eq_zero] at h
    simp [Commute, SemiconjBy, h]
  | zero => exact Commute.zero_right _
  | add x y _ _ hx hy => exact hx.add_right hy
  | smul c x _ hx => exact hx.smul_right c

variable (hq : q ≠ 0) (hq2 : ∀ i, (q ^ D.symmetrizer i) ^ 2 ≠ 1)

/-- `Θ^L_ν ∈ U ⊗ U⁺_ν`, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem lusztigQuasiRComponent_mem_tensorPositivePiece (ν : ι →₀ ℕ) :
    lusztigQuasiRComponent hq hq2 ν ∈ tensorPositivePiece D q ν := by
  classical
  rw [lusztigQuasiRComponent_def hq hq2
      (fun i => (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 i).neg),
    halfCanonicalElement_eq_sum _ (Module.finBasis K _), map_sum]
  refine sum_mem fun j _ => ?_
  rw [Algebra.TensorProduct.map_tmul]
  exact tmul_positiveHalf_mem_tensorPositivePiece _ (Subtype.property _)

/-- `Θ_ν ∈ U ⊗ U⁺_ν`, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem quasiRComponent_mem_tensorPositivePiece (ν : ι →₀ ℕ) :
    quasiRComponent hq hq2 ν ∈ tensorPositivePiece D q ν := by
  classical
  rw [quasiRComponent_def hq hq2 (isUnit_inv_pow_symmetrizer_sub_inv hq hq2),
    halfCanonicalElement_eq_sum _ (Module.finBasis K _), map_sum]
  refine sum_mem fun j _ => ?_
  rw [Algebra.TensorProduct.map_tmul, positiveHalfInv_apply]
  exact tmul_positiveHalf_mem_tensorPositivePiece _
    (halfEquivInv_symm_mem_halfGradedPiece _ _ _ (Subtype.property _))

/-! ### Rigidity -/

include hq hq2 in
/-- **Rigidity.** If `q ≠ 0` and no `qᵢ² = 1`, then an element of `U ⊗ U⁺_ν`, `ν ≠ 0`, that
commutes with every `1 ⊗ Fᵢ` is zero. -/
theorem eq_zero_of_forall_commute_one_tmul_f {ν : ι →₀ ℕ} (hν : ν ≠ 0) {x : U ⊗[K] U}
    (hx : x ∈ tensorPositivePiece D q ν) (h : ∀ i, Commute (1 ⊗ₜ[K] f D q i) x) : x = 0 := by
  let g : ℋ ν →ₗ[K] U := (positiveHalf D q).toLinearMap ∘ₗ (ℋ ν).subtype
  obtain ⟨t, rfl⟩ : ∃ t : ℋ ν ⊗[K] U, TensorProduct.comm K U U (g.rTensor U t) = x := by
    clear h
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, y, hy, rfl⟩ := hx
      exact ⟨⟨y, hy⟩ ⊗ₜ u, by simp [g]⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, by simp⟩
    | smul c x _ hx =>
      obtain ⟨t, rfl⟩ := hx
      exact ⟨c • t, by simp⟩
  suffices ht : t = 0 by rw [ht, map_zero, map_zero]
  let c (i : ι) : U →ₗ[K] U := LinearMap.mulRight K (f D q i) - LinearMap.mulLeft K (f D q i)
  refine tensor_eq_zero_of_forall_rTensor_eq_zero (fun i => c i ∘ₗ g) (fun y hy => ?_) t fun i => ?_
  · have hsub (j : ι) : q ^ D.symmetrizer j - (q ^ D.symmetrizer j)⁻¹ ≠ 0 := fun h0 =>
      (isUnit_inv_pow_symmetrizer_sub_inv hq hq2 j).ne_zero (by rw [h0, inv_zero])
    have h0 := positiveHalf_eq_zero_of_mul_f_sub (D := D) hsub
      (μ := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) ν)
      (fun h0 => hν (Finsupp.ext fun i => by simpa using DFunLike.congr_fun h0 i))
      (positiveHalf_mem_gradedPiece y.property) fun i => ⟨0, by simpa [c, g] using hy i⟩
    exact Subtype.ext (positiveHalf_injective hq (h0.trans (map_zero _).symm))
  · have key (s : U ⊗[K] U) : TensorProduct.comm K U U ((c i).rTensor U s) =
        TensorProduct.comm K U U s * (1 ⊗ₜ[K] f D q i) -
          (1 ⊗ₜ[K] f D q i) * TensorProduct.comm K U U s := by
      induction s with
      | tmul a b => simp [c]
      | add s t hs ht => simp only [map_add, add_mul, mul_add, hs, ht]; abel
    apply (TensorProduct.comm K U U).injective
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, key, (h i).eq, sub_self, map_zero]

include hq hq2 in
/-- A family that commutes with `1 ⊗ Fᵢ` in degree `ν + αᵢ`, as long as its term in degree `ν`
vanishes or `ν = 0`, is zero in nonzero degrees. -/
private theorem eq_zero_of_family {Z : (ι →₀ ℕ) → U ⊗[K] U}
    (hZ : ∀ ν, Z ν ∈ tensorPositivePiece D q ν)
    (hs : ∀ ν i, (ν ≠ 0 → Z ν = 0) → Commute (1 ⊗ₜ[K] f D q i) (Z (ν + Finsupp.single i 1)))
    (ν : ι →₀ ℕ) (hν : ν ≠ 0) : Z ν = 0 := by
  induction hn : ν.degree using Nat.strong_induction_on generalizing ν with
  | _ n ih =>
    refine eq_zero_of_forall_commute_one_tmul_f hq hq2 hν (hZ ν) fun i => ?_
    by_cases hi : ν i = 0
    · exact commute_one_tmul_f_of_mem_tensorPositivePiece hi (hZ ν)
    · have hle : Finsupp.single i 1 ≤ ν := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi)
      have hadd := tsub_add_cancel_of_le hle
      rw [← hadd]
      refine hs _ i fun h0 => ih _ ?_ _ h0 rfl
      have := congrArg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single] at this
      omega

/-! ### Uniqueness -/

/-- **Uniqueness of Lusztig's quasi-R-matrix.** If `q ≠ 0` and no `qᵢ² = 1`, then the components
`Θ^L_ν ∈ U ⊗ U⁺_ν` are determined by `Θ^L_0 = 1` and `Δ(Fᵢ) Θ^L = Θ^L Δ'(Fᵢ)`. Neither the relations
for the `Eᵢ` nor `Θ^L_ν ∈ U⁻ ⊗ U⁺_ν` is needed. -/
theorem eq_lusztigQuasiRComponent {Z : (ι →₀ ℕ) → U ⊗[K] U}
    (hZ : ∀ ν, Z ν ∈ tensorPositivePiece D q ν) (h0 : Z 0 = 1)
    (hs : ∀ ν i, (1 ⊗ₜ[K] f D q i) * Z (ν + Finsupp.single i 1) +
        (f D q i ⊗ₜ[K] simpleKInv D q i) * Z ν =
      Z (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) + Z ν * (f D q i ⊗ₜ[K] simpleK D q i))
    (ν : ι →₀ ℕ) : Z ν = lusztigQuasiRComponent hq hq2 ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · rw [h0, lusztigQuasiRComponent_zero]
  refine sub_eq_zero.1 (eq_zero_of_family hq hq2
    (Z := fun ν => Z ν - lusztigQuasiRComponent hq hq2 ν)
    (fun ν => sub_mem (hZ ν) (lusztigQuasiRComponent_mem_tensorPositivePiece hq hq2 ν))
    (fun ν i h => ?_) ν hν)
  have hz : Z ν = lusztigQuasiRComponent hq hq2 ν := by
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [h0, lusztigQuasiRComponent_zero]
    · exact sub_eq_zero.1 (h hν)
  have h1 := congrArg₂ (· - ·) (hs ν i)
    (one_tmul_f_mul_lusztigQuasiRComponent_add_single_add hq hq2 ν i)
  simp only [hz, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub] at h1
  exact h1

/-- **Uniqueness of `Θ`.** If `q ≠ 0` and no `qᵢ² = 1`, then the components `Θ_ν ∈ U ⊗ U⁺_ν` are
determined by `Θ_0 = 1` and `Θ Δ(Fᵢ) = Δ'(Fᵢ) Θ`. Neither the relations for the `Eᵢ` nor
`Θ_ν ∈ U⁻ ⊗ U⁺_ν` is needed. -/
theorem eq_quasiRComponent {Z : (ι →₀ ℕ) → U ⊗[K] U}
    (hZ : ∀ ν, Z ν ∈ tensorPositivePiece D q ν) (h0 : Z 0 = 1)
    (hs : ∀ ν i, Z (ν + Finsupp.single i 1) * (1 ⊗ₜ[K] f D q i) +
        Z ν * (f D q i ⊗ₜ[K] simpleKInv D q i) =
      (1 ⊗ₜ[K] f D q i) * Z (ν + Finsupp.single i 1) + (f D q i ⊗ₜ[K] simpleK D q i) * Z ν)
    (ν : ι →₀ ℕ) : Z ν = quasiRComponent hq hq2 ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · rw [h0, quasiRComponent_zero]
  refine sub_eq_zero.1 (eq_zero_of_family hq hq2 (Z := fun ν => Z ν - quasiRComponent hq hq2 ν)
    (fun ν => sub_mem (hZ ν) (quasiRComponent_mem_tensorPositivePiece hq hq2 ν))
    (fun ν i h => ?_) ν hν)
  have hz : Z ν = quasiRComponent hq hq2 ν := by
    rcases eq_or_ne ν 0 with rfl | hν
    · rw [h0, quasiRComponent_zero]
    · exact sub_eq_zero.1 (h hν)
  have h1 := congrArg₂ (· - ·) (hs ν i)
    (quasiRComponent_add_single_mul_one_tmul_f_add hq hq2 ν i)
  simp only [hz, add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub] at h1
  exact h1.symm

/-! ### The inverse -/

/-- **`Θ^L Θ = 1`**, in degree `ν` of the second factor, for `q ≠ 0` and no `qᵢ² = 1`. -/
theorem sum_lusztigQuasiRComponent_mul_quasiRComponent (ν : ι →₀ ℕ) :
    ∑ r ∈ antidiagonal ν, lusztigQuasiRComponent hq hq2 r.1 * quasiRComponent hq hq2 r.2 =
      if ν = 0 then 1 else 0 := by
  split_ifs with hν
  · simp [hν]
  -- The generating series of the two families. A power series is the function of its coefficients.
  let A : MvPowerSeries ι (U ⊗[K] U) := lusztigQuasiRComponent hq hq2
  let B : MvPowerSeries ι (U ⊗[K] U) := quasiRComponent hq hq2
  have hA' (ν : ι →₀ ℕ) : MvPowerSeries.coeff ν A = lusztigQuasiRComponent hq hq2 ν := rfl
  have hB' (ν : ι →₀ ℕ) : MvPowerSeries.coeff ν B = quasiRComponent hq hq2 ν := rfl
  have hAB (ν : ι →₀ ℕ) : MvPowerSeries.coeff ν (A * B) = ∑ r ∈ antidiagonal ν,
      lusztigQuasiRComponent hq hq2 r.1 * quasiRComponent hq hq2 r.2 :=
    MvPowerSeries.coeff_mul ν A B
  have h0 : MvPowerSeries.coeff 0 (A * B) = 1 := by simp [hAB]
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
  refine eq_zero_of_family hq hq2 (Z := fun ν => MvPowerSeries.coeff ν (A * B)) (fun ν => ?_)
    (fun ν i h => ?_) ν hν
  · rw [hAB]
    refine sum_mem fun r hr => ?_
    rw [← mem_antidiagonal.1 hr]
    exact mul_mem_tensorPositivePiece (lusztigQuasiRComponent_mem_tensorPositivePiece hq hq2 _)
      (quasiRComponent_mem_tensorPositivePiece hq hq2 _)
  · have h1 := (hZ i).2 ν
    have h2 : MvPowerSeries.coeff ν (A * B) * (f D q i ⊗ₜ[K] simpleKInv D q i) =
        (f D q i ⊗ₜ[K] simpleKInv D q i) * MvPowerSeries.coeff ν (A * B) := by
      rcases eq_or_ne ν 0 with rfl | hν
      · rw [h0, one_mul, mul_one]
      · rw [h hν, zero_mul, mul_zero]
    rw [h2] at h1
    exact (add_right_cancel h1).symm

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
