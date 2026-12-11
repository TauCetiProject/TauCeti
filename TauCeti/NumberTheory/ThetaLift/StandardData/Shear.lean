/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.NumberTheory.ThetaLift.StandardData.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant
import TauCeti.Topology.LocallyConstant.Compact

/-!
# Shear invariance of the standard column datum

Let `O` be a compact subring of a commutative topological ring `A`, `χ` a multiplicative
character of `O`, and `s` an integral matrix with `b` rows and `b + a` columns. A matrix `u` with
`p` columns and `s * u = 0` defines the shears `y ↦ y + u * z * s * y` of `(b + a) × b` matrices.
An `ℝ`-linear map `Λ` that is invariant under all these shears on a set `M` of locally constant,
compactly supported functions takes the same value on the standard column datum
`O.standardColDatum χ s` and on its composite with `y ↦ y + u * r * y`, for any matrix `r` with
`p` rows and `r * u = 0`, when both functions lie in `M`.

The proof replaces each function by its mean over the shears by `r * t`, for integral `t`, with
respect to a Haar measure on the compact group of integral matrices. This does not change `Λ`, since
the shears form a locally constant family (`IsLocallyConstant.comp_of_leftInverse`,
`IsLocallyConstant.map_integral_apply_eq`). The two means agree: where the datum does not vanish
identically along `u`, the shear by `r` is a translation of the parameter `t`.

## Main results

* `Subring.map_shear_standardColDatum_eq`: a shear-invariant linear map takes the same value on
  the standard column datum and on its shear by `r`.

## References

This is [ShortProof], `lsernau/grh-lean` at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
[grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/SiegelWeil/Tower/LineGaussSums.lean)
(`New.Exchange.map_shear_stdColDatum_eq`, `New.isIntMatrix_of_stdColDatum_ne_zero`), with the
averaging inputs `New.schwartzBruhat.isLocallyConstant_curry` and
`New.integral_mem_of_isLocallyConstant` from
[grh/src/Lib/Adelic/Adeles/LocalFactors.lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Adeles/LocalFactors.lean)
(Apache 2.0, Copyright 2026 Anthropic, PBC). It is generalized from a semilocal field to a compact
subring of a commutative topological ring, from a column `u` to a block of `p` columns, from `ℂ`
to any complete normed field of values that is a normed `ℝ`-space, and from `ℂ`-valued linear
forms to `ℝ`-linear maps into any `ℝ`-module `E`; the space `M` is any set of locally constant,
compactly supported functions, with no `Submodule` structure and no prescribed vanishing set `U`.
-/

public section

noncomputable section

open Matrix MeasureTheory

namespace Subring

variable {A C E b a p : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [NormedField C] [NormedSpace ℝ C] [CompleteSpace C] [AddCommGroup E] [Module ℝ E]
  [Fintype b] [Fintype a] [Fintype p] [DecidableEq b]

omit [TopologicalSpace A] [IsTopologicalRing A] in
/-- Taking values in `A` commutes with matrix multiplication over a subring `O`. -/
theorem matrix_map_val_mul {m n l : Type*} [Fintype n] (O : Subring A) (x : Matrix m n O)
    (y : Matrix n l O) : (x * y).map Subtype.val = x.map Subtype.val * y.map Subtype.val :=
  Matrix.map_mul (f := O.subtype)

/-- Let `O` be a compact subring of `A`, `s` an integral matrix, and `u`, `r` matrices with
`s * u = 0` and `r * u = 0`. If an `ℝ`-linear map `Λ` is invariant under the shears
`Ψ ↦ Ψ (· + u * z * s * ·)` of the members of a set `M` of locally constant, compactly supported
functions, then it takes the same value on the standard column datum `Ψ_s` and on
`y ↦ Ψ_s (y + u * r * y)`, when both lie in `M`. -/
theorem map_shear_standardColDatum_eq (O : Subring A) (hO : IsCompact (O : Set A))
    (χ : MulChar O C) (s : Matrix b (b ⊕ a) O) {u : Matrix (b ⊕ a) p A}
    {r : Matrix p (b ⊕ a) A} (hsu : s.map Subtype.val * u = 0) (hru : r * u = 0)
    {M : Set (Matrix (b ⊕ a) b A → C)}
    (hM : ∀ Ψ ∈ M, IsLocallyConstant Ψ ∧ HasCompactSupport Ψ)
    (Λ : (Matrix (b ⊕ a) b A → C) →ₗ[ℝ] E) (hΛ : ∀ Ψ ∈ M, ∀ z : Matrix p b A,
      Λ (fun y ↦ Ψ (y + u * (z * (s.map Subtype.val * y)))) = Λ Ψ)
    (h_std : O.standardColDatum χ s ∈ M)
    (h_shear : (fun y ↦ O.standardColDatum χ s (y + u * (r * y))) ∈ M) :
    Λ (fun y ↦ O.standardColDatum χ s (y + u * (r * y))) = Λ (O.standardColDatum χ s) := by
  set s' : Matrix b (b ⊕ a) A := s.map Subtype.val
  set Ψ₀ := O.standardColDatum χ s
  -- Average over the shears by `r * t` for integral `t`, with the normalized Haar measure `ν`.
  have : CompactSpace O := isCompact_iff_compactSpace.1 hO
  let S := Matrix (b ⊕ a) b O
  have : CompactSpace S := inferInstanceAs (CompactSpace ((b ⊕ a) → b → O))
  borelize S
  let μ : Measure S := .addHaar
  let ν : Measure S := (μ Set.univ)⁻¹ • μ
  let τ (t : S) (y : Matrix (b ⊕ a) b A) := y + u * (r * t.map Subtype.val * (s' * y))
  have hsτ (t : S) (y) : s' * τ t y = s' * y := by
    simp [τ, Matrix.mul_add, ← Matrix.mul_assoc, s', hsu]
  let mean (Φ : Matrix (b ⊕ a) b A → C) (y : Matrix (b ⊕ a) b A) : C := ∫ t, Φ (τ t y) ∂ν
  have h_mean {Φ} (hΦ : Φ ∈ M) : Λ (mean Φ) = Λ Φ :=
    IsLocallyConstant.map_integral_apply_eq ((hM Φ hΦ).1.comp_of_leftInverse (hM Φ hΦ).2
      (fun _ ↦ image_eq_zero_of_notMem_tsupport)
      (g := fun t x ↦ x - u * (r * t.map Subtype.val * (s' * x)))
      (fun t y ↦ by simp [hsτ, τ]) (by fun_prop) (by fun_prop)) Λ
      fun t ↦ by simpa [τ, Matrix.mul_assoc] using hΛ Φ hΦ (r * t.map Subtype.val)
  suffices h_eq : mean (fun y ↦ Ψ₀ (y + u * (r * y))) = mean Ψ₀ by
    rw [← h_mean h_shear, h_eq, h_mean h_std]
  funext y
  by_cases hy : ∃ ρ : Matrix p b A, Ψ₀ (y + u * ρ) ≠ 0
  · -- Then `s' * y = s * y₀` for an integral `y₀ = y + u * ρ` with `s * y₀` invertible, and the
    -- shear by `r` moves `τ t y` to `τ (t + t₀) y` for the integral `t₀ = y₀ * (s * y₀)⁻¹`.
    obtain ⟨ρ, hρ⟩ := hy
    obtain ⟨y₀, hy₀, hdet⟩ := (O.standardColDatum_ne_zero_iff χ s).1 hρ
    have hsy : s' * y = (s * y₀).map Subtype.val := by
      rw [matrix_map_val_mul, hy₀, Matrix.mul_add, ← Matrix.mul_assoc, hsu, Matrix.zero_mul,
        add_zero]
    let t₀ : S := y₀ * (s * y₀)⁻¹
    have ht₀ : t₀.map Subtype.val * (s' * y) = y + u * ρ := by
      rw [hsy, ← matrix_map_val_mul, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one,
        hy₀]
    have h_shift (t : S) : τ t y + u * (r * τ t y) = τ (t + t₀) y := by
      simp [τ, Matrix.map_add Subtype.val (fun (_ _ : O) ↦ rfl) t t₀, Matrix.add_mul,
        Matrix.mul_add, Matrix.mul_assoc, ht₀, ← Matrix.mul_assoc r u, hru, add_assoc]
    simp only [mean, h_shift]
    exact integral_add_right_eq_self (fun t ↦ Ψ₀ (τ t y)) t₀
  · -- Otherwise both integrands vanish.
    have h_zero (ρ : Matrix p b A) : Ψ₀ (y + u * ρ) = 0 := not_not.1 (not_exists.1 hy ρ)
    simp [mean, τ, h_zero, add_assoc, ← Matrix.mul_add]

end Subring
