/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Frame.RankBound
public import TauCeti.LinearAlgebra.Dimension.BaseChange
import Mathlib.RingTheory.Finiteness.Descent

/-!
# Rank of a sum of images from a nearly tight frame at one place

Let `φ i : E i → F` be linear maps over a field `K`, and suppose that at one embedding of `K`
into `ℝ` or `ℂ` their rescaled base changes factor a nearly tight frame on an inner product
space `H` which surjects onto the base change of `F`. The results here bound from below the
`K`-dimension of `∑ i, φ i (N i)` for subspaces `N i ⊆ E i` of small total codimension. Hence
an estimate at one place controls a rank over `K`.

The main results are `TauCeti.finrank_sub_finrank_iSup_map_le_of_frame_defect`, with the bound
relative to `dim H`, and, with the bound relative to `dim F`,
`TauCeti.finrank_sub_finrank_iSup_map_le_inv_mul_of_frame_defect` and its version for `e ≤ 1 / 4`,
`TauCeti.finrank_sub_finrank_iSup_map_le_inv_mul_of_frame_defect_of_le_one_div_four`.

## References

The frame estimate and its use for ranks follow `Formalism.HN.FrameLA1` in Levent Alpöge's
[`StatementFrameF.lean`][alpoege].

[alpoege]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Formalism/HarderNarasimhan/StatementFrameF.lean
-/

public section

open Module LinearMap Finset
open TauCeti.UnitarilyInvariantSeminorm

namespace TauCeti

variable {K 𝕜 H F F' : Type*} [Field K] [RCLike 𝕜] [Algebra K 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [FiniteDimensional 𝕜 H]
  [AddCommGroup F] [Module K F]
  [AddCommGroup F'] [Module K F'] [Module 𝕜 F'] [IsScalarTower K 𝕜 F']
  {ι : Type*} [Fintype ι] {E E' : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
  [∀ i, NormedAddCommGroup (E' i)] [∀ i, InnerProductSpace 𝕜 (E' i)]
  [∀ i, FiniteDimensional 𝕜 (E' i)] [∀ i, Module K (E' i)] [∀ i, IsScalarTower K 𝕜 (E' i)]
  {jE : ∀ i, E i →ₗ[K] E' i} {jF : F →ₗ[K] F'} {π : H →ₗ[𝕜] F'}
  {A : ∀ i, E' i →ₗ[𝕜] H} {φ : ∀ i, E i →ₗ[K] F} {c : ι → 𝕜}

/-- **Rank of a sum of images, relative to the frame space.** Let `jE i : E i → E' i` and
`jF : F → F'` be base changes from `K` to `𝕜`, let `π : H → F'` be surjective, and let
`A i : E' i → H` satisfy `π (A i (jE i x)) = c i • jF (φ i x)`. Assume that the source spaces
have positive total dimension `R`, that the summed squared Gram error of the `A i` is at most
`e * R` with `e < 1`, that the frame operator has second moment at most `1 + η` times that of a
scalar with the same trace, and that the subspaces `N i` have total codimension at most `ε * R`.
Then `dim F - dim (∑ i, φ i (N i)) ≤ (η + 2 (ε + √(ε e)) / (1 - √e)) * dim H`. -/
theorem finrank_sub_finrank_iSup_map_le_of_frame_defect
    (hE : ∀ i, IsBaseChange 𝕜 (jE i)) (hF : IsBaseChange 𝕜 jF) (hπ : Function.Surjective π)
    (hcomm : ∀ i x, π (A i (jE i x)) = c i • jF (φ i x))
    (N : ∀ i, Submodule K (E i)) {e ε η : ℝ} (he : e < 1)
    (hR : 0 < ∑ i, (finrank K (E i) : ℝ))
    (hgram : ∑ i, frobenius 𝕜 (E' i) (E' i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e * ∑ i, (finrank K (E i) : ℝ))
    (hmoment : (finrank 𝕜 H : ℝ) * frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint) ^ 2 ≤
      (1 + η) * (RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint))) ^ 2)
    (hremoved : ∑ i, ((finrank K (E i) : ℝ) - finrank K (N i)) ≤
      ε * ∑ i, (finrank K (E i) : ℝ)) :
    (finrank K F : ℝ) - finrank K (⨆ i, (N i).map (φ i) : Submodule K F) ≤
      (η + 2 * (ε + √(ε * e)) / (1 - √e)) * (finrank 𝕜 H : ℝ) := by
  let U := fun i ↦ Submodule.span 𝕜 (jE i '' N i)
  let S := ⨆ i, (U i).map (A i)
  let W := ⨆ i, (N i).map (φ i)
  have hdimE (i) : (finrank 𝕜 (E' i) : ℝ) = finrank K (E i) := by rw [(hE i).finrank_eq]
  have hperp (i) : (finrank 𝕜 (U i)ᗮ : ℝ) = finrank K (E i) - finrank K (N i) := by
    dsimp only [U]
    have h := (Submodule.span 𝕜 (jE i '' N i)).finrank_add_finrank_orthogonal
    rw [(hE i).finrank_span_image (N i) (ComplementedLattice.exists_isCompl _),
      (hE i).finrank_eq] at h
    rw [eq_sub_iff_add_eq']
    exact_mod_cast h
  have hframe := finrank_orthogonal_iSup_map_le_of_frame_defect A U (e := e) (ε := ε) (η := η) he
    (by simpa only [hdimE] using hR) (by simpa only [hdimE] using hgram) hmoment
    (by simpa only [hdimE, hperp] using hremoved)
  have : Module.Finite 𝕜 F' := .of_surjective π hπ
  have htop : S.map π ⊔ Sᗮ.map π = ⊤ := by
    rw [← Submodule.map_sup, Submodule.sup_orthogonal_of_hasOrthogonalProjection,
      Submodule.map_top, range_eq_top.2 hπ]
  have hle : S.map π ≤ Submodule.span 𝕜 (jF '' W) := by
    rw [Submodule.map_iSup]
    refine iSup_le fun i ↦ ?_
    rw [Submodule.map_le_iff_le_comap, Submodule.map_le_iff_le_comap]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, hcomm]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨φ i x, Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx), rfl⟩)
  have hsum := Submodule.finrank_add_le_finrank_add_finrank (S.map π) (Sᗮ.map π)
  rw [htop, finrank_top, hF.finrank_eq] at hsum
  have hkeep := (Submodule.finrank_mono hle).trans_eq
    (hF.finrank_span_image W (ComplementedLattice.exists_isCompl _))
  have hlost := Submodule.finrank_map_le π Sᗮ
  have hdims : finrank K F ≤ finrank K W + finrank 𝕜 Sᗮ := by omega
  have hrank : (finrank K F : ℝ) ≤ finrank K W + finrank 𝕜 Sᗮ := by exact_mod_cast hdims
  dsimp only [S, W] at hrank hframe ⊢
  linarith only [hrank, hframe]

/-- **Rank of a sum of images from a nearly tight frame.** In the setting of
`TauCeti.finrank_sub_finrank_iSup_map_le_of_frame_defect`, assume also that `δ < 1` and
`dim H - dim F ≤ δ * dim H`. Then
`dim F - dim (∑ i, φ i (N i)) ≤ (1 - δ)⁻¹ * (η + 2 (ε + √(ε e)) / (1 - √e)) * dim F`. -/
theorem finrank_sub_finrank_iSup_map_le_inv_mul_of_frame_defect
    (hE : ∀ i, IsBaseChange 𝕜 (jE i)) (hF : IsBaseChange 𝕜 jF) (hπ : Function.Surjective π)
    (hcomm : ∀ i x, π (A i (jE i x)) = c i • jF (φ i x))
    (N : ∀ i, Submodule K (E i)) {e ε η δ : ℝ} (he : e < 1) (hδ : δ < 1)
    (hdim : (finrank 𝕜 H : ℝ) - finrank K F ≤ δ * finrank 𝕜 H)
    (hR : 0 < ∑ i, (finrank K (E i) : ℝ))
    (hgram : ∑ i, frobenius 𝕜 (E' i) (E' i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e * ∑ i, (finrank K (E i) : ℝ))
    (hmoment : (finrank 𝕜 H : ℝ) * frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint) ^ 2 ≤
      (1 + η) * (RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint))) ^ 2)
    (hremoved : ∑ i, ((finrank K (E i) : ℝ) - finrank K (N i)) ≤
      ε * ∑ i, (finrank K (E i) : ℝ)) :
    (finrank K F : ℝ) - finrank K (⨆ i, (N i).map (φ i) : Submodule K F) ≤
      (1 - δ)⁻¹ * (η + 2 * (ε + √(ε * e)) / (1 - √e)) * (finrank K F : ℝ) := by
  have h := finrank_sub_finrank_iSup_map_le_of_frame_defect hE hF hπ hcomm N he hR hgram
    hmoment hremoved
  have : Module.Finite 𝕜 F' := .of_surjective π hπ
  have : Module.Finite 𝕜 (TensorProduct K 𝕜 F) := .equiv hF.equiv.symm
  have : Module.Finite K F := .of_finite_tensorProduct_of_faithfullyFlat 𝕜
  have hFH : finrank K F ≤ finrank 𝕜 H := by
    rw [← hF.finrank_eq]
    exact π.finrank_le_finrank_of_surjective hπ
  obtain ⟨C, hC⟩ : ∃ C, C = η + 2 * (ε + √(ε * e)) / (1 - √e) := ⟨_, rfl⟩
  rw [← hC] at h ⊢
  have hCH : 0 ≤ C * (finrank 𝕜 H : ℝ) :=
    (sub_nonneg.2 (by exact_mod_cast Submodule.finrank_le _)).trans h
  have hCF : (1 - δ) * (C * (finrank 𝕜 H : ℝ)) ≤ C * (finrank K F : ℝ) := by
    rcases (Nat.cast_nonneg (α := ℝ) (finrank 𝕜 H)).eq_or_lt with hH | hH
    · have hF0 : finrank K F = 0 := by
        have : finrank 𝕜 H = 0 := by exact_mod_cast hH.symm
        omega
      simp [← hH, hF0]
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [hdim])
        (nonneg_of_mul_nonneg_left hCH hH)
  rw [mul_assoc, le_inv_mul_iff₀ (sub_pos.2 hδ)]
  exact (mul_le_mul_of_nonneg_left h (sub_pos.2 hδ).le).trans hCF

/-- **Rank of a sum of images, for a Gram defect at most one quarter.** In the setting of
`TauCeti.finrank_sub_finrank_iSup_map_le_inv_mul_of_frame_defect`, if `e ≤ 1 / 4` then
`dim F - dim (∑ i, φ i (N i)) ≤ (1 - δ)⁻¹ * (η + 4 ε + 4 √(ε e)) * dim F`. -/
theorem finrank_sub_finrank_iSup_map_le_inv_mul_of_frame_defect_of_le_one_div_four
    (hE : ∀ i, IsBaseChange 𝕜 (jE i)) (hF : IsBaseChange 𝕜 jF) (hπ : Function.Surjective π)
    (hcomm : ∀ i x, π (A i (jE i x)) = c i • jF (φ i x))
    (N : ∀ i, Submodule K (E i)) {e ε η δ : ℝ} (he : e ≤ 1 / 4) (hδ : δ < 1)
    (hdim : (finrank 𝕜 H : ℝ) - finrank K F ≤ δ * finrank 𝕜 H)
    (hR : 0 < ∑ i, (finrank K (E i) : ℝ))
    (hgram : ∑ i, frobenius 𝕜 (E' i) (E' i) ((A i).adjoint ∘ₗ A i - 1) ^ 2 ≤
      e * ∑ i, (finrank K (E i) : ℝ))
    (hmoment : (finrank 𝕜 H : ℝ) * frobenius 𝕜 H H (∑ i, A i ∘ₗ (A i).adjoint) ^ 2 ≤
      (1 + η) * (RCLike.re (trace 𝕜 H (∑ i, A i ∘ₗ (A i).adjoint))) ^ 2)
    (hremoved : ∑ i, ((finrank K (E i) : ℝ) - finrank K (N i)) ≤
      ε * ∑ i, (finrank K (E i) : ℝ)) :
    (finrank K F : ℝ) - finrank K (⨆ i, (N i).map (φ i) : Submodule K F) ≤
      (1 - δ)⁻¹ * (η + 4 * ε + 4 * √(ε * e)) * (finrank K F : ℝ) := by
  have hε : 0 ≤ ε := by
    refine nonneg_of_mul_nonneg_left ((sum_nonneg fun i _ ↦ sub_nonneg.2 ?_).trans hremoved) hR
    have h : finrank K (N i) ≤ finrank K (E i) := by
      rw [← (hE i).finrank_span_image (N i) (ComplementedLattice.exists_isCompl _),
        ← (hE i).finrank_eq]
      exact Submodule.finrank_le _
    exact_mod_cast h
  have hsqrt : √e ≤ 1 / 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [he]⟩
  have hC : η + 2 * (ε + √(ε * e)) / (1 - √e) ≤ η + 4 * ε + 4 * √(ε * e) := by
    have h : 2 * (ε + √(ε * e)) / (1 - √e) ≤ 4 * (ε + √(ε * e)) := by
      rw [div_le_iff₀ (by linarith only [hsqrt])]
      have hgap : 0 ≤ 1 - 2 * √e := by linarith only [hsqrt]
      have := mul_nonneg (add_nonneg hε (Real.sqrt_nonneg (ε * e))) hgap
      linarith only [this]
    linarith only [h]
  refine (finrank_sub_finrank_iSup_map_le_inv_mul_of_frame_defect hE hF hπ hcomm N
    (by linarith only [he]) hδ hdim hR hgram hmoment hremoved).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC (inv_nonneg.2 (sub_nonneg.2 hδ.le))) (Nat.cast_nonneg _)

end TauCeti
