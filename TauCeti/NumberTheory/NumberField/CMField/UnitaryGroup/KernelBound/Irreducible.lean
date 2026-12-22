/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.FirstMinimum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.LinearAlgebra.Matrix.Charpoly.InvariantSubmodule
import TauCeti.LinearAlgebra.SesquilinearForm.Rank
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic.Height
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Stretch
import TauCeti.Topology.Algebra.InfiniteSum.Real

/-!
# The kernel sum over rational points with irreducible characteristic polynomial

Let `V = (J, x)` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`,
with `f` infinite places. Let `φ` be a bounded compactly supported function on the finite adelic
unitary group `G_f`, and let `k` be a function on `G_∞(s)` with `|k(z)| ‖z‖ ^ B` bounded, where
`‖z‖` is the size (`TauCeti.infiniteAdelicUnitaryGroup.size`). By
`TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le` the kernel sums of `k ⊗ φ` at
`(g, x)` are bounded by a power of the height of `x`. This file proves that on the diagonal the sum
over the rational points `γ` with irreducible characteristic polynomial is bounded uniformly in
`x`, if `B > 4 n³ + 4 n²`.

High in a cusp, short lattice vectors span a nonzero isotropic subspace `A` and its orthogonal
complement `A^⊥`. A rational point `γ` with irreducible characteristic polynomial does not keep
`A`, so it pairs a short vector of `A` non-trivially with a short vector of `A^⊥`. Then `x⁻¹ γ x` is
large at infinity, and the decay of `k` compensates for the power of the height.

## Main results

* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le_mul_pow`: the bound for the kernel
  sum over points at which the archimedean component is large.
* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem`: the
  bound for the sum over rational points that do not keep a subspace spanned, like its orthogonal
  complement, by short lattice vectors.
* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_irreducible_le`: the uniform bound.

## Attribution

Adapted from `New.Space.exists_tsum_enorm_kernelTerm_le`,
`New.Space.exists_lattice_vecs_dotProduct_ne_zero`,
`New.Space.exists_tsum_enorm_kernelTerm_le_of_notMem` and
`New.Space.exists_tsum_enorm_irreducibleTerm_le` in `src/Lib/Adelic/TraceFormula/Convergence.lean`
of https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), where the uniform bound is proved for
`B ≥ 13 n³`.
-/

public section

noncomputable section

open Matrix NumberField
open scoped Matrix.Norms.L2Operator

namespace TauCeti.FramedHermitianSpace

open adelicUnitaryGroup infiniteAdelicUnitaryGroup

section General

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

/-- **The kernel sum over points that are large at infinity.** Let `|k(z)| ‖z‖ ^ B` be bounded on
`G_∞(s)`, where `B ≥ A + j` and `A > 4 n²`, and let `φ` be a bounded compactly supported function
on `G_f`. There is `C ≥ 0` such that, if `ρ ‖(g⁻¹ γ x)_∞‖ ≥ 1` for all `γ ∈ Z` with
`φ((g⁻¹ γ x)_f) ≠ 0`, the sum of `|(k ⊗ φ)(g⁻¹ γ x)|` over `γ ∈ Z` converges and is at most
`C ρ ^ j ht_V(x) ^ (4 f n²)`. -/
theorem exists_tsum_norm_kernelTerm_le_mul_pow [Nonempty ι] {A B j : ℕ}
    (hA : 4 * Fintype.card ι ^ 2 < A) (hB : A + j ≤ B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : Set (unitaryGroupOf V.gram)) (g x : adelicUnitaryGroup E s) (ρ : ℝ),
      0 ≤ ρ → (∀ γ ∈ Z, φ (finitePart E s (g⁻¹ * V.rationalEmbedding γ * x)) ≠ 0 →
        1 ≤ ρ * size (infinitePart E s (g⁻¹ * V.rationalEmbedding γ * x))) →
      Summable (fun γ ↦ ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖) ∧
      ∑' γ, ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤
        C * ρ ^ j * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  obtain ⟨C, hC⟩ := hk
  have hC₀ : 0 ≤ C := (mul_nonneg (norm_nonneg _) (pow_nonneg (size_nonneg _) _)).trans (hC 1)
  obtain ⟨D, hD, h_sum⟩ := V.exists_tsum_majorant_le hA hφc hφb
  refine ⟨C * D, mul_nonneg hC₀ hD, fun Z g x ρ hρ h_large ↦ ?_⟩
  -- each term is at most `C ρ ^ j` times the majorant of exponent `A`
  have h_term (γ : unitaryGroupOf V.gram) : ‖V.kernelTerm k φ (Z.indicator 1) g γ x‖ ≤
      C * ρ ^ j * majorant φ A (g⁻¹ * V.rationalEmbedding γ * x) := by
    set y := g⁻¹ * V.rationalEmbedding γ * x
    have h_nonneg : 0 ≤ C * ρ ^ j * majorant φ A y :=
      mul_nonneg (by positivity) (majorant_nonneg _ _ _)
    by_cases hγ : γ ∈ Z
    swap
    · simpa [kernelTerm_def, hγ] using h_nonneg
    by_cases hφ : φ (finitePart E s y) = 0
    · rw [kernelTerm_def, hφ, mul_zero, mul_zero, norm_zero]
      exact h_nonneg
    have h_one := one_le_size (infinitePart E s y)
    have h_k : ‖k (infinitePart E s y)‖ ≤ C * ρ ^ j / size (infinitePart E s y) ^ A := by
      rw [le_div_iff₀ (by positivity)]
      calc _ ≤ ‖k (infinitePart E s y)‖ * size (infinitePart E s y) ^ A *
              (ρ * size (infinitePart E s y)) ^ j :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (h_large γ hγ hφ))
        _ = ‖k (infinitePart E s y)‖ * size (infinitePart E s y) ^ (A + j) * ρ ^ j := by ring
        _ ≤ ‖k (infinitePart E s y)‖ * size (infinitePart E s y) ^ B * ρ ^ j := by gcongr
        _ ≤ C * ρ ^ j := by gcongr; exact hC _
    rw [kernelTerm_def, Set.indicator_of_mem hγ, Pi.one_apply, one_mul, norm_mul, majorant_def]
    calc _ ≤ C * ρ ^ j / size (infinitePart E s y) ^ A * ‖φ (finitePart E s y)‖ := by gcongr
      _ = _ := by ring
  obtain ⟨h_summable, h_le⟩ := h_sum g x
  have h := summable_and_tsum_le_of_le_mul (fun _ ↦ norm_nonneg _) h_term (by positivity)
    h_summable h_le
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- Let the subspace `A` and its orthogonal complement be spanned by sets `S` and `T`. A rational
matrix that does not keep `A` pairs some vector of `S` non-trivially with some vector of `T`. -/
private theorem exists_star_dotProduct_gram_mulVec_ne_zero {A : Submodule E (ι → E)}
    {S T : Set (ι → E)} (hS : Submodule.span E S = A)
    (hT : Submodule.span E T = A.orthogonalBilin V.gramForm) {M : Matrix ι ι E}
    (hM : ∃ v ∈ A, M *ᵥ v ∉ A) : ∃ y ∈ S, ∃ y' ∈ T, star y' ⬝ᵥ V.gram *ᵥ (M *ᵥ y) ≠ 0 := by
  by_contra! h
  -- the orthogonal complement of `A^⊥` is `A`
  have hAA : (A.orthogonalBilin V.gramForm).orthogonalBilin V.gramForm = A := by
    refine (Submodule.eq_of_le_of_finrank_le (fun v hv ↦ ?_) ?_).symm
    · rw [Submodule.mem_orthogonalBilin]
      intro w hw
      have h₀ : V.gramForm v w = 0 := Submodule.mem_orthogonalBilin.1 hw v hv
      exact (V.star_gramForm v w).symm.trans (by rw [h₀, star_zero])
    · have h₁ := A.finrank_add_finrank_orthogonalBilin V.nondegenerate_gramForm.1
      have h₂ := (A.orthogonalBilin V.gramForm).finrank_add_finrank_orthogonalBilin
        V.nondegenerate_gramForm.1
      omega
  have hle : A ≤ A.comap M.mulVecLin := by
    conv_lhs => rw [← hS]
    refine Submodule.span_le.2 fun y hy ↦ ?_
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ← hAA, ← hT,
      Submodule.mem_orthogonalBilin_span]
    intro y' hy'
    rw [gramForm_apply]
    exact h y hy y' hy'
  obtain ⟨v, hv, hMv⟩ := hM
  exact hMv (hle hv)

/-- **The kernel sum over points that move a short subspace.** Let `|k(z)| ‖z‖ ^ B` be bounded on
`G_∞(s)` with `B > 4 n³ + 4 n²`, and let `φ` be a bounded compactly supported function on `G_f`.
There is `C ≥ 0` with the following property. Let `A` be a subspace of `E^n` such that `A` and its
orthogonal complement are spanned by vectors of the lattice of `V · x` of lengths at most `r` and
`R`, where `r R ≤ δ`. If no `γ ∈ Z` keeps `A`, the sum of `|(k ⊗ φ)(x⁻¹ γ x)|` over `γ ∈ Z`
converges and is at most `C (δ ^ n ht_V(x)) ^ (4 f n²)`. -/
theorem exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem [Nonempty ι] {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : adelicUnitaryGroup E s) (A : Submodule E (ι → E)) (δ r R : ℝ), 0 ≤ δ →
      r * R ≤ δ →
      Submodule.span E {y ∈ A | y ∈ (MulOpposite.op x • V).lattice ∧
        (MulOpposite.op x • V).vectorLength y ≤ r} = A →
      Submodule.span E {y ∈ A.orthogonalBilin V.gramForm | y ∈ (MulOpposite.op x • V).lattice ∧
        (MulOpposite.op x • V).vectorLength y ≤ R} = A.orthogonalBilin V.gramForm →
      ∀ Z : Set (unitaryGroupOf V.gram),
        (∀ γ ∈ Z, ∃ v ∈ A, ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∉ A) →
        Summable (fun γ ↦ ‖V.kernelTerm k φ (Z.indicator 1) x γ x‖) ∧
        ∑' γ, ‖V.kernelTerm k φ (Z.indicator 1) x γ x‖ ≤
          C * (δ ^ Fintype.card ι * V.height x) ^
            (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  set n := Fintype.card ι
  set f := Fintype.card (InfinitePlace E)
  obtain ⟨C, hC, h_bound⟩ := V.exists_tsum_norm_kernelTerm_le_mul_pow (A := 4 * n ^ 2 + 1)
    (j := 4 * n ^ 3) (Nat.lt_succ_self _) (by omega) hk hφc hφb
  obtain ⟨c, hc, h_stretch⟩ := exists_one_le_pow_mul_prod_norm (s := s) hφc.isCompact
  refine ⟨C * (c ^ n) ^ (4 * f * n ^ 2), by positivity,
    fun x A δ r R hδ hrR hA hA' Z hZ ↦ ?_⟩
  obtain ⟨h_summable, h_le⟩ := h_bound Z x x ((c * δ) ^ f) (by positivity) fun γ hγ hφ ↦ by
    obtain ⟨y, ⟨-, hy, hyr⟩, y', ⟨-, hy', hyR⟩, h_ne⟩ :=
      V.exists_star_dotProduct_gram_mulVec_ne_zero hA hA' (hZ γ hγ)
    have h_len : (MulOpposite.op x • V).vectorLength y * (MulOpposite.op x • V).vectorLength y' ≤
        δ :=
      (mul_le_mul hyr hyR (vectorLength_nonneg _ _) ((vectorLength_nonneg _ _).trans hyr)).trans hrR
    simpa only [size_def, archMatrixAt_eq_coe_proj_infinitePart] using
      h_stretch V x γ y y' δ hy hy' h_len (subset_tsupport φ hφ) h_ne
  exact ⟨h_summable, h_le.trans_eq (by ring)⟩

end General

/-- **The kernel sum over the irreducible rational points is bounded.** Let `|k(z)| ‖z‖ ^ B` be
bounded on `G_∞(s)` with `B > 4 n³ + 4 n²`, and let `φ` be a bounded compactly supported function
on `G_f`. There is `C ≥ 0` such that for every `x ∈ G(s)` the sum of `|(k ⊗ φ)(x⁻¹ γ x)|` over the
rational points `γ` with irreducible characteristic polynomial converges and is at most `C`. -/
theorem exists_tsum_norm_kernelTerm_irreducible_le {E : Type} [Field E] [NumberField E]
    [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : adelicUnitaryGroup E s,
      Summable (fun γ ↦ ‖V.kernelTerm k φ ({γ : unitaryGroupOf V.gram |
        Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly}.indicator 1) x γ x‖) ∧
      ∑' γ, ‖V.kernelTerm k φ ({γ : unitaryGroupOf V.gram |
        Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly}.indicator 1) x γ x‖ ≤ C := by
  set Z := {γ : unitaryGroupOf V.gram | Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly}
  set N := 4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2
  obtain ⟨C₀, hC₀, h_low⟩ := V.exists_tsum_norm_kernelTerm_le (by omega) hk hφc hφb
  obtain ⟨κ, hκ, h_cusp⟩ := exists_short_isotropic_subspace_of_mul_firstMinimum_lt_one E ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨C₀, hC₀, fun x ↦ by
      simpa [N, Fintype.card_eq_zero, height_def] using h_low Z x x⟩
  obtain ⟨C₁, -, h_moves⟩ :=
    V.exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem hB hk hφc hφb
  refine ⟨max C₀ C₁ * κ ^ N, by positivity, fun x ↦ ?_⟩
  have h_height := V.height_pos x
  set W := MulOpposite.op x • V
  have h_form : W.gramForm = V.gramForm :=
    LinearMap.ext₂ fun v w ↦ by rw [gramForm_apply, gramForm_apply, gram_smul]
  by_cases h : κ * W.firstMinimum < 1
  · -- high in a cusp, the points of `Z` move the isotropic subspace
    obtain ⟨δ, A, r, R, hδ, -, hδ_pow, hA_ne, hA_iso, hrR, hA, hA'⟩ := h_cusp W h
    rw [h_form] at hA_iso hA'
    obtain ⟨h_summable, h_le⟩ := h_moves x A δ r R hδ.le hrR.le hA hA' Z fun γ hγ ↦ by
      by_contra! h_keeps
      refine Matrix.not_irreducible_charpoly_of_isotropic V.isUnit_gram.ne_zero hA_ne
        (fun v hv w hw ↦ ?_) h_keeps hγ
      rw [← gramForm_apply]
      exact Submodule.mem_orthogonalBilin.1 (hA_iso hw) v hv
    refine ⟨h_summable, h_le.trans ?_⟩
    have h_scale : δ ^ Fintype.card ι * V.height x = κ := by
      rw [hδ_pow, height_def, mul_assoc, mul_inv_cancel₀ W.firstMinimum_pos.ne', mul_one]
    rw [h_scale]
    gcongr
    exact le_max_right _ _
  · -- otherwise the height is at most `κ`
    have h_ht : V.height x ≤ κ := by
      rw [height_def, inv_le_iff_one_le_mul₀ W.firstMinimum_pos]
      exact not_lt.1 h
    obtain ⟨h_summable, h_le⟩ := h_low Z x x
    refine ⟨h_summable, h_le.trans ?_⟩
    gcongr
    exact le_max_left _ _

end TauCeti.FramedHermitianSpace
