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
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.CuspFrame
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic.Height
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Stretch

/-!
# The kernel sum over rational points with irreducible characteristic polynomial

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, of dimension `n`, with `f`
infinite places. Let `φ` be a bounded compactly supported function on the finite adelic unitary
group `G_f`, and let `k` be a function on `G_∞(s)` with `|k(z)| ‖z‖ ^ B` bounded, where
`‖z‖` is the size (`TauCeti.infiniteAdelicUnitaryGroup.size`). By
`TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le` the kernel sums of `k ⊗ φ` at
`g, x ∈ G(s)` are bounded by a power of the height of `x`. This file proves that on the diagonal the
sum over the rational points `γ` with irreducible characteristic polynomial is bounded uniformly in
the point `x ∈ G(s)`, if `B > 4 n³ + 4 n²` or `n = 0`. The bound depends on `V`, and so on its
frame.

High in a cusp, short lattice vectors span a nonzero isotropic subspace `A` and its orthogonal
complement `A^⊥`. A rational point `γ` with irreducible characteristic polynomial does not keep
`A`, so it pairs a short vector of `A` non-trivially with a short vector of `A^⊥`. Then `x⁻¹ γ x` is
large at infinity, and the decay of `k` compensates for the power of the height.

## Main results

* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem`: the
  bound for the sum over rational points that do not keep a subspace spanned, like its orthogonal
  complement, by short lattice vectors.
* `TauCeti.FramedHermitianSpace.exists_norm_partialKernel_sdiff_le`: the same bound for the partial
  kernel over the points that move a covered cusp of `V · x`.
* `TauCeti.FramedHermitianSpace.exists_tsum_norm_kernelTerm_irreducible_le`: the uniform bound.

## Attribution

Adapted from `New.Space.exists_lattice_vecs_dotProduct_ne_zero`,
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

/-- Let the subspace `A` and its orthogonal complement be spanned by sets `S` and `T`. A rational
matrix that does not keep `A` pairs some vector of `S` non-trivially with some vector of `T`. -/
private theorem exists_star_dotProduct_gram_mulVec_ne_zero {A : Submodule E (ι → E)}
    {S T : Set (ι → E)} (hS : Submodule.span E S = A)
    (hT : Submodule.span E T = A.orthogonalBilin V.gramForm) {M : Matrix ι ι E}
    (hM : ∃ v ∈ A, M *ᵥ v ∉ A) : ∃ y ∈ S, ∃ y' ∈ T, star y' ⬝ᵥ V.gram *ᵥ (M *ᵥ y) ≠ 0 := by
  by_contra! h
  have hle : A ≤ A.comap M.mulVecLin := by
    conv_lhs => rw [← hS]
    refine Submodule.span_le.2 fun y hy ↦ ?_
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply,
      ← A.orthogonalBilin_orthogonalBilin_eq V.isRefl_gramForm V.nondegenerate_gramForm.1, ← hT,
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
theorem exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : adelicUnitaryGroup E s) (A : Submodule E (ι → E)) (δ r R : ℝ),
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
    fun x A δ r R hrR hA hA' Z hZ ↦ ?_⟩
  -- the bound for `|δ|` is the bound for `δ`, as the exponent is even
  obtain ⟨h_summable, h_le⟩ := h_bound Z x x ((c * |δ|) ^ f) (by positivity) fun γ hγ hφ ↦ by
    obtain ⟨y, ⟨-, hy, hyr⟩, y', ⟨-, hy', hyR⟩, h_ne⟩ :=
      V.exists_star_dotProduct_gram_mulVec_ne_zero hA hA' (hZ γ hγ)
    have h_len : (MulOpposite.op x • V).vectorLength y * (MulOpposite.op x • V).vectorLength y' ≤
        |δ| :=
      ((mul_le_mul hyr hyR (vectorLength_nonneg _ _) ((vectorLength_nonneg _ _).trans hyr)).trans
        hrR).trans (le_abs_self δ)
    simpa only [size_def, archMatrixAt_eq_coe_proj_infinitePart] using
      h_stretch V x γ y y' |δ| hy hy' h_len (subset_tsupport φ hφ) h_ne
  have h_even : Even (4 * f * n ^ 2) := ⟨2 * f * n ^ 2, by ring⟩
  refine ⟨h_summable, h_le.trans_eq ?_⟩
  rw [mul_pow (δ ^ n), ← h_even.pow_abs (δ ^ n), abs_pow]
  ring

/-- **The points that move a covered cusp.** Let `|k(z)| ‖z‖ ^ B` be bounded with
`B > 4 n³ + 4 n²` and `φ` bounded with compact support, where `n = |ι|`. There is `C ≥ 0` such
that for every cusp `X` of `V · x` with a complement `Y` as in
`exists_covered_cusp_of_mul_firstMinimum_lt_one`, the partial kernel at `(x, x)` over the points of
`Z` that move the span of the columns of `X` is at most `C (δ ^ n ht_V(x)) ^ (4 f n²)`, where `f`
is the number of infinite places of `E`. -/
theorem exists_norm_partialKernel_sdiff_le {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * infiniteAdelicUnitaryGroup.size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) {p q : Type*} [Fintype p] [Fintype q] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : adelicUnitaryGroup E s) (X : Matrix ι p E) (Y : Matrix ι q E)
      (P : Matrix q ι E) (Q : Matrix ι p E) (δ r R : ℝ),
      Xᴴ * (MulOpposite.op x • V).gram * Y = 0 →
      Y * P + Q * (Xᴴ * (MulOpposite.op x • V).gram) = 1 →
      (∀ j, X.col j ∈ (MulOpposite.op x • V).lattice) →
      (∀ j, Y.col j ∈ (MulOpposite.op x • V).lattice) →
      (∀ j, (MulOpposite.op x • V).vectorLength (X.col j) ≤ r) →
      (∀ j, (MulOpposite.op x • V).vectorLength (Y.col j) ≤ R) → r * R ≤ δ →
      ∀ Z : Set (unitaryGroupOf V.gram), ‖V.partialKernel k φ (Z \ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)}) x x‖ ≤
        C * (δ ^ Fintype.card ι * V.height x) ^
          (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
  obtain ⟨C, hC, h_moves⟩ :=
    V.exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem hB hk hφc hφb
  refine ⟨C, hC, fun x X Y P Q δ r R hXY hsplit hXL hYL hXr hYR hrR Z ↦ ?_⟩
  set W := MulOpposite.op x • V
  have hQ := W.orthogonalBilin_span_range_col_eq hXY hsplit
  rw [gramForm_smul] at hQ
  exact V.norm_partialKernel_le (h_moves x (Submodule.span E (Set.range X.col)) δ r R hrR
    (W.span_short_eq_span_range_col hXL hXr)
    (by rw [hQ]; exact W.span_short_eq_span_range_col hYL hYR) _ fun γ hγ ↦ by
      by_contra! h
      exact hγ.2 h)

end General

/-- **The kernel sum over the irreducible rational points is bounded.** Let `|k(z)| ‖z‖ ^ B` be
bounded on `G_∞(s)`, with `B > 4 n³ + 4 n²` unless `n = 0`, and let `φ` be a bounded compactly
supported function on `G_f`. There is `C ≥ 0` such that for every `x ∈ G(s)` the sum of
`|(k ⊗ φ)(x⁻¹ γ x)|` over the rational points `γ` with irreducible characteristic polynomial
converges and is at most `C`. -/
theorem exists_tsum_norm_kernelTerm_irreducible_le {E : Type} [Field E] [NumberField E]
    [IsCMField E] {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ}
    (V : FramedHermitianSpace E s) {B : ℕ}
    (hB : Fintype.card ι ≠ 0 → 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : adelicUnitaryGroup E s,
      Summable (fun γ ↦ ‖V.kernelTerm k φ ({γ : unitaryGroupOf V.gram |
        Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly}.indicator 1) x γ x‖) ∧
      ∑' γ, ‖V.kernelTerm k φ ({γ : unitaryGroupOf V.gram |
        Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly}.indicator 1) x γ x‖ ≤ C := by
  set Z := {γ : unitaryGroupOf V.gram | Irreducible ((γ : GL ι E) : Matrix ι ι E).charpoly}
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- the characteristic polynomial of the empty matrix is `1`, so `Z` is empty
    have hZ : Z = ∅ := Set.eq_empty_of_forall_notMem fun γ hγ ↦
      by simp [Z, Matrix.charpoly] at hγ
    exact ⟨0, le_rfl, fun x ↦ by simp [hZ, kernelTerm_def, summable_zero]⟩
  replace hB := hB Fintype.card_ne_zero
  set N := 4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2
  obtain ⟨C₀, hC₀, h_low⟩ := V.exists_tsum_norm_kernelTerm_le (by omega) hk hφc hφb
  obtain ⟨κ, hκ, h_cusp⟩ := exists_short_isotropic_subspace_of_mul_firstMinimum_lt_one E ι
  obtain ⟨C₁, -, h_moves⟩ :=
    V.exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem hB hk hφc hφb
  refine ⟨max C₀ C₁ * κ ^ N, by positivity, fun x ↦ ?_⟩
  have h_height := V.height_pos x
  set W := MulOpposite.op x • V
  by_cases h : κ * W.firstMinimum < 1
  · -- high in a cusp, the points of `Z` move the isotropic subspace
    obtain ⟨δ, A, r, R, -, -, hδ_pow, hA_ne, hA_iso, hrR, hA, hA'⟩ := h_cusp W h
    rw [gramForm_smul] at hA_iso hA'
    obtain ⟨h_summable, h_le⟩ := h_moves x A δ r R hrR.le hA hA' Z fun γ hγ ↦ by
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
