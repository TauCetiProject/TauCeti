/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.Decay
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound.Irreducible
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Partial kernels of a cusp kernel on the diagonal

Let `E` be a CM field, `V` a framed hermitian space over `E` of signature `s`, `e` a cusp kernel
on `G_∞(s)` and `φ` a compactly supported function on `G_f` with a level. For a set `S` of
polynomials, the partial kernel `x ↦ ∑ (e ⊗ φ)(x⁻¹ γ x)`, summed over the rational points `γ` with
characteristic polynomial in `S`, is bounded on the diagonal uniformly in `S`
(AdelicUnitaryGroupsAndAlgebraicModularForms §7.3 (d)).

At a point `x` of bounded height main's `exists_tsum_norm_kernelTerm_le` bounds the whole sum. At
a point of large height take a covered cusp `X` of the moved space `V · x`
(`exists_covered_cusp_of_mul_firstMinimum_lt_one`) and split the sum. The points `γ` that move the
span `A` of the columns of `X` are bounded by main's
`exists_tsum_norm_kernelTerm_le_of_forall_exists_mulVec_notMem`. The points that keep `A`, with
characteristic polynomial in `S`, are a set invariant under the rational points of the unipotent
radical of `A` (`mul_mem_charpolyPreimage_inter_iff`), so their partial kernel is a function fixed
by `R(e)` and left invariant under those points, and it decays in the cusp
(`IsCuspKernel.exists_norm_le_of_forall_exists_mul_mem_levelBox`).

## Main results

* `TauCeti.FramedHermitianSpace.infiniteConv_partialKernel`,
  `TauCeti.FramedHermitianSpace.continuous_partialKernel`: as a function of its first point, the
  partial kernel of a cusp kernel is fixed by `R(e)` and continuous.
* `TauCeti.FramedHermitianSpace.exists_norm_partialKernel_inter_le`,
  `TauCeti.FramedHermitianSpace.exists_norm_partialKernel_diff_le`: the bounds at `(x, x)` over the
  points that keep, and that move, a covered cusp of `V · x`.
* `TauCeti.FramedHermitianSpace.exists_norm_partialKernel_charpolyPreimage_le`: for a cusp kernel
  of order `B > 4 n³ + 4 n²` there is `D` with
  `‖V.partialKernel e φ (V.charpolyPreimage S) x x‖ ≤ D` for every set `S` and every `x`.

The statement is adapted from `New.Space.exists_norm_partialKernel_spanStabilizer_le` and
`New.Space.exists_norm_tsum_polyTerm_le` in `src/Lib/Adelic/TraceFormula/Convergence.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the cusp comes with a `CuspFrame` and
its stabiliser; here it is the covered cusp of `Unipotent/CuspCovering.lean`.
-/

public section

noncomputable section

open MeasureTheory NumberField Matrix Filter Topology Set Module Polynomial
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type} {ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsHaarMeasure]

omit [μ.IsHaarMeasure] in
/-- The partial kernel of a cusp kernel `e`, as a function of its first point, is fixed by `R(e)`,
for `φ` continuous with compact support. -/
theorem infiniteConv_partialKernel {B : ℕ} (hB : 4 * Fintype.card ι ^ 2 < B)
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ) (hφ : Continuous φ)
    (Z : Set (unitaryGroupOf V.gram)) (h : adelicUnitaryGroup E s) :
    adelicUnitaryGroup.infiniteConv μ e (V.partialKernel e φ Z · h) =
      (V.partialKernel e φ Z · h) := funext fun g ↦ by
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_le hB he.exists_mul_size_pow_le hφc
    (hφc.exists_bound_of_continuous hφ)
  rw [adelicUnitaryGroup.infiniteConv_apply]
  refine V.integral_mul_partialKernel he.continuous.measurable he.integrable.hasFiniteIntegral
    he.toIsIdempotentKernel.integral_mul_inv_mul φ (C := ENNReal.ofReal
      (C * V.height h ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)))
    ENNReal.ofReal_ne_top fun y ↦ ?_
  simp only [← ofReal_norm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) (hC _ _ _).1]
  exact ENNReal.ofReal_le_ofReal (hC _ _ _).2

section Convolution

variable [MeasurableSpace (adelicUnitaryGroup E s)] [BorelSpace (adelicUnitaryGroup E s)]

/-- The partial kernel of a cusp kernel `e`, as a function of its first point, is continuous, for
`φ` with compact support and left invariant under an open subgroup `K`. -/
theorem continuous_partialKernel {B : ℕ} (hB : 4 * Fintype.card ι ^ 2 < B)
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) (hφK : ∀ u ∈ K, ∀ y, φ (u⁻¹ * y) = φ y)
    (Z : Set (unitaryGroupOf V.gram)) (h : adelicUnitaryGroup E s) :
    Continuous (V.partialKernel e φ Z · h) := by
  have hφ : Continuous φ := (K.isLocallyConstant_of_forall_mul_eq fun u hu y ↦ by
    simpa using hφK u⁻¹ (inv_mem hu) y).continuous
  obtain ⟨C, -, hC⟩ := V.exists_tsum_norm_kernelTerm_le hB he.exists_mul_size_pow_le hφc
    (hφc.exists_bound_of_continuous hφ)
  have : Countable (unitaryGroupOf V.gram) :=
    V.rationalEmbedding_injective.codRestrict (fun γ ↦ by
      rw [rationalPoints_def]; exact ⟨γ, rfl⟩) |>.countable (β := V.rationalPoints)
  have hmeas : Measurable (V.partialKernel e φ Z · h) := by
    have h_meas (γ : unitaryGroupOf V.gram) :
        Measurable fun g ↦ V.kernelTerm e φ (Z.indicator 1) g γ h := by
      simp only [kernelTerm_def]
      have := he.continuous
      have := adelicUnitaryGroup.continuous_infinitePart (E := E) s
      have := adelicUnitaryGroup.continuous_finitePart (E := E) s
      exact Continuous.measurable (by fun_prop)
    simp only [partialKernel_def]
    fun_prop
  have hbound (g : adelicUnitaryGroup E s) : ‖V.partialKernel e φ Z g h‖ ≤
      C * V.height h ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2) := by
    rw [partialKernel_def]
    exact (norm_tsum_le_tsum_norm (hC Z g h).1).trans (hC Z g h).2
  rw [← V.infiniteConv_partialKernel hB he hφc hφ Z h]
  exact adelicUnitaryGroup.continuous_infiniteConv_of_measurable he.integrable hmeas hbound K
    fun u hu g ↦ V.partialKernel_mul_ofFinite e (hφK u hu) Z g h

end Convolution

omit [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] [μ.IsHaarMeasure] in
/-- Let `X` be a cusp of the moved space `V · x` and `ν` a rational point of its adelic unipotent
radical. The partial kernel of `V` over the points that keep the span of the columns of `X`, with
characteristic polynomial in `S`, does not change when its first point `x y` becomes
`x ν y`. -/
theorem partialKernel_charpolyPreimage_inter_mul_rationalEmbedding_mul
    (k : infiniteAdelicUnitaryGroup E s → ℂ) (φ : finiteAdelicUnitaryGroup E ι → ℂ)
    {X : Matrix ι ι E} {x : adelicUnitaryGroup E s} {ν : unitaryGroupOf V.gram}
    (hν : (MulOpposite.op x • V).rationalEmbedding ν ∈
      adelicUnipotentRadical s ((MulOpposite.op x • V).adelicFrameInvMul X))
    (S : Set E[X]) (y h : adelicUnitaryGroup E s) :
    V.partialKernel k φ (V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)})
      (x * ((MulOpposite.op x • V).rationalEmbedding ν * y)) h =
    V.partialKernel k φ (V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)}) (x * y) h := by
  have key := (MulOpposite.op x • V).mul_mem_charpolyPreimage_inter_iff hν S
  -- `V · x` has the Gram matrix of `V`, hence the same rational points and polynomials.
  have hZ : (MulOpposite.op x • V).charpolyPreimage S = V.charpolyPreimage S := by
    simp only [charpolyPreimage_def]
    rfl
  rw [hZ] at key
  rw [rationalEmbedding_op_smul, show x * (x⁻¹ * V.rationalEmbedding ν * x * y) =
    V.rationalEmbedding ν * (x * y) by simp [mul_assoc]]
  exact V.partialKernel_rationalEmbedding_mul k φ key (x * y) h

omit [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] in
/-- **The points that move a covered cusp.** Let `|k(z)| ‖z‖ ^ B` be bounded with
`B > 4 n³ + 4 n²` and `φ` bounded with compact support. There is `C ≥ 0` such that for every cusp
`X` of `V · x` with a complement `Y` as in `exists_covered_cusp_of_mul_firstMinimum_lt_one`, the
partial kernel at `(x, x)` over the points of `Z` that move the span of the columns of `X` is at
most `C (δ ^ n ht_V(x)) ^ (4 f n²)`. -/
theorem exists_norm_partialKernel_diff_le {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {k : infiniteAdelicUnitaryGroup E s → ℂ}
    (hk : ∃ C : ℝ, ∀ z, ‖k z‖ * infiniteAdelicUnitaryGroup.size z ^ B ≤ C)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (hφb : ∃ M : ℝ, ∀ u, ‖φ u‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : adelicUnitaryGroup E s) (X Y e f : Matrix ι ι E) (δ r R : ℝ),
      Xᴴ * (MulOpposite.op x • V).gram * Y = 0 →
      Y * e + f * (Xᴴ * (MulOpposite.op x • V).gram) = 1 →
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
  refine ⟨C, hC, fun x X Y e f δ r R hXY hsplit hXL hYL hXr hYR hrR Z ↦ ?_⟩
  set W := MulOpposite.op x • V
  have h_form : W.gramForm = V.gramForm :=
    LinearMap.ext₂ fun v w ↦ by rw [gramForm_apply, gramForm_apply, gram_smul]
  have hQ := W.orthogonalBilin_span_range_col_eq hXY hsplit
  rw [h_form] at hQ
  obtain ⟨hsum, hle⟩ := h_moves x (Submodule.span E (Set.range X.col)) δ r R hrR
    (W.span_short_eq_span_range_col hXL hXr)
    (by rw [hQ]; exact W.span_short_eq_span_range_col hYL hYR) (Z \ {γ : unitaryGroupOf V.gram |
      ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
        Submodule.span E (Set.range X.col)}) fun γ hγ ↦ by
      by_contra! h
      exact hγ.2 h
  rw [partialKernel_def]
  exact (norm_tsum_le_tsum_norm hsum).trans hle

/-- **The points that keep a covered cusp.** Let `e` be a cusp kernel of order `B > 4 n²` and `φ`
compactly supported and left invariant under an open subgroup `K`. For `j : ℕ` there are `C ≥ 0`
and `δ₀ > 0` such that for every cusp `X` of `V · x` covered up to `levelBox s δ J` with `J ≤ K`
compact, the partial kernel at `(x, x)` over the points with characteristic polynomial in `S` that
keep the span of the columns of `X` is at most `(δ / δ₀) ^ j C ht_V(x) ^ (4 f n²)`. -/
theorem exists_norm_partialKernel_inter_le [Nonempty ι] {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 2 < B) {e : infiniteAdelicUnitaryGroup E s → ℂ}
    (he : IsCuspKernel μ B e) {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) (hφK : ∀ u ∈ K, ∀ y, φ (u⁻¹ * y) = φ y)
    (j : ℕ) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (S : Set E[X]) (x : adelicUnitaryGroup E s)
      (X : Matrix ι ι E) (δ : ℝ) (J : Subgroup (finiteAdelicUnitaryGroup E ι)),
      IsCompact (J : Set (finiteAdelicUnitaryGroup E ι)) → J ≤ K.toSubgroup → X ≠ 0 →
      Xᴴ * (MulOpposite.op x • V).gram * X = 0 →
      (∀ u ∈ adelicUnipotentRadical s ((MulOpposite.op x • V).adelicFrameInvMul X),
        ∃ γ ∈ (MulOpposite.op x • V).rationalPoints ⊓
          adelicUnipotentRadical s ((MulOpposite.op x • V).adelicFrameInvMul X),
          γ * u ∈ adelicUnitaryGroup.levelBox s δ J) →
      ‖V.partialKernel e φ (V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)}) x x‖ ≤
        (δ / δ₀) ^ j *
          (C * V.height x ^ (4 * Fintype.card (InfinitePlace E) * Fintype.card ι ^ 2)) := by
  let : MeasurableSpace (adelicUnitaryGroup E s) := borel _
  have : BorelSpace (adelicUnitaryGroup E s) := ⟨rfl⟩
  have hφ : Continuous φ := (K.isLocallyConstant_of_forall_mul_eq fun u hu y ↦ by
    simpa using hφK u⁻¹ (inv_mem hu) y).continuous
  obtain ⟨C, hC, h_low⟩ := V.exists_tsum_norm_kernelTerm_le hB he.exists_mul_size_pow_le hφc
    (hφc.exists_bound_of_continuous hφ)
  obtain ⟨δ₀, hδ₀, hcov⟩ := exists_norm_le_of_covered_cusp he j
  refine ⟨C, δ₀, hC, hδ₀, fun S x X δ J hJc hJK hX hXX hcover ↦ ?_⟩
  set Z := V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)}
  have h := hcov _ X hX hXX δ J hJc hcover (fun y ↦ V.partialKernel e φ Z (x * y) x) _
    ((V.continuous_partialKernel hB he hφc K hφK Z x).comp (continuous_const.mul continuous_id))
    (fun y ↦ by
      rw [partialKernel_def]
      exact (norm_tsum_le_tsum_norm (h_low Z _ x).1).trans (h_low Z _ x).2)
    (funext fun y ↦ by
      rw [adelicUnitaryGroup.infiniteConv_comp_mul_left (F := (V.partialKernel e φ Z · x)),
        V.infiniteConv_partialKernel hB he hφc hφ])
    (fun k hk y ↦ by
      rw [← mul_assoc]
      exact V.partialKernel_mul_ofFinite e (hφK k (hJK hk)) Z _ x)
    fun ν hν y ↦ V.partialKernel_charpolyPreimage_inter_mul_rationalEmbedding_mul e φ hν S y x
  rwa [mul_one] at h

/-- **The partial kernels of a cusp kernel are bounded on the diagonal.** Let `e` be a cusp kernel
of order `B > 4 n³ + 4 n²` and `φ` a compactly supported function on `G_f` that is left invariant
under an open subgroup `K`. There is `D` such that for every set `S` of polynomials and every `x`,
the sum of `(e ⊗ φ)(x⁻¹ γ x)` over the rational points `γ` with characteristic polynomial in `S`
has norm at most `D`. -/
theorem exists_norm_partialKernel_charpolyPreimage_le {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) (hφK : ∀ u ∈ K, ∀ y, φ (u⁻¹ * y) = φ y) :
    ∃ D : ℝ, ∀ (S : Set E[X]) (x : adelicUnitaryGroup E s),
      ‖V.partialKernel e φ (V.charpolyPreimage S) x x‖ ≤ D := by
  classical
  have hφ : Continuous φ := (K.isLocallyConstant_of_forall_mul_eq fun u hu y ↦ by
    simpa using hφK u⁻¹ (inv_mem hu) y).continuous
  have hφb := hφc.exists_bound_of_continuous hφ
  set n := Fintype.card ι
  set N := 4 * Fintype.card (InfinitePlace E) * n ^ 2
  have hB' : 4 * n ^ 2 < B := lt_of_le_of_lt (Nat.le_add_left _ _) hB
  obtain ⟨C₀, hC₀, h_low⟩ :=
    V.exists_tsum_norm_kernelTerm_le hB' he.exists_mul_size_pow_le hφc hφb
  obtain ⟨J, -, hJc, hJK, κ, hκ, hcusp⟩ := exists_level_covered_cusp E ι K
  -- Where `κ λ(V x) ≥ 1`, the height of `x` is at most `κ` and the bound by the height suffices.
  have hlow (Z : Set (unitaryGroupOf V.gram)) (x : adelicUnitaryGroup E s)
      (hx : 1 ≤ κ * (MulOpposite.op x • V).firstMinimum) :
      ‖V.partialKernel e φ Z x x‖ ≤ C₀ * κ ^ N := by
    have hh : V.height x ≤ κ := by
      rw [height_def, inv_le_iff_one_le_mul₀ (MulOpposite.op x • V).firstMinimum_pos]
      exact hx
    rw [partialKernel_def]
    exact (norm_tsum_le_tsum_norm (h_low Z x x).1).trans ((h_low Z x x).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.height_pos x).le hh N) hC₀))
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨C₀ * κ ^ N, fun S x ↦ hlow _ x (not_lt.1 fun h ↦ ?_)⟩
    have := (MulOpposite.op x • V).two_le_card_of_firstMinimum_lt_one
      ((le_mul_of_one_le_left (MulOpposite.op x • V).firstMinimum_pos.le hκ).trans_lt h)
    simp at this
  obtain ⟨C₁, hC₁, h_moves⟩ := V.exists_norm_partialKernel_diff_le hB he.exists_mul_size_pow_le
    hφc hφb
  obtain ⟨C₂, δ₀, hC₂, hδ₀, h_keeps⟩ :=
    V.exists_norm_partialKernel_inter_le hB' he hφc K hφK (n * N)
  refine ⟨C₀ * κ ^ N + (C₂ * κ ^ N / δ₀ ^ (n * N) + C₁ * κ ^ N), fun S x ↦ ?_⟩
  rcases le_or_gt 1 (κ * (MulOpposite.op x • V).firstMinimum) with hx | hx
  · exact (hlow _ x hx).trans (le_add_of_nonneg_right (by positivity))
  refine (?_ : _ ≤ C₂ * κ ^ N / δ₀ ^ (n * N) + C₁ * κ ^ N).trans
    (le_add_of_nonneg_left (by positivity))
  -- In a cusp `X` of `W = V x`, split the sum by whether `γ` keeps the span of the columns of `X`.
  set W := MulOpposite.op x • V
  obtain ⟨δ, -, -, hδpow, X, Y, r, R, hX, hXX, hXY, ⟨e', f', hsplit⟩, hXL, hYL, hXr, hYR, hrR,
    hcover⟩ := hcusp W hx
  have hmin := W.firstMinimum_pos
  have hh : V.height x = W.firstMinimum⁻¹ := height_def V x
  rw [V.partialKernel_eq_inter_add_sdiff e φ _ {γ : unitaryGroupOf V.gram |
      ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
        Submodule.span E (Set.range X.col)} (h_low _ x x).1.of_norm (h_low _ x x).1.of_norm]
  refine norm_add_le_of_le ((h_keeps S x X δ J hJc hJK hX hXX hcover).trans_eq ?_)
    ((h_moves x X Y e' f' δ r R hXY hsplit hXL hYL hXr hYR hrR _).trans_eq ?_)
  · rw [div_pow, pow_mul δ, hδpow, hh, mul_pow, inv_pow]
    have : W.firstMinimum ^ N ≠ 0 := pow_ne_zero _ hmin.ne'
    field_simp
    exact mul_comm _ _
  · rw [hδpow, hh, mul_assoc, mul_inv_cancel₀ hmin.ne', mul_one]

end TauCeti.FramedHermitianSpace
