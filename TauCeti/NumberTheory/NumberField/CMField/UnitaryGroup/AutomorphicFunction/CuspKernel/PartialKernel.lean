/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.CuspKernel.Decay
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.KernelBound.Irreducible
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PartialKernel.Charpoly
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.Kernel.Form
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Partial kernels of a cusp kernel on the diagonal

Let `E` be a CM field, `V` a framed hermitian space over `E` of signature `s`, `e` a cusp kernel
on `G_∞(s)` and `φ` a compactly supported function on `G_f` with a level. For a set `S` of
polynomials, the partial kernel `x ↦ ∑ (e ⊗ φ)(x⁻¹ γ x)`, summed over the rational points `γ` with
characteristic polynomial in `S`, is bounded on the diagonal uniformly in `S`.

At a point `x` of bounded height `exists_tsum_norm_kernelTerm_le` bounds the whole sum. At
a point of large height take a covered cusp `X` of the moved space `V · x`
(`exists_covered_cusp_of_mul_firstMinimum_lt_one`) and split the sum. The points `γ` that move the
span `A` of the columns of `X` are bounded by `exists_norm_partialKernel_sdiff_le`. The points that
keep `A`, with characteristic polynomial in `S`, are a set invariant under the rational points of
the unipotent radical of `A` (`partialKernel_charpolyPreimage_inter_mul_rationalEmbedding_mul`), so
their partial kernel is a function fixed by `R(e)` (`infiniteConv_partialKernel`) and left
invariant under those points, and it decays in the cusp (`exists_norm_le_of_covered_cusp`).

## Main results

* `TauCeti.FramedHermitianSpace.exists_norm_partialKernel_inter_le`: the bound at `(x, x)` over
  the points that keep a covered cusp of `V · x`.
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

section CoveredCusp

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsHaarMeasure]

/-- **The points that keep a covered cusp.** Let `e` be a cusp kernel of order `B > 4 n²` and `φ`
compactly supported and left invariant under an open subgroup `K`. For `j : ℕ` there are `C ≥ 0`
and `δ₀ > 0` such that for every cusp `X` of `V · x` covered up to `levelBox s δ J` with `J ≤ K`
compact, the partial kernel at `(x, x)` over the points with characteristic polynomial in `S` that
keep the span of the columns of `X` is at most `(δ / δ₀) ^ j C ht_V(x) ^ (4 f n²)`, where `n = |ι|`
and `f` is the number of infinite places of `E`. -/
theorem exists_norm_partialKernel_inter_le {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 2 < B) {e : infiniteAdelicUnitaryGroup E s → ℂ}
    (he : IsCuspKernel μ B e) {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) (hφK : ∀ u ∈ K, ∀ y, φ (u * y) = φ y)
    {p : Type*} [Finite p] (j : ℕ) :
    ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (S : Set E[X]) (x : adelicUnitaryGroup E s)
      (X : Matrix ι p E) (δ : ℝ) (J : Subgroup (finiteAdelicUnitaryGroup E ι)),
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
  have hφb := hφc.exists_bound_of_continuous (K.isLocallyConstant_of_forall_mul_eq hφK).continuous
  obtain ⟨C, hC, h_low⟩ := V.exists_tsum_norm_kernelTerm_le hB he.exists_mul_size_pow_le hφc hφb
  obtain ⟨δ₀, hδ₀, hcov⟩ := exists_norm_le_of_covered_cusp he (p := p) j
  refine ⟨C, δ₀, hC, hδ₀, fun S x X δ J hJc hJK hX hXX hcover ↦ ?_⟩
  set Z := V.charpolyPreimage S ∩ {γ : unitaryGroupOf V.gram |
        ∀ v ∈ Submodule.span E (Set.range X.col), ((γ : GL ι E) : Matrix ι ι E) *ᵥ v ∈
          Submodule.span E (Set.range X.col)}
  have h := hcov _ X hX hXX δ J hJc hcover (fun y ↦ V.partialKernel e φ Z (x * y) x) _
    ((V.continuous_partialKernel he.toIsIdempotentKernel hB he.exists_mul_size_pow_le K hφc hφK Z
      x).comp (continuous_const.mul continuous_id))
    (fun y ↦ V.norm_partialKernel_le (h_low Z _ x))
    (funext fun y ↦ by
      rw [adelicUnitaryGroup.infiniteConv_comp_mul_left (F := (V.partialKernel e φ Z · x)),
        V.infiniteConv_partialKernel he.toIsIdempotentKernel hB he.exists_mul_size_pow_le hφc hφb])
    (fun k hk y ↦ by
      rw [← mul_assoc]
      exact V.partialKernel_mul_ofFinite e (hφK _ (inv_mem (hJK hk))) Z _ x)
    fun ν hν y ↦ V.partialKernel_charpolyPreimage_inter_mul_rationalEmbedding_mul e φ hν S y x
  rwa [mul_one] at h

end CoveredCusp

variable {E : Type} {ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι]
  [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)

variable [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
  [BorelSpace (infiniteAdelicUnitaryGroup E s)] {μ : Measure (infiniteAdelicUnitaryGroup E s)}
  [μ.IsHaarMeasure]

/-- **The partial kernels of a cusp kernel are bounded on the diagonal.** Let `e` be a cusp kernel
of order `B > 4 n³ + 4 n²` and `φ` a compactly supported function on `G_f` that is left invariant
under an open subgroup `K`. There is `D` such that for every set `S` of polynomials and every `x`,
the sum of `(e ⊗ φ)(x⁻¹ γ x)` over the rational points `γ` with characteristic polynomial in `S`
has norm at most `D`. -/
theorem exists_norm_partialKernel_charpolyPreimage_le {B : ℕ}
    (hB : 4 * Fintype.card ι ^ 3 + 4 * Fintype.card ι ^ 2 < B)
    {e : infiniteAdelicUnitaryGroup E s → ℂ} (he : IsCuspKernel μ B e)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφc : HasCompactSupport φ)
    (K : OpenSubgroup (finiteAdelicUnitaryGroup E ι)) (hφK : ∀ u ∈ K, ∀ y, φ (u * y) = φ y) :
    ∃ D : ℝ, ∀ (S : Set E[X]) (x : adelicUnitaryGroup E s),
      ‖V.partialKernel e φ (V.charpolyPreimage S) x x‖ ≤ D := by
  classical
  have hφb := hφc.exists_bound_of_continuous (K.isLocallyConstant_of_forall_mul_eq hφK).continuous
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
    exact V.norm_partialKernel_le ⟨(h_low Z x x).1, (h_low Z x x).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (V.height_pos x).le hh N) hC₀)⟩
  obtain ⟨C₁, hC₁, h_moves⟩ := V.exists_norm_partialKernel_sdiff_le hB he.exists_mul_size_pow_le
    hφc hφb (p := ι) (q := ι)
  obtain ⟨C₂, δ₀, hC₂, hδ₀, h_keeps⟩ :=
    V.exists_norm_partialKernel_inter_le hB' he hφc K hφK (p := ι) (n * N)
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
