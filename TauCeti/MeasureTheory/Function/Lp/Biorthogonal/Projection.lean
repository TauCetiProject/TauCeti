/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.Star
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Idempotent
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic

/-!
# Finite biorthogonal projections on Bochner spaces

For scalar coordinates `aᵢ ∈ L^p` and tests `bᵢ ∈ L^q` at conjugate exponents, the operator
`finiteBiorthogonalProjection` sends `F` to the finite sum `∑ᵢ aᵢ ∫ conj(bᵢ) • F`.
If the scalar families are biorthogonal, this is a bounded projection onto the space of
finite sums `∑ᵢ aᵢ xᵢ` with vector coefficients. This range is closed even though it need
not be finite dimensional. The operator norm is at most `∑ᵢ ‖aᵢ‖_p ‖bᵢ‖_q`.

The operator is defined more generally for output coordinates `cᵢ ∈ L^r(ν)` on another measure
space and at another exponent. If `a` and `b` are biorthogonal, it sends `∑ᵢ aᵢ xᵢ` to `∑ᵢ cᵢ xᵢ`
(`finiteBiorthogonalProjection_sum_toSpanSingleton_compLp`). When these sums satisfy
`‖∑ᵢ cᵢ xᵢ‖ ≤ M ‖∑ᵢ aᵢ xᵢ‖`, its norm is at most `M` times the norm of the projection
(`enorm_finiteBiorthogonalProjection_le_mul_of_forall_sum_le`). Thus an estimate between
coefficient sums becomes a bound for an operator on the whole Bochner space, which can be
interpolated. The operators of two families that agree almost everywhere are compatible with
continuous linear maps of the targets (`ae_map_finiteBiorthogonalProjection_eq`).

The measure and the laws of the coordinates are arbitrary. Both endpoint pairs `(1, ∞)`
and `(∞, 1)` are included. No representation theorem for the dual of the Banach target is
needed: scalar biorthogonality suffices.

The construction uses Mathlib's `ContinuousLinearMap.lpPairing` for the vector moments
and `ContinuousLinearMap.compLpL₂` for multiplication of a scalar coordinate by a vector.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and Remark 6.3.6, pp. 29–33.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace TauCeti

variable {Ω Ω' ι 𝕜 E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω} {ν : Measure Ω'} {p q r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  [ENNReal.HolderConjugate q p]

/-- The finite coordinate operator `F ↦ ∑ᵢ aᵢ ∫ conj(bᵢ) • F` associated with scalar coordinates
and conjugate-exponent tests. The coordinates may lie on another measure space and at another
exponent than `F`. When they do not, and `∫ aᵢ conj(bⱼ) = δᵢⱼ`, the operator is a projection. -/
def finiteBiorthogonalProjection (a : ι → Lp 𝕜 r ν) (b : ι → Lp 𝕜 q μ) :
    Lp E p μ →L[𝕜] Lp E r ν := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  exact ∑ i, (((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).flip.compLpL₂ r ν).flip
    (a i)).comp ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).lpPairing μ q p
      (star (b i)))

section Operator

variable (a : ι → Lp 𝕜 r ν) (b : ι → Lp 𝕜 q μ)

/-- The coordinate operator is the sum of the scalar coordinates times their vector moments. -/
theorem finiteBiorthogonalProjection_apply (F : Lp E p μ) :
    finiteBiorthogonalProjection a b F =
      ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜
        (∫ ω, conj (b i ω) • F ω ∂μ)).compLp (a i) := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  simp only [finiteBiorthogonalProjection, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compLpL₂_apply_apply, ContinuousLinearMap.lsmul_flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.lsmul_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 2
  exact integral_congr_ae ((Lp.coeFn_star (b i)).mono fun ω hω ↦ by simp [hω])

/-- A samplewise representative of the finite coordinate operator. -/
theorem coeFn_finiteBiorthogonalProjection (F : Lp E p μ) :
    finiteBiorthogonalProjection a b F =ᵐ[ν]
      fun ω ↦ ∑ i, a i ω • (∫ η, conj (b i η) • F η ∂μ) := by
  rw [finiteBiorthogonalProjection_apply]
  exact Lp.coeFn_sum_toSpanSingleton_compLp Finset.univ a _

/-- Hölder's inequality bounds the finite coordinate operator by the sum of the products of
the coordinate and test norms. This bound does not require biorthogonality. -/
theorem norm_finiteBiorthogonalProjection_le :
    ‖(finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E r ν)‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
  have : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  unfold finiteBiorthogonalProjection
  apply norm_sum_le_of_le Finset.univ
  intro i _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  gcongr
  · have h : ‖((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).flip.compLpL₂
        r ν).flip‖ ≤ 1 := by
      rw [ContinuousLinearMap.opNorm_flip]
      exact (ContinuousLinearMap.norm_compLpL₂_le _).trans (by
        rw [ContinuousLinearMap.opNorm_flip]
        exact ContinuousLinearMap.opNorm_lsmul_le)
    simpa only [one_mul] using ContinuousLinearMap.le_of_opNorm_le _ h (a i)
  · simpa only [one_mul, norm_star] using
      ((ContinuousLinearMap.lsmul 𝕜 𝕜 : 𝕜 →L[𝕜] E →L[𝕜] E).lpPairing μ q p).le_of_opNorm_le
        ((ContinuousLinearMap.norm_lpPairing_le _).trans ContinuousLinearMap.opNorm_lsmul_le)
        (star (b i))

variable {a b}

/-- Coordinate operators whose coordinates and tests agree almost everywhere are compatible with
continuous linear maps of the targets: if `L ∘ F = L' ∘ F'` almost everywhere, then the images of
`F` and `F'` satisfy the same relation. The exponents of the two operators may differ. -/
theorem ae_map_finiteBiorthogonalProjection_eq {E' G : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedSpace 𝕜 E'] [CompleteSpace E'] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedSpace 𝕜 G] [CompleteSpace G] {p' q' r' : ℝ≥0∞} [Fact (1 ≤ p')]
    [Fact (1 ≤ r')] [ENNReal.HolderConjugate q' p'] {a' : ι → Lp 𝕜 r' ν} {b' : ι → Lp 𝕜 q' μ}
    (ha : ∀ i, a i =ᵐ[ν] a' i) (hb : ∀ i, b i =ᵐ[μ] b' i) (L : E →L[𝕜] G) (L' : E' →L[𝕜] G)
    {F : Lp E p μ} {F' : Lp E' p' μ} (h : ∀ᵐ ω ∂μ, L (F ω) = L' (F' ω)) :
    ∀ᵐ ω ∂ν, L (finiteBiorthogonalProjection a b F ω) =
      L' (finiteBiorthogonalProjection a' b' F' ω) := by
  have hm (i : ι) : L (∫ ω, conj (b i ω) • F ω ∂μ) = L' (∫ ω, conj (b' i ω) • F' ω ∂μ) := by
    have hi : Integrable (fun ω ↦ conj (b i ω) • F ω) μ :=
      (Lp.memLp (b i)).star.integrable_smul (Lp.memLp F)
    have hi' : Integrable (fun ω ↦ conj (b' i ω) • F' ω) μ :=
      (Lp.memLp (b' i)).star.integrable_smul (Lp.memLp F')
    rw [← L.integral_comp_comm hi, ← L'.integral_comp_comm hi']
    refine integral_congr_ae ?_
    filter_upwards [h, hb i] with ω hω hbω
    rw [map_smul, map_smul, hω, hbω]
  filter_upwards [coeFn_finiteBiorthogonalProjection a b F,
    coeFn_finiteBiorthogonalProjection a' b' F', ae_all_iff.2 ha] with ω h₁ h₂ h₃
  simp only [h₁, h₂, h₃, map_sum, map_smul, hm]

/-- If coefficient sums in the coordinates `c` are bounded by `M` times the same sums in the
coordinates `a`, then the coordinate operator into the `c` coordinates is bounded by `M` times the
one into the `a` coordinates, for any tests. -/
theorem enorm_finiteBiorthogonalProjection_le_mul_of_forall_sum_le {Ω'' : Type*}
    [MeasurableSpace Ω''] {ρ : Measure Ω''} {s : ℝ≥0∞} [Fact (1 ≤ s)] {c : ι → Lp 𝕜 s ρ}
    {M : ℝ≥0∞} (h : ∀ x : ι → E,
      ‖∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (c i)‖ₑ ≤
        M * ‖∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)‖ₑ) :
    ‖(finiteBiorthogonalProjection c b : Lp E p μ →L[𝕜] Lp E s ρ)‖ₑ ≤
      M * ‖(finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E r ν)‖ₑ := by
  refine ContinuousLinearMap.opENorm_le_bound _ fun F ↦ ?_
  rw [mul_assoc, finiteBiorthogonalProjection_apply]
  refine (h _).trans ?_
  rw [← finiteBiorthogonalProjection_apply]
  gcongr
  exact ContinuousLinearMap.le_opENorm _ F

end Operator

variable (a : ι → Lp 𝕜 p μ) (b : ι → Lp 𝕜 q μ) [DecidableEq ι]

/-- A biorthogonal coordinate operator fixes each scalar coordinate times an arbitrary vector. -/
@[simp]
theorem finiteBiorthogonalProjection_toSpanSingleton_compLp
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (j : ι) (x : E) :
    finiteBiorthogonalProjection a b ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a j)) =
      (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a j) := by
  rw [finiteBiorthogonalProjection_apply]
  have hm (i : ι) :
      (∫ ω, conj (b i ω) • ((ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a j)) ω ∂μ) =
        if j = i then x else 0 := by
    rw [Lp.integral_smul_toSpanSingleton_compLp, hab]
    split_ifs <;> simp
  simp_rw [hm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Ne.symm h]
  · simp

omit [Fact (1 ≤ p)] in
/-- Testing a finite coefficient sum against a biorthogonal test recovers its coefficient. -/
theorem integral_conj_smul_sum_toSpanSingleton_compLp
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (x : ι → E) (j : ι) :
    (∫ ω, conj (b j ω) •
      (∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) ω ∂μ) = x j := by
  have hint (i : ι) : Integrable (fun ω ↦ (a i ω * conj (b j ω)) • x i) μ := by
    apply Integrable.smul_const
    exact memLp_one_iff_integrable.mp ((Lp.memLp (a i)).mul (Lp.memLp (b j)).star)
  calc
    _ = ∫ ω, ∑ i, (a i ω * conj (b j ω)) • x i ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sum_toSpanSingleton_compLp Finset.univ a x] with ω hsum
      simp only [hsum, Finset.smul_sum, smul_smul, mul_comm]
    _ = ∑ i, (∫ ω, a i ω * conj (b j ω) ∂μ) • x i := by
      rw [integral_finsetSum _ (fun i _ ↦ hint i)]
      simp_rw [integral_smul_const]
    _ = x j := by simp [hab]

/-- For biorthogonal `a` and `b`, the coordinate operator into the coordinates `c` replaces `a` by
`c` in every coefficient sum. The coordinates `c` may lie on another measure space and at another
exponent. -/
theorem finiteBiorthogonalProjection_sum_toSpanSingleton_compLp (c : ι → Lp 𝕜 r ν)
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) (x : ι → E) :
    finiteBiorthogonalProjection c b
        (∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i)) =
      ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (c i) := by
  simp only [finiteBiorthogonalProjection_apply,
    integral_conj_smul_sum_toSpanSingleton_compLp a b hab]

/-- The projection preserves every moment against its biorthogonal tests. -/
@[simp]
theorem integral_conj_smul_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (F : Lp E p μ) (j : ι) :
    (∫ ω, conj (b j ω) • (finiteBiorthogonalProjection a b F) ω ∂μ) =
      ∫ ω, conj (b j ω) • F ω ∂μ := by
  rw [finiteBiorthogonalProjection_apply,
    integral_conj_smul_sum_toSpanSingleton_compLp a b hab]

/-- The kernel consists exactly of functions whose moments against all the tests vanish. -/
theorem mem_ker_finiteBiorthogonalProjection_iff
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (F : Lp E p μ) :
    F ∈ (finiteBiorthogonalProjection a b).ker ↔
      ∀ i, (∫ ω, conj (b i ω) • F ω ∂μ) = 0 := by
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro h i
    rw [← integral_conj_smul_finiteBiorthogonalProjection a b hab F i, h]
    exact integral_eq_zero_of_ae (by
      filter_upwards [Lp.coeFn_zero E p μ] with ω hω
      rw [hω]
      simp only [Pi.zero_apply, smul_zero])
  · intro h
    simp [finiteBiorthogonalProjection_apply, h]

/-- The finite biorthogonal coordinate operator is idempotent. -/
theorem isIdempotentElem_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    IsIdempotentElem (finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ) := by
  ext F : 1
  simp only [mul_apply_eq_comp]
  rw [finiteBiorthogonalProjection_apply a b F]
  simp only [map_sum, finiteBiorthogonalProjection_toSpanSingleton_compLp a b hab]

/-- The range of the projection is exactly the space of finite coefficient sums. -/
theorem mem_range_finiteBiorthogonalProjection_iff
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0)
    (F : Lp E p μ) :
    F ∈ (finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ).range ↔
      ∃ x : ι → E, ∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i) = F := by
  constructor
  · rintro ⟨G, rfl⟩
    exact ⟨fun i ↦ ∫ ω, conj (b i ω) • G ω ∂μ,
      (finiteBiorthogonalProjection_apply a b G).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨∑ i, (ContinuousLinearMap.toSpanSingleton 𝕜 (x i)).compLp (a i), ?_⟩
    simp only [ContinuousLinearMap.coe_coe, map_sum,
      finiteBiorthogonalProjection_toSpanSingleton_compLp a b hab]

/-- The range of the projection is the submodule spanned by the elementary tensors. -/
theorem range_finiteBiorthogonalProjection
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    (finiteBiorthogonalProjection a b : Lp E p μ →L[𝕜] Lp E p μ).range =
      Submodule.span 𝕜 {F | ∃ i x, F = (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i)} := by
  apply le_antisymm
  · intro F hF
    obtain ⟨x, rfl⟩ := (mem_range_finiteBiorthogonalProjection_iff a b hab F).mp hF
    exact Submodule.sum_mem _ (fun i _ ↦ Submodule.subset_span ⟨i, x i, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro F ⟨i, x, rfl⟩
    exact ⟨_, finiteBiorthogonalProjection_toSpanSingleton_compLp a b hab i x⟩

omit [Fintype ι] in
/-- The span of the elementary tensors is closed, even for an infinite-dimensional Banach target. -/
theorem isClosed_span_toSpanSingleton_compLp [Finite ι]
    (hab : ∀ i j, (∫ ω, a i ω * conj (b j ω) ∂μ) = if i = j then 1 else 0) :
    IsClosed (Submodule.span 𝕜 {F : Lp E p μ |
      ∃ i x, F = (ContinuousLinearMap.toSpanSingleton 𝕜 x).compLp (a i)} : Set (Lp E p μ)) := by
  let : Fintype ι := Fintype.ofFinite ι
  rw [← range_finiteBiorthogonalProjection a b hab]
  exact ContinuousLinearMap.IsIdempotentElem.isClosed_range
    (isIdempotentElem_finiteBiorthogonalProjection a b hab (E := E))

end TauCeti
