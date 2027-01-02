/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Bochner.Biorthogonal
public import TauCeti.Analysis.Normed.Operator.RBounded.Basic
import TauCeti.Analysis.Normed.Operator.RBounded.Biorthogonal

/-!
# Complex interpolation of R-bounds

Let `(X₀, X₁)` and `(Y₀, Y₁)` be compatible couples of complex Banach spaces and let `0 < θ < 1`.
Let `T₀ⱼ : X₀ → Y₀` and `T₁ⱼ : X₁ → Y₁` be bounded operators that agree on `X₀ ∩ X₁`, for `j` in any
index type, and let `Tⱼ : [X₀, X₁]_θ → [Y₀, Y₁]_θ` be the operators they induce.

Let `ν` be a law on `ℂ` whose independent copies `z₁, …, zₙ` have common biorthogonal tests `bᵢ` at
`p₀` and `p₁`. Suppose the projections `f ↦ ∑ᵢ zᵢ ⊗ E(conj(bᵢ) f)` have norm at most `K₀` on
`L^{p₀}(X₀)` and at most `K₁` on `L^{p₁}(X₁)`, for every `n`. Then
`TauCeti.RBounded.familyBound_complexMethodSpace_le` states that

`R({Tⱼ}) ≤ (K₀ R({T₀ⱼ})) ^ (1 - θ) * (K₁ R({T₁ⱼ})) ^ θ`,

where `R` is `TauCeti.RBounded.familyBound ν` with output moments `r₀`, `r₁`, `r` and input moments
`p₀`, `p₁`, `p`. Here `1 / p = (1 - θ) / p₀ + θ / p₁` and `1 / r = (1 - θ) / r₀ + θ / r₁` with
`1 ≤ p₀, p₁, r₀, r₁ ≤ ∞` and `p, r < ∞`. The constants may be infinite, and the law may have
infinite moments of orders `r₀` and `r₁`.

An R-bound is a bound for operators that are defined on random sums only, and the random sums over
`[X₀, X₁]_θ` need not be the interpolation space of the random sums over `X₀` and `X₁`. The
projections extend these operators to the whole Bochner spaces, which do interpolate. This is how
`K₀` and `K₁` enter. Only the input spaces `X₀` and `X₁` need projections, and no condition is
imposed on `Y₀` and `Y₁`.

Random signs and uniform complex phases are biorthogonal to themselves at every exponent, and
standard Gaussian variables at every exponent strictly between one and infinity
(`MeasureTheory.Measure.IsUnitLaw.biorthogonalAt_self`,
`MeasureTheory.Measure.IsStandardGaussianLaw.biorthogonalAt_self`). For random signs or uniform
complex phases with `bᵢ = zᵢ` and `1 < pₖ < ∞`, a finite bound on the projection norms on
`L^{pₖ}(Xₖ)` uniform in `n` is equivalent to K-convexity of `Xₖ`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, 8.4.4, pp. 213–214.
-/

public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace TauCeti.RBounded

variable {J X₀ X₁ V Y₀ Y₁ W : Type*}
  [NormedAddCommGroup X₀] [NormedSpace ℂ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℂ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace ℂ Y₀] [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace ℂ Y₁] [CompleteSpace Y₁]
  [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  (C : CompatibleCouple ℂ X₀ X₁ V) (D : CompatibleCouple ℂ Y₀ Y₁ W) {ν : Measure ℂ}
  {p₀ p₁ p r₀ r₁ r : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (1 ≤ r₀)] [Fact (1 ≤ r₁)] {θ : ℝ}

/-- Let `K` bound the norm of the projection onto at least one coordinate. If a family contains a
nonzero operator, then the product of `K` and its bound is positive, and if this product is finite,
the coordinates lie in `Lᵖ` for the output moment `p ≠ 0`. -/
private theorem mul_familyBound_ne_zero_and_memLp_eval {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {n : ℕ} {β : Fin n → (Fin n → ℂ) → ℂ}
    (h : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) β q (Measure.pi fun _ ↦ ν))
    {K : ℝ≥0∞} (hK : ‖h.truncation X Finset.univ‖ₑ ≤ K) (hp : p ≠ 0) {S : Set (X →L[ℂ] Y)}
    {T : X →L[ℂ] Y} (hT : T ∈ S) (hT0 : T ≠ 0) (i : Fin n) :
    K * familyBound ν p q S ≠ 0 ∧ (K * familyBound ν p q S ≠ ∞ →
      ∀ i : Fin n, MemLp (fun z : Fin n → ℂ ↦ z i) p (Measure.pi fun _ ↦ ν)) := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hT0
  have : Nontrivial X := nontrivial_of_ne x 0 fun h ↦ hx (by simp [h])
  have hK0 : K ≠ 0 := (one_pos.trans_le
    ((h.one_le_eNorm_truncation Finset.univ (Finset.mem_univ i)).trans hK)).ne'
  refine ⟨mul_ne_zero hK0 (familyBound_ne_zero_of_biorthogonalAt h hp hT hT0 i), fun htop ↦
    memLp_eval_of_familyBound_ne_top h hp (fun hS ↦ htop ?_) hT hT0⟩
  rw [hS, ENNReal.mul_top hK0]

/-- The estimate for one tuple of operators, if the coordinates have finite output moments. -/
private theorem lawNorm_map_complexMethodSpace_le
    {T₀ : J → X₀ →L[ℂ] Y₀} {T₁ : J → X₁ →L[ℂ] Y₁}
    (hT : ∀ j, ∀ x : C.inter, D.fstToSum (T₀ j (C.interFst x)) = D.sndToSum (T₁ j (C.interSnd x)))
    {n : ℕ} {β : Fin n → (Fin n → ℂ) → ℂ}
    (h₀ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) β p₀ (Measure.pi fun _ ↦ ν))
    (h₁ : BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) β p₁ (Measure.pi fun _ ↦ ν))
    (hr₀ : ∀ i : Fin n, MemLp (fun z : Fin n → ℂ ↦ z i) r₀ (Measure.pi fun _ ↦ ν))
    (hr₁ : ∀ i : Fin n, MemLp (fun z : Fin n → ℂ ↦ z i) r₁ (Measure.pi fun _ ↦ ν))
    {K₀ K₁ : ℝ≥0∞} (hK₀ : ‖h₀.truncation X₀ Finset.univ‖ₑ ≤ K₀)
    (hK₁ : ‖h₁.truncation X₁ Finset.univ‖ₑ ≤ K₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞)
    (σ : Fin n → J) (y : Fin n → C.ComplexMethodSpace θ) :
    lawNorm ν r (fun i ↦
        CompatibleCouple.ComplexMethodSpace.map θ (T₀ (σ i)) (T₁ (σ i)) (hT (σ i)) (y i)) ≤
      (K₀ * familyBound ν r₀ p₀ (range T₀)) ^ (1 - θ) *
        (K₁ * familyBound ν r₁ p₁ (range T₁)) ^ θ * lawNorm ν p y := by
  simp only [lawNorm_def]
  refine C.eLpNorm_sum_smul_map_complexMethodSpace_le D h₀ h₁ (t := Finset.univ)
    (γ := fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (fun i _ ↦ hr₀ i) (fun i _ ↦ hr₁ i)
    (T₀ := fun i ↦ T₀ (σ i)) (T₁ := fun i ↦ T₁ (σ i)) (fun i ↦ hT (σ i)) hK₀ hK₁
    (fun x ↦ ?_) (fun x ↦ ?_) hθ hp hp_top hr hr_top y
  · simpa only [lawNorm_def] using
      lawNorm_le_familyBound_mul_of_biorthogonalAt h₀ (fun i ↦ mem_range_self (σ i)) x
  · simpa only [lawNorm_def] using
      lawNorm_le_familyBound_mul_of_biorthogonalAt h₁ (fun i ↦ mem_range_self (σ i)) x

/-- **Complex interpolation of R-bounds.** Let `T₀ⱼ : X₀ → Y₀` and `T₁ⱼ : X₁ → Y₁` agree on
`X₀ ∩ X₁`. Let the independent copies of the law have common biorthogonal tests at the input moments
`p₀` and `p₁`, and let the projections onto their random sums be bounded by `K₀` on `L^{p₀}(X₀)` and
by `K₁` on `L^{p₁}(X₁)`, for every number of copies. Then the bound of the family of induced
operators from `[X₀, X₁]_θ` to `[Y₀, Y₁]_θ` with output moment `r` and input moment `p` is at most
`(K₀ R₀) ^ (1 - θ) * (K₁ R₁) ^ θ` in `[0, ∞]`, where `R₀` and `R₁` are the bounds of the endpoint
families with output moments `r₀`, `r₁` and input moments `p₀`, `p₁`. The law may have infinite
moments of orders `r₀` and `r₁`: then the right-hand side is infinite, unless one of the endpoint
families consists of zero operators and all induced operators vanish. -/
theorem familyBound_complexMethodSpace_le
    {T₀ : J → X₀ →L[ℂ] Y₀} {T₁ : J → X₁ →L[ℂ] Y₁}
    (hT : ∀ j, ∀ x : C.inter, D.fstToSum (T₀ j (C.interFst x)) = D.sndToSum (T₁ j (C.interSnd x)))
    {β : ∀ n, Fin n → (Fin n → ℂ) → ℂ}
    (h₀ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (β n) p₀
      (Measure.pi fun _ ↦ ν))
    (h₁ : ∀ n, BiorthogonalAt (fun (i : Fin n) (z : Fin n → ℂ) ↦ z i) (β n) p₁
      (Measure.pi fun _ ↦ ν))
    {K₀ K₁ : ℝ≥0∞} (hK₀ : ∀ n, ‖(h₀ n).truncation X₀ Finset.univ‖ₑ ≤ K₀)
    (hK₁ : ∀ n, ‖(h₁ n).truncation X₁ Finset.univ‖ₑ ≤ K₁) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) (hp_top : p ≠ ∞)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) (hr_top : r ≠ ∞) :
    familyBound ν r p
        (range fun j ↦ CompatibleCouple.ComplexMethodSpace.map θ (T₀ j) (T₁ j) (hT j)) ≤
      (K₀ * familyBound ν r₀ p₀ (range T₀)) ^ (1 - θ) *
        (K₁ * familyBound ν r₁ p₁ (range T₁)) ^ θ := by
  rcases eq_or_ne ((K₀ * familyBound ν r₀ p₀ (range T₀)) ^ (1 - θ) *
    (K₁ * familyBound ν r₁ p₁ (range T₁)) ^ θ) ∞ with htop | htop
  · exact htop ▸ le_top
  have hθ₁ : 0 < 1 - θ := sub_pos.2 hθ.2
  refine familyBound_le_of_forall fun n T hT' y ↦ ?_
  choose σ hσ using hT'
  obtain rfl : T = fun i ↦ _ := funext fun i ↦ (hσ i).symm
  by_cases h0 : ∀ i, CompatibleCouple.ComplexMethodSpace.map θ (T₀ (σ i)) (T₁ (σ i)) (hT (σ i)) = 0
  · simp [h0, ← Pi.zero_def]
  -- Some induced operator does not vanish. Then neither do the two endpoint operators.
  obtain ⟨i, hi⟩ := not_forall.1 h0
  have hle := CompatibleCouple.ComplexMethodSpace.opNorm_map_le_opNorm (θ := θ) _ _ (hT (σ i))
  have hi₀ : T₀ (σ i) ≠ 0 := fun h ↦ hi <| norm_le_zero_iff.1 <| hle.trans_eq <| by
    rw [h, norm_zero, Real.zero_rpow hθ₁.ne', zero_mul]
  have hi₁ : T₁ (σ i) ≠ 0 := fun h ↦ hi <| norm_le_zero_iff.1 <| hle.trans_eq <| by
    rw [h, norm_zero, Real.zero_rpow hθ.1.ne', mul_zero]
  obtain ⟨hA, hA'⟩ := mul_familyBound_ne_zero_and_memLp_eval (h₀ n) (hK₀ n) (p := r₀)
    (one_pos.trans_le Fact.out).ne' (mem_range_self (σ i)) hi₀ i
  obtain ⟨hB, hB'⟩ := mul_familyBound_ne_zero_and_memLp_eval (h₁ n) (hK₁ n) (p := r₁)
    (one_pos.trans_le Fact.out).ne' (mem_range_self (σ i)) hi₁ i
  refine lawNorm_map_complexMethodSpace_le C D hT (h₀ n) (h₁ n) (hA' fun h ↦ htop ?_)
    (hB' fun h ↦ htop ?_) (hK₀ n) (hK₁ n) hθ hp hp_top hr hr_top σ y
  · rw [h, ENNReal.top_rpow_of_pos hθ₁,
      ENNReal.top_mul (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hB) hθ.1.le).ne']
  · rw [h, ENNReal.top_rpow_of_pos hθ.1,
      ENNReal.mul_top (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hA) hθ₁.le).ne']

end TauCeti.RBounded
