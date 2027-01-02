/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Normed.Module.Bases.NormBounds
import TauCeti.Analysis.Normed.Module.Multilinear.Basis
import TauCeti.Analysis.Normed.Module.Seminorm.WeightedSup

/-!
# The Schwartz topology in coordinates

Let `b` be a basis of a finite-dimensional real normed space `E`, indexed by `Fin d`. For
multi-indices `α β : Fin d → ℕ`, the monomial `x ^ α` is `∏ i, b.repr x i ^ α i`, and the coordinate
partial derivative `∂ ^ β f` of a Schwartz function `f` is its iterated derivative
`∂^{b ∘ TauCeti.multiIndexWord β} f` along the basis vectors, each `b i` occurring `β i` times.
The classical seminorms of Schwartz space are

`p_{α,β}(f) = sup_x |x ^ α| ‖∂ ^ β f x‖` (`SchwartzMap.coordSeminorm`).

They define the same topology as the seminorms `sup_x ‖x‖ ^ k ‖D ^ n f x‖` of Mathlib
(`schwartz_withSeminorms`), with explicit constants in both directions
(`SchwartzMap.withSeminorms_coordSeminorm`). Order by order in the derivative:

* `p_{α,β}` is at most a constant times the seminorm of order `(|α|, |β|)`
  (`SchwartzMap.coordSeminorm_le_mul_seminorm`);
* the seminorm of order `(k, n)` is at most a constant times the sum over the words
  `r : Fin n → Fin d` of `p_{0,β} + ∑ i, ‖b i‖ ^ k p_{k e_i,β}`, where
  `β = TauCeti.wordMultiIndex r` is the multi-index of `r` and `k e_i` is the multi-index
  `Pi.single i k` (`SchwartzMap.seminorm_le_mul_sum_coordSeminorm`). Thus only the weight `1` and
  the pure powers `|x_i| ^ k` of the coordinates are needed.

For the derivatives, an iterated derivative along a word of basis vectors depends only on the
multi-index of the word
(`LineDeriv.iteratedLineDerivOp_comp_eq_iteratedLineDerivOp_multiIndexWord`), and the coordinate
partial derivatives of order `n` span all iterated derivatives of order `n` along constant vectors
(`SchwartzMap.iteratedLineDerivOp_eq_sum_prod_repr_smul`). Differentiating `f` along `b i` shifts
the index of the seminorm: `p_{α,β}(∂_{b i} f) = p_{α,β+e_i}(f)`, where `e_i` is `Pi.single i 1`
(`SchwartzMap.coordSeminorm_lineDerivOp`).
-/

public section

open LineDeriv TauCeti
open scoped SchwartzMap

namespace SchwartzMap

variable {𝕜 E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F] {d : ℕ}

variable (𝕜) in
/-- The value `x ^ α ∂ ^ β f x` at a point `x`, as a linear map in the Schwartz function `f`. -/
private noncomputable def weightedDerivAt (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) (x : E) :
    𝓢(E, F) →ₗ[𝕜] F :=
  DistribSMul.toLinearMap 𝕜 F (∏ i, b.repr x i ^ α i) ∘ₗ FunLike.evalLinearMap 𝕜 𝓢(E, F) x ∘ₗ
    (iteratedLineDerivOpCLM 𝕜 𝓢(E, F) (b ∘ multiIndexWord β)).toLinearMap

private theorem norm_weightedDerivAt_apply (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) (x : E)
    (f : 𝓢(E, F)) : ‖weightedDerivAt 𝕜 b α β x f‖ =
      |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖ := by
  simp only [weightedDerivAt, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    iteratedLineDerivOpCLM_apply, FunLike.evalLinearMap_apply, DistribSMul.toLinearMap_apply,
    norm_smul, Real.norm_eq_abs]

variable (𝕜) in
/-- The pointwise form of `SchwartzMap.coordSeminorm_le_mul_seminorm`. -/
private theorem norm_weightedDerivAt_le (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ)
    (f : 𝓢(E, F)) (x : E) : ‖weightedDerivAt 𝕜 b α β x f‖ ≤
      ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, α i) * (∏ i, ‖b i‖ ^ β i) *
        SchwartzMap.seminorm 𝕜 (∑ i, α i) (∑ i, β i) f := by
  have hβ := seminorm_iteratedLineDerivOp_le (𝕜 := 𝕜) (b ∘ multiIndexWord β) f (∑ i, α i) 0
  simp only [Function.comp_apply, prod_multiIndexWord β fun i ↦ ‖b i‖, zero_add] at hβ
  rw [norm_weightedDerivAt_apply]
  calc |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖
      ≤ (‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ * ‖x‖) ^ (∑ i, α i) *
        ‖(∂^{b ∘ multiIndexWord β} f) x‖ := by
        gcongr
        simpa only [Real.norm_eq_abs] using b.norm_prod_repr_pow_le x α
    _ = ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, α i) *
        (‖x‖ ^ (∑ i, α i) * ‖(∂^{b ∘ multiIndexWord β} f) x‖) := by ring
    _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((norm_pow_mul_le_seminorm 𝕜 _ _ x).trans hβ)
          (by positivity)

variable (𝕜) in
private theorem exists_norm_weightedDerivAt_le (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ)
    (f : 𝓢(E, F)) : ∃ C, ∀ x, ‖weightedDerivAt 𝕜 b α β x f‖ ≤ C * 1 :=
  ⟨_, fun x ↦ (norm_weightedDerivAt_le 𝕜 b α β f x).trans_eq (mul_one _).symm⟩

variable (𝕜) in
/-- The seminorm `p_{α,β}(f) = sup_x |x ^ α| ‖∂ ^ β f x‖` on Schwartz space, for multi-indices
`α` and `β` and the coordinates of a basis `b`. It is `Seminorm.weightedSup` for the family of maps
`f ↦ x ^ α ∂ ^ β f x`, indexed by the points `x`, with the constant denominator `1`; see
`SchwartzMap.coordSeminorm_apply` for the formula and `SchwartzMap.coordSeminorm_le_iff` for its
characterization by pointwise bounds. -/
noncomputable def coordSeminorm (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) :
    Seminorm 𝕜 𝓢(E, F) :=
  .weightedSup (weightedDerivAt 𝕜 b α β) (fun _ ↦ 1) fun _ ↦ one_pos

variable (𝕜) in
/-- The seminorm `p_{α,β}(f)` is the supremum of `|x ^ α| ‖∂ ^ β f x‖` over all points `x`. -/
theorem coordSeminorm_apply (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) (f : 𝓢(E, F)) :
    coordSeminorm 𝕜 b α β f =
      ⨆ x, |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖ := by
  rw [coordSeminorm, Seminorm.weightedSup_apply _ _ _ (exists_norm_weightedDerivAt_le 𝕜 b α β)]
  simp only [norm_weightedDerivAt_apply, div_one]

variable (𝕜) in
/-- The seminorm `p_{α,β}(f)` bounds `|x ^ α| ‖∂ ^ β f x‖` at every point `x`. -/
theorem le_coordSeminorm (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) (f : 𝓢(E, F)) (x : E) :
    |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖ ≤ coordSeminorm 𝕜 b α β f := by
  simpa only [coordSeminorm, norm_weightedDerivAt_apply, mul_one] using
    Seminorm.norm_le_weightedSup _ _ (fun _ ↦ one_pos) (exists_norm_weightedDerivAt_le 𝕜 b α β) f x

/-- The seminorm `p_{α,β}(f)` is the least upper bound of `|x ^ α| ‖∂ ^ β f x‖`. -/
theorem coordSeminorm_le_iff {b : Module.Basis (Fin d) ℝ E} {α β : Fin d → ℕ} {f : 𝓢(E, F)}
    {M : ℝ} : coordSeminorm 𝕜 b α β f ≤ M ↔
      ∀ x, |∏ i, b.repr x i ^ α i| * ‖(∂^{b ∘ multiIndexWord β} f) x‖ ≤ M := by
  refine ⟨fun h x ↦ (le_coordSeminorm 𝕜 b α β f x).trans h, fun h ↦ ?_⟩
  rw [coordSeminorm]
  refine Seminorm.weightedSup_le _ _ _ ((by positivity : (0 : ℝ) ≤ _).trans (h 0)) fun x ↦ ?_
  simpa only [norm_weightedDerivAt_apply, mul_one] using h x

/-- Without weight and derivatives, `p_{0,0}(f) = sup_x ‖f x‖` is Mathlib's Schwartz seminorm of
order `(0, 0)`. -/
@[simp]
theorem coordSeminorm_zero_zero (b : Module.Basis (Fin d) ℝ E) :
    (coordSeminorm 𝕜 b 0 0 : Seminorm 𝕜 𝓢(E, F)) = SchwartzMap.seminorm 𝕜 0 0 := by
  ext f
  refine le_antisymm (coordSeminorm_le_iff.2 fun x ↦ ?_)
    (seminorm_le_bound 𝕜 0 0 f (apply_nonneg _ _) fun x ↦ ?_)
  · simpa using norm_le_seminorm 𝕜 f x
  · simpa using le_coordSeminorm 𝕜 b 0 0 f x

/-- The seminorm `p_{α,β}` of the partial derivative `∂ ^ γ f` is the seminorm `p_{α,β+γ}` of
`f`. -/
@[simp]
theorem coordSeminorm_iteratedLineDerivOp (b : Module.Basis (Fin d) ℝ E) (α β γ : Fin d → ℕ)
    (f : 𝓢(E, F)) :
    coordSeminorm 𝕜 b α β (∂^{b ∘ multiIndexWord γ} f) = coordSeminorm 𝕜 b α (β + γ) f := by
  simp only [coordSeminorm_apply,
    iteratedLineDerivOp_multiIndexWord_iteratedLineDerivOp_multiIndexWord commute_lineDerivOp]

/-- The seminorm `p_{α,β}` of the `k`-th iterated derivative of `f` along the basis vector `b i` is
the seminorm `p_{α,β+k e_i}` of `f`, where `k e_i` is the multi-index `Pi.single i k`. -/
@[simp]
theorem coordSeminorm_iterate_lineDerivOp (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ)
    (i : Fin d) (k : ℕ) (f : 𝓢(E, F)) :
    coordSeminorm 𝕜 b α β (∂_{b i}^[k] f) = coordSeminorm 𝕜 b α (β + Pi.single i k) f := by
  rw [← iteratedLineDerivOp_multiIndexWord_single, coordSeminorm_iteratedLineDerivOp]

/-- The seminorm `p_{α,β}` of the partial derivative of `f` along the basis vector `b i` is the
seminorm `p_{α,β+e_i}` of `f`, where `e_i` is the multi-index `Pi.single i 1`. -/
@[simp]
theorem coordSeminorm_lineDerivOp (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) (i : Fin d)
    (f : 𝓢(E, F)) :
    coordSeminorm 𝕜 b α β (∂_{b i} f) = coordSeminorm 𝕜 b α (β + Pi.single i 1) f := by
  simpa only [Function.iterate_one] using coordSeminorm_iterate_lineDerivOp b α β i 1 f

/-- The seminorm `p_{α,β}` is at most a constant times the seminorm `sup_x ‖x‖ ^ k ‖D ^ n f x‖` with
`k = |α|` and `n = |β|`. -/
theorem coordSeminorm_le_mul_seminorm (f : 𝓢(E, F)) (b : Module.Basis (Fin d) ℝ E)
    (α β : Fin d → ℕ) :
    coordSeminorm 𝕜 b α β f ≤ ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, α i) *
      (∏ i, ‖b i‖ ^ β i) * SchwartzMap.seminorm 𝕜 (∑ i, α i) (∑ i, β i) f :=
  coordSeminorm_le_iff.2 fun x ↦ by
    simpa only [norm_weightedDerivAt_apply] using norm_weightedDerivAt_le 𝕜 b α β f x

/-- The seminorm `sup_x ‖x‖ ^ k ‖D ^ n f x‖` is at most a constant times the sum, over the words
`r : Fin n → Fin d`, of `p_{0,β} + ∑ i, ‖b i‖ ^ k p_{k e_i,β}`, where `β = TauCeti.wordMultiIndex r`
is the multi-index of `r` and `k e_i` is `Pi.single i k`. A multi-index occurs once for each of its
words. The factor for the derivative is that of
`ContinuousMultilinearMap.opNorm_le_prod_mul_sum_norm_apply_basis`. -/
theorem seminorm_le_mul_sum_coordSeminorm (f : 𝓢(E, F)) (b : Module.Basis (Fin d) ℝ E) (k n : ℕ) :
    SchwartzMap.seminorm 𝕜 k n f ≤
      (d + 1) ^ (k - 1) * ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
        ∑ r : Fin n → Fin d, (coordSeminorm 𝕜 b 0 (wordMultiIndex r) f +
          ∑ i, ‖b i‖ ^ k * coordSeminorm 𝕜 b (Pi.single i k) (wordMultiIndex r) f) := by
  refine seminorm_le_bound 𝕜 k n f (by positivity) fun x ↦ ?_
  have hk : ‖x‖ ^ k ≤ (d + 1) ^ (k - 1) * (1 + ∑ i, (‖b i‖ * ‖b.repr x i‖) ^ k) := by
    refine (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k).trans ?_
    simpa using b.one_add_norm_pow_le x k
  have hn := (iteratedFDeriv ℝ n f x).opNorm_le_prod_mul_sum_norm_apply_basis fun _ ↦ b
  rw [Fin.prod_const] at hn
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖
      ≤ ((d + 1) ^ (k - 1) * (1 + ∑ i, (‖b i‖ * ‖b.repr x i‖) ^ k)) *
        (‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
          ∑ r : Fin n → Fin d, ‖iteratedFDeriv ℝ n f x fun j ↦ b (r j)‖) := by gcongr
    _ = (d + 1) ^ (k - 1) * ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
        ∑ r : Fin n → Fin d, (1 + ∑ i, (‖b i‖ * ‖b.repr x i‖) ^ k) *
          ‖(∂^{b ∘ multiIndexWord (wordMultiIndex r)} f) x‖ := by
        simp_rw [
          ← iteratedLineDerivOp_comp_eq_iteratedLineDerivOp_multiIndexWord commute_lineDerivOp,
          iteratedLineDerivOp_eq_iteratedFDeriv, ← Finset.mul_sum, Function.comp_def]
        ring
    _ ≤ _ := by
        gcongr with r
        rw [add_mul, one_mul, Finset.sum_mul]
        refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
        · simpa using le_coordSeminorm 𝕜 b 0 (wordMultiIndex r) f x
        · rw [mul_pow, mul_assoc]
          gcongr
          simpa [Pi.single_apply, pow_ite] using
            le_coordSeminorm 𝕜 b (Pi.single i k) (wordMultiIndex r) f x

variable (𝕜 F) in
/-- The seminorms `p_{α,β}(f) = sup_x |x ^ α| ‖∂ ^ β f x‖`, for all multi-indices `α` and `β` in the
coordinates of a basis `b`, define the topology of Schwartz space. -/
theorem withSeminorms_coordSeminorm (b : Module.Basis (Fin d) ℝ E) :
    WithSeminorms fun m : (Fin d → ℕ) × (Fin d → ℕ) ↦
      (coordSeminorm 𝕜 b m.1 m.2 : Seminorm 𝕜 𝓢(E, F)) := by
  classical
  refine (schwartz_withSeminorms 𝕜 E F).congr (Seminorm.IsBounded.of_real fun m ↦ ?_)
    (Seminorm.IsBounded.of_real fun ⟨k, n⟩ ↦ ?_)
  · refine ⟨{(∑ i, m.1 i, ∑ i, m.2 i)}, ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ (∑ i, m.1 i) *
      (∏ i, ‖b i‖ ^ m.2 i), fun f ↦ ?_⟩
    simpa using coordSeminorm_le_mul_seminorm f b m.1 m.2
  · -- The weights `1` and `x_i ^ k`, and the multi-indices of the words of length `n`.
    let s : Finset ((Fin d → ℕ) × (Fin d → ℕ)) :=
      insert 0 (Finset.univ.image fun i ↦ Pi.single i k) ×ˢ
        Finset.univ.image fun r : Fin n → Fin d ↦ wordMultiIndex r
    refine ⟨s, (d + 1) ^ (k - 1) * ‖(b.equivFunL : E →L[ℝ] Fin d → ℝ)‖ ^ n *
      ∑ _r : Fin n → Fin d, (1 + ∑ i, ‖b i‖ ^ k), fun f ↦ ?_⟩
    let p (m : (Fin d → ℕ) × (Fin d → ℕ)) : Seminorm 𝕜 𝓢(E, F) := coordSeminorm 𝕜 b m.1 m.2
    have hs (m : (Fin d → ℕ) × (Fin d → ℕ)) (hm : m ∈ s) : p m f ≤ s.sup p f :=
      Seminorm.le_finset_sup_apply hm
    refine (seminorm_le_mul_sum_coordSeminorm f b k n).trans ?_
    rw [mul_assoc _ (∑ _r : Fin n → Fin d, _), Finset.sum_mul]
    gcongr with r
    rw [add_mul, one_mul, Finset.sum_mul]
    gcongr with i
    · exact hs (0, wordMultiIndex r) (by simp [s])
    · exact hs (Pi.single i k, wordMultiIndex r) (by simp [s])

/-- The seminorms `p_{α,β}` are continuous on Schwartz space. -/
@[fun_prop]
theorem continuous_coordSeminorm (b : Module.Basis (Fin d) ℝ E) (α β : Fin d → ℕ) :
    Continuous (coordSeminorm 𝕜 b α β : 𝓢(E, F) → ℝ) :=
  (withSeminorms_coordSeminorm 𝕜 F b).continuous_seminorm (α, β)

end SchwartzMap
