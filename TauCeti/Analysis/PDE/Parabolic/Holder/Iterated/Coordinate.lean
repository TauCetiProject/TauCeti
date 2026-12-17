/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Iterated.Basic
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-!
# The parabolic Hölder norm in coordinates

On a slab `ℝⁿ × [a, b]`, the space `C_{par,b}^{k+α}` (`TauCeti.ParabolicCkHolderSpace`) records
the mixed derivatives `D_t^r D_x^m u`, `2 r + m ≤ k`, as fields of `m`-multilinear maps, and its
norm uses their operator norms. The classical norm of this space (Lunardi, Krylov) is written
instead with the scalar partial derivatives `D_t^r ∂_{j₁} ⋯ ∂_{jₘ} u` along the coordinate
directions: it is the sum of their supremum norms, of their parabolic `α`-Hölder seminorms when
`2 r + m = k`, and of their temporal `(1 + α) / 2`-Hölder seminorms when `2 r + m = k - 1`. This
file defines these coordinate fields and that norm, and proves that the two norms are equivalent,
with constants depending only on `n` and `k`.

The coordinate field along a word `w = (j₁, …, jₘ)` of coordinate indices is the field
`D_t^r D_x^m u` evaluated on the standard basis vectors `e_{j₁}, …, e_{jₘ}`; it is the iterated
partial derivative `∂_{j₁} ⋯ ∂_{jₘ}` of `D_t^r u` in space
(`TauCeti.ParabolicCkHolderSpace.coordinateDerivL_slabMk`). The norm sums over words rather than
over multi-indices `β` with `|β| = m`: a multi-index corresponds to the words containing each index
`j` exactly `β_j` times, and these all give the same field by the symmetry of the derivative, so
the two conventions differ only by the multiplicities, at most `m!`.

The comparison rests on two facts about an `m`-multilinear map `M` on `ℝⁿ`: each value
`M (e_{j₁}, …, e_{jₘ})` has norm at most `‖M‖`
(`ContinuousMultilinearMap.norm_apply_orthonormalBasis_le_opNorm`), and conversely `‖M‖` is at most
the sum of the norms of these `nᵐ` values (`ContinuousMultilinearMap.norm_le_sum_single`). Applied
pointwise and to differences (`HolderWith.apply_orthonormalBasis`,
`HolderWith.of_apply_orthonormalBasis`), they compare the supremum norms and the Hölder seminorms of
the fields with those of their coordinate components.

## Main declarations

* `TauCeti.ParabolicCkHolderSpace.coordinateDerivL`: the coordinate field
  `D_t^r ∂_{w 0} ⋯ ∂_{w (m - 1)} u`, as a continuous linear map into bounded continuous functions.
* `TauCeti.ParabolicCkHolderSpace.coordinateDerivL_slabMk`: it is the iterated partial derivative
  in space of the `r`-th time derivative of `u`.
* `TauCeti.ParabolicCkHolderSpace.coordinateNorm`: the norm of `C_{par,b}^{k+α}` written with the
  coordinate fields.
* `TauCeti.ParabolicCkHolderSpace.coordinateNorm_le_mul_norm`,
  `TauCeti.ParabolicCkHolderSpace.norm_le_two_mul_coordinateNorm`: the equivalence
  `‖u‖ / 2 ≤ coordinateNorm u ≤ max 1 n ^ k ‖u‖`.

## References

* A. Lunardi, *Linear and nonlinear diffusion problems*, Cortona lecture notes, 2004, Chapter 3.
* N. V. Krylov, *Lectures on elliptic and parabolic equations in Hölder spaces*, AMS, 1996,
  Chapter 8.
-/

public section
noncomputable section

namespace TauCeti

open Set ParabolicSpaceTime
open scoped NNReal ENNReal BoundedContinuousFunction

variable {n m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ParabolicCkHolderSpace

variable {k : ℕ} {α : ℝ≥0} {a b : ℝ} {hab : a < b}

/-! ### The coordinate fields -/

/-- The coordinate field `D_t^r ∂_{w 0} ⋯ ∂_{w (m - 1)} u` of `u ∈ C_{par,b}^{k+α}` on the slab
`ℝⁿ × [a, b]`: the field `D_t^r D_x^m u` evaluated on the standard basis vectors
`e_{w 0}, …, e_{w (m - 1)}`. It is zero unless `2 r + m ≤ k`; for `2 r + m ≤ k` it is the iterated
partial derivative of `D_t^r u` in space (`ParabolicCkHolderSpace.coordinateDerivL_slabMk`). -/
def coordinateDerivL (r : ℕ) (w : Fin m → Fin n) :
    ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab →L[ℝ]
      (slab (E := EuclideanSpace ℝ (Fin n)) a b →ᵇ F) :=
  ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => EuclideanSpace ℝ (Fin n)) F
    fun i => EuclideanSpace.single (w i) 1).compLeftContinuousBounded _).comp (mixedDerivL r m)

@[simp]
theorem coordinateDerivL_apply (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    coordinateDerivL r w f p = mixedDerivL r m f p fun i => EuclideanSpace.single (w i) 1 :=
  (rfl)

/-- The coordinate field along `w`, as a function on the slab. -/
theorem coe_coordinateDerivL (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ⇑(coordinateDerivL r w f) = fun p ↦ mixedDerivL r m f p fun i ↦ EuclideanSpace.single (w i) 1 :=
  funext (coordinateDerivL_apply r w f)

/-- **The coordinate fields are partial derivatives.** For `2 r + m ≤ k`, the coordinate field along
the word `w` at `(x, t)` is the iterated partial derivative `∂_{w 0} ⋯ ∂_{w (m - 1)}` in `x` of the
`r`-th iterated derivative of `u` in time within `[a, b]`. -/
theorem coordinateDerivL_slabMk (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab)
    {r : ℕ} (h : 2 * r + m ≤ k) (w : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin n))
    (t : Icc a b) :
    coordinateDerivL r w f (slabMk x t) = coordinateDeriv (List.ofFn w) (fun y ↦
      iteratedDerivWithin r (ParabolicC2HolderSpace.timeExtension hab.le f y) (Icc a b) t) x := by
  have hd : ContDiff ℝ m fun y ↦
      iteratedDerivWithin r (ParabolicC2HolderSpace.timeExtension hab.le f y) (Icc a b) t := by
    have hf := ((hasFTaylorSeriesUpTo_mixedDerivL f r t).contDiff).of_le
      (m := m) (by exact_mod_cast (by omega : m ≤ k - 2 * r))
    rwa [show (fun y ↦ (mixedDerivL r 0 f (slabMk y t)).curry0) = fun y ↦ iteratedDerivWithin r
      (ParabolicC2HolderSpace.timeExtension hab.le f y) (Icc a b) t from
        funext fun y ↦ curry0_mixedDerivL_slabMk f (by omega) y t] at hf
  rw [coordinateDeriv_ofFn_eq_iteratedFDeriv w hd, coordinateDerivL_apply, mixedDerivL_slabMk f h]

/-- Each coordinate field is bounded by the field `D_t^r D_x^m u`. -/
theorem norm_coordinateDerivL_le (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ‖coordinateDerivL r w f‖ ≤ ‖mixedDerivL r m f‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg (mixedDerivL r m f))).2 fun p ↦ ?_
  have h := (mixedDerivL r m f p).norm_apply_orthonormalBasis_le_opNorm
    (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) w
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [coordinateDerivL_apply]
  exact h.trans ((mixedDerivL r m f).norm_coe_le_norm p)

/-- The field `D_t^r D_x^m u` is bounded by the sum of its coordinate fields. -/
theorem norm_mixedDerivL_le_sum_norm_coordinateDerivL (r m : ℕ)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ‖mixedDerivL r m f‖ ≤ ∑ w : Fin m → Fin n, ‖coordinateDerivL r w f‖ := by
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun p ↦ ?_
  refine (mixedDerivL r m f p).norm_le_sum_single.trans (Finset.sum_le_sum fun w _ ↦ ?_)
  rw [← coordinateDerivL_apply]
  exact (coordinateDerivL r w f).norm_coe_le_norm p

/-- Each coordinate field has temporal `γ`-seminorm at most that of `D_t^r D_x^m u`. -/
theorem timeEHolderNorm_coordinateDerivL_le (γ : ℝ≥0) (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    timeEHolderNorm γ (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) ≤
      timeEHolderNorm γ
        (mixedDerivL r m f : slab (E := EuclideanSpace ℝ (Fin n)) a b → _ [×m]→L[ℝ] F) := by
  refine timeEHolderNorm_le_iff.2 fun x t s ↦ ?_
  refine (edist_le_eHolderNorm_mul γ (fun t ↦ coordinateDerivL r w f (slabMk x t)) t s).trans ?_
  gcongr
  refine le_trans ?_ (eHolderNorm_le_timeEHolderNorm _ _ x)
  refine iInf₂_mono' fun C hC ↦ ⟨C, ?_, le_rfl⟩
  simpa only [coordinateDerivL_apply, EuclideanSpace.basisFun_apply] using
    hC.apply_orthonormalBasis (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) w

/-- Each coordinate field has parabolic `γ`-seminorm at most that of `D_t^r D_x^m u`. -/
theorem eHolderNorm_coordinateDerivL_le (γ : ℝ≥0) (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    eHolderNorm γ (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) ≤
      eHolderNorm γ
        (mixedDerivL r m f : slab (E := EuclideanSpace ℝ (Fin n)) a b → _ [×m]→L[ℝ] F) := by
  refine iInf₂_mono' fun C hC ↦ ⟨C, ?_, le_rfl⟩
  simpa only [coe_coordinateDerivL, EuclideanSpace.basisFun_apply] using
    hC.apply_orthonormalBasis (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ) w

/-! ### The coordinate norm -/

/-- The contribution of the coordinate field along `w` at the pair `(r, m)` to the coordinate norm:
its supremum norm, plus its temporal `(1 + α) / 2`-seminorm if `2 r + m = k - 1`, plus its parabolic
`α`-seminorm if `2 r + m = k`. -/
private def coordinateTerm (r : ℕ) (w : Fin m → Fin n)
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) : ℝ :=
  ‖coordinateDerivL r w f‖ +
    ((if 2 * r + m + 1 = k then (timeEHolderNorm ((1 + α) / 2)
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)).toReal
      else 0) +
    (if 2 * r + m = k then
        (nnHolderNorm α (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) :
          ℝ)
      else 0))

/-- **The coordinate norm of `C_{par,b}^{k+α}`.** The sum, over the pairs `(r, m)` with
`2 r + m ≤ k` and the words `w` of `m` coordinate indices, of the supremum norm of the coordinate
field `D_t^r ∂_{w 0} ⋯ ∂_{w (m - 1)} u`, of its temporal `(1 + α) / 2`-Hölder seminorm when
`2 r + m = k - 1`, and of its parabolic `α`-Hölder seminorm when `2 r + m = k`. It is equivalent to
the norm of `C_{par,b}^{k+α}` (`ParabolicCkHolderSpace.coordinateNorm_le_mul_norm`,
`ParabolicCkHolderSpace.norm_le_two_mul_coordinateNorm`). -/
def coordinateNorm (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) : ℝ :=
  ∑ p ∈ parabolicDerivPairs k, ∑ w : Fin p.2 → Fin n, coordinateTerm p.1 w f

/-- The coordinate norm, written out as the sum of the supremum norms and the Hölder seminorms of
the coordinate fields. -/
theorem coordinateNorm_eq (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    coordinateNorm f = ∑ p ∈ parabolicDerivPairs k, ∑ w : Fin p.2 → Fin n,
      (‖coordinateDerivL p.1 w f‖ +
        ((if 2 * p.1 + p.2 + 1 = k then (timeEHolderNorm ((1 + α) / 2)
            (coordinateDerivL p.1 w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)).toReal
          else 0) +
        (if 2 * p.1 + p.2 = k then (nnHolderNorm α
            (coordinateDerivL p.1 w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) : ℝ)
          else 0))) :=
  (rfl)

/-- The contribution of one coordinate field is at most that of the pair `(r, m)` to the norm. -/
private theorem coordinateTerm_le (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab)
    (r : ℕ) (w : Fin m → Fin n) :
    coordinateTerm r w f ≤
      ‖mixedDerivL r m f‖ + (‖timeSliceL r m f‖ + ‖mixedDerivHolderL r m f‖) := by
  have hsup := norm_coordinateDerivL_le r w f
  unfold coordinateTerm
  by_cases h₁ : 2 * r + m + 1 = k
  · rw [ite_eq_left h₁, ite_eq_right (by omega), add_zero]
    have ht : (timeEHolderNorm ((1 + α) / 2)
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)).toReal ≤
          ‖timeSliceL r m f‖ := by
      rw [← coe_nnNorm, ← ENNReal.coe_toReal]
      exact ENNReal.toReal_mono ENNReal.coe_ne_top
        ((timeEHolderNorm_coordinateDerivL_le _ r w f).trans (timeEHolderNorm_mixedDerivL_le f h₁))
    linarith [norm_nonneg (mixedDerivHolderL r m f)]
  · rw [ite_eq_right h₁, zero_add]
    by_cases h₂ : 2 * r + m = k
    · rw [ite_eq_left h₂, norm_mixedDerivHolderL f h₂]
      have hh : (nnHolderNorm α
          (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) : ℝ) ≤
            nnHolderNorm α (mixedDerivL r m f :
              slab (E := EuclideanSpace ℝ (Fin n)) a b → _ [×m]→L[ℝ] F) :=
        NNReal.coe_le_coe.2 (ENNReal.toNNReal_mono (f.memHolder_mixedDerivL h₂).eHolderNorm_ne_top
          (eHolderNorm_coordinateDerivL_le α r w f))
      linarith [norm_nonneg (timeSliceL r m f), norm_nonneg (mixedDerivL r m f)]
    · rw [ite_eq_right h₂, add_zero]
      linarith [norm_nonneg (timeSliceL r m f), norm_nonneg (mixedDerivHolderL r m f)]

/-- The contribution of the pair `(r, m)` to the norm is at most twice the sum of the contributions
of its coordinate fields. -/
private theorem le_two_mul_sum_coordinateTerm
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) (r m : ℕ) :
    ‖mixedDerivL r m f‖ + (‖timeSliceL r m f‖ + ‖mixedDerivHolderL r m f‖) ≤
      2 * ∑ w : Fin m → Fin n, coordinateTerm r w f := by
  -- The Hölder constants of the coordinate fields that enter at the pair `(r, m)`.
  set c : (Fin m → Fin n) → ℝ≥0 := fun w ↦
    (if 2 * r + m + 1 = k then (timeEHolderNorm ((1 + α) / 2)
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)).toNNReal
      else 0) +
    (if 2 * r + m = k then
        nnHolderNorm α (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F)
      else 0) with hc
  have hterm : ∀ w, coordinateTerm r w f = ‖coordinateDerivL r w f‖ + c w := fun w ↦ by
    simp only [coordinateTerm, hc, NNReal.coe_add]
    split_ifs <;> simp [ENNReal.coe_toNNReal_eq_toReal]
  have hs : 2 * r + m + 1 = k → ∀ x : EuclideanSpace ℝ (Fin n),
      HolderWith (∑ w, c w) ((1 + α) / 2) fun t : Icc a b ↦ mixedDerivL r m f (slabMk x t) := by
    intro h₁ x
    refine HolderWith.of_apply_orthonormalBasis (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ)
      fun w ↦ ?_
    simp only [EuclideanSpace.basisFun_apply]
    have hlt : timeEHolderNorm ((1 + α) / 2)
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) < ∞ :=
      (timeEHolderNorm_coordinateDerivL_le _ r w f).trans_lt
        (f.timeEHolderNorm_mixedDerivL_lt_top h₁)
    have hm := memHolder_timeSlice_of_timeEHolderNorm_lt_top hlt x
    refine hm.holderWith.mono ?_
    simp only [hc, ite_eq_left h₁]
    refine le_add_right (ENNReal.toNNReal_mono hlt.ne ?_)
    exact eHolderNorm_le_timeEHolderNorm _ _ x
  have hh : 2 * r + m = k → HolderWith (∑ w, c w) α
      (mixedDerivL r m f : slab (E := EuclideanSpace ℝ (Fin n)) a b → _) := by
    intro h₂
    refine HolderWith.of_apply_orthonormalBasis (fun _ ↦ EuclideanSpace.basisFun (Fin n) ℝ)
      fun w ↦ ?_
    simp only [EuclideanSpace.basisFun_apply]
    have hm : MemHolder α
        (coordinateDerivL r w f : slab (E := EuclideanSpace ℝ (Fin n)) a b → F) :=
      eHolderNorm_lt_top.1 ((eHolderNorm_coordinateDerivL_le α r w f).trans_lt
        (eHolderNorm_lt_top.2 (f.memHolder_mixedDerivL h₂)))
    refine hm.holderWith.mono ?_
    simp only [hc, ite_eq_left h₂]
    exact le_add_left le_rfl
  refine (norm_add_norm_timeSliceL_add_norm_mixedDerivHolderL_le f
    (norm_mixedDerivL_le_sum_norm_coordinateDerivL r m f) hs hh).trans ?_
  simp only [hterm, Finset.sum_add_distrib, NNReal.coe_sum, mul_add]
  linarith [Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) ↦ (c w).coe_nonneg]

/-- **The norm is controlled by the coordinate norm**, with constant `2`. -/
theorem norm_le_two_mul_coordinateNorm
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    ‖f‖ ≤ 2 * coordinateNorm f := by
  rw [norm_eq, coordinateNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ le_two_mul_sum_coordinateTerm f p.1 p.2

/-- **The coordinate norm is controlled by the norm**, with constant `max 1 n ^ k`: at the pair
`(r, m)` there are `nᵐ` coordinate fields, each contributing at most the contribution of the pair to
the norm. -/
theorem coordinateNorm_le_mul_norm
    (f : ParabolicCkHolderSpace k α (EuclideanSpace ℝ (Fin n)) F hab) :
    coordinateNorm f ≤ max 1 n ^ k * ‖f‖ := by
  rw [norm_eq, coordinateNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpk : p.2 ≤ k := by
    have := mem_parabolicDerivPairs.1 hp
    omega
  have hcard : ((Finset.univ : Finset (Fin p.2 → Fin n)).card : ℝ) ≤ max 1 n ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast (Nat.pow_le_pow_left (le_max_right 1 n) p.2).trans
      (Nat.pow_le_pow_right (le_max_left 1 n) hpk)
  refine (Finset.sum_le_card_nsmul _ _ _ fun w _ ↦ coordinateTerm_le f p.1 w).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hcard (by positivity)

end ParabolicCkHolderSpace

end TauCeti
