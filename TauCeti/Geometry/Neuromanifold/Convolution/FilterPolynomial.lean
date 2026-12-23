/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.OfFn
public import TauCeti.Geometry.Neuromanifold.Convolution.Composition
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Polynomial.OfFn

/-!
# A linear convolutional network is one convolution

The filter `w : Fin k → K` of a valid convolution has the *filter polynomial*
`Polynomial.ofFn k w = Σ_j w_j X^j`. Composing two valid convolutions multiplies filter
polynomials after a substitution: if the first layer has filter `v` and stride `s` and the second
has filter `w` and stride `t`, the composite is the valid convolution with stride `s * t` whose
filter polynomial is `v(X) · w(X^s)` (`convolution_comp_convolution`). This is an identity over
every commutative semiring, and holds for zero strides as well.

For a convolutional specification `A : ConvolutionSpec K L` and bias-free filters `w : A.Weights`,
writing `S_i = s_0 ⋯ s_(i-1)` for the product of the strides below layer `i`:

* `ConvolutionSpec.compositeLength A = 1 + Σ_i (k_i - 1) S_i` is the end-to-end filter length;
* `ConvolutionSpec.compositeFilterPoly A w = Π_i (ofFn k_i (w i))(X^(S_i))` is the end-to-end
  filter polynomial; its degree is less than `compositeLength A`
  (`ConvolutionSpec.natDegree_compositeFilterPoly_lt`), so its first `compositeLength A`
  coefficients determine it.

When every hidden activation is the identity, every filter length is positive and the output
length is positive, the input length is `(Π_i s_i) (d_L - 1) + compositeLength A`
(`ConvolutionSpec.width_zero_eq_compositeLength`) and the bias-free realization is the single
valid convolution with stride `Π_i s_i` and filter the first `compositeLength A` coefficients of
`compositeFilterPoly A w` (`ConvolutionSpec.realizeWeights_eq_convolution`).

## References

* Kathlén Kohn, Thomas Merkh, Guido Montúfar, Matthew Trager, *Geometry of Linear Convolutional
  Networks*, [arXiv:2108.01538v2](https://arxiv.org/abs/2108.01538v2), Proposition 2.2 with
  equations (6)–(7), Proposition 2.6 and Remark 2.8.
-/

public section

open Polynomial

namespace TauCeti.Neuromanifold

variable {K : Type*} [CommSemiring K] [DecidableEq K]

/-- Composing two valid convolutions gives a valid convolution: stride `s` with filter `v`
followed by stride `t` with filter `w` is stride `s * t` with filter polynomial `v(X) · w(X^s)`
(Kohn–Merkh–Montúfar–Trager, Proposition 2.2 and Remark 2.8). Any length equation `h` for the
composite may be used; when `w` is nonempty it forces the filter length `r = s * (l - 1) + k`. -/
theorem convolution_comp_convolution {n m p k l s t r : ℕ} (h₁ : n = s * (m - 1) + k)
    (h₂ : m = t * (p - 1) + l) (h : n = s * t * (p - 1) + r) (v : Fin k → K)
    (w : Fin l → K) :
    convolution h₂ w ∘ convolution h₁ v =
      convolution h (toFn r (ofFn k v * (ofFn l w).comp (X ^ s))) := by
  funext x a
  simp only [Function.comp_apply, convolution_apply, toFn, LinearMap.pi_apply, lcoeff_apply,
    coeff_ofFn_mul_ofFn_comp_X_pow, Finset.sum_mul, Finset.mul_sum, ite_mul, zero_mul]
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp
  have hr : r = s * (l - 1) + k := by
    have hm : m - 1 = t * (p - 1) + (l - 1) := by omega
    rw [hm, mul_add, ← mul_assoc] at h₁
    omega
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt : s * j + i < r := by
    have := Nat.mul_le_mul_left s (Nat.le_sub_one_of_lt j.isLt)
    omega
  rw [Finset.sum_eq_single (⟨s * j + i, hlt⟩ : Fin r)
    (fun q _ hq => ite_eq_right fun hq' => hq (Fin.ext hq'.symm)) (by simp), ite_eq_left rfl,
    mul_comm (v i) (w j), ← mul_assoc]
  congr 2
  ext
  simp only [convolutionIndex_val]
  ring

namespace ConvolutionSpec

variable {L : ℕ}

section Length

variable {R : Type*}

/-- The end-to-end filter length `1 + Σ_i (k_i - 1) s_0 ⋯ s_(i-1)` of a convolutional
specification with filter lengths `k_i` and strides `s_i`. -/
def compositeLength (A : ConvolutionSpec R L) : ℕ :=
  1 + ∑ i, (A.filterLength i - 1) * ∏ j ∈ Finset.Iio i, A.stride j

/-- The end-to-end filter length as a sum over the layers. -/
theorem compositeLength_def (A : ConvolutionSpec R L) :
    A.compositeLength = 1 + ∑ i, (A.filterLength i - 1) * ∏ j ∈ Finset.Iio i, A.stride j :=
  (rfl)

/-- The end-to-end filter length of the empty network is `1`. -/
@[simp]
theorem compositeLength_depth_zero (A : ConvolutionSpec R 0) : A.compositeLength = 1 := by
  simp [compositeLength_def]

/-- The end-to-end filter length is positive. -/
theorem compositeLength_pos (A : ConvolutionSpec R L) : 0 < A.compositeLength := by
  rw [compositeLength_def]
  omega

/-- Splitting off layer `0`: the end-to-end filter length of `A` is
`s_0 (compositeLength A.tail - 1) + (k_0 - 1) + 1`, which is
`s_0 (compositeLength A.tail - 1) + k_0` when `k_0 ≥ 1`. -/
theorem compositeLength_succ (A : ConvolutionSpec R (L + 1)) :
    A.compositeLength =
      A.stride 0 * (A.tail.compositeLength - 1) + (A.filterLength 0 - 1) + 1 := by
  simp only [compositeLength_def, Fin.sum_univ_succ, Fin.prod_Iio_succ, tail_filterLength,
    tail_stride, Nat.add_sub_cancel_left, Finset.mul_sum]
  have h₀ : ∏ j ∈ Finset.Iio (0 : Fin (L + 1)), A.stride j = 1 := by simp
  rw [h₀, mul_one, Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _]
  omega

/-- At stride one, the end-to-end filter length is `1 + Σ_i (k_i - 1)`. -/
theorem compositeLength_of_stride_eq_one (A : ConvolutionSpec R L) (hs : ∀ i, A.stride i = 1) :
    A.compositeLength = 1 + ∑ i, (A.filterLength i - 1) := by
  simp [compositeLength_def, hs]

/-- For positive filter lengths and a nonempty output, the input length of a convolutional
specification is `(Π_i s_i) (d_L - 1) + compositeLength A`
(Kohn–Merkh–Montúfar–Trager, Proposition 2.2). -/
theorem width_zero_eq_compositeLength (A : ConvolutionSpec R L)
    (hk : ∀ i, 0 < A.filterLength i) (hm : 0 < A.width (Fin.last L)) :
    A.width 0 = (∏ i, A.stride i) * (A.width (Fin.last L) - 1) + A.compositeLength := by
  induction L with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, compositeLength_depth_zero]
    simp only [Fin.last_zero] at hm ⊢
    omega
  | succ L ih =>
    have h₀ := A.length_eq 0
    have h₁ := ih A.tail (fun i => hk i.succ)
      (by simpa only [toMLPSpec_tail, MLPSpec.tail_width, Fin.succ_last] using hm)
    have hk₀ := hk 0
    have hr := A.tail.compositeLength_pos
    simp only [toMLPSpec_tail, MLPSpec.tail_width, Fin.succ_zero_eq_one, Fin.succ_last,
      tail_stride] at h₁
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h₀
    rw [compositeLength_succ, Fin.prod_univ_succ, h₀, h₁]
    have : (∏ i : Fin L, A.stride i.succ) * (A.width (Fin.last (L + 1)) - 1) +
        A.tail.compositeLength - 1 = (∏ i : Fin L, A.stride i.succ) *
          (A.width (Fin.last (L + 1)) - 1) + (A.tail.compositeLength - 1) := by
      omega
    rw [this, mul_add, mul_assoc]
    omega

end Length

section FilterPolynomial

variable {K : Type*} [CommSemiring K] [DecidableEq K]

/-- The end-to-end filter polynomial `Π_i (ofFn k_i (w i))(X^(s_0 ⋯ s_(i-1)))` of the filters
`w` of a convolutional specification (Kohn–Merkh–Montúfar–Trager, Proposition 2.6 and
Remark 2.8). -/
noncomputable def compositeFilterPoly (A : ConvolutionSpec K L) (w : A.Weights) : K[X] :=
  ∏ i, (ofFn (A.filterLength i) (w i)).comp (X ^ ∏ j ∈ Finset.Iio i, A.stride j)

/-- The end-to-end filter polynomial as a product over the layers. -/
theorem compositeFilterPoly_def (A : ConvolutionSpec K L) (w : A.Weights) :
    A.compositeFilterPoly w =
      ∏ i, (ofFn (A.filterLength i) (w i)).comp (X ^ ∏ j ∈ Finset.Iio i, A.stride j) :=
  (rfl)

/-- The end-to-end filter polynomial of the empty network is `1`. -/
@[simp]
theorem compositeFilterPoly_depth_zero (A : ConvolutionSpec K 0) (w : A.Weights) :
    A.compositeFilterPoly w = 1 := by
  simp [compositeFilterPoly_def]

/-- Splitting off layer `0`: the end-to-end filter polynomial of `A` is
`(ofFn k_0 (w 0)) · P(X^(s_0))`, where `P` is the end-to-end filter polynomial of `A.tail`. -/
theorem compositeFilterPoly_succ (A : ConvolutionSpec K (L + 1)) (w : A.Weights) :
    A.compositeFilterPoly w =
      ofFn (A.filterLength 0) (w 0) * (A.tail.compositeFilterPoly (Fin.tail w)).comp
        (X ^ A.stride 0) := by
  have h₀ : ∏ j ∈ Finset.Iio (0 : Fin (L + 1)), A.stride j = 1 := by simp
  -- `A.tail` has the filter lengths and strides of `A` from layer `1` on, by definition.
  have h₁ : A.tail.compositeFilterPoly (Fin.tail w) = ∏ i : Fin L,
      (ofFn (A.filterLength i.succ) (w i.succ)).comp (X ^ ∏ j ∈ Finset.Iio i, A.stride j.succ) :=
    compositeFilterPoly_def _ _
  rw [h₁, compositeFilterPoly_def, Fin.prod_univ_succ, h₀, pow_one, comp_X, prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [comp_assoc, X_pow_comp, ← pow_mul, Fin.prod_Iio_succ]

/-- At stride one, the end-to-end filter polynomial is the product of the filter polynomials of
the layers (Kohn–Merkh–Montúfar–Trager, Proposition 2.6). -/
theorem compositeFilterPoly_of_stride_eq_one (A : ConvolutionSpec K L) (hs : ∀ i, A.stride i = 1)
    (w : A.Weights) : A.compositeFilterPoly w = ∏ i, ofFn (A.filterLength i) (w i) := by
  simp [compositeFilterPoly_def, hs]

/-- The end-to-end filter polynomial has degree less than the end-to-end filter length, so the
first `compositeLength A` coefficients determine it. -/
theorem natDegree_compositeFilterPoly_lt (A : ConvolutionSpec K L) (w : A.Weights) :
    (A.compositeFilterPoly w).natDegree < A.compositeLength := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h₀ : (ofFn (A.filterLength 0) (w 0)).natDegree ≤ A.filterLength 0 - 1 := by
      rcases Nat.eq_zero_or_pos (A.filterLength 0) with hk | hk
      · rw [ofFn_eq_sum_monomial]
        simp [hk]
      · exact Nat.le_sub_one_of_lt (ofFn_natDegree_lt hk _)
    have h₁ := ih A.tail (Fin.tail w)
    have h₂ : ((A.tail.compositeFilterPoly (Fin.tail w)).comp (X ^ A.stride 0)).natDegree ≤
        (A.tail.compositeLength - 1) * A.stride 0 :=
      natDegree_comp_le.trans (Nat.mul_le_mul (by omega) (natDegree_X_pow_le _))
    rw [compositeFilterPoly_succ, compositeLength_succ, mul_comm (A.stride 0)]
    exact (natDegree_mul_le).trans_lt (by omega)

/-- A linear convolutional network is one valid convolution: if every hidden activation is the
identity, every filter length is positive and the output is nonempty, the bias-free realization
is the valid convolution with stride `Π_i s_i`, filter length `compositeLength A` and filter the
coefficients of `compositeFilterPoly A w` (Kohn–Merkh–Montúfar–Trager, Proposition 2.2,
Proposition 2.6 and Remark 2.8). -/
theorem realizeWeights_eq_convolution (A : ConvolutionSpec K L) (hact : ∀ j, A.activation j = id)
    (hk : ∀ i, 0 < A.filterLength i) (hm : 0 < A.width (Fin.last L)) (w : A.Weights) :
    A.realizeWeights w = convolution (A.width_zero_eq_compositeLength hk hm)
      (toFn A.compositeLength (A.compositeFilterPoly w)) := by
  induction L with
  | zero =>
    funext x a
    rw [realizeWeights_depth_zero, id_eq, convolution_apply,
      Finset.sum_eq_single (⟨0, A.compositeLength_pos⟩ : Fin A.compositeLength)
        (fun j _ hj => ?_) (by simp)]
    · simp only [compositeFilterPoly_depth_zero, toFn, LinearMap.pi_apply, lcoeff_apply,
        coeff_one, ite_true, one_mul]
      congr 1
      ext
      simp
    · simp only [compositeFilterPoly_depth_zero, toFn, LinearMap.pi_apply, lcoeff_apply]
      rw [coeff_one, ite_eq_right fun h => hj (Fin.ext h), zero_mul]
  | succ L ih =>
    have h₁ := A.length_eq 0
    have hm' : 0 < A.tail.width (Fin.last L) := by
      simpa only [toMLPSpec_tail, MLPSpec.tail_width, Fin.succ_last] using hm
    have h₂ := A.tail.width_zero_eq_compositeLength (fun i => hk i.succ) hm'
    have h : A.width 0 = (A.stride 0 * ∏ i, A.tail.stride i) * (A.tail.width (Fin.last L) - 1) +
        A.compositeLength := by
      simp only [A.width_zero_eq_compositeLength hk hm, Fin.prod_univ_succ, tail_stride,
        toMLPSpec_tail, MLPSpec.tail_width, Fin.succ_last]
    rw [realizeWeights_eq_tail_comp,
      ih A.tail (fun j => (MLPSpec.tail_activation _ j).trans (hact _)) (fun i => hk i.succ) hm'
        (Fin.tail w),
      A.toMLPSpec.layerActivation_eq_id_of_activation_eq_id hact, activation_id,
      Function.id_comp]
    have hP : ofFn (A.filterLength 0) (w 0) * (ofFn A.tail.compositeLength
        (toFn A.tail.compositeLength (A.tail.compositeFilterPoly (Fin.tail w)))).comp
          (X ^ A.stride 0) = A.compositeFilterPoly w :=
      (congrArg (fun P => ofFn _ (w 0) * P.comp (X ^ A.stride 0))
        (ofFn_comp_toFn_eq_id_of_natDegree_lt (A.tail.natDegree_compositeFilterPoly_lt _))).trans
          (A.compositeFilterPoly_succ w).symm
    -- `h₁` ends at width `A.width (Fin.succ 0)` and `h₂` starts at `A.tail.width 0`, which are
    -- equal by definition of `ConvolutionSpec.tail`; `realizeWeights_eq_tail_comp` already
    -- composes the two layers at this width.
    refine (convolution_comp_convolution h₁ h₂ h _ _).trans ?_
    rw [hP]
    -- The two convolutions differ only in how the stride `Π_i s_i` is written.
    have key : ∀ {S : ℕ} (_ : A.stride 0 * ∏ i, A.tail.stride i = S)
        (h' : A.width 0 = S * (A.width (Fin.last (L + 1)) - 1) + A.compositeLength),
        convolution h (toFn A.compositeLength (A.compositeFilterPoly w)) =
          convolution h' (toFn A.compositeLength (A.compositeFilterPoly w)) := by
      -- Both length equations are proofs of the same proposition once `S` is substituted.
      rintro S rfl _
      rfl
    exact key (Fin.prod_univ_succ _).symm _

end FilterPolynomial

end ConvolutionSpec

end TauCeti.Neuromanifold
