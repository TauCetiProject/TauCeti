/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.NeuralNetwork.Robustness.IntervalBound
public import TauCeti.Analysis.NeuralNetwork.Robustness.ReluEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear bound propagation through one hidden ReLU layer

The CROWN method certifies a one-hidden-layer network
`f x = W₂ *ᵥ relu (W₁ *ᵥ x + b₁) + b₂` by bounding a linear specification `c ⬝ᵥ f x` of its
output below by an affine function `Λ ⬝ᵥ x + κ` of its input. Given bounds `l ≤ W₁ *ᵥ x + b₁ ≤ u`
on the pre-activations over a set `S` of inputs (for instance the interval bounds
`TauCeti.ibpAffine` on a box), each hidden neuron `p` is replaced by the affine function
`crownRelax (a p) (l p) (u p) (α p)` of `TauCeti.crownRelax`, chosen according to the sign of its
output coefficient `a = c ᵥ* W₂`. Pulling the resulting affine function of the hidden layer back
through the first layer gives `Λ = (a * λ) ᵥ* W₁` and `κ = (a * λ) ⬝ᵥ b₁ + a ⬝ᵥ μ + c ⬝ᵥ b₂`,
where `(λ p, μ p)` is the relaxation of the neuron `p`.

On the box `Set.Icc (x₀ - ε) (x₀ + ε)`, the closed `ℓ∞` ball of radius `ε ≥ 0` about `x₀`, the
affine function `x ↦ Λ ⬝ᵥ x` has the least value `Λ ⬝ᵥ x₀ - ε * ∑ q, |Λ q|`
(`TauCeti.isLeast_dotProduct_image_Icc`). Taking
`c = e i - e j` for each other class `j`, a positive least value of every such bound certifies
the class `i` on the box.

## Main declarations

* `TauCeti.crownBound`: the slope `Λ` and the offset `κ` of the CROWN lower bound.
* `TauCeti.crownBound_fst_dotProduct_add_snd_le`: the soundness of the CROWN lower bound.
* `TauCeti.crownBound_fst_dotProduct_add_snd_eq`: the bound is exact when every hidden neuron is
  active.
* `TauCeti.certifiedOn_of_crownBound`, `TauCeti.certifiedOn_Icc_of_crownBound`: the margin
  certificates on a set and on a box.

## References

* H. Zhang, T.-W. Weng, P.-Y. Chen, C.-J. Hsieh and L. Daniel, *Efficient neural network
  robustness certification with general activation functions*, NeurIPS 2018, arXiv:1811.00866,
  Theorem 3.2 and Corollary 3.3, and Tables 2 and 3.
-/

public section

open Set Matrix

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {m n o : Type*} [Fintype m] [Fintype n]
  [Fintype o]

/-! ### The CROWN lower bound -/

omit [Fintype n] in
/-- The CROWN lower bound of the specification `c ⬝ᵥ f x` of the one-hidden-layer network
`f x = W₂ *ᵥ relu (W₁ *ᵥ x + b₁) + b₂`, for the pre-activation bounds `l ≤ W₁ *ᵥ x + b₁ ≤ u` and
the lower slopes `α`. With the output coefficients `a = c ᵥ* W₂` of the hidden neurons and the
relaxation `(λ p, μ p) = crownRelax (a p) (l p) (u p) (α p)` of each hidden neuron `p`, it is the
pair of the slope `Λ = (a * λ) ᵥ* W₁` and the offset `κ = (a * λ) ⬝ᵥ b₁ + a ⬝ᵥ μ + c ⬝ᵥ b₂` of the
affine lower bound `x ↦ Λ ⬝ᵥ x + κ`. -/
def crownBound (W₁ : Matrix m n 𝕜) (b₁ : m → 𝕜) (W₂ : Matrix o m 𝕜) (b₂ c : o → 𝕜)
    (l u α : m → 𝕜) : (n → 𝕜) × 𝕜 :=
  ((fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ᵥ* W₁,
    (fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ⬝ᵥ b₁ +
      (c ᵥ* W₂) ⬝ᵥ (fun p => (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).2) + c ⬝ᵥ b₂)

omit [Fintype n] in
/-- The slope of the CROWN lower bound: the coefficients `a p * λ p` of the relaxed hidden layer,
pulled back through the first layer. -/
theorem crownBound_fst (W₁ : Matrix m n 𝕜) (b₁ : m → 𝕜) (W₂ : Matrix o m 𝕜) (b₂ c : o → 𝕜)
    (l u α : m → 𝕜) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 =
      (fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ᵥ* W₁ :=
  (rfl)

omit [Fintype n] in
/-- The offset of the CROWN lower bound: the contributions of the first bias, of the intercepts
of the relaxed neurons and of the output bias. -/
theorem crownBound_snd (W₁ : Matrix m n 𝕜) (b₁ : m → 𝕜) (W₂ : Matrix o m 𝕜) (b₂ c : o → 𝕜)
    (l u α : m → 𝕜) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).2 =
      (fun p => (c ᵥ* W₂) p * (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1) ⬝ᵥ b₁ +
        (c ᵥ* W₂) ⬝ᵥ (fun p => (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).2) + c ⬝ᵥ b₂ :=
  (rfl)

variable {W₁ : Matrix m n 𝕜} {b₁ : m → 𝕜} {W₂ : Matrix o m 𝕜} {b₂ c : o → 𝕜}
  {l u α : m → 𝕜} {x : n → 𝕜}

/-- The CROWN lower bound at `x` is the relaxed hidden layer evaluated at the pre-activation
`W₁ *ᵥ x + b₁`, plus the contribution `c ⬝ᵥ b₂` of the output bias. -/
private theorem crownBound_fst_dotProduct_add_snd_eq_sum (x : n → 𝕜) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 ⬝ᵥ x + (crownBound W₁ b₁ W₂ b₂ c l u α).2 =
      ∑ p, (c ᵥ* W₂) p * ((crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).1 *
        (W₁ *ᵥ x + b₁) p + (crownRelax ((c ᵥ* W₂) p) (l p) (u p) (α p)).2) + c ⬝ᵥ b₂ := by
  rw [crownBound_fst, crownBound_snd, ← dotProduct_mulVec, ← add_assoc, ← add_assoc,
    ← dotProduct_add]
  simp only [dotProduct, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

omit [LinearOrder 𝕜] in
/-- The specification of the output of the network is the specification `c ᵥ* W₂` of the hidden
layer plus the contribution `c ⬝ᵥ b₂` of the output bias. -/
private theorem dotProduct_mulVec_add_eq_sum (z : m → 𝕜) :
    c ⬝ᵥ (W₂ *ᵥ z + b₂) = ∑ p, (c ᵥ* W₂) p * z p + c ⬝ᵥ b₂ := by
  rw [dotProduct_add, dotProduct_mulVec]
  rfl

/-- **Soundness of the CROWN lower bound.** If the pre-activation `W₁ *ᵥ x + b₁` lies between
`l` and `u`, then the affine function `x ↦ Λ ⬝ᵥ x + κ` given by `crownBound` is at most the
specification `c ⬝ᵥ f x` of the network `f x = W₂ *ᵥ relu (W₁ *ᵥ x + b₁) + b₂`. The slope `α p`
must lie in `[0, 1]` only for an unstable neuron (`l p < 0 < u p`) with a positive output
coefficient `(c ᵥ* W₂) p`, the only case where it enters the bound. -/
theorem crownBound_fst_dotProduct_add_snd_le [IsStrictOrderedRing 𝕜]
    (hα : ∀ p, l p < 0 → 0 < u p → 0 < (c ᵥ* W₂) p → α p ∈ Icc 0 1)
    (hx : W₁ *ᵥ x + b₁ ∈ Icc l u) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 ⬝ᵥ x + (crownBound W₁ b₁ W₂ b₂ c l u α).2 ≤
      c ⬝ᵥ (W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂) := by
  rw [crownBound_fst_dotProduct_add_snd_eq_sum, dotProduct_mulVec_add_eq_sum]
  exact add_le_add_left
    (Finset.sum_le_sum fun p _ => mul_crownRelax_le (hα p) ⟨hx.1 p, hx.2 p⟩) _

/-- **Exactness of the CROWN lower bound on active neurons.** If every lower pre-activation bound
`l p` is nonnegative, so that every hidden neuron is active on the inputs considered, then the
CROWN lower bound equals the specification `c ⬝ᵥ f x` wherever `l ≤ W₁ *ᵥ x + b₁`. -/
theorem crownBound_fst_dotProduct_add_snd_eq (hl : 0 ≤ l)
    (hx : l ≤ W₁ *ᵥ x + b₁) :
    (crownBound W₁ b₁ W₂ b₂ c l u α).1 ⬝ᵥ x + (crownBound W₁ b₁ W₂ b₂ c l u α).2 =
      c ⬝ᵥ (W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂) := by
  rw [crownBound_fst_dotProduct_add_snd_eq_sum, dotProduct_mulVec_add_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlp : 0 ≤ l p := hl p
  rw [crownRelax_of_nonneg hlp, max_eq_right (hlp.trans (hx p))]
  ring

/-! ### Margin certificates -/

variable [DecidableEq o] {i : o}

omit [LinearOrder 𝕜] in
/-- The specification `e i - e j` picks out the gap `y i - y j` of the output `y`. -/
private theorem single_sub_single_dotProduct (i j : o) (y : o → 𝕜) :
    (Pi.single i 1 - Pi.single j 1) ⬝ᵥ y = y i - y j := by
  rw [sub_dotProduct, single_one_dotProduct, single_one_dotProduct]

/-- **CROWN certificate.** Suppose that the pre-activations `W₁ *ᵥ x + b₁` of the inputs `x ∈ S`
lie between `l` and `u`. If for every other class `j` the CROWN lower bound of the gap
`f x i - f x j`, with the specification `e i - e j` and the lower slopes `α j`, is positive on
`S`, then the network `f x = W₂ *ᵥ relu (W₁ *ᵥ x + b₁) + b₂` is certified on `S` with class
`i`. -/
theorem certifiedOn_of_crownBound {W₁ : Matrix m n ℝ} {b₁ : m → ℝ} {W₂ : Matrix o m ℝ}
    {b₂ : o → ℝ} {l u : m → ℝ} {α : o → m → ℝ} {S : Set (n → ℝ)}
    (hα : ∀ j p, l p < 0 → 0 < u p → 0 < ((Pi.single i 1 - Pi.single j 1) ᵥ* W₂) p →
      α j p ∈ Icc 0 1)
    (hS : ∀ x ∈ S, W₁ *ᵥ x + b₁ ∈ Icc l u)
    (h : ∀ j, j ≠ i → ∀ x ∈ S,
      0 < (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 ⬝ᵥ x +
        (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).2) :
    CertifiedOn (fun x => W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂) S i := by
  refine certifiedOn_iff.2 fun x hx j hj => sub_pos.1 ?_
  rw [← single_sub_single_dotProduct]
  exact (h j hj x hx).trans_le (crownBound_fst_dotProduct_add_snd_le (hα j) (hS x hx))

/-- **CROWN certificate on an `ℓ∞` ball.** Suppose that the pre-activations `W₁ *ᵥ x + b₁` of the
inputs `x` in the box `Set.Icc (x₀ - ε) (x₀ + ε)` lie between `l` and `u`. If for every other
class `j` the least value `Λ ⬝ᵥ x₀ + κ - ε * ∑ q, |Λ q|` on the box of the CROWN lower bound
`(Λ, κ)` of the gap `f x i - f x j` is positive, then the network
`f x = W₂ *ᵥ relu (W₁ *ᵥ x + b₁) + b₂` is certified on the box with class `i`. -/
theorem certifiedOn_Icc_of_crownBound {W₁ : Matrix m n ℝ} {b₁ : m → ℝ} {W₂ : Matrix o m ℝ}
    {b₂ : o → ℝ} {l u : m → ℝ} {α : o → m → ℝ} {x₀ : n → ℝ} {ε : ℝ}
    (hα : ∀ j p, l p < 0 → 0 < u p → 0 < ((Pi.single i 1 - Pi.single j 1) ᵥ* W₂) p →
      α j p ∈ Icc 0 1)
    (hS : ∀ x ∈ Icc (x₀ - Function.const n ε) (x₀ + Function.const n ε), W₁ *ᵥ x + b₁ ∈ Icc l u)
    (h : ∀ j, j ≠ i →
      0 < (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 ⬝ᵥ x₀ +
        (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).2 -
          ε * ∑ q, |(crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 q|) :
    CertifiedOn (fun x => W₂ *ᵥ (fun p => max 0 ((W₁ *ᵥ x + b₁) p)) + b₂)
      (Icc (x₀ - Function.const n ε) (x₀ + Function.const n ε)) i := by
  refine certifiedOn_of_crownBound hα hS fun j hj x hx => (h j hj).trans_le ?_
  -- For a negative radius the box is empty unless there are no input coordinates, in which case
  -- both sides agree; otherwise the least value on the box bounds the slope term.
  rcases lt_or_ge ε 0 with hε | hε
  · rcases isEmpty_or_nonempty n with hn | ⟨⟨q⟩⟩
    · simp [dotProduct]
    · have h₁ := hx.1 q
      have h₂ := hx.2 q
      simp only [Pi.sub_apply, Pi.add_apply, Function.const_apply] at h₁ h₂
      linarith
  · have h' := (isLeast_dotProduct_image_Icc
      (crownBound W₁ b₁ W₂ b₂ (Pi.single i 1 - Pi.single j 1) l u (α j)).1 x₀ hε).2
      ⟨x, hx, rfl⟩
    linarith

/-! ### Examples -/

/-- The specification `c = 0` gives the zero lower bound. -/
example (W₁ : Matrix (Fin 2) (Fin 2) ℚ) (b₁ l u α : Fin 2 → ℚ) (W₂ : Matrix (Fin 2) (Fin 2) ℚ)
    (b₂ : Fin 2 → ℚ) : crownBound W₁ b₁ W₂ b₂ 0 l u α = (0, 0) := by
  ext p <;> simp [crownBound_fst, crownBound_snd, vecMul, dotProduct]

/-- For the network with `W₁ = [[1, 0], [1, 1]]`, `W₂ = [[1, -1], [0, 0]]` and zero biases, on
the box of radius `ε` about `(1, -1)`, the interval bounds of the pre-activations are
`[1 - ε, 1 + ε]` and `[-2ε, 2ε]`, ... -/
example (ε : ℚ) :
    ibpAffine !![1, 0; 1, 1] 0 (![1, -1] - Function.const _ ε) (![1, -1] + Function.const _ ε) =
      (![1 - ε, -(2 * ε)], ![1 + ε, 2 * ε]) := by
  ext p <;> fin_cases p <;>
    simp [ibpAffine_fst, ibpAffine_snd, mulVec, dotProduct, Fin.sum_univ_two, vecHead, vecTail] <;>
      ring

/-- ... and for `0 < ε < 1`, where the first hidden neuron is active and the second is unstable,
the CROWN lower bound of the gap between the two logits has the slope `(1/2, -1/2)` and the
offset `-ε`, ... -/
example {ε α₁ α₂ : ℚ} (hε : 0 < ε) (hε₁ : ε < 1) :
    crownBound !![1, 0; 1, 1] 0 !![1, -1; 0, 0] 0 (Pi.single 0 1 - Pi.single 1 1)
      ![1 - ε, -(2 * ε)] ![1 + ε, 2 * ε] ![α₁, α₂] = (![1 / 2, -1 / 2], -ε) := by
  have ha : (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℚ) ᵥ* !![1, -1; 0, 0] = ![1, -1] := by
    ext p; fin_cases p <;> simp [vecMul, dotProduct, Fin.sum_univ_two]
  have h₁ : crownRelax (1 : ℚ) (1 - ε) (1 + ε) α₁ = (1, 0) := crownRelax_of_nonneg (by linarith)
  have h₂ : crownRelax (-1 : ℚ) (-(2 * ε)) (2 * ε) α₂ = (1 / 2, ε) := by
    rw [crownRelax_of_neg_of_pos_of_neg (by linarith) (by linarith) (by norm_num)]
    have h : 2 * ε - -(2 * ε) = 4 * ε := by ring
    rw [h, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  ext p
  · fin_cases p <;> simp [crownBound_fst, h₁, h₂, vecMul, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  · simp [crownBound_snd, ha, h₁, h₂, dotProduct, Fin.sum_univ_two]

/-- ... and its least value `1 - 2ε` on the box is positive for `ε < 1 / 2`. -/
example (ε : ℚ) :
    (![1 / 2, -1 / 2] : Fin 2 → ℚ) ⬝ᵥ ![1, -1] + -ε - ε * ∑ q, |(![1 / 2, -1 / 2] : Fin 2 → ℚ) q| =
      1 - 2 * ε := by
  norm_num [dotProduct, Fin.sum_univ_two]
  ring

end TauCeti
