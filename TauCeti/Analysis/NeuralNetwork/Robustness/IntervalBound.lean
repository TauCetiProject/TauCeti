/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Bounds.Defs
public import TauCeti.Analysis.NeuralNetwork.Robustness.Margin
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
import TauCeti.Algebra.Module.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interval bound propagation

Interval bound propagation certifies a neural network on a box of inputs by pushing the box
through the network one layer at a time. A box is `Set.Icc l u` in `n → 𝕜`, with centre
`(l + u) / 2` and radius `(u - l) / 2`.

An affine layer `x ↦ W *ᵥ x + b` maps the box into the box whose centre is the image
`W *ᵥ c + b` of the centre `c` and whose radius is `|W| *ᵥ r`, where `|W|` is the entrywise
absolute value `W.map abs` and `r` is the radius of the input box. When `l ≤ u` these bounds are
exact coordinatewise: each lower and each upper bound is attained at a vertex of the input box.
A monotone activation `σ` applied coordinatewise maps `Set.Icc l u` into
`Set.Icc (σ ∘ l) (σ ∘ u)`, and when `l ≤ u` it attains both bounds, at `l` and at `u`; without
`l ≤ u` only the inclusion holds, since the box is then empty. Composing these two steps along
the layers of a multilayer perceptron bounds every prefix of the network when every hidden
activation is monotone, and each step is
exact coordinatewise: if the box of the prefix `i` is nonempty and the activation of the layer `i`
is monotone on the values of the affine part of that layer on this box, then every coordinate of
the bounds of the prefix `i + 1` is attained by the layer `i`.
Monotonicity cannot be dropped: the activation `t ↦ t ^ 2` maps the bounds `[-1, 1]` to
`[1, 1]`, which miss its value `0`. The composed bounds are not exact in general, since the
layerwise boxes forget the correlations between coordinates.

The output box `Set.Icc lo hi` certifies the class `i` on the input box when `hi j < lo i` for
every other class `j`. A sharper test bounds each gap `y i - y j` of the output `y` directly: the
gaps form an affine function of the last hidden layer, with the rows `W i - W j` and the biases
`b i - b j` of the output layer `(W, b)`, and propagating the last hidden box through this
specification layer gives a lower bound on each gap. Since `|W i q - W j q| ≤ |W i q| + |W j q|`,
on a nonempty last hidden box this lower bound is never below `lo i - hi j`, and it can be
strictly larger.

## Main declarations

* `TauCeti.ibpAffine W b l u`: the lower and upper bounds of the image of the box `Set.Icc l u`
  under `x ↦ W *ᵥ x + b`.
* `TauCeti.ibpAffine_sub_add`: these bounds on the box `Set.Icc (x₀ - r) (x₀ + r)`.
* `TauCeti.mulVec_add_mem_ibpAffine`: the soundness of these bounds.
* `TauCeti.isLeast_ibpAffine_fst`, `TauCeti.isGreatest_ibpAffine_snd`: their coordinatewise
  exactness on a nonempty box.
* `TauCeti.comp_mem_Icc_of_monotone`: a monotone activation maps a box into the box of the images
  of its bounds, and `TauCeti.isLeast_comp_image_Icc_of_monotone`,
  `TauCeti.isGreatest_comp_image_Icc_of_monotone`: on a nonempty box both bounds are attained.
* `TauCeti.mem_lowerBounds_dotProduct_image_Icc`, `TauCeti.isLeast_dotProduct_image_Icc`: the
  lower bound `v ⬝ᵥ x₀ - ε * ∑ q, |v q|` of a linear functional `x ↦ v ⬝ᵥ x` on the box
  `Set.Icc (x₀ - ε) (x₀ + ε)`, and for `ε ≥ 0`, when the box is the closed `ℓ∞` ball of radius
  `ε` about `x₀`, its least value.
* `TauCeti.Neuromanifold.MLPSpec.ibpBounds`: the interval bounds of every prefix of a multilayer
  perceptron, by the recursion of `TauCeti.Neuromanifold.MLPSpec.evalPrefix`.
* `TauCeti.Neuromanifold.MLPSpec.evalPrefix_mem_ibpBounds`,
  `TauCeti.Neuromanifold.MLPSpec.realize_mem_ibpBounds`: the soundness of the propagated bounds
  for monotone hidden activations.
* `TauCeti.Neuromanifold.MLPSpec.isLeast_ibpBounds_succ_fst`,
  `TauCeti.Neuromanifold.MLPSpec.isGreatest_ibpBounds_succ_snd`: the coordinatewise exactness of
  the propagated bounds of each layer on a nonempty box, for an activation that is monotone on
  the values of the affine part of the layer.
* `TauCeti.ibpAffine_fst_sub_ibpAffine_snd_le`: the bound of a gap from the specification layer
  is at least the difference of the bounds of the two coordinates.
* `TauCeti.Neuromanifold.MLPSpec.ibpGapBounds`: the specification-layer lower bounds of the gaps
  of the output of a multilayer perceptron, with their soundness
  `TauCeti.Neuromanifold.MLPSpec.ibpGapBounds_le_realize_sub`.
* `TauCeti.Neuromanifold.MLPSpec.certifiedOn_Icc_of_ibpBounds`,
  `TauCeti.Neuromanifold.MLPSpec.certifiedOn_Icc_of_ibpGapBounds`: the margin certificates from
  the output box and from the specification layer.

## References

* S. Gowal et al., *On the effectiveness of interval bound propagation for training verifiably
  robust models*, 2018, arXiv:1810.12715, Equations (6) and (7) for the propagation of boxes,
  and Equation (9) for eliding the last layer into the specification.
-/

public section

open Set Matrix

namespace TauCeti

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] {m n : Type*} [Fintype n]

/-! ### Affine layers -/

/-- The interval bounds of the affine layer `x ↦ W *ᵥ x + b` on the box `Set.Icc l u`: the
centre `W *ᵥ c + b` of the image box, minus and plus its radius `|W| *ᵥ r`, where `c` and `r` are
the centre and the radius of the input box and `|W|` is the entrywise absolute value of `W`. -/
def ibpAffine (W : Matrix m n 𝕜) (b : m → 𝕜) (l u : n → 𝕜) : (m → 𝕜) × (m → 𝕜) :=
  (W *ᵥ ((2 : 𝕜)⁻¹ • (l + u)) + b - W.map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l)),
    W *ᵥ ((2 : 𝕜)⁻¹ • (l + u)) + b + W.map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l)))

variable {W : Matrix m n 𝕜} {b : m → 𝕜} {l u x : n → 𝕜}

/-- The lower interval bound of an affine layer is its centre minus its radius. -/
theorem ibpAffine_fst (W : Matrix m n 𝕜) (b : m → 𝕜) (l u : n → 𝕜) :
    (ibpAffine W b l u).1 =
      W *ᵥ ((2 : 𝕜)⁻¹ • (l + u)) + b - W.map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l)) :=
  (rfl)

/-- The upper interval bound of an affine layer is its centre plus its radius. -/
theorem ibpAffine_snd (W : Matrix m n 𝕜) (b : m → 𝕜) (l u : n → 𝕜) :
    (ibpAffine W b l u).2 =
      W *ᵥ ((2 : 𝕜)⁻¹ • (l + u)) + b + W.map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l)) :=
  (rfl)

section Ordered

variable [IsStrictOrderedRing 𝕜]

/-- On a degenerate box `Set.Icc l l` both interval bounds of an affine layer are its value at
`l`. -/
@[simp]
theorem ibpAffine_self (W : Matrix m n 𝕜) (b : m → 𝕜) (l : n → 𝕜) :
    ibpAffine W b l l = (W *ᵥ l + b, W *ᵥ l + b) := by
  rw [ibpAffine, inv_two_smul_add_self]
  simp

/-- On the box `Set.Icc (x₀ - r) (x₀ + r)`, the box of radius vector `r` about `x₀` (the closed
`ℓ∞` ball of radius `ε` when `r` is the constant `ε ≥ 0`), the interval bounds of an affine layer
are its value at `x₀` minus and plus `|W|` applied to `r`. -/
theorem ibpAffine_sub_add (W : Matrix m n 𝕜) (b : m → 𝕜) (x₀ r : n → 𝕜) :
    ibpAffine W b (x₀ - r) (x₀ + r) =
      (W *ᵥ x₀ + b - W.map abs *ᵥ r, W *ᵥ x₀ + b + W.map abs *ᵥ r) := by
  rw [ibpAffine, sub_add_add_cancel, add_sub_sub_cancel, inv_two_smul_add_self,
    inv_two_smul_add_self]

/-- **Soundness of interval bounds for an affine layer.** If `x` lies in the box `Set.Icc l u`,
then `W *ᵥ x + b` lies between the interval bounds `ibpAffine W b l u`. -/
theorem mulVec_add_mem_ibpAffine (hx : x ∈ Icc l u) :
    W *ᵥ x + b ∈ Icc (ibpAffine W b l u).1 (ibpAffine W b l u).2 := by
  -- Each coordinate of `W *ᵥ (x - c)` is bounded by the triangle inequality, since every
  -- coordinate of `x - c` is bounded in absolute value by the radius of the box.
  have key (p : m) : |(W *ᵥ (x - (2 : 𝕜)⁻¹ • (l + u))) p| ≤
      (W.map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l))) p := by
    simp only [mulVec, dotProduct, map_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h₁ := hx.1 q
    have h₂ := hx.2 q
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [abs_le]
    constructor <;> linarith
  refine ⟨fun p => ?_, fun p => ?_⟩ <;>
  · obtain ⟨h₁, h₂⟩ := abs_le.mp (key p)
    simp only [mulVec_sub, Pi.sub_apply] at h₁ h₂
    simp only [ibpAffine, Pi.add_apply, Pi.sub_apply]
    linarith

/-- Choosing `l` for a nonnegative weight `w` and `u` otherwise gives the product
`w * c - |w| * r` with the centre `c` and the radius `r` of `[l, u]`. -/
private theorem mul_ite_eq_sub (w l u : 𝕜) :
    w * (if 0 ≤ w then l else u) = w * (2⁻¹ * (l + u)) - |w| * (2⁻¹ * (u - l)) := by
  split_ifs with hw
  · rw [abs_of_nonneg hw]; ring
  · rw [abs_of_neg (not_le.mp hw)]; ring

/-- Choosing `u` for a nonnegative weight `w` and `l` otherwise gives the product
`w * c + |w| * r` with the centre `c` and the radius `r` of `[l, u]`. -/
private theorem mul_ite_eq_add (w l u : 𝕜) :
    w * (if 0 ≤ w then u else l) = w * (2⁻¹ * (l + u)) + |w| * (2⁻¹ * (u - l)) := by
  split_ifs with hw
  · rw [abs_of_nonneg hw]; ring
  · rw [abs_of_neg (not_le.mp hw)]; ring

/-- **Exactness of the lower interval bound of an affine layer.** On a nonempty box
`Set.Icc l u`, each coordinate of the lower bound `(ibpAffine W b l u).1` is the least value of
the corresponding coordinate of `W *ᵥ x + b`. It is attained at the vertex of the box that takes
`l q` where `W p q` is nonnegative and `u q` elsewhere. -/
theorem isLeast_ibpAffine_fst (hlu : l ≤ u) (p : m) :
    IsLeast ((fun x => (W *ᵥ x + b) p) '' Icc l u) ((ibpAffine W b l u).1 p) := by
  refine ⟨⟨fun q => if 0 ≤ W p q then l q else u q, ⟨fun q => ?_, fun q => ?_⟩, ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    exacts [le_rfl, hlu q]
  · dsimp only
    split_ifs
    exacts [hlu q, le_rfl]
  · simp only [ibpAffine, Pi.add_apply, Pi.sub_apply, mulVec, dotProduct, map_apply,
      Pi.smul_apply, smul_eq_mul, mul_ite_eq_sub, Finset.sum_sub_distrib]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    exact (mulVec_add_mem_ibpAffine hx).1 p

/-- **Exactness of the upper interval bound of an affine layer.** On a nonempty box
`Set.Icc l u`, each coordinate of the upper bound `(ibpAffine W b l u).2` is the greatest value of
the corresponding coordinate of `W *ᵥ x + b`. It is attained at the vertex of the box that takes
`u q` where `W p q` is nonnegative and `l q` elsewhere. -/
theorem isGreatest_ibpAffine_snd (hlu : l ≤ u) (p : m) :
    IsGreatest ((fun x => (W *ᵥ x + b) p) '' Icc l u) ((ibpAffine W b l u).2 p) := by
  refine ⟨⟨fun q => if 0 ≤ W p q then u q else l q, ⟨fun q => ?_, fun q => ?_⟩, ?_⟩, ?_⟩
  · dsimp only
    split_ifs
    exacts [hlu q, le_rfl]
  · dsimp only
    split_ifs
    exacts [le_rfl, hlu q]
  · simp only [ibpAffine, Pi.add_apply, mulVec, dotProduct, map_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, mul_ite_eq_add, Finset.sum_add_distrib]
    ring
  · rintro _ ⟨x, hx, rfl⟩
    exact (mulVec_add_mem_ibpAffine hx).2 p

/-- On a nonempty box the lower interval bound of an affine layer lies below its upper bound. -/
theorem ibpAffine_fst_le_snd (hlu : l ≤ u) : (ibpAffine W b l u).1 ≤ (ibpAffine W b l u).2 :=
  have h := mulVec_add_mem_ibpAffine (W := W) (b := b) (left_mem_Icc.2 hlu)
  h.1.trans h.2

/-- **The specification layer tightens interval margin bounds.** On a nonempty box, the lower
interval bound of the gap `(W *ᵥ x + b) i - (W *ᵥ x + b) j`, obtained from the affine layer with
the rows `W i - W j` and the biases `b i - b j`, is at least the difference `lo i - hi j` of the
interval bounds `(lo, hi)` of the layer `x ↦ W *ᵥ x + b`. -/
theorem ibpAffine_fst_sub_ibpAffine_snd_le (hlu : l ≤ u) (i j : m) :
    (ibpAffine W b l u).1 i - (ibpAffine W b l u).2 j ≤
      (ibpAffine (Matrix.of fun j => W i - W j) (fun j => b i - b j) l u).1 j := by
  -- The two sides have the same centre term, and `|W i q - W j q| ≤ |W i q| + |W j q|` bounds
  -- the radius of the gap by the sum of the radii of the two coordinates.
  have key : ((Matrix.of fun j => W i - W j).map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l))) j ≤
      (W.map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l))) i + (W.map abs *ᵥ ((2 : 𝕜)⁻¹ • (u - l))) j := by
    simp only [mulVec, ← add_dotProduct]
    exact dotProduct_le_dotProduct_of_nonneg_right (fun q => abs_sub _ _)
      fun q => mul_nonneg (inv_nonneg.2 zero_le_two) (sub_nonneg.2 (hlu q))
  rw [ibpAffine_fst, ibpAffine_fst, ibpAffine_snd, of_sub_mulVec_add_sub]
  simp only [Pi.add_apply, Pi.sub_apply]
  linarith

/-- The lower interval bound of the single row `v` on the box `Set.Icc (x₀ - ε) (x₀ + ε)` is
`v ⬝ᵥ x₀ - ε * ∑ q, |v q|`. -/
private theorem ibpAffine_replicateRow_fst (v x₀ : n → 𝕜) (ε : 𝕜) :
    (ibpAffine (replicateRow Unit v) 0 (x₀ - Function.const n ε)
      (x₀ + Function.const n ε)).1 () = v ⬝ᵥ x₀ - ε * ∑ q, |v q| := by
  simp only [ibpAffine_fst, replicateRow_mulVec_eq_const, Pi.sub_apply, Pi.add_apply,
    Function.const_apply, add_zero, mulVec, dotProduct, map_apply, replicateRow_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  ring

/-- On the box `Set.Icc (x₀ - ε) (x₀ + ε)`, the linear functional `x ↦ v ⬝ᵥ x` is at least
`v ⬝ᵥ x₀ - ε * ∑ q, |v q|`, for every `ε`. For `0 ≤ ε` this is its least value
(`TauCeti.isLeast_dotProduct_image_Icc`); for `ε < 0` the box is empty unless `n` is. -/
theorem mem_lowerBounds_dotProduct_image_Icc (v x₀ : n → 𝕜) (ε : 𝕜) :
    v ⬝ᵥ x₀ - ε * ∑ q, |v q| ∈
      lowerBounds ((v ⬝ᵥ ·) '' Icc (x₀ - Function.const n ε) (x₀ + Function.const n ε)) := by
  -- This is the soundness of the lower interval bound for the single row `v`.
  rintro _ ⟨x, hx, rfl⟩
  have h := (mulVec_add_mem_ibpAffine (W := replicateRow Unit v) (b := 0) hx).1 ()
  simpa only [ibpAffine_replicateRow_fst, replicateRow_mulVec_eq_const, add_zero,
    Function.const_apply] using h

/-- **The least value of a linear functional on an `ℓ∞` ball.** On the box
`Set.Icc (x₀ - ε) (x₀ + ε)` with `0 ≤ ε`, the least value of `x ↦ v ⬝ᵥ x` is
`v ⬝ᵥ x₀ - ε * ∑ q, |v q|`. -/
theorem isLeast_dotProduct_image_Icc (v x₀ : n → 𝕜) {ε : 𝕜} (hε : 0 ≤ ε) :
    IsLeast ((v ⬝ᵥ ·) '' Icc (x₀ - Function.const n ε) (x₀ + Function.const n ε))
      (v ⬝ᵥ x₀ - ε * ∑ q, |v q|) := by
  -- This is the exactness of the lower interval bound for the single row `v`.
  have h := isLeast_ibpAffine_fst (W := replicateRow Unit v) (b := 0)
    (l := x₀ - Function.const n ε) (u := x₀ + Function.const n ε)
    (fun q => by simp only [Pi.sub_apply, Pi.add_apply, Function.const_apply]; linarith) ()
  simpa only [ibpAffine_replicateRow_fst, replicateRow_mulVec_eq_const, add_zero,
    Function.const_apply] using h

end Ordered

/-! ### Activations -/

/-- **Interval bounds of a monotone activation.** A monotone `σ` applied coordinatewise maps the
box `Set.Icc l u` into the box `Set.Icc (σ ∘ l) (σ ∘ u)`. No hypothesis `l ≤ u` is needed. -/
theorem comp_mem_Icc_of_monotone {ι α β : Type*} [Preorder α] [Preorder β] {σ : α → β}
    (hσ : Monotone σ) {l u x : ι → α} (hx : x ∈ Icc l u) : σ ∘ x ∈ Icc (σ ∘ l) (σ ∘ u) :=
  ⟨fun p => hσ (hx.1 p), fun p => hσ (hx.2 p)⟩

/-- **Exactness of the lower interval bound of a monotone activation.** On a nonempty box
`Set.Icc l u`, the lower bound `σ ∘ l` is the least value of `x ↦ σ ∘ x`, attained at `l`. -/
theorem isLeast_comp_image_Icc_of_monotone {ι α β : Type*} [Preorder α] [Preorder β]
    {σ : α → β} (hσ : Monotone σ) {l u : ι → α} (hlu : l ≤ u) :
    IsLeast ((fun x => σ ∘ x) '' Icc l u) (σ ∘ l) :=
  ⟨⟨l, left_mem_Icc.2 hlu, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩
    exact (comp_mem_Icc_of_monotone hσ hx).1⟩

/-- **Exactness of the upper interval bound of a monotone activation.** On a nonempty box
`Set.Icc l u`, the upper bound `σ ∘ u` is the greatest value of `x ↦ σ ∘ x`, attained at `u`. -/
theorem isGreatest_comp_image_Icc_of_monotone {ι α β : Type*} [Preorder α] [Preorder β]
    {σ : α → β} (hσ : Monotone σ) {l u : ι → α} (hlu : l ≤ u) :
    IsGreatest ((fun x => σ ∘ x) '' Icc l u) (σ ∘ u) :=
  ⟨⟨u, right_mem_Icc.2 hlu, rfl⟩, by
    rintro _ ⟨x, hx, rfl⟩
    exact (comp_mem_Icc_of_monotone hσ hx).2⟩

/-! ### Multilayer perceptrons -/

namespace Neuromanifold.MLPSpec

variable {L : ℕ}

/-- The interval bounds of the prefixes of a multilayer perceptron on the input box
`Set.Icc l u`, by the recursion of `MLPSpec.evalPrefix`: the bounds of the layer `i + 1` are the
interval bounds `ibpAffine` of the affine map of the layer `i`, with the activation of the layer
applied to both. -/
def ibpBounds (A : MLPSpec 𝕜 L) (θ : A.Parameters) (l u : Fin (A.width 0) → 𝕜) :
    (i : Fin (L + 1)) → (Fin (A.width i) → 𝕜) × (Fin (A.width i) → 𝕜) :=
  Fin.induction (l, u) fun i B =>
    (A.layerActivation i ∘ (ibpAffine (θ i).1 (θ i).2 B.1 B.2).1,
      A.layerActivation i ∘ (ibpAffine (θ i).1 (θ i).2 B.1 B.2).2)

/-- The interval bounds of the zeroth prefix are the input box. -/
@[simp]
theorem ibpBounds_zero (A : MLPSpec 𝕜 L) (θ : A.Parameters) (l u : Fin (A.width 0) → 𝕜) :
    A.ibpBounds θ l u 0 = (l, u) :=
  Fin.induction_zero ..

/-- The recursion of interval bounds through one layer of a multilayer perceptron. -/
@[simp]
theorem ibpBounds_succ (A : MLPSpec 𝕜 L) (θ : A.Parameters) (l u : Fin (A.width 0) → 𝕜)
    (i : Fin L) :
    A.ibpBounds θ l u i.succ =
      (A.layerActivation i ∘
          (ibpAffine (θ i).1 (θ i).2 (A.ibpBounds θ l u i.castSucc).1
            (A.ibpBounds θ l u i.castSucc).2).1,
        A.layerActivation i ∘
          (ibpAffine (θ i).1 (θ i).2 (A.ibpBounds θ l u i.castSucc).1
            (A.ibpBounds θ l u i.castSucc).2).2) :=
  Fin.induction_succ ..

variable [IsStrictOrderedRing 𝕜]

/-- **Soundness of interval bound propagation.** If every hidden activation of `A` is monotone
and the input `x` lies in the box `Set.Icc l u`, then every prefix `A.evalPrefix θ x i` lies in
the box given by the interval bounds `A.ibpBounds θ l u i`. -/
theorem evalPrefix_mem_ibpBounds (A : MLPSpec 𝕜 L) (θ : A.Parameters)
    (hσ : ∀ j, Monotone (A.activation j)) {l u x : Fin (A.width 0) → 𝕜} (hx : x ∈ Icc l u)
    (i : Fin (L + 1)) :
    A.evalPrefix θ x i ∈ Icc (A.ibpBounds θ l u i).1 (A.ibpBounds θ l u i).2 := by
  induction i using Fin.induction with
  | zero => simpa using hx
  | succ i ih =>
    have h := mulVec_add_mem_ibpAffine (W := (θ i).1) (b := (θ i).2) ih
    have hm := A.monotone_layerActivation hσ i
    rw [evalPrefix_succ, ibpBounds_succ]
    exact comp_mem_Icc_of_monotone hm h

/-- **Interval bounds for the output of a multilayer perceptron.** If every hidden activation of
`A` is monotone and the input `x` lies in the box `Set.Icc l u`, then the realization
`A.realize θ x` lies in the box given by the last interval bounds. -/
theorem realize_mem_ibpBounds (A : MLPSpec 𝕜 L) (θ : A.Parameters)
    (hσ : ∀ j, Monotone (A.activation j)) {l u x : Fin (A.width 0) → 𝕜} (hx : x ∈ Icc l u) :
    A.realize θ x ∈
      Icc (A.ibpBounds θ l u (Fin.last L)).1 (A.ibpBounds θ l u (Fin.last L)).2 := by
  rw [realize_def]
  exact A.evalPrefix_mem_ibpBounds θ hσ hx (Fin.last L)

/-- If every hidden activation of `A` is monotone and the input box `Set.Icc l u` is nonempty,
then so is every propagated box: its lower bounds lie below its upper bounds. -/
theorem ibpBounds_fst_le_snd (A : MLPSpec 𝕜 L) (θ : A.Parameters)
    (hσ : ∀ j, Monotone (A.activation j)) {l u : Fin (A.width 0) → 𝕜} (hlu : l ≤ u)
    (i : Fin (L + 1)) : (A.ibpBounds θ l u i).1 ≤ (A.ibpBounds θ l u i).2 :=
  have h := A.evalPrefix_mem_ibpBounds θ hσ (left_mem_Icc.2 hlu) i
  h.1.trans h.2

/-- **Exactness of the lower interval bound of a layer.** Let `σ` be the activation and `(W, b)`
the parameters of the layer `i`. If the box of the prefix `i` is nonempty and `σ` is monotone on
the values of `y ↦ (W *ᵥ y + b) p` on this box, then the coordinate `p` of the lower bound of the
prefix `i + 1` is the least value of `y ↦ σ ((W *ᵥ y + b) p)` on this box. Every propagated box is
nonempty when the input box is nonempty and every hidden activation is monotone
(`TauCeti.Neuromanifold.MLPSpec.ibpBounds_fst_le_snd`). -/
theorem isLeast_ibpBounds_succ_fst (A : MLPSpec 𝕜 L) (θ : A.Parameters)
    {l u : Fin (A.width 0) → 𝕜} {i : Fin L}
    (hlu : (A.ibpBounds θ l u i.castSucc).1 ≤ (A.ibpBounds θ l u i.castSucc).2)
    (p : Fin (A.width i.succ))
    (hσ : MonotoneOn (A.layerActivation i) ((fun y => ((θ i).1 *ᵥ y + (θ i).2) p) ''
      Icc (A.ibpBounds θ l u i.castSucc).1 (A.ibpBounds θ l u i.castSucc).2)) :
    IsLeast ((fun y => A.layerActivation i (((θ i).1 *ᵥ y + (θ i).2) p)) ''
        Icc (A.ibpBounds θ l u i.castSucc).1 (A.ibpBounds θ l u i.castSucc).2)
      ((A.ibpBounds θ l u i.succ).1 p) := by
  rw [ibpBounds_succ, ← image_image]
  exact hσ.map_isLeast (isLeast_ibpAffine_fst hlu p)

/-- **Exactness of the upper interval bound of a layer.** Let `σ` be the activation and `(W, b)`
the parameters of the layer `i`. If the box of the prefix `i` is nonempty and `σ` is monotone on
the values of `y ↦ (W *ᵥ y + b) p` on this box, then the coordinate `p` of the upper bound of the
prefix `i + 1` is the greatest value of `y ↦ σ ((W *ᵥ y + b) p)` on this box. Every propagated
box is nonempty when the input box is nonempty and every hidden activation is monotone
(`TauCeti.Neuromanifold.MLPSpec.ibpBounds_fst_le_snd`). -/
theorem isGreatest_ibpBounds_succ_snd (A : MLPSpec 𝕜 L) (θ : A.Parameters)
    {l u : Fin (A.width 0) → 𝕜} {i : Fin L}
    (hlu : (A.ibpBounds θ l u i.castSucc).1 ≤ (A.ibpBounds θ l u i.castSucc).2)
    (p : Fin (A.width i.succ))
    (hσ : MonotoneOn (A.layerActivation i) ((fun y => ((θ i).1 *ᵥ y + (θ i).2) p) ''
      Icc (A.ibpBounds θ l u i.castSucc).1 (A.ibpBounds θ l u i.castSucc).2)) :
    IsGreatest ((fun y => A.layerActivation i (((θ i).1 *ᵥ y + (θ i).2) p)) ''
        Icc (A.ibpBounds θ l u i.castSucc).1 (A.ibpBounds θ l u i.castSucc).2)
      ((A.ibpBounds θ l u i.succ).2 p) := by
  rw [ibpBounds_succ, ← image_image]
  exact hσ.map_isGreatest (isGreatest_ibpAffine_snd hlu p)

end Neuromanifold.MLPSpec

/-! ### Margin bounds -/

namespace Neuromanifold.MLPSpec

variable {L : ℕ}

/-- The specification-layer interval bounds of a multilayer perceptron for the class `i` on the
input box `Set.Icc l u`. The gaps `y i - y j` of the output `y` form an affine function of the
last hidden layer, with the rows `W i - W j` and the biases `b i - b j` of the output layer
`(W, b)`; the coordinate `j` is the lower interval bound of the gap `y i - y j` for this merged
layer on the last hidden box. -/
def ibpGapBounds (A : MLPSpec 𝕜 (L + 1)) (θ : A.Parameters) (l u : Fin (A.width 0) → 𝕜)
    (i : Fin (A.width (Fin.last (L + 1)))) : Fin (A.width (Fin.last (L + 1))) → 𝕜 :=
  (ibpAffine (Matrix.of fun j => (θ (Fin.last L)).1 i - (θ (Fin.last L)).1 j)
    (fun j => (θ (Fin.last L)).2 i - (θ (Fin.last L)).2 j)
    (A.ibpBounds θ l u (Fin.last L).castSucc).1 (A.ibpBounds θ l u (Fin.last L).castSucc).2).1

/-- The specification-layer interval bounds are the lower interval bounds of the affine layer
with the rows `W i - W j` and the biases `b i - b j` on the last hidden box. -/
theorem ibpGapBounds_def (A : MLPSpec 𝕜 (L + 1)) (θ : A.Parameters) (l u : Fin (A.width 0) → 𝕜)
    (i : Fin (A.width (Fin.last (L + 1)))) :
    A.ibpGapBounds θ l u i =
      (ibpAffine (Matrix.of fun j => (θ (Fin.last L)).1 i - (θ (Fin.last L)).1 j)
        (fun j => (θ (Fin.last L)).2 i - (θ (Fin.last L)).2 j)
        (A.ibpBounds θ l u (Fin.last L).castSucc).1
        (A.ibpBounds θ l u (Fin.last L).castSucc).2).1 :=
  (rfl)

variable [IsStrictOrderedRing 𝕜]

/-- **Soundness of the specification-layer bounds.** If every hidden activation of `A` is
monotone and `x` lies in the box `Set.Icc l u`, then each gap `A.realize θ x i - A.realize θ x j`
is at least the bound `A.ibpGapBounds θ l u i j`. -/
theorem ibpGapBounds_le_realize_sub (A : MLPSpec 𝕜 (L + 1)) (θ : A.Parameters)
    (hσ : ∀ j, Monotone (A.activation j)) {l u x : Fin (A.width 0) → 𝕜} (hx : x ∈ Icc l u)
    (i j : Fin (A.width (Fin.last (L + 1)))) :
    A.ibpGapBounds θ l u i j ≤ A.realize θ x i - A.realize θ x j := by
  have h := (mulVec_add_mem_ibpAffine
    (W := Matrix.of fun j => (θ (Fin.last L)).1 i - (θ (Fin.last L)).1 j)
    (b := fun j => (θ (Fin.last L)).2 i - (θ (Fin.last L)).2 j)
    (A.evalPrefix_mem_ibpBounds θ hσ hx (Fin.last L).castSucc)).1 j
  rw [of_sub_mulVec_add_sub] at h
  rw [realize_succ, ibpGapBounds_def]
  exact h

/-- **The specification layer is never worse than the output box.** If the last hidden box is
nonempty, then the specification-layer bound `A.ibpGapBounds θ l u i j` of the gap `y i - y j` is
at least the difference `lo i - hi j` of the interval bounds `(lo, hi)` of the output. -/
theorem ibpBounds_fst_sub_snd_le_ibpGapBounds (A : MLPSpec 𝕜 (L + 1)) (θ : A.Parameters)
    {l u : Fin (A.width 0) → 𝕜}
    (hlu : (A.ibpBounds θ l u (Fin.last L).castSucc).1 ≤
      (A.ibpBounds θ l u (Fin.last L).castSucc).2)
    (i j : Fin (A.width (Fin.last (L + 1)))) :
    (A.ibpBounds θ l u (Fin.last (L + 1))).1 i - (A.ibpBounds θ l u (Fin.last (L + 1))).2 j ≤
      A.ibpGapBounds θ l u i j := by
  have h := ibpAffine_fst_sub_ibpAffine_snd_le (W := (θ (Fin.last L)).1)
    (b := (θ (Fin.last L)).2) hlu i j
  -- The output box is the box of the output layer, whose activation is the identity. The
  -- ascription relies on `(Fin.last L).succ` reducing to `Fin.last (L + 1)`; rewriting with
  -- `Fin.succ_last` instead would hit a dependent-type motive through `A.width`.
  have e : A.ibpBounds θ l u (Fin.last (L + 1)) = _ := A.ibpBounds_succ θ l u (Fin.last L)
  rw [e, ibpGapBounds_def]
  simpa only [layerActivation_last, Function.id_comp] using h

end Neuromanifold.MLPSpec

/-! ### Margin certificates -/

namespace Neuromanifold.MLPSpec

variable {L : ℕ}

/-- **Interval bound certificate.** If every hidden activation of `A` is monotone and, for the
interval bounds `(lo, hi)` of the output on the box `Set.Icc l u`, the upper bound `hi j` of every
other class lies below the lower bound `lo i`, then `A.realize θ` is certified on the box with
class `i`. -/
theorem certifiedOn_Icc_of_ibpBounds (A : MLPSpec ℝ L) (θ : A.Parameters)
    (hσ : ∀ j, Monotone (A.activation j)) {l u : Fin (A.width 0) → ℝ}
    {i : Fin (A.width (Fin.last L))}
    (h : ∀ j, j ≠ i → (A.ibpBounds θ l u (Fin.last L)).2 j < (A.ibpBounds θ l u (Fin.last L)).1 i) :
    CertifiedOn (A.realize θ) (Icc l u) i :=
  certifiedOn_of_mapsTo_Icc (fun _ hx => A.realize_mem_ibpBounds θ hσ hx) h

/-- **Specification-layer certificate.** If every hidden activation of `A` is monotone and every
specification-layer bound `A.ibpGapBounds θ l u i j` with `j ≠ i` is positive, then
`A.realize θ` is certified on the box `Set.Icc l u` with class `i`. -/
theorem certifiedOn_Icc_of_ibpGapBounds (A : MLPSpec ℝ (L + 1)) (θ : A.Parameters)
    (hσ : ∀ j, Monotone (A.activation j)) {l u : Fin (A.width 0) → ℝ}
    {i : Fin (A.width (Fin.last (L + 1)))} (h : ∀ j, j ≠ i → 0 < A.ibpGapBounds θ l u i j) :
    CertifiedOn (A.realize θ) (Icc l u) i :=
  certifiedOn_iff.2 fun _ hx j hj =>
    sub_pos.1 ((h j hj).trans_le (A.ibpGapBounds_le_realize_sub θ hσ hx i j))

end Neuromanifold.MLPSpec

/-! ### Examples -/

/-- The layer `W = [[1, -1]]` on the box `[0, 1]²` has the interval bounds `[-1, 1]`. -/
example : ibpAffine !![(1 : ℚ), -1] 0 0 1 = (![-1], ![1]) := by
  ext p <;> fin_cases p <;>
    norm_num [ibpAffine, mulVec, dotProduct, Fin.sum_univ_two, vecHead]

/-- The lower bound `-1` of the layer `W = [[1, -1]]` on `[0, 1]²` is attained at `(0, 1)`, and
the upper bound `1` at `(1, 0)`. -/
example : (!![(1 : ℚ), -1] *ᵥ ![0, 1]) 0 = -1 ∧ (!![(1 : ℚ), -1] *ᵥ ![1, 0]) 0 = 1 := by
  simp

/-- The layer `W = [[1, 1]]` on the box of radius `ε` about `(1, -1)` has the interval bounds
`[-2ε, 2ε]`. -/
example (ε : ℚ) :
    ibpAffine !![1, 1] 0 ![1 - ε, -1 - ε] ![1 + ε, -1 + ε] = (![-2 * ε], ![2 * ε]) := by
  ext p <;> fin_cases p <;>
    simp [ibpAffine, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Composed interval bounds are not exact: `x ↦ x - x`, as the layers `[[1], [1]]` and
`[[1, -1]]` with the identity activation, has the composed bounds `[-1, 1]` on `[0, 1]`, ... -/
example :
    ibpAffine !![(1 : ℚ), -1] 0 (ibpAffine !![(1 : ℚ); 1] 0 0 1).1
      (ibpAffine !![(1 : ℚ); 1] 0 0 1).2 = (![-1], ![1]) := by
  have h : ibpAffine !![(1 : ℚ); 1] 0 0 1 = (0, 1) := by
    ext p <;> fin_cases p <;> norm_num [ibpAffine, mulVec, dotProduct, vecHead, vecTail]
  rw [h]
  ext p <;> fin_cases p <;> norm_num [ibpAffine, mulVec, dotProduct, Fin.sum_univ_two, vecHead]

/-- ... while the function itself is zero. -/
example (x : Fin 1 → ℚ) : !![(1 : ℚ), -1] *ᵥ (!![(1 : ℚ); 1] *ᵥ x) = 0 := by
  ext p
  fin_cases p
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The layer `x ↦ (x + 1, x)` on the box `[0, 1]` has the interval bounds `[1, 2]` and `[0, 1]`:
the upper bound `1` of the second logit equals the lower bound of the first, so the bounds of the
output box do not separate the classes, ... -/
example : ibpAffine !![(1 : ℚ); 1] ![1, 0] 0 1 = (![1, 0], ![2, 1]) := by
  ext p <;> fin_cases p <;> norm_num [ibpAffine, mulVec, dotProduct, vecHead, vecTail]

/-- ... while the specification layer bounds the gap between the two logits below by `1 > 0`. -/
example :
    (ibpAffine (Matrix.of fun j => !![(1 : ℚ); 1] 0 - !![(1 : ℚ); 1] j)
      (fun j => ![(1 : ℚ), 0] 0 - ![(1 : ℚ), 0] j) 0 1).1 1 = 1 := by
  norm_num [ibpAffine, mulVec, dotProduct, vecHead, vecTail]

/-- The comparison of the specification layer with the output box needs a nonempty box: on the
reversed box `l = 1`, `u = -1`, the layer `x ↦ (x, x)` has the bounds `lo = (1, 1)` and
`hi = (-1, -1)`, so `lo 0 - hi 1 = 2`, ... -/
example : ibpAffine !![(1 : ℚ); 1] 0 1 (-1) = (1, -1) := by
  ext p <;> fin_cases p <;> norm_num [ibpAffine, mulVec, dotProduct, vecHead, vecTail]

/-- ... while on the box `l = -1`, `u = 1` the same layer has the bounds `lo = (-1, -1)` and
`hi = (1, 1)`, so `lo 0 - hi 1 = -2`, ... -/
example : ibpAffine !![(1 : ℚ); 1] 0 (-1) 1 = (-1, 1) := by
  ext p <;> fin_cases p <;> norm_num [ibpAffine, mulVec, dotProduct, vecHead, vecTail]

/-- ... and on every box, reversed or not, the specification-layer bound of the gap is `0`. So
the comparison fails on the reversed box `l = 1`, `u = -1`, where `0 < 2`, and on the box
`l = -1`, `u = 1` it reads `0 ≥ -2`. -/
example (l u : Fin 1 → ℚ) :
    (ibpAffine (Matrix.of fun j => !![(1 : ℚ); 1] 0 - !![(1 : ℚ); 1] j)
      (fun j => (0 : Fin 2 → ℚ) 0 - (0 : Fin 2 → ℚ) j) l u).1 1 = 0 := by
  norm_num [ibpAffine, mulVec, dotProduct, vecHead, vecTail]

/-- For a network whose output layer has zero weights, and which is therefore constant, the
output box and the specification layer give the same bound `lo i - hi j` of every gap. -/
example {L : ℕ} (A : Neuromanifold.MLPSpec 𝕜 (L + 1))
    (θ : A.Parameters) (l u : Fin (A.width 0) → 𝕜) (h : (θ (Fin.last L)).1 = 0)
    (i j : Fin (A.width (Fin.last (L + 1)))) :
    A.ibpGapBounds θ l u i j =
      (A.ibpBounds θ l u (Fin.last (L + 1))).1 i - (A.ibpBounds θ l u (Fin.last (L + 1))).2 j := by
  -- As in `ibpBounds_fst_sub_snd_le_ibpGapBounds`, the ascription relies on `(Fin.last L).succ`
  -- reducing to `Fin.last (L + 1)`.
  have e : A.ibpBounds θ l u (Fin.last (L + 1)) = _ := A.ibpBounds_succ θ l u (Fin.last L)
  have h₀ : (Matrix.of fun j => (θ (Fin.last L)).1 i - (θ (Fin.last L)).1 j) = 0 := by
    ext; simp [h]
  rw [e, Neuromanifold.MLPSpec.ibpGapBounds_def, h₀]
  -- Without an ordered ring structure, `|0| = 0` comes from `|a| = a ⊔ -a`.
  have h₁ : |(0 : 𝕜)| = 0 := by simp [abs]
  simp [ibpAffine, h, Matrix.map_zero _ h₁]

/-- Monotonicity cannot be dropped from the soundness of interval bound propagation: with the
hidden activation `t ↦ t ^ 2` and identity weights, the bounds of the hidden layer on the box
`[-1, 1]` are `[1, 1]`, which miss the value `0` of the hidden layer at the input `0`. -/
example :
    let A : Neuromanifold.MLPSpec ℚ 2 := ⟨fun _ => 1, fun _ t => t ^ 2⟩
    let θ : A.Parameters := fun _ => (1, 0)
    A.ibpBounds θ (-1) 1 1 = (1, 1) ∧ (0 : Fin 1 → ℚ) ∈ Icc (-1) 1 ∧
      A.evalPrefix θ 0 1 ∉ Icc (A.ibpBounds θ (-1) 1 1).1 (A.ibpBounds θ (-1) 1 1).2 := by
  intro A θ
  have hσ : A.layerActivation 0 = fun t => t ^ 2 := A.layerActivation_of_lt 0 (by decide)
  -- The ascriptions rely on `(0 : Fin 2).succ` reducing to `1`; rewriting `1` into this form
  -- would hit a dependent-type motive through `A.width`.
  have e : A.ibpBounds θ (-1) 1 1 = _ := A.ibpBounds_succ θ (-1) 1 0
  have e' : A.evalPrefix θ 0 1 = _ := A.evalPrefix_succ θ 0 0
  have hb : A.ibpBounds θ (-1) 1 1 = (1, 1) := by
    rw [e, hσ, Fin.castSucc_zero, Neuromanifold.MLPSpec.ibpBounds_zero]
    ext p <;> fin_cases p <;> norm_num [θ, ibpAffine, mulVec, dotProduct]
  refine ⟨hb, ⟨fun _ => by norm_num, fun _ => by norm_num⟩, fun h => ?_⟩
  rw [hb, e', hσ, Fin.castSucc_zero, Neuromanifold.MLPSpec.evalPrefix_zero] at h
  have := h.1 0
  norm_num [θ] at this

/-- Without `l ≤ u` an activation step keeps only the inclusion: for `l = 1` and `u = 0` the box is
empty, so no point attains the bounds `σ ∘ l` and `σ ∘ u`. -/
example (σ : ℚ → ℚ) : (fun x => σ ∘ x) '' Icc (1 : Fin 1 → ℚ) 0 = ∅ := by
  have h : ¬(1 : Fin 1 → ℚ) ≤ 0 := fun h => absurd (h 0) (by norm_num)
  rw [Icc_eq_empty h, image_empty]

/-- ReLU on the box `[-1, 1]` attains its lower bound `0` at `-1` and its upper bound `1` at
`1`. -/
example :
    IsLeast ((fun x => (fun t : ℚ => max t 0) ∘ x) '' Icc (-1 : Fin 1 → ℚ) 1) 0 ∧
      IsGreatest ((fun x => (fun t : ℚ => max t 0) ∘ x) '' Icc (-1 : Fin 1 → ℚ) 1) 1 := by
  have hσ : Monotone fun t : ℚ => max t 0 := fun _ _ h => max_le_max_right 0 h
  have hlu : (-1 : Fin 1 → ℚ) ≤ 1 := fun _ => by norm_num
  have h₀ : (fun t : ℚ => max t 0) ∘ (-1 : Fin 1 → ℚ) = 0 := by ext; norm_num
  have h₁ : (fun t : ℚ => max t 0) ∘ (1 : Fin 1 → ℚ) = 1 := by ext; norm_num
  exact ⟨h₀ ▸ isLeast_comp_image_Icc_of_monotone hσ hlu,
    h₁ ▸ isGreatest_comp_image_Icc_of_monotone hσ hlu⟩

end TauCeti
