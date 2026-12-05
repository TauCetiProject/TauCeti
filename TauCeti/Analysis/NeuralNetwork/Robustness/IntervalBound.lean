/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.Bounds.Defs
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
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
`Set.Icc (σ ∘ l) (σ ∘ u)`, by `Monotone.comp_le_comp_left`. Composing these two steps along the
layers of a multilayer perceptron bounds every prefix of the network. The composed bounds are not
exact in general, since the layerwise boxes forget the correlations between coordinates.

## Main declarations

* `TauCeti.ibpAffine W b l u`: the lower and upper bounds of the image of the box `Set.Icc l u`
  under `x ↦ W *ᵥ x + b`.
* `TauCeti.mulVec_add_mem_ibpAffine`: the soundness of these bounds.
* `TauCeti.isLeast_ibpAffine_fst`, `TauCeti.isGreatest_ibpAffine_snd`: their coordinatewise
  exactness on a nonempty box.
* `TauCeti.Neuromanifold.MLPSpec.ibpBounds`: the interval bounds of every prefix of a multilayer
  perceptron, by the recursion of `TauCeti.Neuromanifold.MLPSpec.evalPrefix`.
* `TauCeti.Neuromanifold.MLPSpec.evalPrefix_mem_ibpBounds`,
  `TauCeti.Neuromanifold.MLPSpec.realize_mem_ibpBounds`: the soundness of the propagated bounds
  for monotone hidden activations.

## References

* S. Gowal et al., *On the effectiveness of interval bound propagation for training verifiably
  robust models*, 2018, arXiv:1810.12715, Equations (6) and (7).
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
  have hc : (2 : 𝕜)⁻¹ • (l + l) = l := by
    rw [← two_smul 𝕜 l, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  simp [ibpAffine, hc]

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

end Ordered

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
    exact ⟨fun p => hm (h.1 p), fun p => hm (h.2 p)⟩

/-- **Interval bounds for the output of a multilayer perceptron.** If every hidden activation of
`A` is monotone and the input `x` lies in the box `Set.Icc l u`, then the realization
`A.realize θ x` lies in the box given by the last interval bounds. -/
theorem realize_mem_ibpBounds (A : MLPSpec 𝕜 L) (θ : A.Parameters)
    (hσ : ∀ j, Monotone (A.activation j)) {l u x : Fin (A.width 0) → 𝕜} (hx : x ∈ Icc l u) :
    A.realize θ x ∈
      Icc (A.ibpBounds θ l u (Fin.last L)).1 (A.ibpBounds θ l u (Fin.last L)).2 := by
  rw [realize_def]
  exact A.evalPrefix_mem_ibpBounds θ hσ hx (Fin.last L)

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

end TauCeti
