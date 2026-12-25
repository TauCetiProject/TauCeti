/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Propagation of operators on `lp` sums

The propagation of an operator is the supremum of the distances across which it has a
nonzero matrix block. The support criterion below passes from one-coordinate inputs to
arbitrary vectors at finite exponent by summing their coordinate expansions. It gives
subadditivity under composition without any local finiteness hypothesis on the index space.

For Hilbert spaces the adjoint interchanges the two indices of each block and preserves
propagation. Thus finite propagation defines a star-subalgebra.

## References

* J. Špakula and R. Willett, *On rigidity of Roe algebras*, Definitions 1.3 and 2.1.
-/

public section

open scoped ENNReal

namespace ContinuousLinearMap

variable {X 𝕜 : Type*} {E : X → Type*} [∀ x, NormedAddCommGroup (E x)]

section Normed

variable [NormedField 𝕜] [∀ x, NormedSpace 𝕜 (E x)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Distance

variable [EDist X] {r : ℝ≥0∞}

open Classical in
/-- The supremum of distances from input to output over nonzero matrix blocks. -/
noncomputable def propagation (T : lp E p →L[𝕜] lp E p) : ℝ≥0∞ :=
  ⨆ x : X, ⨆ y : X, ⨆ _ : ∃ v : E x, T (lp.single p x v) y ≠ 0, edist x y

variable {T : lp E p →L[𝕜] lp E p}

open Classical in
/-- A propagation bound amounts to vanishing of the blocks beyond the bound. -/
theorem propagation_le_iff : T.propagation ≤ r ↔
    ∀ (x y : X) (v : E x), r < edist x y → T (lp.single p x v) y = 0 := by
  simp only [propagation, iSup_le_iff]
  constructor
  · intro h x y v hxy
    by_contra hv
    exact hxy.not_ge (h x y ⟨v, hv⟩)
  · rintro h x y ⟨v, hv⟩
    exact le_of_not_gt fun hxy => hv (h x y v hxy)

open Classical in
/-- Each nonzero block witnesses a lower bound on propagation. -/
theorem edist_le_propagation {x y : X} {v : E x} (hv : T (lp.single p x v) y ≠ 0) :
    edist x y ≤ T.propagation :=
  le_of_not_gt fun h => hv (propagation_le_iff.mp le_rfl x y v h)

open Classical in
/-- Blocks at distances strictly greater than the propagation vanish. -/
theorem apply_single_eq_zero_of_propagation_lt {x y : X} (v : E x)
    (h : T.propagation < edist x y) : T (lp.single p x v) y = 0 :=
  propagation_le_iff.mp le_rfl x y v h

omit [EDist X] in
private theorem evalCLM_apply_lp (y : X) (f : lp E p) : lp.evalCLM 𝕜 E p y f = f y :=
  rfl

/-- At finite exponent a propagation bound is equivalent to the support condition that
the output vanishes at each point where the input vanishes on the corresponding closed ball. -/
theorem propagation_le_iff_forall_eq_zero (hp : p ≠ ⊤) : T.propagation ≤ r ↔
    ∀ (f : lp E p) (y : X), (∀ x, edist x y ≤ r → f x = 0) → T f y = 0 := by
  classical
  constructor
  · intro h f y hf
    have hs := (lp.hasSum_single hp f).mapL ((lp.evalCLM 𝕜 E p y).comp T)
    simp only [comp_apply, evalCLM_apply_lp] at hs
    refine hs.unique ?_
    convert! (hasSum_zero : HasSum (fun _ : X => (0 : E y)) 0) using 1
    funext x
    rcases le_or_gt (edist x y) r with hx | hx
    · simp [hf x hx]
    · exact propagation_le_iff.mp h x y _ hx
  · intro h
    refine propagation_le_iff.mpr fun x y v hxy => h _ _ ?_
    intro z hz
    exact lp.single_apply_ne _ _ _ fun he => hxy.not_ge (he ▸ hz)

/-- The propagation of a sum is bounded by the larger of the two propagations. -/
theorem propagation_add_le (T S : lp E p →L[𝕜] lp E p) :
    (T + S).propagation ≤ max T.propagation S.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  obtain ⟨ht, hs⟩ := max_lt_iff.mp h
  simp [T.apply_single_eq_zero_of_propagation_lt v ht,
    S.apply_single_eq_zero_of_propagation_lt v hs]

/-- Scalar multiplication does not enlarge propagation. -/
theorem propagation_smul_le (c : 𝕜) (T : lp E p →L[𝕜] lp E p) :
    (c • T).propagation ≤ T.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  simp [T.apply_single_eq_zero_of_propagation_lt v h]

/-- Nonzero scalar multiplication preserves propagation. -/
theorem propagation_smul {c : 𝕜} (hc : c ≠ 0) (T : lp E p →L[𝕜] lp E p) :
    (c • T).propagation = T.propagation := by
  refine le_antisymm (propagation_smul_le c T) ?_
  simpa only [inv_smul_smul₀ hc] using propagation_smul_le c⁻¹ (c • T)

/-- Negating an operator preserves propagation. -/
@[simp]
theorem propagation_neg (T : lp E p →L[𝕜] lp E p) : (-T).propagation = T.propagation := by
  simpa using propagation_smul (neg_ne_zero.mpr (one_ne_zero : (1 : 𝕜) ≠ 0)) T

/-- A difference has propagation at most the larger propagation of its terms. -/
theorem propagation_sub_le (T S : lp E p →L[𝕜] lp E p) :
    (T - S).propagation ≤ max T.propagation S.propagation := by
  simpa only [sub_eq_add_neg, propagation_neg] using propagation_add_le T (-S)

@[simp]
theorem propagation_zero : propagation (0 : lp E p →L[𝕜] lp E p) = 0 :=
  le_bot_iff.mp (propagation_le_iff.mpr fun _ _ _ _ => by simp)

end Distance

variable [PseudoEMetricSpace X]

/-- The propagation of a product at finite exponent is at most the sum of the propagations. -/
theorem propagation_mul_le (hp : p ≠ ⊤) (T S : lp E p →L[𝕜] lp E p) :
    (T * S).propagation ≤ T.propagation + S.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  refine (propagation_le_iff_forall_eq_zero hp).mp (le_refl T.propagation) _ y fun z hz => ?_
  apply S.apply_single_eq_zero_of_propagation_lt
  exact lt_of_not_ge fun hx => h.not_ge ((edist_triangle x z y).trans
    ((add_le_add hx hz).trans_eq (add_comm _ _)))

@[simp]
theorem propagation_one : propagation (1 : lp E p →L[𝕜] lp E p) = 0 := by
  classical
  refine le_bot_iff.mp (propagation_le_iff.mpr fun x y v h => ?_)
  exact lp.single_apply_ne _ _ _ fun he => by simp [he] at h

end Normed

section Hilbert

variable [PseudoEMetricSpace X] [RCLike 𝕜] [∀ x, InnerProductSpace 𝕜 (E x)]
  [∀ x, CompleteSpace (E x)]

private theorem propagation_adjoint_le (T : lp E 2 →L[𝕜] lp E 2) :
    (adjoint T).propagation ≤ T.propagation := by
  classical
  refine propagation_le_iff.mpr fun x y v h => ?_
  apply ext_inner_left 𝕜
  intro w
  rw [← lp.inner_single_left (𝕜 := 𝕜) (G := E) y w,
    adjoint_inner_right, lp.inner_single_right (𝕜 := 𝕜),
    T.apply_single_eq_zero_of_propagation_lt w (by rwa [edist_comm]),
    inner_zero_right, inner_zero_left]

/-- Taking the Hilbert space adjoint preserves propagation. -/
@[simp]
theorem propagation_adjoint (T : lp E 2 →L[𝕜] lp E 2) :
    (adjoint T).propagation = T.propagation := by
  refine le_antisymm (propagation_adjoint_le T) ?_
  simpa using propagation_adjoint_le (adjoint T)

/-- The star operation on Hilbert sum endomorphisms preserves propagation. -/
@[simp]
theorem propagation_star (T : lp E 2 →L[𝕜] lp E 2) : (star T).propagation = T.propagation := by
  rw [star_eq_adjoint, propagation_adjoint]

variable (𝕜 E) in
/-- The star-subalgebra of operators of finite propagation on a Hilbert sum. -/
def finitePropagationStarSubalgebra : StarSubalgebra 𝕜 (lp E 2 →L[𝕜] lp E 2) where
  carrier := {T | T.propagation < ⊤}
  add_mem' {T S} hT hS := (propagation_add_le T S).trans_lt (max_lt hT hS)
  mul_mem' {T S} hT hS :=
    (propagation_mul_le (by norm_num) T S).trans_lt (ENNReal.add_lt_top.mpr ⟨hT, hS⟩)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (propagation_smul_le c _).trans_lt (by simp)
  star_mem' {T} hT := by
    simpa only [Set.mem_ofPred_eq, propagation_star] using hT

@[simp]
theorem mem_finitePropagationStarSubalgebra (T : lp E 2 →L[𝕜] lp E 2) :
    T ∈ finitePropagationStarSubalgebra 𝕜 E ↔ T.propagation < ⊤ :=
  Iff.rfl

end Hilbert

end ContinuousLinearMap
