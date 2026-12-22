/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Derivatives of positive semidefinite quadratic forms at a null direction

At a null vector of a positive semidefinite matrix, the derivative of the quadratic
form is independent of the first derivative of the vector. At a local contact with
the boundary of the positive semidefinite cone, second derivatives along affine
vector variations satisfy a nonnegativity inequality.

## References

* B. Chow et al., *The Ricci Flow: Techniques and Applications, Part II*, §15.4.5.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Filter
open scoped Topology

namespace Matrix

variable {I : Type*} [Fintype I]

/-- At a null direction, varying the argument of a positive semidefinite quadratic form
contributes zero to its first derivative, including a derivative within a set. -/
theorem PosSemidef.hasDerivWithinAt_dotProduct_mulVec_self_of_eq_zero
    {A : ℝ → Matrix I I ℝ} {A' : Matrix I I ℝ}
    {z : ℝ → I → ℝ} {z' : I → ℝ} {s : Set ℝ} {t : ℝ}
    (hpos : (A t).PosSemidef) (hnull : z t ⬝ᵥ (A t *ᵥ z t) = 0)
    (hA : ∀ i j, HasDerivWithinAt (fun r ↦ A r i j) (A' i j) s t)
    (hz : ∀ i, HasDerivWithinAt (fun r ↦ z r i) (z' i) s t) :
    HasDerivWithinAt (fun r ↦ z r ⬝ᵥ (A r *ᵥ z r))
      (z t ⬝ᵥ (A' *ᵥ z t)) s t := by
  have hzero : A t *ᵥ z t = 0 :=
    hpos.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hnull)
  have hleft : z t ᵥ* A t = 0 := by
    simpa only [star_trivial] using hpos.star_vecMul_eq_zero_of_dotProduct_mulVec_eq_zero
      (z := z t) (by simpa only [star_trivial] using hnull)
  simpa only [hzero, dotProduct_zero, dotProduct_mulVec, hleft, zero_dotProduct,
    zero_add, add_zero] using
    hasDerivWithinAt_dotProduct_mulVec_self_of_entries hA (hasDerivWithinAt_pi.2 hz)

/-- At a null direction, an arbitrary affine variation of the argument of a locally
positive semidefinite matrix curve has nonnegative second derivative. -/
theorem dotProduct_mulVec_second_deriv_nonneg_of_posSemidef
    {A A' : ℝ → Matrix I I ℝ} {A'' : Matrix I I ℝ} {t : ℝ}
    (hA : ∀ᶠ r in 𝓝 t, ∀ i j, HasDerivAt (fun s ↦ A s i j) (A' r i j) r)
    (hA' : ∀ i j, HasDerivAt (fun r ↦ A' r i j) (A'' i j) t)
    (hpos : ∀ᶠ r in 𝓝 t, (A r).PosSemidef)
    (u v : I → ℝ) (hnull : u ⬝ᵥ (A t *ᵥ u) = 0) :
    0 ≤ u ⬝ᵥ (A'' *ᵥ u) +
      2 * (v ⬝ᵥ (A' t *ᵥ u) + u ⬝ᵥ (A' t *ᵥ v)) +
      2 * (v ⬝ᵥ (A t *ᵥ v)) := by
  let z : ℝ → I → ℝ := fun r ↦ u + (r - t) • v
  have hz (r : ℝ) : HasDerivAt z v r := by
    simpa only [z, id_eq, one_smul] using
      (((hasDerivAt_id r).sub_const t).smul_const v).const_add u
  have hzt : z t = u := by simp [z]
  let f (r : ℝ) := z r ⬝ᵥ (A r *ᵥ z r)
  let f' (r : ℝ) := v ⬝ᵥ (A r *ᵥ z r) + z r ⬝ᵥ (A' r *ᵥ z r) + z r ⬝ᵥ (A r *ᵥ v)
  have hf : ∀ᶠ r in 𝓝 t, HasDerivAt f (f' r) r := by
    filter_upwards [hA] with r hr
    exact hasDerivAt_dotProduct_mulVec_self_of_entries hr (hz r)
  have hv := hasDerivAt_const t v
  have hdd := ((hv.dotProduct (hasDerivAt_mulVec_of_entries hA.self_of_nhds (hz t))).add
      (hasDerivAt_dotProduct_mulVec_self_of_entries hA' (hz t))).add
    ((hz t).dotProduct (hasDerivAt_mulVec_of_entries hA.self_of_nhds hv))
  have hmin : IsLocalMin f t := by
    filter_upwards [hpos] with r hr
    simpa only [f, hzt, hnull, star_trivial] using hr.dotProduct_mulVec_nonneg (z r)
  have hnonneg := TauCeti.deriv_deriv_nonneg_of_isLocalMin hf.self_of_nhds.continuousAt hmin
  have hfirst : deriv f =ᶠ[𝓝 t] f' := hf.mono fun _ h ↦ h.deriv
  rw [hfirst.deriv_eq] at hnonneg
  have hd := hdd.deriv
  -- Fold the sum of the three product-rule functions into `f'` for the derivative rewrite.
  change deriv f' t = _ at hd
  rw [hd] at hnonneg
  simp only [hzt, dotProduct_add, mulVec_zero, add_zero, zero_add, zero_dotProduct] at hnonneg
  linarith only [hnonneg]

end Matrix
