/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.CriticalValuePreimage
import Mathlib.Tactic.ComputeDegree
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Example: the critical values of `z ↦ z² (z - 1)` have noncritical preimages

The factorization of a closed pseudoholomorphic curve `u` through a simple curve is built off the
finite set `B = u⁻¹(u(Crit u))` (`TauCeti.criticalValuePreimage`), and not off the critical set
`Crit u` alone. The two sets differ already for the extension `u` of the polynomial
`p = X² (X - 1)` to the Riemann sphere, and for its composition `ι ∘ u` with an embedded line `ι`,
for instance a line in `ℂℙ²`.

* `p' = 3 X² - 2 X = X (3 X - 2)` has the roots `0` and `2 / 3`, and `p` has degree `3`, so the
  critical points of `u` are `∞`, `0` and `2 / 3`
  (`TauCeti.Examples.CriticalValuePreimage.setOf_mfderiv_cubicSphere_eq_zero`).
* The critical values are `∞`, `p(0) = 0` and `p(2 / 3) = -4 / 27`. Their preimages are `∞`,
  the roots `0, 1` of `p` and the roots `2 / 3, -1 / 3` of
  `p + 4 / 27 = (X - 2 / 3)² (X + 1 / 3)`, so
  `B = {∞, 0, 1, 2 / 3, -1 / 3}`
  (`TauCeti.Examples.CriticalValuePreimage.criticalValuePreimage_cubicSphere`).
* So `1` and `-1 / 3` lie in `B` without being critical: each is the noncritical partner of a
  critical point with the same value
  (`TauCeti.Examples.CriticalValuePreimage.one_mem_criticalValuePreimage_cubicSphere`,
  `TauCeti.Examples.CriticalValuePreimage.mfderiv_cubicSphere_one_ne_zero`). Near `1` the map is
  a local biholomorphism, but its branch there meets the branch at `0`, where `u` is not
  immersed.
* Composing with an embedded line `ι` changes neither set
  (`TauCeti.Examples.CriticalValuePreimage.criticalValuePreimage_comp_cubicSphere`,
  `TauCeti.Examples.CriticalValuePreimage.mfderiv_comp_cubicSphere_one_ne_zero`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., American
  Mathematical Society Colloquium Publications 52, 2012, Proposition 2.5.1 and its proof.
-/

public section

open Function OnePoint Polynomial Set

open scoped Manifold

namespace TauCeti.Examples.CriticalValuePreimage

open RiemannSurface

/-- The polynomial `X² (X - 1)`. -/
noncomputable def cubicPoly : ℂ[X] := X ^ 2 * (X - 1)

/-- The extension `z ↦ z² (z - 1)`, `∞ ↦ ∞`, of `X² (X - 1)` to the Riemann sphere. -/
noncomputable def cubicSphere : OnePoint ℂ → OnePoint ℂ :=
  OnePoint.map fun z : ℂ ↦ cubicPoly.eval z

/-- The polynomial `X² (X - 1)` has degree `3`. -/
theorem natDegree_cubicPoly : cubicPoly.natDegree = 3 := by
  unfold cubicPoly
  compute_degree!

/-- The value of `X² (X - 1)` at `z` is `z² (z - 1)`. -/
theorem eval_cubicPoly (z : ℂ) : cubicPoly.eval z = z ^ 2 * (z - 1) := by
  simp [cubicPoly]

/-- The critical points of `X² (X - 1)` are the roots `0` and `2 / 3` of its derivative. -/
theorem isRoot_derivative_cubicPoly_iff {c : ℂ} :
    cubicPoly.derivative.IsRoot c ↔ c = 0 ∨ c = 2 / 3 := by
  have h : cubicPoly.derivative.eval c = c * (3 * c - 2) := by
    simp [cubicPoly]
    ring
  rw [IsRoot.def, h, mul_eq_zero, sub_eq_zero]
  refine or_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · linear_combination h / 3
  · rw [h]
    norm_num

/-- `z ↦ z² (z - 1)` takes the critical value `0` exactly at `0` and `1`. -/
private theorem eval_cubicPoly_eq_zero_iff {z : ℂ} : cubicPoly.eval z = 0 ↔ z = 0 ∨ z = 1 := by
  rw [eval_cubicPoly, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero]

/-- `z ↦ z² (z - 1)` takes the critical value `-4 / 27` exactly at `2 / 3` and `-1 / 3`, since
`z² (z - 1) + 4 / 27 = (z - 2 / 3)² (z + 1 / 3)`. -/
private theorem eval_cubicPoly_eq_neg_iff {z : ℂ} :
    cubicPoly.eval z = -4 / 27 ↔ z = 2 / 3 ∨ z = -1 / 3 := by
  have h : cubicPoly.eval z - (-4 / 27) = (z - 2 / 3) ^ 2 * (z - (-1 / 3)) := by
    rw [eval_cubicPoly]
    ring
  rw [← sub_eq_zero, h, mul_eq_zero, pow_eq_zero_iff two_ne_zero, sub_eq_zero, sub_eq_zero]

/-- The map `z ↦ z² (z - 1)` of the Riemann sphere is differentiable as a map of real surfaces. -/
theorem mdifferentiable_cubicSphere : MDifferentiable 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubicSphere := by
  simpa only [cubicSphere, modelWithCornersSelf_restrictScalars] using
    (mdifferentiable_onePointMap_eval (natDegree_cubicPoly ▸ three_pos)).restrictScalars ℝ

/-- **The critical points of `z ↦ z² (z - 1)`** on the Riemann sphere are `∞`, `0` and
`2 / 3`. -/
theorem setOf_mfderiv_cubicSphere_eq_zero :
    {x | mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubicSphere x = 0} =
      {∞, ((0 : ℂ) : OnePoint ℂ), ((2 / 3 : ℂ) : OnePoint ℂ)} := by
  rw [cubicSphere, setOf_mfderiv_real_onePointMap_eval_eq_zero
    (by rw [natDegree_cubicPoly]; norm_num)]
  ext x
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rw [mem_insert_iff, or_iff_right (coe_ne_infty z), coe_injective.mem_set_image]
    simp only [mem_insert_iff, mem_singleton_iff, coe_eq_coe, coe_ne_infty, false_or]
    exact isRoot_derivative_cubicPoly_iff

/-- **The preimage of the critical values of `z ↦ z² (z - 1)`** on the Riemann sphere is
`{∞, 0, 1, 2 / 3, -1 / 3}`: besides the critical points `∞`, `0` and `2 / 3`, it contains the
noncritical points `1` and `-1 / 3`, with the critical values `0` and `-4 / 27`. -/
theorem criticalValuePreimage_cubicSphere :
    criticalValuePreimage 𝓘(ℝ, ℂ) cubicSphere =
      {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 / 3 : ℂ) : OnePoint ℂ),
        ((-1 / 3 : ℂ) : OnePoint ℂ)} := by
  rw [cubicSphere, criticalValuePreimage_onePointMap_eval
    (by rw [natDegree_cubicPoly]; norm_num)]
  ext x
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    have h0 : cubicPoly.eval 0 = 0 := by simp [eval_cubicPoly]
    have hval : cubicPoly.eval (2 / 3) = -4 / 27 := by
      rw [eval_cubicPoly]
      norm_num
    rw [mem_insert_iff, or_iff_right (coe_ne_infty z), coe_injective.mem_set_image]
    simp only [mem_insert_iff, mem_singleton_iff, coe_eq_coe, coe_ne_infty, false_or]
    constructor
    · rintro ⟨c, hc, hcz⟩
      rcases isRoot_derivative_cubicPoly_iff.1 hc with rfl | rfl
      · rcases eval_cubicPoly_eq_zero_iff.1 (hcz.symm.trans h0) with h | h <;> simp [h]
      · rcases eval_cubicPoly_eq_neg_iff.1 (hcz.symm.trans hval) with h | h <;> norm_num [h]
    · rintro (h | h | h | h)
      · exact ⟨0, isRoot_derivative_cubicPoly_iff.2 (.inl rfl), by rw [h]⟩
      · exact ⟨0, isRoot_derivative_cubicPoly_iff.2 (.inl rfl),
          by rw [h0, eval_cubicPoly_eq_zero_iff.2 (.inr h)]⟩
      · exact ⟨2 / 3, isRoot_derivative_cubicPoly_iff.2 (.inr rfl), by rw [h]⟩
      · exact ⟨2 / 3, isRoot_derivative_cubicPoly_iff.2 (.inr rfl),
          by rw [hval, eval_cubicPoly_eq_neg_iff.2 (.inr h)]⟩

/-- **A noncritical point of `B`.** The point `1` lies in the preimage of the critical values of
`z ↦ z² (z - 1)`: it has the critical value `0`, the value at the critical point `0`. -/
theorem one_mem_criticalValuePreimage_cubicSphere :
    ((1 : ℂ) : OnePoint ℂ) ∈ criticalValuePreimage 𝓘(ℝ, ℂ) cubicSphere := by
  rw [criticalValuePreimage_cubicSphere]
  simp

/-- The point `1` is not a critical point of `z ↦ z² (z - 1)`. -/
theorem mfderiv_cubicSphere_one_ne_zero :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubicSphere ((1 : ℂ) : OnePoint ℂ) ≠ 0 := by
  intro h
  have h1 : ((1 : ℂ) : OnePoint ℂ) ∈ {x | mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) cubicSphere x = 0} := h
  rw [setOf_mfderiv_cubicSphere_eq_zero] at h1
  norm_num at h1

/-! ### Composition with an embedded line -/

variable {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] {ι : OnePoint ℂ → N}

/-- **`z ↦ z² (z - 1)` composed with a line.** For an injective map `ι` of the Riemann sphere with
injective differential, such as a line in `ℂℙ²`, the preimage of the critical values of
`ι ∘ u`, for `u` the map `z ↦ z² (z - 1)`, is still `{∞, 0, 1, 2 / 3, -1 / 3}`. -/
theorem criticalValuePreimage_comp_cubicSphere (hι : Injective ι)
    (hι' : ∀ y, Injective (mfderiv 𝓘(ℝ, ℂ) I ι y)) :
    criticalValuePreimage I (ι ∘ cubicSphere) =
      {∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 / 3 : ℂ) : OnePoint ℂ),
        ((-1 / 3 : ℂ) : OnePoint ℂ)} := by
  -- A differential injective on `ℂ` is nonzero, so `ι` is differentiable.
  have hιd (y : OnePoint ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) I ι y :=
    not_not.1 fun h ↦ mfderiv_ne_zero_of_injective (hι' y) (mfderiv_zero_of_not_mdifferentiableAt h)
  rw [criticalValuePreimage_comp hι.injOn (fun _ ↦ hιd _) (fun _ ↦ hι' _)
    mdifferentiable_cubicSphere, criticalValuePreimage_cubicSphere]

/-- For an immersion `ι` of the Riemann sphere, the point `1` is not a critical point of `ι ∘ u`,
for `u` the map `z ↦ z² (z - 1)`, although it lies in the preimage of its critical values. -/
theorem mfderiv_comp_cubicSphere_one_ne_zero (hι' : ∀ y, Injective (mfderiv 𝓘(ℝ, ℂ) I ι y)) :
    mfderiv 𝓘(ℝ, ℂ) I (ι ∘ cubicSphere) ((1 : ℂ) : OnePoint ℂ) ≠ 0 := by
  -- A differential injective on `ℂ` is nonzero, so `ι` is differentiable.
  have hιd : MDifferentiableAt 𝓘(ℝ, ℂ) I ι (cubicSphere ((1 : ℂ) : OnePoint ℂ)) :=
    not_not.1 fun h ↦ mfderiv_ne_zero_of_injective (hι' _) (mfderiv_zero_of_not_mdifferentiableAt h)
  rw [mfderiv_comp _ hιd (mdifferentiable_cubicSphere _)]
  refine fun h ↦ mfderiv_cubicSphere_one_ne_zero (ContinuousLinearMap.ext fun v ↦ hι' _ ?_)
  simpa using congr($h v)

end TauCeti.Examples.CriticalValuePreimage
