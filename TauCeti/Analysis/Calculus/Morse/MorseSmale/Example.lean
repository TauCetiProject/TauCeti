/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Manifold
import TauCeti.Analysis.Calculus.Morse.MorseSmale.Fredholm
import TauCeti.Analysis.Calculus.Morse.SumAddProd

/-!
# A Morse–Smale function on the plane

The function `f(x, y) = cos x + y² / 2` on `ℝ²` has globally Lipschitz gradient
`∇f(x, y) = (-sin x, y)`. Its critical points are the points `(kπ, 0)`, `k ∈ ℤ`, all nondegenerate:
saddles of Morse index `1` for even `k` and minima of Morse index `0` for odd `k`. Its
negative-gradient flow is Morse–Smale. By `TauCeti.IsMorseSmale.of_forall_ne_of_morseIndex_ne`,
only trajectories between distinct critical points neither of which is a minimum need to be
examined; such points are saddles, all of value `1`, and there are no such trajectories, since a
trajectory between distinct critical points lowers the value.

For a saddle `p` and a minimum `q` (for instance `(0, 0)` and `(π, 0)`), the set of points on
trajectories from `p` to `q` is a manifold of dimension `1`, and its level slices are manifolds of
dimension `0`.

## Main results

* `TauCeti.lipschitzWith_gradient_cosAddHalfSq`: the gradient is `1`-Lipschitz.
* `TauCeti.fderiv_cosAddHalfSq_eq_zero_iff`, `TauCeti.isNondegenerateCriticalPoint_cosAddHalfSq`,
  `TauCeti.hasNondegenerateCriticalPointsOn_cosAddHalfSq`,
  `TauCeti.morseIndex_cosAddHalfSq_of_cos_eq_one`,
  `TauCeti.morseIndex_cosAddHalfSq_of_cos_eq_neg_one`: the critical points, their nondegeneracy
  and their Morse indices.
* `TauCeti.isMorseSmale_cosAddHalfSq`: the negative-gradient flow of `cosAddHalfSq` is
  Morse–Smale.
* `TauCeti.exists_isManifold_cosAddHalfSq_saddle_min` and
  `TauCeti.exists_isManifold_cosAddHalfSq_saddle_min_level`: the dimension formulas for a saddle
  and a minimum.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014.
-/

public section

open Set Filter Topology InnerProductSpace
open scoped Gradient NNReal RealInnerProductSpace Manifold

namespace TauCeti

/-- The function `cos x + y² / 2` on the Euclidean plane. -/
noncomputable def cosAddHalfSq (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (z 0) + z 1 ^ 2 / 2

@[simp]
theorem cosAddHalfSq_apply (z : EuclideanSpace ℝ (Fin 2)) :
    cosAddHalfSq z = Real.cos (z 0) + z 1 ^ 2 / 2 :=
  (rfl)

/-- The function `cos x + y² / 2` is smooth: it is `C^n` for every differentiability order `n`. -/
theorem contDiff_cosAddHalfSq {n : WithTop ℕ∞} : ContDiff ℝ n cosAddHalfSq :=
  (Real.contDiff_cos.comp (EuclideanSpace.proj (0 : Fin 2)).contDiff).add
    (((EuclideanSpace.proj (1 : Fin 2)).contDiff.pow 2).div_const 2)

/-- The function `cos x + y² / 2` is `A x + B y + C x * D y` for `A = cos`, `B y = y² / 2` and
`C = D = 0`. -/
private theorem cosAddHalfSq_eq_sumAddProd :
    cosAddHalfSq = sumAddProd Real.cos (fun y ↦ y ^ 2 / 2) (fun _ ↦ 0) fun _ ↦ 0 := by
  funext z
  simp

private theorem contDiff_half_sq {n : WithTop ℕ∞} : ContDiff ℝ n fun y : ℝ ↦ y ^ 2 / 2 :=
  (contDiff_id.pow 2).div_const 2

private theorem deriv_half_sq : deriv (fun y : ℝ ↦ y ^ 2 / 2) = fun y ↦ y :=
  funext fun y ↦ (((hasDerivAt_id y).pow 2).div_const 2).deriv.trans (by simp)

private theorem deriv_deriv_half_sq : deriv (deriv fun y : ℝ ↦ y ^ 2 / 2) = fun _ ↦ 1 := by
  rw [deriv_half_sq]
  exact deriv_id'

/-- The first coordinate of the gradient is `-sin x`. -/
@[simp]
theorem gradient_cosAddHalfSq_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ cosAddHalfSq z 0 = -Real.sin (z 0) := by
  rw [cosAddHalfSq_eq_sumAddProd, gradient_sumAddProd_apply_zero Real.differentiable_cos
    (by fun_prop) (by fun_prop) (by fun_prop)]
  simp

/-- The second coordinate of the gradient is `y`. -/
@[simp]
theorem gradient_cosAddHalfSq_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    ∇ cosAddHalfSq z 1 = z 1 := by
  rw [cosAddHalfSq_eq_sumAddProd, gradient_sumAddProd_apply_one Real.differentiable_cos
    (by fun_prop) (by fun_prop) (by fun_prop), deriv_half_sq]
  simp

/-- **The gradient is `1`-Lipschitz.** -/
theorem lipschitzWith_gradient_cosAddHalfSq : LipschitzWith 1 (∇ cosAddHalfSq) := by
  rw [cosAddHalfSq_eq_sumAddProd]
  simpa using lipschitzWith_gradient_sumAddProd (Ma := 1) (Mb := 0) (Md := 1) Real.contDiff_cos
    contDiff_half_sq contDiff_const contDiff_const
    (fun x _ ↦ by simpa using Real.abs_cos_le_one x) (fun _ _ ↦ by simp)
    (fun _ _ ↦ by simp [deriv_deriv_half_sq])

/-- The value of the Hessian quadratic form: `-cos x · u₀² + u₁²`. -/
theorem hessianQuadraticForm_cosAddHalfSq (z u : EuclideanSpace ℝ (Fin 2)) :
    hessianQuadraticForm cosAddHalfSq z u = -Real.cos (z 0) * u 0 ^ 2 + u 1 ^ 2 := by
  rw [cosAddHalfSq_eq_sumAddProd, hessianQuadraticForm_sumAddProd Real.contDiff_cos
    contDiff_half_sq contDiff_const contDiff_const]
  simp [deriv_deriv_half_sq]

/-- The critical points of `cos x + y² / 2` are the points with `sin x = 0` and `y = 0`. -/
@[simp]
theorem fderiv_cosAddHalfSq_eq_zero_iff {z : EuclideanSpace ℝ (Fin 2)} :
    fderiv ℝ cosAddHalfSq z = 0 ↔ Real.sin (z 0) = 0 ∧ z 1 = 0 := by
  rw [cosAddHalfSq_eq_sumAddProd, fderiv_sumAddProd_eq_zero_iff Real.differentiable_cos
    (by fun_prop) (by fun_prop) (by fun_prop), deriv_half_sq]
  simp

/-- **The critical points are nondegenerate.** -/
theorem isNondegenerateCriticalPoint_cosAddHalfSq {z : EuclideanSpace ℝ (Fin 2)}
    (hz : fderiv ℝ cosAddHalfSq z = 0) : IsNondegenerateCriticalPoint cosAddHalfSq z := by
  have hc : Real.cos (z 0) ≠ 0 := by
    rcases Real.sin_eq_zero_iff_cos_eq.1 (fderiv_cosAddHalfSq_eq_zero_iff.1 hz).1 with h | h <;>
      rw [h] <;> norm_num
  rw [cosAddHalfSq_eq_sumAddProd] at hz ⊢
  exact isNondegenerateCriticalPoint_sumAddProd Real.contDiff_cos contDiff_half_sq contDiff_const
    contDiff_const hz (by simp) (by simpa using hc)
    (by simp [deriv_deriv_half_sq])

/-- **`cos x + y² / 2` is a Morse function**: every critical point is nondegenerate. -/
theorem hasNondegenerateCriticalPointsOn_cosAddHalfSq :
    HasNondegenerateCriticalPointsOn cosAddHalfSq univ :=
  hasNondegenerateCriticalPointsOn_iff.2 fun _ _ hz ↦ isNondegenerateCriticalPoint_cosAddHalfSq hz

/-- At a critical point with `cos x = 1`, the Morse index is `1`. -/
private theorem morseIndex_cosAddHalfSq_of_isCritical_of_cos_eq_one {z : EuclideanSpace ℝ (Fin 2)}
    (hz : fderiv ℝ cosAddHalfSq z = 0) (hc : Real.cos (z 0) = 1) :
    morseIndex cosAddHalfSq z = 1 := by
  rw [cosAddHalfSq_eq_sumAddProd] at hz ⊢
  exact morseIndex_sumAddProd_eq_one Real.contDiff_cos contDiff_half_sq contDiff_const
    contDiff_const hz (by simp) (by simp [deriv_deriv_half_sq, hc])

/-- The Morse index of `cos x + y² / 2` at a point depends only on `cos` of its first coordinate,
because so does the Hessian quadratic form; criticality in the second coordinate plays no role. -/
private theorem morseIndex_cosAddHalfSq_congr {z w : EuclideanSpace ℝ (Fin 2)}
    (h : Real.cos (z 0) = Real.cos (w 0)) :
    morseIndex cosAddHalfSq z = morseIndex cosAddHalfSq w := by
  rw [morseIndex_def, morseIndex_def]
  congr 1
  exact QuadraticMap.ext fun u ↦ by
    rw [hessianQuadraticForm_cosAddHalfSq, hessianQuadraticForm_cosAddHalfSq, h]

/-- The projection `(z 0, 0)` of `z` to the `x`-axis; it is critical when `sin (z 0) = 0`. -/
private noncomputable abbrev onAxis (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (z 0)

private theorem fderiv_cosAddHalfSq_onAxis {z : EuclideanSpace ℝ (Fin 2)}
    (h : Real.cos (z 0) = 1) : fderiv ℝ cosAddHalfSq (onAxis z) = 0 := by
  refine fderiv_cosAddHalfSq_eq_zero_iff.2 ⟨?_, by simp⟩
  simpa using Real.sin_eq_zero_iff_cos_eq.2 (Or.inl h)

/-- At a point with `cos x = -1`, a minimum when it is critical, the Morse index is `0`. -/
theorem morseIndex_cosAddHalfSq_of_cos_eq_neg_one {z : EuclideanSpace ℝ (Fin 2)}
    (hc : Real.cos (z 0) = -1) : morseIndex cosAddHalfSq z = 0 := by
  rw [cosAddHalfSq_eq_sumAddProd]
  exact morseIndex_sumAddProd_eq_zero Real.contDiff_cos contDiff_half_sq contDiff_const
    contDiff_const (by simp) (by simp [hc]) (by simp [deriv_deriv_half_sq])

/-- At a point with `cos x = 1`, a saddle when it is critical, the Morse index is `1`. -/
theorem morseIndex_cosAddHalfSq_of_cos_eq_one {z : EuclideanSpace ℝ (Fin 2)}
    (hc : Real.cos (z 0) = 1) : morseIndex cosAddHalfSq z = 1 := by
  have hw : Real.cos (onAxis z 0) = 1 := by simpa using hc
  rw [morseIndex_cosAddHalfSq_congr (w := onAxis z) (by rw [hc, hw]),
    morseIndex_cosAddHalfSq_of_isCritical_of_cos_eq_one
      (fderiv_cosAddHalfSq_onAxis hc) hw]

/-- The negative-gradient flow of `cos x + y² / 2`. -/
local notation "Φ" => negativeGradientFlow cosAddHalfSq lipschitzWith_gradient_cosAddHalfSq

/-- **`cos x + y² / 2` is Morse–Smale.** For all critical points `p` and `q`, the unstable set of
`p` and the stable set of `q` of its negative-gradient flow are transverse at every common
point. -/
theorem isMorseSmale_cosAddHalfSq :
    IsMorseSmale cosAddHalfSq lipschitzWith_gradient_cosAddHalfSq := by
  refine .of_forall_ne_of_morseIndex_ne contDiff_cosAddHalfSq
    fun p q y hp hq hpq hp0 _ hq0 _ hy ↦ absurd ?_ (lt_irrefl (1 : ℝ))
  -- A critical point which is not a minimum is a saddle, of value `1`; but a trajectory between
  -- distinct critical points lowers the value.
  have hsaddle {z : EuclideanSpace ℝ (Fin 2)} (hz : IsNondegenerateCriticalPoint cosAddHalfSq z)
      (h0 : morseIndex cosAddHalfSq z ≠ 0) : cosAddHalfSq z = 1 := by
    have hzc := fderiv_cosAddHalfSq_eq_zero_iff.1 hz.fderiv_eq_zero
    rcases Real.sin_eq_zero_iff_cos_eq.1 hzc.1 with hc | hc
    · simp [hc, hzc.2]
    · exact absurd (morseIndex_cosAddHalfSq_of_cos_eq_neg_one hc) h0
  have hfs : ContDiff ℝ 1 cosAddHalfSq := contDiff_cosAddHalfSq
  have hlt := (isNegativeGradient_negativeGradientFlow _
    lipschitzWith_gradient_cosAddHalfSq).value_lt_of_mem_unstableSet_inter_stableSet
    (fun _ ↦ hfs.differentiable one_ne_zero _) hfs.continuous.continuousAt
    hfs.continuous.continuousAt hpq hy
  rwa [hsaddle hp hp0, hsaddle hq hq0] at hlt

variable {p q : EuclideanSpace ℝ (Fin 2)}

/-- **The connecting locus from a saddle to a minimum is a manifold of dimension `1`.** For a
saddle `p` (`cos (p 0) = 1`) and a minimum `q` (`cos (q 0) = -1`), the set
`W^u(p) ∩ W^s(q)` of points on trajectories from `p` to `q` is a `C¹` manifold of dimension
`1 = morseIndex p - morseIndex q`, modelled on any one-dimensional subspace, with `C¹` inclusion
into the plane; for example `p = (0, 0)` and `q = (π, 0)`. -/
theorem exists_isManifold_cosAddHalfSq_saddle_min (hp : fderiv ℝ cosAddHalfSq p = 0)
    (hpc : Real.cos (p 0) = 1) (hq : fderiv ℝ cosAddHalfSq q = 0) (hqc : Real.cos (q 0) = -1)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L = 1) :
    ∃ C : ChartedSpace L ↥(Flow.unstableSet Φ p ∩ Flow.stableSet Φ q), letI := C
      IsManifold 𝓘(ℝ, L) 1 ↥(Flow.unstableSet Φ p ∩ Flow.stableSet Φ q) ∧
      ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
        (Subtype.val : ↥(Flow.unstableSet Φ p ∩ Flow.stableSet Φ q) →
          EuclideanSpace ℝ (Fin 2)) := by
  refine isMorseSmale_cosAddHalfSq.exists_isManifold_unstableSet_inter_stableSet
    le_rfl contDiff_cosAddHalfSq (isNondegenerateCriticalPoint_cosAddHalfSq hp)
    (isNondegenerateCriticalPoint_cosAddHalfSq hq) ?_
  rw [hL, morseIndex_cosAddHalfSq_of_cos_eq_one hpc,
    morseIndex_cosAddHalfSq_of_cos_eq_neg_one hqc]

/-- **Level slices of the connecting locus from a saddle to a minimum are manifolds of dimension
`0`.** For a saddle `p` and a minimum `q`, each level slice `W^u(p) ∩ W^s(q) ∩ {f = c}` is a
`C¹` manifold of dimension `0`, modelled on any subspace of dimension `0`, and its inclusion into
the plane is `C¹`. -/
theorem exists_isManifold_cosAddHalfSq_saddle_min_level (hp : fderiv ℝ cosAddHalfSq p = 0)
    (hpc : Real.cos (p 0) = 1) (hq : fderiv ℝ cosAddHalfSq q = 0) (hqc : Real.cos (q 0) = -1)
    {L : Submodule ℝ (EuclideanSpace ℝ (Fin 2))} (hL : Module.finrank ℝ L = 0) (c : ℝ) :
    ∃ C : ChartedSpace L ↥(Flow.unstableSet Φ p ∩ Flow.stableSet Φ q ∩
        {x | cosAddHalfSq x = c}), letI := C
      IsManifold 𝓘(ℝ, L) 1 ↥(Flow.unstableSet Φ p ∩ Flow.stableSet Φ q ∩
        {x | cosAddHalfSq x = c}) ∧
      ContMDiff 𝓘(ℝ, L) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 1
        (Subtype.val : ↥(Flow.unstableSet Φ p ∩ Flow.stableSet Φ q ∩
          {x | cosAddHalfSq x = c}) → EuclideanSpace ℝ (Fin 2)) := by
  refine isMorseSmale_cosAddHalfSq.exists_isManifold_unstableSet_inter_stableSet_level
    le_rfl contDiff_cosAddHalfSq (isNondegenerateCriticalPoint_cosAddHalfSq hp)
    (isNondegenerateCriticalPoint_cosAddHalfSq hq) ?_
  rw [hL, morseIndex_cosAddHalfSq_of_cos_eq_one hpc,
    morseIndex_cosAddHalfSq_of_cos_eq_neg_one hqc]

end TauCeti
