/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.Fredholm
public import TauCeti.Analysis.Calculus.Morse.IntervalBase.Basic
public import TauCeti.Analysis.Calculus.Morse.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-!
# The ordered-triangle base of a composition of continuations

Two continuations `f₀ ⇝ f₁ ⇝ f₂` and the direct continuation `f₀ ⇝ f₂` are compared through a
two-parameter family over the ordered triangle `0 ≤ v ≤ u ≤ 1` (`TauCeti.triangleBase`). Its base
field is `(a(u), a(v))`, the field `a(t) = C t (1 - t²)` of the interval base
(`TauCeti.intervalBasePotential`) in each coordinate: the negative gradient of the separated sum
`C h(u) + C h(v)` (`TauCeti.triangleBasePotential`) on the `L²` plane. This file describes its
dynamics on the triangle. The overview below assumes that the rate `C` is positive; each declaration
states its own hypothesis on `C`.

* **Vertices.** The zeros of the field in the triangle are its three vertices `(0, 0)`, `(1, 0)`
  and `(1, 1)`, nondegenerate critical points of Morse index `2`, `1` and `0`.
* **Flow and face invariance.** The flow acts coordinatewise by the explicit flow of the interval
  base (`TauCeti.triangleBaseFlow`). It preserves the triangle, and each of its three faces: the
  edge `v = 0` from `(0, 0)` to `(1, 0)`, the edge `u = 1` from `(1, 0)` to `(1, 1)`, and the
  diagonal `u = v` from `(0, 0)` to `(1, 1)`.
* **The interval of source-to-sink orbits.** A point of the triangle with `0 < v` and `u < 1`
  flows from the source `(0, 0)` to the sink `(1, 1)`. Since both coordinates advance at the
  same rate `C` in the time coordinate `U(t) = log t - (1 / 2) log (1 - t²)` of the interval base,
  the difference `U(u) - U(v)` (`TauCeti.triangleBaseOrbitParameter`) is constant along orbits,
  and it classifies them: two such points lie on one orbit exactly when their parameters agree,
  and the parameters fill `[0, ∞)`. The value `0` is the diagonal, the direct edge from the
  source to the sink. As the parameter tends to `∞`, the orbits converge to the broken pair of
  edges through `(1, 0)`: on a fixed level of `u` the coordinate `v` tends to `0`, and on a fixed
  level of `v` the coordinate `u` tends to `1`. So the source-to-sink orbits form a half-open
  interval `[0, ∞)`, and the broken orbit is their limit at `∞`.
* **Regularity of the linearized operators.** Along every nonconstant orbit between two vertices,
  the linearized operator `ξ ↦ ξ' + Hess(γ) ξ` from `W^{1,2}(ℝ, ℝ²)` to `L²(ℝ, ℝ²)` is onto. The
  Hessian acts coordinatewise, so the linearized equation is the direct sum of the scalar
  linearized equations of the interval base along the two coordinates, whose regularity is proved
  in `TauCeti.Analysis.Calculus.Morse.IntervalBase.Fredholm`. Along a source-to-sink orbit,
  including the diagonal, every linearized solution is square integrable, so the kernel has
  dimension two, equal to the index. On the edge `v = 0` the square-integrable solutions start in
  the tangent line `ℝ × 0`, and on the edge `u = 1` they start in `0 × ℝ`. The transverse coordinate
  sits at a vertex of the interval base, where the constant linearized operator is invertible. So
  each kernel is one dimensional, the index. At the three vertices the linearized operators are
  bijective, by `TauCeti.IsNondegenerateCriticalPoint.bijective_trajectoryOperator_hessianOperator`.
* **The normal kernel ray of the diagonal.** The orbit parameter `P` is a first integral, so the
  linearized flow preserves its derivative: along a source-to-sink trajectory, `dP_{γ s} (ξ s)` is
  the same for every time `s` and every linearized solution `ξ`. On the diagonal `dP` is a positive
  multiple of the component `ξ.fst - ξ.snd` normal to the diagonal, and it vanishes exactly on the
  tangent line `ℝ (1, 1)` of the diagonal face. So the two-dimensional kernel along the diagonal
  consists of that tangent line and two open half-planes, each preserved by the linearized flow.
  The positive one, where `ξ.snd < ξ.fst`, is where `P` increases and the vectors pointing into the
  triangle lie. It contains the velocity `(C t (1 - t²), 0)` with which the points `(Φ_σ t, t)`,
  `σ ≥ 0`, leave the diagonal point `(t, t)` and sweep out the source-to-sink orbits of parameter
  `C σ`.

## Main declarations

* `TauCeti.triangleBasePotential`, `TauCeti.gradient_triangleBasePotential`: the potential and
  its gradient.
* `TauCeti.gradient_triangleBasePotential_eq_zero_iff`: the zeros of the field in the triangle.
* `TauCeti.add_pos_of_mem_triangleBase_of_gradient_ne_zero`: away from the vertices the base speed
  `u (1 - u²) + v (1 - v²)` is positive on the triangle.
* `TauCeti.morseIndex_triangleBasePotential_toLp_zero_zero`,
  `TauCeti.morseIndex_triangleBasePotential_toLp_one_zero`,
  `TauCeti.morseIndex_triangleBasePotential_toLp_one_one`: the vertex indices `2`, `1`, `0`.
* `TauCeti.isCompact_triangleBase`: the triangle is compact.
* `TauCeti.triangleBaseFlow`, `TauCeti.isIntegralCurve_triangleBaseFlow`,
  `TauCeti.triangleBaseFlow_add`: the flow.
* `TauCeti.eq_of_isIntegralCurve_triangleBasePotential`,
  `TauCeti.eq_triangleBaseFlow_of_isIntegralCurve`: trajectories are determined by one of their
  points, and those through the square `[-1, 1]²` are flow lines.
* `TauCeti.mapsTo_triangleBaseFlow`, `TauCeti.snd_triangleBaseFlow_eq_zero_iff`,
  `TauCeti.fst_triangleBaseFlow_eq_one_iff`, `TauCeti.fst_triangleBaseFlow_eq_snd_iff`: invariance
  of the triangle and of its faces.
* `TauCeti.tendsto_triangleBaseFlow_atBot_toLp_zero_zero`,
  `TauCeti.tendsto_triangleBaseFlow_atTop_toLp_one_one` and the two limits at `(1, 0)`: the ends
  of the orbits.
* `TauCeti.triangleBaseOrbitParameter`, `TauCeti.triangleBaseOrbitParameter_triangleBaseFlow`,
  `TauCeti.exists_triangleBaseFlow_eq_iff`, `TauCeti.surjOn_triangleBaseOrbitParameter`: the
  parameter of the source-to-sink orbits.
* `TauCeti.tendsto_snd_nhds_zero_of_tendsto_triangleBaseOrbitParameter_atTop`,
  `TauCeti.tendsto_fst_nhds_one_of_tendsto_triangleBaseOrbitParameter_atTop`: convergence to the
  broken orbit.
* `TauCeti.hessianOperator_triangleBasePotential_apply`: the Hessian acts coordinatewise.
* `TauCeti.isIntegralCurve_triangleBasePotential_iff` and
  `TauCeti.mem_squareIntegrableSolutions_triangleBasePotential`: the trajectories and their
  linearized equations split into those of the interval base along the two coordinates.
* `TauCeti.squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_top`,
  `TauCeti.squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_span_toLp_one_zero`,
  `TauCeti.squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_span_toLp_zero_one`:
  the kernels of the linearized operators along the source-to-sink orbits and along the two
  edges through the corner.
* `TauCeti.surjective_trajectoryOperator_triangleBasePotential_toLp_zero_zero_toLp_one_one`,
  `TauCeti.surjective_trajectoryOperator_triangleBasePotential_toLp_zero_zero_toLp_one_zero` and
  `TauCeti.surjective_trajectoryOperator_triangleBasePotential_toLp_one_zero_toLp_one_one`: the
  linearized operators along these orbits are onto.
* `TauCeti.hasFDerivAt_triangleBaseOrbitParameter`,
  `TauCeti.fderiv_triangleBaseOrbitParameter_toLp_apply` and
  `TauCeti.ker_fderiv_triangleBaseOrbitParameter_toLp`: the derivative of the orbit parameter, and
  on the diagonal its kernel, the tangent line of the diagonal face.
* `TauCeti.eventually_add_smul_mem_triangleBase_iff`: the vectors at the open diagonal pointing
  into the triangle.
* `TauCeti.triangleBaseOrbitParameter_toLp_intervalBaseFlow`,
  `TauCeti.toLp_intervalBaseFlow_mem_triangleBase_iff`, `TauCeti.hasDerivAt_toLp_intervalBaseFlow`
  and `TauCeti.fderiv_triangleBaseOrbitParameter_toLp_apply_toLp`: the points `(Φ_σ t, t)` leaving
  the diagonal into the triangle, and their velocity along the positive normal ray.
* `TauCeti.exists_eq_intervalBaseOrbit_of_isIntegralCurve_triangleBasePotential`,
  `TauCeti.mem_Ioo_of_isIntegralCurve_triangleBasePotential` and
  `TauCeti.fst_eq_snd_of_isIntegralCurve_triangleBasePotential`: the source-to-sink trajectories are
  pairs of translates of `q`, stay in the open square, and run along the diagonal if they meet it.
* `TauCeti.fderiv_triangleBaseOrbitParameter_apply_eq_of_isIntegralCurve_triangleBasePotential`:
  the linearized flow preserves the derivative of the orbit parameter.
* `TauCeti.sign_fst_sub_snd_eq_of_isIntegralCurve_triangleBasePotential`: along the diagonal the
  normal component of every linearized solution keeps its sign.
* `TauCeti.triangleBaseOrbitCurve`, `TauCeti.triangleBaseFlow_triangleBaseOrbitCurve` and
  `TauCeti.neg_gradient_triangleBasePotential_triangleBaseOrbitCurve`: the orbit curves
  `t ↦ (Φ_σ t, t)` from the source to the sink, along which the base field is tangent and moves at
  the speed of the interval base in the parameter `t`.
* `TauCeti.eventually_forall_triangleBaseOrbitCurve_mem_of_mem_nhdsWithin_toLp_zero_zero` and
  `TauCeti.eventually_forall_triangleBaseOrbitCurve_mem_of_mem_nhdsWithin_toLp_one_one`: the orbit
  curves of the times in `[0, S]` leave the source, and those of all times `σ ≥ 0` reach the sink,
  uniformly in the time.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.2 (composition of continuation maps).
* M. Schwarz, *Morse Homology*, Progress in Mathematics **111**, Birkhäuser, 1993, Chapter 2
  (the linearized trajectory operator).
-/

public section

open Filter Set
open scoped Gradient Topology

namespace TauCeti

variable {C : ℝ}

/-! ### The potential and its critical points -/

/-- The potential `C h(u) + C h(v)` of the ordered-triangle base, with `h(t) = (t² - 1)² / 4`: the
separated sum of two copies of the interval base potential on the `L²` plane. Its negative
gradient is the field `(C u (1 - u²), C v (1 - v²))`. -/
noncomputable def triangleBasePotential (C : ℝ) : WithLp 2 (ℝ × ℝ) → ℝ :=
  separatedSum (intervalBasePotential C) (intervalBasePotential C)

theorem triangleBasePotential_apply (C : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    triangleBasePotential C z = intervalBasePotential C z.fst + intervalBasePotential C z.snd := by
  rw [triangleBasePotential, separatedSum_apply]

/-- The potential of the triangle base is smooth. -/
theorem contDiff_triangleBasePotential (C : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (triangleBasePotential C) :=
  (contDiff_intervalBasePotential C).separatedSum (contDiff_intervalBasePotential C)

/-- The gradient of the potential is `(C u (u² - 1), C v (v² - 1))`. -/
@[simp]
theorem gradient_triangleBasePotential (C : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    ∇ (triangleBasePotential C) z =
      WithLp.toLp 2 (C * z.fst * (z.fst ^ 2 - 1), C * z.snd * (z.snd ^ 2 - 1)) := by
  have hd : Differentiable ℝ (intervalBasePotential C) :=
    (contDiff_intervalBasePotential C (n := 1)).differentiable one_ne_zero
  rw [triangleBasePotential, gradient_separatedSum (hd _) (hd _), gradient_intervalBasePotential,
    gradient_intervalBasePotential]

/-- The ordered triangle `0 ≤ v ≤ u ≤ 1` in the coordinates `z = (u, v)`. -/
def triangleBase : Set (WithLp 2 (ℝ × ℝ)) :=
  {z | 0 ≤ z.snd ∧ z.snd ≤ z.fst ∧ z.fst ≤ 1}

@[simp]
theorem mem_triangleBase {z : WithLp 2 (ℝ × ℝ)} :
    z ∈ triangleBase ↔ 0 ≤ z.snd ∧ z.snd ≤ z.fst ∧ z.fst ≤ 1 :=
  Iff.rfl

/-- The triangle is compact. -/
theorem isCompact_triangleBase : IsCompact triangleBase := by
  set S := {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1}
  have hS : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_fst).inter
          (isClosed_le continuous_fst continuous_const)))
      fun p hp ↦ ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
  -- The triangle is the image of `S` under the continuous map `toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ)`.
  have himage : triangleBase = WithLp.toLp 2 '' S := by
    ext z
    refine ⟨fun hz ↦ ⟨WithLp.ofLp z, by simpa [S, mem_triangleBase] using hz, WithLp.toLp_ofLp 2 z⟩,
      ?_⟩
    rintro ⟨p, hp, rfl⟩
    simpa [S, mem_triangleBase] using hp
  rw [himage]
  exact hS.image (WithLp.prod_continuous_toLp 2 ℝ ℝ)

private theorem fst_mem_Icc_of_mem_triangleBase {z : WithLp 2 (ℝ × ℝ)} (hz : z ∈ triangleBase) :
    z.fst ∈ Icc 0 1 :=
  ⟨hz.1.trans hz.2.1, hz.2.2⟩

private theorem snd_mem_Icc_of_mem_triangleBase {z : WithLp 2 (ℝ × ℝ)} (hz : z ∈ triangleBase) :
    z.snd ∈ Icc 0 1 :=
  ⟨hz.1, hz.2.1.trans hz.2.2⟩

private theorem mul_mul_sq_sub_one_eq_zero_iff (hC : C ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    C * t * (t ^ 2 - 1) = 0 ↔ t = 0 ∨ t = 1 := by
  rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, pow_eq_one_iff_of_nonneg ht two_ne_zero]
  simp [hC]

/-- **The zeros of the field in the triangle are its vertices** `(0, 0)`, `(1, 0)` and `(1, 1)`. -/
theorem gradient_triangleBasePotential_eq_zero_iff (hC : C ≠ 0) {z : WithLp 2 (ℝ × ℝ)}
    (hz : z ∈ triangleBase) :
    ∇ (triangleBasePotential C) z = 0 ↔
      z = WithLp.toLp 2 (0, 0) ∨ z = WithLp.toLp 2 (1, 0) ∨ z = WithLp.toLp 2 (1, 1) := by
  rw [gradient_triangleBasePotential, WithLp.toLp_eq_zero, Prod.mk_eq_zero,
    mul_mul_sq_sub_one_eq_zero_iff hC (fst_mem_Icc_of_mem_triangleBase hz).1,
    mul_mul_sq_sub_one_eq_zero_iff hC hz.1]
  simp only [WithLp.ext_iff, Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd]
  have := hz.2.1
  constructor
  · rintro ⟨hu | hu, hv | hv⟩
    · exact Or.inl ⟨hu, hv⟩
    · -- `u = 0` and `v = 1` contradict `v ≤ u`.
      linarith
    · exact Or.inr (Or.inl ⟨hu, hv⟩)
    · exact Or.inr (Or.inr ⟨hu, hv⟩)
  · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩) <;> simp [hu, hv]

/-- **The base speed is positive on the triangle away from its vertices.** On the triangle, the sum
`u (1 - u²) + v (1 - v²)` of the coordinates of the field, divided by `C`, is positive away from the
zeros of the field. -/
theorem add_pos_of_mem_triangleBase_of_gradient_ne_zero {z : WithLp 2 (ℝ × ℝ)}
    (hz : z ∈ triangleBase) (hgrad : ∇ (triangleBasePotential C) z ≠ 0) :
    0 < z.fst * (1 - z.fst ^ 2) + z.snd * (1 - z.snd ^ 2) := by
  obtain ⟨hv, hvu, hu⟩ := mem_triangleBase.1 hz
  have h₁ : 0 ≤ z.fst * (1 - z.fst ^ 2) := mul_nonneg (hv.trans hvu) (by nlinarith)
  have h₂ : 0 ≤ z.snd * (1 - z.snd ^ 2) := mul_nonneg hv (by nlinarith)
  -- If the base speed vanished, so would both coordinates of the gradient.
  refine lt_of_le_of_ne (add_nonneg h₁ h₂) fun h ↦ hgrad ?_
  have e₁ : z.fst * (1 - z.fst ^ 2) = 0 := by linarith
  have e₂ : z.snd * (1 - z.snd ^ 2) = 0 := by linarith
  rw [gradient_triangleBasePotential, WithLp.toLp_eq_zero, Prod.mk_eq_zero]
  exact ⟨by linear_combination (-C) * e₁, by linear_combination (-C) * e₂⟩

/-- For `C ≠ 0` the vertex `(0, 0)`, the source when `C > 0`, is a nondegenerate critical point. -/
theorem isNondegenerateCriticalPoint_triangleBasePotential_toLp_zero_zero (hC : C ≠ 0) :
    IsNondegenerateCriticalPoint (triangleBasePotential C) (WithLp.toLp 2 (0, 0)) :=
  (isNondegenerateCriticalPoint_intervalBasePotential_zero hC).separatedSum
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC)

/-- For `C ≠ 0` the corner `(1, 0)` is a nondegenerate critical point. -/
theorem isNondegenerateCriticalPoint_triangleBasePotential_toLp_one_zero (hC : C ≠ 0) :
    IsNondegenerateCriticalPoint (triangleBasePotential C) (WithLp.toLp 2 (1, 0)) :=
  (isNondegenerateCriticalPoint_intervalBasePotential_one hC).separatedSum
    (isNondegenerateCriticalPoint_intervalBasePotential_zero hC)

/-- For `C ≠ 0` the vertex `(1, 1)`, the sink when `C > 0`, is a nondegenerate critical point. -/
theorem isNondegenerateCriticalPoint_triangleBasePotential_toLp_one_one (hC : C ≠ 0) :
    IsNondegenerateCriticalPoint (triangleBasePotential C) (WithLp.toLp 2 (1, 1)) :=
  (isNondegenerateCriticalPoint_intervalBasePotential_one hC).separatedSum
    (isNondegenerateCriticalPoint_intervalBasePotential_one hC)

private theorem morseIndex_triangleBasePotential (C : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    morseIndex (triangleBasePotential C) z =
      morseIndex (intervalBasePotential C) z.fst + morseIndex (intervalBasePotential C) z.snd :=
  morseIndex_separatedSum (contDiff_intervalBasePotential C).contDiffAt
    (contDiff_intervalBasePotential C).contDiffAt

/-- For `C > 0` the source `(0, 0)` is a local maximum: its Morse index is `2`. -/
@[simp]
theorem morseIndex_triangleBasePotential_toLp_zero_zero (hC : 0 < C) :
    morseIndex (triangleBasePotential C) (WithLp.toLp 2 (0, 0)) = 2 := by
  simp [morseIndex_triangleBasePotential, hC]

/-- For `C > 0` the corner `(1, 0)` is a saddle: its Morse index is `1`. -/
@[simp]
theorem morseIndex_triangleBasePotential_toLp_one_zero (hC : 0 < C) :
    morseIndex (triangleBasePotential C) (WithLp.toLp 2 (1, 0)) = 1 := by
  simp [morseIndex_triangleBasePotential, hC, hC.le]

/-- For nonnegative rate the Morse index at `(1, 1)` is `0`. -/
@[simp]
theorem morseIndex_triangleBasePotential_toLp_one_one (hC : 0 ≤ C) :
    morseIndex (triangleBasePotential C) (WithLp.toLp 2 (1, 1)) = 0 := by
  simp [morseIndex_triangleBasePotential, hC]

/-! ### The flow -/

/-- The flow of the triangle base field `(C u (1 - u²), C v (1 - v²))`: the flow
`TauCeti.intervalBaseFlow` of the interval base in each coordinate. It is the negative gradient
flow of `TauCeti.triangleBasePotential` on the square `[-1, 1]²`. -/
noncomputable def triangleBaseFlow (C s : ℝ) (z : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (intervalBaseFlow C s z.fst, intervalBaseFlow C s z.snd)

@[simp]
theorem fst_triangleBaseFlow (C s : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    (triangleBaseFlow C s z).fst = intervalBaseFlow C s z.fst :=
  (rfl)

@[simp]
theorem snd_triangleBaseFlow (C s : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    (triangleBaseFlow C s z).snd = intervalBaseFlow C s z.snd :=
  (rfl)

/-- At time `0` the flow is the identity. -/
@[simp]
theorem triangleBaseFlow_zero (C : ℝ) (z : WithLp 2 (ℝ × ℝ)) : triangleBaseFlow C 0 z = z := by
  simp [triangleBaseFlow, WithLp.ext_iff, Prod.ext_iff]

/-- The flow fixes the vertex `(0, 0)`. -/
@[simp]
theorem triangleBaseFlow_toLp_zero_zero (C s : ℝ) :
    triangleBaseFlow C s (WithLp.toLp 2 (0, 0)) = WithLp.toLp 2 (0, 0) := by
  simp [triangleBaseFlow]

/-- The flow fixes the corner `(1, 0)`. -/
@[simp]
theorem triangleBaseFlow_toLp_one_zero (C s : ℝ) :
    triangleBaseFlow C s (WithLp.toLp 2 (1, 0)) = WithLp.toLp 2 (1, 0) := by
  simp [triangleBaseFlow]

/-- The flow fixes the vertex `(1, 1)`. -/
@[simp]
theorem triangleBaseFlow_toLp_one_one (C s : ℝ) :
    triangleBaseFlow C s (WithLp.toLp 2 (1, 1)) = WithLp.toLp 2 (1, 1) := by
  simp [triangleBaseFlow]

/-- **The flow property** on the square `[-1, 1]²`. -/
theorem triangleBaseFlow_add (C s r : ℝ) {z : WithLp 2 (ℝ × ℝ)} (hu : z.fst ∈ Icc (-1) 1)
    (hv : z.snd ∈ Icc (-1) 1) :
    triangleBaseFlow C (s + r) z = triangleBaseFlow C s (triangleBaseFlow C r z) := by
  simp only [triangleBaseFlow, WithLp.toLp_fst, WithLp.toLp_snd, intervalBaseFlow_add C s r hu,
    intervalBaseFlow_add C s r hv]

/-- The flow lines through the square `[-1, 1]²` are negative gradient trajectories of the
potential. -/
theorem isIntegralCurve_triangleBaseFlow (C : ℝ) {z : WithLp 2 (ℝ × ℝ)} (hu : z.fst ∈ Icc (-1) 1)
    (hv : z.snd ∈ Icc (-1) 1) :
    IsIntegralCurve (fun s ↦ triangleBaseFlow C s z)
      (fun _ w ↦ -∇ (triangleBasePotential C) w) := by
  have hd : Differentiable ℝ (intervalBasePotential C) :=
    (contDiff_intervalBasePotential C (n := 1)).differentiable one_ne_zero
  unfold triangleBaseFlow triangleBasePotential
  exact (isIntegralCurve_intervalBaseFlow C hu).separatedSum (isIntegralCurve_intervalBaseFlow C hv)
    (fun _ ↦ hd _) (fun _ ↦ hd _)

/-- **Uniqueness of trajectories.** Two trajectories of the triangle base field on the plane
which agree at one time agree at all times. -/
theorem eq_of_isIntegralCurve_triangleBasePotential {γ γ' : ℝ → WithLp 2 (ℝ × ℝ)}
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hγ' : IsIntegralCurve γ' (fun _ z ↦ -∇ (triangleBasePotential C) z)) {t₀ : ℝ}
    (h : γ t₀ = γ' t₀) : γ = γ' :=
  hγ.eq_of_contDiff ((contDiff_triangleBasePotential C (n := ⊤)).gradient_right le_top).neg hγ' h

/-- **The trajectories through the square are flow lines.** A trajectory of the triangle base field
which lies in the square `[-1, 1]²` at time `s₀` is, at every time `s`, the image of that point
under the flow for time `s - s₀`. -/
theorem eq_triangleBaseFlow_of_isIntegralCurve {γ : ℝ → WithLp 2 (ℝ × ℝ)}
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z)) {s₀ : ℝ}
    (hu : (γ s₀).fst ∈ Icc (-1) 1) (hv : (γ s₀).snd ∈ Icc (-1) 1) (s : ℝ) :
    γ s = triangleBaseFlow C (s - s₀) (γ s₀) :=
  congrFun (eq_of_isIntegralCurve_triangleBasePotential hγ
    (fun s ↦ (isIntegralCurve_triangleBaseFlow C hu hv (s - s₀)).comp_sub_const s s₀)
    (t₀ := s₀) (by simp)) s

/-- **The flow preserves the triangle.** -/
theorem mapsTo_triangleBaseFlow (C s : ℝ) :
    MapsTo (triangleBaseFlow C s) triangleBase triangleBase := fun _ hz ↦
  ⟨(intervalBaseFlow_mem_Icc_zero_one C s (snd_mem_Icc_of_mem_triangleBase hz)).1,
    (strictMonoOn_intervalBaseFlow C s).monotoneOn
      (Icc_subset_Icc_left (by norm_num) (snd_mem_Icc_of_mem_triangleBase hz))
      (Icc_subset_Icc_left (by norm_num) (fst_mem_Icc_of_mem_triangleBase hz)) hz.2.1,
    (intervalBaseFlow_mem_Icc_zero_one C s (fst_mem_Icc_of_mem_triangleBase hz)).2⟩

/-- **The flow preserves the edge `v = 0`** and its complement in the triangle. -/
theorem snd_triangleBaseFlow_eq_zero_iff (C s : ℝ) {z : WithLp 2 (ℝ × ℝ)}
    (hv : z.snd ∈ Icc (-1) 1) : (triangleBaseFlow C s z).snd = 0 ↔ z.snd = 0 := by
  rw [snd_triangleBaseFlow, intervalBaseFlow_eq_zero_iff C s hv]

/-- **The flow preserves the edge `u = 1`** and its complement in the triangle. -/
theorem fst_triangleBaseFlow_eq_one_iff (C s : ℝ) {z : WithLp 2 (ℝ × ℝ)}
    (hu : z.fst ∈ Icc (-1) 1) : (triangleBaseFlow C s z).fst = 1 ↔ z.fst = 1 := by
  rw [fst_triangleBaseFlow, intervalBaseFlow_eq_one_iff C s hu]

/-- **The flow preserves the diagonal `u = v`** and its complement in the triangle. -/
theorem fst_triangleBaseFlow_eq_snd_iff (C s : ℝ) {z : WithLp 2 (ℝ × ℝ)}
    (hu : z.fst ∈ Icc (-1) 1) (hv : z.snd ∈ Icc (-1) 1) :
    (triangleBaseFlow C s z).fst = (triangleBaseFlow C s z).snd ↔ z.fst = z.snd := by
  rw [fst_triangleBaseFlow, snd_triangleBaseFlow]
  exact (strictMonoOn_intervalBaseFlow C s).injOn.eq_iff hu hv

/-! ### The ends of the orbits -/

private theorem tendsto_triangleBaseFlow {l : Filter ℝ} {z : WithLp 2 (ℝ × ℝ)} {a b : ℝ}
    (hu : Tendsto (fun s ↦ intervalBaseFlow C s z.fst) l (𝓝 a))
    (hv : Tendsto (fun s ↦ intervalBaseFlow C s z.snd) l (𝓝 b)) :
    Tendsto (fun s ↦ triangleBaseFlow C s z) l (𝓝 (WithLp.toLp 2 (a, b))) :=
  ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto (a, b)).comp (hu.prodMk_nhds hv)

/-- For `C > 0`, the flow line through a point of the open square `(-1, 1)²` starts at the
source `(0, 0)`. -/
theorem tendsto_triangleBaseFlow_atBot_toLp_zero_zero (hC : 0 < C) {z : WithLp 2 (ℝ × ℝ)}
    (hu : z.fst ∈ Ioo (-1) 1) (hv : z.snd ∈ Ioo (-1) 1) :
    Tendsto (fun s ↦ triangleBaseFlow C s z) atBot (𝓝 (WithLp.toLp 2 (0, 0))) :=
  tendsto_triangleBaseFlow (tendsto_intervalBaseFlow_atBot hC hu)
    (tendsto_intervalBaseFlow_atBot hC hv)

/-- For `C > 0`, the flow line through a point of `(0, 1]²` ends at the sink `(1, 1)`. -/
theorem tendsto_triangleBaseFlow_atTop_toLp_one_one (hC : 0 < C) {z : WithLp 2 (ℝ × ℝ)}
    (hu : z.fst ∈ Ioc 0 1) (hv : z.snd ∈ Ioc 0 1) :
    Tendsto (fun s ↦ triangleBaseFlow C s z) atTop (𝓝 (WithLp.toLp 2 (1, 1))) :=
  tendsto_triangleBaseFlow (tendsto_intervalBaseFlow_atTop hC hu)
    (tendsto_intervalBaseFlow_atTop hC hv)

/-- For `C > 0`, the flow line through a point of the edge `v = 0` with `0 < u` ends at the
corner `(1, 0)`. -/
theorem tendsto_triangleBaseFlow_atTop_toLp_one_zero (hC : 0 < C) {z : WithLp 2 (ℝ × ℝ)}
    (hu : z.fst ∈ Ioc 0 1) (hv : z.snd = 0) :
    Tendsto (fun s ↦ triangleBaseFlow C s z) atTop (𝓝 (WithLp.toLp 2 (1, 0))) :=
  tendsto_triangleBaseFlow (tendsto_intervalBaseFlow_atTop hC hu)
    (by simp [hv])

/-- For `C > 0`, the flow line through a point of the edge `u = 1` with `-1 < v < 1` starts at the
corner `(1, 0)`. -/
theorem tendsto_triangleBaseFlow_atBot_toLp_one_zero (hC : 0 < C) {z : WithLp 2 (ℝ × ℝ)}
    (hu : z.fst = 1) (hv : z.snd ∈ Ioo (-1) 1) :
    Tendsto (fun s ↦ triangleBaseFlow C s z) atBot (𝓝 (WithLp.toLp 2 (1, 0))) :=
  tendsto_triangleBaseFlow (by simp [hu]) (tendsto_intervalBaseFlow_atBot hC hv)

/-! ### The interval of source-to-sink orbits -/

/-- The parameter `U(u) - U(v)` of the orbits of the triangle base through the open square
`(0, 1)²`, where `U(t) = log t - (1 / 2) log (1 - t²)` is the time coordinate of the interval base
(`TauCeti.intervalBaseTimeCoordinate`). It is constant along the flow
(`TauCeti.triangleBaseOrbitParameter_triangleBaseFlow`) and, for `C ≠ 0`, classifies the orbits
(`TauCeti.exists_triangleBaseFlow_eq_iff`). On the part of the triangle in the open square
`(0, 1)²` it is nonnegative and vanishes exactly on the diagonal. Its values off `(0, 1)²` are
meaningless. -/
noncomputable def triangleBaseOrbitParameter (z : WithLp 2 (ℝ × ℝ)) : ℝ :=
  intervalBaseTimeCoordinate z.fst - intervalBaseTimeCoordinate z.snd

theorem triangleBaseOrbitParameter_apply (z : WithLp 2 (ℝ × ℝ)) :
    triangleBaseOrbitParameter z =
      intervalBaseTimeCoordinate z.fst - intervalBaseTimeCoordinate z.snd :=
  (rfl)

/-- **The orbit parameter is a first integral** of the flow on the open square `(0, 1)²`. -/
@[simp]
theorem triangleBaseOrbitParameter_triangleBaseFlow (C s : ℝ) {z : WithLp 2 (ℝ × ℝ)}
    (hu : z.fst ∈ Ioo 0 1) (hv : z.snd ∈ Ioo 0 1) :
    triangleBaseOrbitParameter (triangleBaseFlow C s z) = triangleBaseOrbitParameter z := by
  rw [triangleBaseOrbitParameter, fst_triangleBaseFlow, snd_triangleBaseFlow,
    intervalBaseTimeCoordinate_intervalBaseFlow C s hu,
    intervalBaseTimeCoordinate_intervalBaseFlow C s hv, triangleBaseOrbitParameter]
  ring

/-- On the open square `(0, 1)²` the orbit parameter is nonnegative exactly on the triangle
`v ≤ u`. -/
@[simp]
theorem triangleBaseOrbitParameter_nonneg_iff {z : WithLp 2 (ℝ × ℝ)} (hu : z.fst ∈ Ioo 0 1)
    (hv : z.snd ∈ Ioo 0 1) : 0 ≤ triangleBaseOrbitParameter z ↔ z.snd ≤ z.fst := by
  rw [triangleBaseOrbitParameter, sub_nonneg]
  exact strictMonoOn_intervalBaseTimeCoordinate.le_iff_le hv hu

/-- On the open square `(0, 1)²` the orbit parameter vanishes exactly on the diagonal. -/
@[simp]
theorem triangleBaseOrbitParameter_eq_zero_iff {z : WithLp 2 (ℝ × ℝ)} (hu : z.fst ∈ Ioo 0 1)
    (hv : z.snd ∈ Ioo 0 1) : triangleBaseOrbitParameter z = 0 ↔ z.fst = z.snd := by
  rw [triangleBaseOrbitParameter, sub_eq_zero]
  exact strictMonoOn_intervalBaseTimeCoordinate.injOn.eq_iff hu hv

/-- **The orbit parameter classifies the orbits.** For `C ≠ 0`, two points of the open square
`(0, 1)²` lie on the same flow line exactly when their orbit parameters agree. -/
theorem exists_triangleBaseFlow_eq_iff (hC : C ≠ 0) {z w : WithLp 2 (ℝ × ℝ)}
    (hzu : z.fst ∈ Ioo 0 1) (hzv : z.snd ∈ Ioo 0 1) (hwu : w.fst ∈ Ioo 0 1)
    (hwv : w.snd ∈ Ioo 0 1) :
    (∃ s, triangleBaseFlow C s z = w) ↔
      triangleBaseOrbitParameter z = triangleBaseOrbitParameter w := by
  refine ⟨fun ⟨s, hs⟩ ↦ hs ▸ (triangleBaseOrbitParameter_triangleBaseFlow C s hzu hzv).symm,
    fun h ↦ ?_⟩
  -- Flow for the time that moves the time coordinate of `u` to that of `w.fst`; the equal
  -- parameters then force the time coordinate of `v` to move to that of `w.snd`.
  set s := (intervalBaseTimeCoordinate w.fst - intervalBaseTimeCoordinate z.fst) / C
  have hs : C * s = intervalBaseTimeCoordinate w.fst - intervalBaseTimeCoordinate z.fst :=
    mul_div_cancel₀ _ hC
  rw [triangleBaseOrbitParameter, triangleBaseOrbitParameter] at h
  have h₁ : intervalBaseFlow C s z.fst = w.fst := by
    refine strictMonoOn_intervalBaseTimeCoordinate.injOn
      (intervalBaseFlow_mem_Ioo_zero_one C s hzu) hwu ?_
    rw [intervalBaseTimeCoordinate_intervalBaseFlow C s hzu, hs]
    ring
  have h₂ : intervalBaseFlow C s z.snd = w.snd := by
    refine strictMonoOn_intervalBaseTimeCoordinate.injOn
      (intervalBaseFlow_mem_Ioo_zero_one C s hzv) hwv ?_
    rw [intervalBaseTimeCoordinate_intervalBaseFlow C s hzv, hs]
    linarith
  refine ⟨s, ?_⟩
  simp only [WithLp.ext_iff, Prod.ext_iff, WithLp.ofLp_fst, WithLp.ofLp_snd, fst_triangleBaseFlow,
    snd_triangleBaseFlow]
  exact ⟨h₁, h₂⟩

/-- **The source-to-sink orbits of the triangle form the interval `[0, ∞)`.** Every nonnegative
value is the orbit parameter of a point of the triangle with `0 < v ≤ u < 1`. -/
theorem surjOn_triangleBaseOrbitParameter :
    SurjOn triangleBaseOrbitParameter
      {z | z.fst ∈ Ioo 0 1 ∧ z.snd ∈ Ioo 0 1 ∧ z.snd ≤ z.fst} (Ici 0) := by
  intro c hc
  obtain ⟨v, hv, hUv⟩ := bijOn_intervalBaseTimeCoordinate.surjOn (mem_univ (-c))
  obtain ⟨u, hu, hUu⟩ := bijOn_intervalBaseTimeCoordinate.surjOn (mem_univ 0)
  have hz : (WithLp.toLp 2 (u, v)).fst ∈ Ioo 0 1 ∧ (WithLp.toLp 2 (u, v)).snd ∈ Ioo 0 1 :=
    ⟨hu, hv⟩
  have hP : triangleBaseOrbitParameter (WithLp.toLp 2 (u, v)) = c := by
    rw [triangleBaseOrbitParameter, WithLp.toLp_fst, WithLp.toLp_snd, hUu, hUv, zero_sub, neg_neg]
  exact ⟨WithLp.toLp 2 (u, v), ⟨hz.1, hz.2,
    (triangleBaseOrbitParameter_nonneg_iff hz.1 hz.2).1 (hP ▸ hc)⟩, hP⟩

/-- **Orbits with parameter tending to `∞` approach the edge `v = 0`.** If points with second
coordinates in `(0, 1)` have first coordinates tending to `u₀ ∈ (0, 1)` and orbit parameters
tending to `∞`, their second coordinates tend to `0`. -/
theorem tendsto_snd_nhds_zero_of_tendsto_triangleBaseOrbitParameter_atTop {α : Type*}
    {l : Filter α} {z : α → WithLp 2 (ℝ × ℝ)} {u₀ : ℝ} (hu₀ : u₀ ∈ Ioo 0 1)
    (hz : ∀ᶠ i in l, (z i).snd ∈ Ioo 0 1)
    (hfst : Tendsto (fun i ↦ (z i).fst) l (𝓝 u₀))
    (h : Tendsto (fun i ↦ triangleBaseOrbitParameter (z i)) l atTop) :
    Tendsto (fun i ↦ (z i).snd) l (𝓝 0) := by
  refine tendsto_nhds_zero_of_tendsto_intervalBaseTimeCoordinate_atBot hz ?_
  have hU := ((hasDerivAt_intervalBaseTimeCoordinate hu₀).continuousAt.tendsto.comp hfst).add_atBot
    (tendsto_neg_atTop_atBot.comp h)
  refine hU.congr fun i ↦ ?_
  simp only [Function.comp_apply, triangleBaseOrbitParameter]
  ring

/-- **Orbits with parameter tending to `∞` approach the edge `u = 1`.** If points with first
coordinates in `(0, 1)` have second coordinates tending to `v₀ ∈ (0, 1)` and orbit parameters
tending to `∞`, their first coordinates tend to `1`. -/
theorem tendsto_fst_nhds_one_of_tendsto_triangleBaseOrbitParameter_atTop {α : Type*}
    {l : Filter α} {z : α → WithLp 2 (ℝ × ℝ)} {v₀ : ℝ} (hv₀ : v₀ ∈ Ioo 0 1)
    (hz : ∀ᶠ i in l, (z i).fst ∈ Ioo 0 1)
    (hsnd : Tendsto (fun i ↦ (z i).snd) l (𝓝 v₀))
    (h : Tendsto (fun i ↦ triangleBaseOrbitParameter (z i)) l atTop) :
    Tendsto (fun i ↦ (z i).fst) l (𝓝 1) := by
  refine tendsto_nhds_one_of_tendsto_intervalBaseTimeCoordinate_atTop hz ?_
  have hU := h.atTop_add ((hasDerivAt_intervalBaseTimeCoordinate hv₀).continuousAt.tendsto.comp
    hsnd)
  refine hU.congr fun i ↦ ?_
  simp only [Function.comp_apply, triangleBaseOrbitParameter]
  ring

/-! ### Regularity of the linearized operators -/

section Operator

open MeasureTheory TopologicalSpace TauCeti.WeakDerivStep
open scoped ENNReal

/-- The Hessian operator of the triangle potential at `(u, v)` multiplies the first coordinate by
`C (3 u² - 1)` and the second by `C (3 v² - 1)`. -/
@[simp]
theorem hessianOperator_triangleBasePotential_apply (C : ℝ) (z w : WithLp 2 (ℝ × ℝ)) :
    hessianOperator (triangleBasePotential C) z w =
      WithLp.toLp 2 (C * (3 * z.fst ^ 2 - 1) * w.fst, C * (3 * z.snd ^ 2 - 1) * w.snd) := by
  rw [triangleBasePotential, hessianOperator_separatedSum_apply
    (contDiff_intervalBasePotential C).contDiffAt (contDiff_intervalBasePotential C).contDiffAt]
  simp

variable {γ : ℝ → WithLp 2 (ℝ × ℝ)}
  {AL : Lp (WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ)) ∞
    (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))}

/-- **The linearized equation along a trajectory of the triangle base decouples** into the
linearized equations of the interval base along its two coordinates: a vector is the initial value
of a square-integrable linearized solution exactly when each coordinate is one for the
corresponding coordinate of the trajectory. -/
theorem mem_squareIntegrableSolutions_triangleBasePotential {x : WithLp 2 (ℝ × ℝ)} :
    x ∈ squareIntegrableSolutions (fun s ↦ hessianOperator (triangleBasePotential C) (γ s)) ↔
      x.fst ∈ squareIntegrableSolutions
          (fun s ↦ hessianOperator (intervalBasePotential C) (γ s).fst) ∧
        x.snd ∈ squareIntegrableSolutions
          (fun s ↦ hessianOperator (intervalBasePotential C) (γ s).snd) :=
  mem_squareIntegrableSolutions_iff_of_apply_eq_toLp fun _ _ ↦
    hessianOperator_separatedSum_apply (contDiff_intervalBasePotential C).contDiffAt
      (contDiff_intervalBasePotential C).contDiffAt _

/-- **Trajectories of the triangle base** are exactly the curves whose two coordinates are
trajectories of the interval base. -/
theorem isIntegralCurve_triangleBasePotential_iff :
    IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z) ↔
      IsIntegralCurve (fun s ↦ (γ s).fst) (fun _ t ↦ -∇ (intervalBasePotential C) t) ∧
        IsIntegralCurve (fun s ↦ (γ s).snd) (fun _ t ↦ -∇ (intervalBasePotential C) t) :=
  isIntegralCurve_separatedSum_iff
    (fun _ ↦ (contDiff_intervalBasePotential C (n := 1)).differentiable one_ne_zero _)
    (fun _ ↦ (contDiff_intervalBasePotential C (n := 1)).differentiable one_ne_zero _)

/-- A trajectory of the triangle-base potential whose first coordinate goes from `0` to `1`
has positive rate, regardless of the second coordinates of its endpoints. -/
theorem _root_.IsIntegralCurve.pos_of_tendsto_triangleBasePotential_fst
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z)) {a b : ℝ}
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, a))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, b)))) : 0 < C :=
  (isIntegralCurve_triangleBasePotential_iff.1 hγ).1.pos_of_tendsto_intervalBasePotential
    (((WithLp.continuous_fst 2 ℝ ℝ).tendsto' _ 0 rfl).comp hbot)
    (((WithLp.continuous_fst 2 ℝ ℝ).tendsto' _ 1 rfl).comp htop)

/-- A trajectory of the triangle-base potential whose second coordinate goes from `0` to `1`
has positive rate, regardless of the first coordinates of its endpoints. -/
theorem _root_.IsIntegralCurve.pos_of_tendsto_triangleBasePotential_snd
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z)) {a b : ℝ}
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (a, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (b, 1)))) : 0 < C :=
  (isIntegralCurve_triangleBasePotential_iff.1 hγ).2.pos_of_tendsto_intervalBasePotential
    (((WithLp.continuous_snd 2 ℝ ℝ).tendsto' _ 0 rfl).comp hbot)
    (((WithLp.continuous_snd 2 ℝ ℝ).tendsto' _ 1 rfl).comp htop)

/-- **Along a source-to-sink orbit every linearized solution decays.** Along a trajectory of the
triangle base from the source `(0, 0)` to the sink `(1, 1)`, including the diagonal, every solution
of the linearized equation `ξ' + Hess(γ) ξ = 0` is square integrable. So the kernel of the
linearized operator on `W^{1,2}(ℝ, ℝ²)` is two dimensional
(`TauCeti.WeakDerivStep.kerTrajectoryOperatorEquiv`). -/
theorem squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_top
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1)))) :
    squareIntegrableSolutions (fun s ↦ hessianOperator (triangleBasePotential C) (γ s)) = ⊤ := by
  obtain ⟨hu, hv⟩ := isIntegralCurve_triangleBasePotential_iff.1 hγ
  have hubot := ((WithLp.continuous_fst 2 ℝ ℝ).tendsto' _ 0 rfl).comp hbot
  have hutop := ((WithLp.continuous_fst 2 ℝ ℝ).tendsto' _ 1 rfl).comp htop
  have hvbot := ((WithLp.continuous_snd 2 ℝ ℝ).tendsto' _ 0 rfl).comp hbot
  have hvtop := ((WithLp.continuous_snd 2 ℝ ℝ).tendsto' _ 1 rfl).comp htop
  ext x
  simp only [mem_squareIntegrableSolutions_triangleBasePotential, Submodule.mem_top,
    hu.squareIntegrableSolutions_hessianOperator_eq_top (Module.finrank_self ℝ)
      (contDiff_intervalBasePotential C) hubot hutop zero_ne_one,
    hv.squareIntegrableSolutions_hessianOperator_eq_top (Module.finrank_self ℝ)
      (contDiff_intervalBasePotential C) hvbot hvtop zero_ne_one, and_self]

/-- **Along the edge `v = 0` the linearized solutions are tangent to the edge.** Along
a trajectory of the triangle base from the source `(0, 0)` to the corner `(1, 0)`, the initial
values of the square-integrable solutions of the linearized equation form the line `ℝ × 0`
tangent to the edge. -/
theorem squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_span_toLp_one_zero
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 0)))) :
    squareIntegrableSolutions (fun s ↦ hessianOperator (triangleBasePotential C) (γ s)) =
      ℝ ∙ WithLp.toLp 2 (1, 0) := by
  have hC := hγ.pos_of_tendsto_triangleBasePotential_fst hbot htop
  obtain ⟨hu, hv⟩ := isIntegralCurve_triangleBasePotential_iff.1 hγ
  ext x
  -- The second coordinate runs from `0` to `0`, so no solution decays in it.
  rw [mem_squareIntegrableSolutions_triangleBasePotential,
    hu.squareIntegrableSolutions_hessianOperator_eq_top (Module.finrank_self ℝ)
      (contDiff_intervalBasePotential C) (((WithLp.continuous_fst 2 ℝ ℝ).tendsto _).comp hbot)
      (((WithLp.continuous_fst 2 ℝ ℝ).tendsto _).comp htop) zero_ne_one,
    hv.squareIntegrableSolutions_hessianOperator_eq_bot
      ((contDiff_intervalBasePotential C (n := 1)).differentiable one_ne_zero)
      (isNondegenerateCriticalPoint_intervalBasePotential_zero hC.ne')
      (((WithLp.continuous_snd 2 ℝ ℝ).tendsto _).comp hbot)
      (((WithLp.continuous_snd 2 ℝ ℝ).tendsto _).comp htop),
    Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨x.fst, ?_⟩, ?_⟩
  · refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [(Submodule.mem_bot ℝ).1 h.2]
  · rintro ⟨a, rfl⟩
    simp

/-- **Along the edge `u = 1` the linearized solutions are tangent to the edge.** Along
a trajectory of the triangle base from the corner `(1, 0)` to the sink `(1, 1)`, the initial values
of the square-integrable solutions of the linearized equation form the line `0 × ℝ` tangent to the
edge. -/
theorem squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_span_toLp_zero_one
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (1, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1)))) :
    squareIntegrableSolutions (fun s ↦ hessianOperator (triangleBasePotential C) (γ s)) =
      ℝ ∙ WithLp.toLp 2 (0, 1) := by
  have hC := hγ.pos_of_tendsto_triangleBasePotential_snd hbot htop
  obtain ⟨hu, hv⟩ := isIntegralCurve_triangleBasePotential_iff.1 hγ
  ext x
  -- The first coordinate runs from `1` to `1`, so no solution decays in it.
  rw [mem_squareIntegrableSolutions_triangleBasePotential,
    hu.squareIntegrableSolutions_hessianOperator_eq_bot
      ((contDiff_intervalBasePotential C (n := 1)).differentiable one_ne_zero)
      (isNondegenerateCriticalPoint_intervalBasePotential_one hC.ne')
      (((WithLp.continuous_fst 2 ℝ ℝ).tendsto _).comp hbot)
      (((WithLp.continuous_fst 2 ℝ ℝ).tendsto _).comp htop),
    hv.squareIntegrableSolutions_hessianOperator_eq_top (Module.finrank_self ℝ)
      (contDiff_intervalBasePotential C) (((WithLp.continuous_snd 2 ℝ ℝ).tendsto _).comp hbot)
      (((WithLp.continuous_snd 2 ℝ ℝ).tendsto _).comp htop) zero_ne_one,
    Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨x.snd, ?_⟩, ?_⟩
  · refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [(Submodule.mem_bot ℝ).1 h.1]
  · rintro ⟨a, rfl⟩
    simp

/-- **The linearized operator along a source-to-sink orbit is onto.** Along a
trajectory of the triangle base from the source `(0, 0)` to the sink `(1, 1)`, including the
diagonal, the linearized operator `ξ ↦ ξ' + Hess(γ) ξ` from `W^{1,2}(ℝ, ℝ²)` to `L²(ℝ, ℝ²)` is
surjective. Its index is `2`, the drop of the Morse index. -/
theorem surjective_trajectoryOperator_triangleBasePotential_toLp_zero_zero_toLp_one_one
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1))))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (triangleBasePotential C) (γ s)) :
    Function.Surjective (trajectoryOperator (p := 2) AL) := by
  have hC := hγ.pos_of_tendsto_triangleBasePotential_fst hbot htop
  refine (hγ.surjective_trajectoryOperator_hessianOperator_iff_finrank_squareIntegrableSolutions
    (contDiff_triangleBasePotential C)
    (isNondegenerateCriticalPoint_triangleBasePotential_toLp_zero_zero hC.ne')
    (isNondegenerateCriticalPoint_triangleBasePotential_toLp_one_one hC.ne') hbot htop hAL).2 ?_
  rw [squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_top hγ hbot htop,
    finrank_top, morseIndex_triangleBasePotential_toLp_zero_zero hC,
    morseIndex_triangleBasePotential_toLp_one_one hC.le,
    (WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq,
    Module.finrank_prod, Module.finrank_self]
  norm_num

/-- **The linearized operator along the edge `v = 0` is onto.** Along a trajectory of
the triangle base from the source `(0, 0)` to the corner `(1, 0)`, the linearized operator
`ξ ↦ ξ' + Hess(γ) ξ` from `W^{1,2}(ℝ, ℝ²)` to `L²(ℝ, ℝ²)` is surjective. Its index is `1`. -/
theorem surjective_trajectoryOperator_triangleBasePotential_toLp_zero_zero_toLp_one_zero
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 0))))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (triangleBasePotential C) (γ s)) :
    Function.Surjective (trajectoryOperator (p := 2) AL) := by
  have hC := hγ.pos_of_tendsto_triangleBasePotential_fst hbot htop
  refine (hγ.surjective_trajectoryOperator_hessianOperator_iff_finrank_squareIntegrableSolutions
    (contDiff_triangleBasePotential C)
    (isNondegenerateCriticalPoint_triangleBasePotential_toLp_zero_zero hC.ne')
    (isNondegenerateCriticalPoint_triangleBasePotential_toLp_one_zero hC.ne') hbot htop hAL).2 ?_
  rw [squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_span_toLp_one_zero
      hγ hbot htop,
    finrank_span_singleton (by simp), morseIndex_triangleBasePotential_toLp_zero_zero hC,
    morseIndex_triangleBasePotential_toLp_one_zero hC]
  norm_num

/-- **The linearized operator along the edge `u = 1` is onto.** Along a trajectory of
the triangle base from the corner `(1, 0)` to the sink `(1, 1)`, the linearized operator
`ξ ↦ ξ' + Hess(γ) ξ` from `W^{1,2}(ℝ, ℝ²)` to `L²(ℝ, ℝ²)` is surjective. Its index is `1`. -/
theorem surjective_trajectoryOperator_triangleBasePotential_toLp_one_zero_toLp_one_one
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (1, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1))))
    (hAL : AL =ᵐ[volume.restrict ((⊤ : Opens ℝ) : Set ℝ)]
      fun s ↦ hessianOperator (triangleBasePotential C) (γ s)) :
    Function.Surjective (trajectoryOperator (p := 2) AL) := by
  have hC := hγ.pos_of_tendsto_triangleBasePotential_snd hbot htop
  refine (hγ.surjective_trajectoryOperator_hessianOperator_iff_finrank_squareIntegrableSolutions
    (contDiff_triangleBasePotential C)
    (isNondegenerateCriticalPoint_triangleBasePotential_toLp_one_zero hC.ne')
    (isNondegenerateCriticalPoint_triangleBasePotential_toLp_one_one hC.ne') hbot htop hAL).2 ?_
  rw [squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_span_toLp_zero_one
      hγ hbot htop,
    finrank_span_singleton (by simp), morseIndex_triangleBasePotential_toLp_one_zero hC,
    morseIndex_triangleBasePotential_toLp_one_one hC.le]
  norm_num

/-! ### The normal kernel ray of the diagonal -/

/-- **The derivative of the orbit parameter.** On the open square `(0, 1)²` the orbit parameter
`U(u) - U(v)` has derivative `ξ ↦ ξ.fst / (u (1 - u²)) - ξ.snd / (v (1 - v²))`. -/
theorem hasFDerivAt_triangleBaseOrbitParameter {z : WithLp 2 (ℝ × ℝ)} (hu : z.fst ∈ Ioo 0 1)
    (hv : z.snd ∈ Ioo 0 1) :
    HasFDerivAt triangleBaseOrbitParameter
      ((z.fst * (1 - z.fst ^ 2))⁻¹ • WithLp.fstL 2 ℝ ℝ ℝ -
        (z.snd * (1 - z.snd ^ 2))⁻¹ • WithLp.sndL 2 ℝ ℝ ℝ) z := by
  have h₁ := (hasDerivAt_intervalBaseTimeCoordinate hu).hasFDerivAt.comp z
    (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have h₂ := (hasDerivAt_intervalBaseTimeCoordinate hv).hasFDerivAt.comp z
    (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  refine (h₁.sub h₂).congr_fderiv (ContinuousLinearMap.ext fun ξ ↦ ?_)
  simp [mul_comm]

/-- The value of the derivative of the orbit parameter on a vector, on the open square. -/
theorem fderiv_triangleBaseOrbitParameter_apply {z : WithLp 2 (ℝ × ℝ)} (hu : z.fst ∈ Ioo 0 1)
    (hv : z.snd ∈ Ioo 0 1) (ξ : WithLp 2 (ℝ × ℝ)) :
    fderiv ℝ triangleBaseOrbitParameter z ξ =
      (z.fst * (1 - z.fst ^ 2))⁻¹ * ξ.fst - (z.snd * (1 - z.snd ^ 2))⁻¹ * ξ.snd := by
  simp [(hasFDerivAt_triangleBaseOrbitParameter hu hv).fderiv]

/-- On the diagonal the derivative of the orbit parameter only sees the component
`ξ.fst - ξ.snd` normal to the diagonal. -/
theorem fderiv_triangleBaseOrbitParameter_toLp_apply {t : ℝ} (ht : t ∈ Ioo 0 1)
    (ξ : WithLp 2 (ℝ × ℝ)) :
    fderiv ℝ triangleBaseOrbitParameter (WithLp.toLp 2 (t, t)) ξ =
      (t * (1 - t ^ 2))⁻¹ * (ξ.fst - ξ.snd) := by
  rw [fderiv_triangleBaseOrbitParameter_apply (z := WithLp.toLp 2 (t, t)) ht ht, WithLp.toLp_fst,
    WithLp.toLp_snd]
  ring

/-- **On the diagonal, the derivative of the orbit parameter vanishes exactly on the diagonal
line** `ℝ (1, 1)`, the tangent line of the diagonal face. -/
theorem ker_fderiv_triangleBaseOrbitParameter_toLp {t : ℝ} (ht : t ∈ Ioo 0 1) :
    LinearMap.ker (fderiv ℝ triangleBaseOrbitParameter (WithLp.toLp 2 (t, t))).toLinearMap =
      ℝ ∙ WithLp.toLp 2 ((1 : ℝ), (1 : ℝ)) := by
  have hc : (t * (1 - t ^ 2))⁻¹ ≠ 0 := inv_ne_zero (mul_one_sub_sq_pos_of_mem_Ioo ht).ne'
  ext ξ
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    fderiv_triangleBaseOrbitParameter_toLp_apply ht, mul_eq_zero, or_iff_right hc, sub_eq_zero,
    Submodule.mem_span_singleton]
  refine ⟨fun h ↦ ⟨ξ.fst, ?_⟩, ?_⟩
  · refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_) <;> simp [h]
  · rintro ⟨a, rfl⟩
    simp

/-- **A vector at a point of the open diagonal points into the triangle** exactly when its
component normal to the diagonal is nonnegative, `ξ.snd ≤ ξ.fst`, that is, when the derivative of
the orbit parameter is nonnegative on it. -/
theorem eventually_add_smul_mem_triangleBase_iff {t : ℝ} (ht : t ∈ Ioo 0 1)
    (ξ : WithLp 2 (ℝ × ℝ)) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), WithLp.toLp 2 (t, t) + ε • ξ ∈ triangleBase) ↔ ξ.snd ≤ ξ.fst := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨ε, hmem⟩ := (h.and self_mem_nhdsWithin).exists
    have := hmem.1.2.1
    simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst, smul_eq_mul,
      WithLp.toLp_fst, WithLp.toLp_snd] at this
    exact le_of_mul_le_mul_left (by linarith) (mem_Ioi.1 hmem.2)
  · -- Near `ε = 0` both coordinates stay in `(0, 1)`; the order `v ≤ u` holds for every `ε ≥ 0`.
    have hcont : Continuous fun ε : ℝ ↦ WithLp.toLp 2 (t, t) + ε • ξ := by fun_prop
    have hfst : ∀ᶠ ε in 𝓝 (0 : ℝ), (WithLp.toLp 2 (t, t) + ε • ξ).fst ∈ Ioo 0 1 :=
      ((WithLp.continuous_fst 2 ℝ ℝ).comp hcont).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds (by simpa using ht))
    have hsnd : ∀ᶠ ε in 𝓝 (0 : ℝ), (WithLp.toLp 2 (t, t) + ε • ξ).snd ∈ Ioo 0 1 :=
      ((WithLp.continuous_snd 2 ℝ ℝ).comp hcont).continuousAt.eventually_mem
        (isOpen_Ioo.mem_nhds (by simpa using ht))
    filter_upwards [nhdsWithin_le_nhds hfst, nhdsWithin_le_nhds hsnd, self_mem_nhdsWithin]
      with ε hεu hεv hε
    refine ⟨hεv.1.le, ?_, hεu.2.le⟩
    simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.add_fst, WithLp.smul_fst, smul_eq_mul,
      WithLp.toLp_fst, WithLp.toLp_snd]
    nlinarith [mem_Ioi.1 hε]

/-- **The orbits leaving the diagonal.** Flowing the first coordinate of a diagonal point
`(t, t)` of the open square for the time `σ` gives the point `(Φ_σ t, t)`, whose orbit parameter
is `C σ`. For `C > 0`, as `σ` runs through `[0, ∞)` these points meet every source-to-sink orbit
once, since the orbit parameter classifies the orbits (`TauCeti.exists_triangleBaseFlow_eq_iff`) and
takes every value in `[0, ∞)` on the triangle (`TauCeti.surjOn_triangleBaseOrbitParameter`). -/
@[simp]
theorem triangleBaseOrbitParameter_toLp_intervalBaseFlow (C σ : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    triangleBaseOrbitParameter (WithLp.toLp 2 (intervalBaseFlow C σ t, t)) = C * σ := by
  rw [triangleBaseOrbitParameter_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    intervalBaseTimeCoordinate_intervalBaseFlow C σ ht]
  ring

/-- For `C > 0` the point `(Φ_σ t, t)` leaving the diagonal lies in the triangle exactly when
`σ ≥ 0`. -/
theorem toLp_intervalBaseFlow_mem_triangleBase_iff (hC : 0 < C) {σ t : ℝ} (ht : t ∈ Ioo 0 1) :
    WithLp.toLp 2 (intervalBaseFlow C σ t, t) ∈ triangleBase ↔ 0 ≤ σ := by
  have hΦ := intervalBaseFlow_mem_Ioo_zero_one C σ ht
  have key := triangleBaseOrbitParameter_nonneg_iff
    (z := WithLp.toLp 2 (intervalBaseFlow C σ t, t)) hΦ ht
  rw [triangleBaseOrbitParameter_toLp_intervalBaseFlow C σ ht, WithLp.toLp_fst,
    WithLp.toLp_snd, mul_nonneg_iff_of_pos_left hC] at key
  rw [mem_triangleBase, WithLp.toLp_fst, WithLp.toLp_snd, ← key]
  exact ⟨fun h ↦ h.2.1, fun h ↦ ⟨ht.1.le, h, hΦ.2.le⟩⟩

/-- The points `(Φ_σ t, t)` leave the diagonal point `(t, t)` with velocity `(C t (1 - t²), 0)`. -/
theorem hasDerivAt_toLp_intervalBaseFlow (C : ℝ) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    HasDerivAt (fun σ ↦ WithLp.toLp 2 (intervalBaseFlow C σ t, t))
      (WithLp.toLp 2 (C * t * (1 - t ^ 2), 0)) 0 := by
  have h := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
    (HasDerivAt.prodMk (hasDerivAt_intervalBaseFlow C 0 ht) (hasDerivAt_const (0 : ℝ) t))
  simp only [Function.comp_def, WithLp.prodContinuousLinearEquiv_symm_apply,
    intervalBaseFlow_zero] at h
  exact h

/-- **The orbits leave the diagonal along the positive normal ray.** At a point `(t, t)` of the
open diagonal, the velocity `(C t (1 - t²), 0)` of the points `(Φ_σ t, t)` is a direction in which
the orbit parameter increases, at the rate `C`. -/
theorem fderiv_triangleBaseOrbitParameter_toLp_apply_toLp (C : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    fderiv ℝ triangleBaseOrbitParameter (WithLp.toLp 2 (t, t))
      (WithLp.toLp 2 (C * t * (1 - t ^ 2), 0)) = C := by
  rw [fderiv_triangleBaseOrbitParameter_toLp_apply ht, WithLp.toLp_fst, WithLp.toLp_snd,
    inv_mul_eq_iff_eq_mul₀ (mul_one_sub_sq_pos_of_mem_Ioo ht).ne']
  ring

/-- **The source-to-sink trajectories.** The two coordinates of a trajectory of the
triangle base from the source `(0, 0)` to the sink `(1, 1)` are translates `s ↦ q (s + τ)` of the
trajectory `q` of the interval base (`TauCeti.intervalBaseOrbit`). -/
theorem exists_eq_intervalBaseOrbit_of_isIntegralCurve_triangleBasePotential
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1)))) :
    ∃ τ₁ τ₂, ∀ s, (γ s).fst = intervalBaseOrbit C (s + τ₁) ∧
      (γ s).snd = intervalBaseOrbit C (s + τ₂) := by
  obtain ⟨hu, hv⟩ := isIntegralCurve_triangleBasePotential_iff.1 hγ
  obtain ⟨τ₁, h₁⟩ := exists_eq_intervalBaseOrbit_of_isIntegralCurve hu
    (((WithLp.continuous_fst 2 ℝ ℝ).tendsto' _ 0 rfl).comp hbot)
    (((WithLp.continuous_fst 2 ℝ ℝ).tendsto' _ 1 rfl).comp htop)
  obtain ⟨τ₂, h₂⟩ := exists_eq_intervalBaseOrbit_of_isIntegralCurve hv
    (((WithLp.continuous_snd 2 ℝ ℝ).tendsto' _ 0 rfl).comp hbot)
    (((WithLp.continuous_snd 2 ℝ ℝ).tendsto' _ 1 rfl).comp htop)
  exact ⟨τ₁, τ₂, fun s ↦ ⟨congrFun h₁ s, congrFun h₂ s⟩⟩

/-- **A source-to-sink trajectory stays in the open square.** A trajectory of the
triangle base from the source `(0, 0)` to the sink `(1, 1)` has both coordinates in `(0, 1)` at all
times. -/
theorem mem_Ioo_of_isIntegralCurve_triangleBasePotential
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1)))) (s : ℝ) :
    (γ s).fst ∈ Ioo 0 1 ∧ (γ s).snd ∈ Ioo 0 1 := by
  obtain ⟨τ₁, τ₂, h⟩ :=
    exists_eq_intervalBaseOrbit_of_isIntegralCurve_triangleBasePotential hγ hbot htop
  rw [(h s).1, (h s).2]
  exact ⟨intervalBaseOrbit_mem_Ioo C _, intervalBaseOrbit_mem_Ioo C _⟩

/-- **A source-to-sink trajectory meeting the diagonal runs along it.** A trajectory
of the triangle base from the source `(0, 0)` to the sink `(1, 1)` which lies on the diagonal
`u = v` at one time lies on it at all times. -/
theorem fst_eq_snd_of_isIntegralCurve_triangleBasePotential
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1)))) {r : ℝ} (hr : (γ r).fst = (γ r).snd)
    (s : ℝ) : (γ s).fst = (γ s).snd := by
  obtain ⟨τ₁, τ₂, h⟩ :=
    exists_eq_intervalBaseOrbit_of_isIntegralCurve_triangleBasePotential hγ hbot htop
  have hC := hγ.pos_of_tendsto_triangleBasePotential_fst hbot htop
  -- Equal at time `r`, the two translates of `q` have the same translation, since the time
  -- coordinate of `q (s)` is `C s`.
  have hτ : τ₁ = τ₂ := by
    have hU := congrArg intervalBaseTimeCoordinate ((h r).1.symm.trans (hr.trans (h r).2))
    rw [intervalBaseTimeCoordinate_intervalBaseOrbit,
      intervalBaseTimeCoordinate_intervalBaseOrbit] at hU
    linarith [mul_left_cancel₀ hC.ne' hU]
  rw [(h s).1, (h s).2, hτ]

/-- **The linearized flow preserves the derivative of the orbit parameter.** Along a trajectory
`γ` of the triangle base in the open square `(0, 1)²`, for every solution `ξ` of the linearized
equation `ξ' + Hess(γ) ξ = 0` the value `dP_{γ s} (ξ s)` of the derivative of the orbit parameter
`P` does not depend on `s`. Since `P` is a first integral of the flow
(`TauCeti.triangleBaseOrbitParameter_triangleBaseFlow`), this is the linearization of
`P ∘ Φ_s = P`. -/
theorem fderiv_triangleBaseOrbitParameter_apply_eq_of_isIntegralCurve_triangleBasePotential
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hγI : ∀ s, (γ s).fst ∈ Ioo 0 1 ∧ (γ s).snd ∈ Ioo 0 1) {ξ : ℝ → WithLp 2 (ℝ × ℝ)}
    (hξ : ∀ s, HasDerivAt ξ (-hessianOperator (triangleBasePotential C) (γ s) (ξ s)) s)
    (s r : ℝ) :
    fderiv ℝ triangleBaseOrbitParameter (γ s) (ξ s) =
      fderiv ℝ triangleBaseOrbitParameter (γ r) (ξ r) := by
  obtain ⟨hu, hv⟩ := isIntegralCurve_triangleBasePotential_iff.1 hγ
  -- The coordinates of `ξ` solve the scalar linearized equations along those of `γ`.
  have hw₁ (s : ℝ) :
      HasDerivAt (fun s ↦ (ξ s).fst) (-(C * (3 * (γ s).fst ^ 2 - 1) * (ξ s).fst)) s := by
    refine ((WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hξ s)).congr_deriv ?_
    simp
  have hw₂ (s : ℝ) :
      HasDerivAt (fun s ↦ (ξ s).snd) (-(C * (3 * (γ s).snd ^ 2 - 1) * (ξ s).snd)) s := by
    refine ((WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hξ s)).congr_deriv ?_
    simp
  rw [fderiv_triangleBaseOrbitParameter_apply (hγI s).1 (hγI s).2,
    fderiv_triangleBaseOrbitParameter_apply (hγI r).1 (hγI r).2,
    mul_one_sub_sq_inv_mul_eq_of_hasDerivAt (hasDerivAt_of_isIntegralCurve_intervalBasePotential hu)
      (fun s ↦ (hγI s).1) hw₁ s r,
    mul_one_sub_sq_inv_mul_eq_of_hasDerivAt (hasDerivAt_of_isIntegralCurve_intervalBasePotential hv)
      (fun s ↦ (hγI s).2) hw₂ s r]

/-- **The positive normal kernel ray of the diagonal.** Let `γ` be a trajectory of
the triangle base from the source `(0, 0)` to the sink `(1, 1)` along the diagonal `u = v`. Every
solution `ξ` of the linearized equation `ξ' + Hess(γ) ξ = 0` along it is square integrable
(`TauCeti.squareIntegrableSolutions_hessianOperator_triangleBasePotential_eq_top`), and its
component `ξ.fst - ξ.snd` normal to the diagonal keeps its sign for all times. So the kernel of the
linearized operator splits into the tangent line of the diagonal face, where this component
vanishes, and two open half-planes which the linearized flow preserves. The positive one, where
`ξ.snd < ξ.fst`, is the one pointing into the triangle
(`TauCeti.eventually_add_smul_mem_triangleBase_iff`), and on it the orbit parameter increases
(`TauCeti.fderiv_triangleBaseOrbitParameter_toLp_apply`). -/
theorem sign_fst_sub_snd_eq_of_isIntegralCurve_triangleBasePotential
    (hγ : IsIntegralCurve γ (fun _ z ↦ -∇ (triangleBasePotential C) z))
    (hbot : Tendsto γ atBot (𝓝 (WithLp.toLp 2 (0, 0))))
    (htop : Tendsto γ atTop (𝓝 (WithLp.toLp 2 (1, 1)))) {r₀ : ℝ}
    (hdiag : (γ r₀).fst = (γ r₀).snd) {ξ : ℝ → WithLp 2 (ℝ × ℝ)}
    (hξ : ∀ s, HasDerivAt ξ (-hessianOperator (triangleBasePotential C) (γ s) (ξ s)) s)
    (s r : ℝ) :
    SignType.sign ((ξ s).fst - (ξ s).snd) = SignType.sign ((ξ r).fst - (ξ r).snd) := by
  have hγI := mem_Ioo_of_isIntegralCurve_triangleBasePotential hγ hbot htop
  have h := fderiv_triangleBaseOrbitParameter_apply_eq_of_isIntegralCurve_triangleBasePotential
    hγ hγI hξ s r
  -- On the diagonal the derivative of the orbit parameter is a positive multiple of the normal
  -- component.
  have hd (s : ℝ) : fderiv ℝ triangleBaseOrbitParameter (γ s) (ξ s) =
      ((γ s).fst * (1 - (γ s).fst ^ 2))⁻¹ * ((ξ s).fst - (ξ s).snd) := by
    have hs : γ s = WithLp.toLp 2 ((γ s).fst, (γ s).fst) := by
      refine (WithLp.ext_iff 2).2 (Prod.ext rfl ?_)
      simpa using (fst_eq_snd_of_isIntegralCurve_triangleBasePotential hγ hbot htop hdiag s).symm
    conv_lhs => rw [hs]
    rw [fderiv_triangleBaseOrbitParameter_toLp_apply (hγI s).1]
  have hpos (s : ℝ) : 0 < ((γ s).fst * (1 - (γ s).fst ^ 2))⁻¹ :=
    inv_pos.2 (mul_one_sub_sq_pos_of_mem_Ioo (hγI s).1)
  rw [hd, hd] at h
  have hsign := congrArg SignType.sign h
  rwa [sign_mul, sign_mul, sign_pos (hpos s), sign_pos (hpos r), one_mul, one_mul] at hsign

end Operator

/-! ### The orbit curves -/

section OrbitCurve

variable {σ t : ℝ}

/-- The **orbit curve** `t ↦ (Φ_σ t, t)` of the ordered-triangle base, where `Φ_σ` is the flow of
the interval base for the time `σ`. It sends `0` to the source `(0, 0)` and `1` to the sink
`(1, 1)`. For `C σ ≥ 0` it maps `[0, 1]` into the triangle
(`TauCeti.triangleBaseOrbitCurve_mem_triangleBase`) and `(0, 1)` onto the source-to-sink orbit of
parameter `C σ` (`TauCeti.triangleBaseOrbitParameter_triangleBaseOrbitCurve`), and the flow of the
base moves along it as the interval base moves its parameter
(`TauCeti.triangleBaseFlow_triangleBaseOrbitCurve`). For `σ = 0` it is the diagonal
(`TauCeti.triangleBaseOrbitCurve_zero`). -/
noncomputable def triangleBaseOrbitCurve (C σ t : ℝ) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (intervalBaseFlow C σ t, t)

@[simp]
theorem fst_triangleBaseOrbitCurve (C σ t : ℝ) :
    (triangleBaseOrbitCurve C σ t).fst = intervalBaseFlow C σ t :=
  (rfl)

@[simp]
theorem snd_triangleBaseOrbitCurve (C σ t : ℝ) : (triangleBaseOrbitCurve C σ t).snd = t :=
  (rfl)

/-- The orbit curves start at the source `(0, 0)`. -/
@[simp]
theorem triangleBaseOrbitCurve_apply_zero (C σ : ℝ) :
    triangleBaseOrbitCurve C σ 0 = WithLp.toLp 2 (0, 0) := by
  simp [triangleBaseOrbitCurve]

/-- The orbit curves end at the sink `(1, 1)`. -/
@[simp]
theorem triangleBaseOrbitCurve_apply_one (C σ : ℝ) :
    triangleBaseOrbitCurve C σ 1 = WithLp.toLp 2 (1, 1) := by
  simp [triangleBaseOrbitCurve]

/-- The orbit curve of time `0` is the diagonal `t ↦ (0, 0) + t • (1, 1)`. -/
theorem triangleBaseOrbitCurve_zero (C t : ℝ) :
    triangleBaseOrbitCurve C 0 t = WithLp.toLp 2 (0, 0) + t • WithLp.toLp 2 (1, 1) := by
  simp [triangleBaseOrbitCurve, WithLp.ext_iff]

/-- On `(0, 1)` the orbit curve of time `σ` runs along the orbit of parameter `C σ`. -/
@[simp]
theorem triangleBaseOrbitParameter_triangleBaseOrbitCurve (C σ : ℝ) (ht : t ∈ Ioo 0 1) :
    triangleBaseOrbitParameter (triangleBaseOrbitCurve C σ t) = C * σ :=
  triangleBaseOrbitParameter_toLp_intervalBaseFlow C σ ht

/-- For `C σ ≥ 0` the orbit curve maps `[0, 1]` into the triangle. -/
theorem triangleBaseOrbitCurve_mem_triangleBase (hCσ : 0 ≤ C * σ) (ht : t ∈ Icc 0 1) :
    triangleBaseOrbitCurve C σ t ∈ triangleBase :=
  ⟨ht.1, le_intervalBaseFlow hCσ ht, (intervalBaseFlow_mem_Icc_zero_one C σ ht).2⟩

/-- **The flow moves along the orbit curves.** On `[-1, 1]`, the flow of the triangle base for the
time `s` moves the point of parameter `t` of an orbit curve to its point of parameter `Φ_s t`. -/
theorem triangleBaseFlow_triangleBaseOrbitCurve (C s σ : ℝ) (ht : t ∈ Icc (-1) 1) :
    triangleBaseFlow C s (triangleBaseOrbitCurve C σ t) =
      triangleBaseOrbitCurve C σ (intervalBaseFlow C s t) := by
  -- The time maps of the interval base commute.
  simp only [triangleBaseFlow, triangleBaseOrbitCurve, WithLp.toLp_fst, WithLp.toLp_snd,
    ← intervalBaseFlow_add C _ _ ht, add_comm s σ]

/-- For `C σ ≥ 0` the orbit curve has velocity `(Φ_σ' t, 1)`. -/
theorem hasDerivAt_triangleBaseOrbitCurve (hCσ : 0 ≤ C * σ) (t : ℝ) :
    HasDerivAt (triangleBaseOrbitCurve C σ)
      (WithLp.toLp 2 (deriv (intervalBaseFlow C σ) t, 1)) t := by
  have hΦ := ((contDiff_intervalBaseFlow_of_mul_nonneg hCσ (n := 1)).differentiable
    one_ne_zero t).hasDerivAt
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.hasFDerivAt.comp_hasDerivAt t
    (hΦ.prodMk (hasDerivAt_id t))

/-- For `C σ ≥ 0` the orbit curve is smooth. -/
theorem contDiff_triangleBaseOrbitCurve (hCσ : 0 ≤ C * σ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (triangleBaseOrbitCurve C σ) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.contDiff.comp
    ((contDiff_intervalBaseFlow_of_mul_nonneg hCσ).prodMk contDiff_id)

/-- **The base field is tangent to the orbit curves.** For `C σ ≥ 0`, the field of the triangle
base at the point of parameter `t` of the orbit curve is `C t (1 - t²)` times the velocity of the
curve: the curve moves at the speed of the interval base in its parameter. -/
theorem neg_gradient_triangleBasePotential_triangleBaseOrbitCurve (hCσ : 0 ≤ C * σ) (t : ℝ) :
    -∇ (triangleBasePotential C) (triangleBaseOrbitCurve C σ t) =
      (C * t * (1 - t ^ 2)) • WithLp.toLp 2 (deriv (intervalBaseFlow C σ) t, 1) := by
  have h := mul_one_sub_sq_mul_deriv_intervalBaseFlow hCσ t
  rw [gradient_triangleBasePotential]
  refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
  · simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.fst_neg, Prod.smul_fst,
      smul_eq_mul, fst_triangleBaseOrbitCurve]
    linear_combination (-C) * h
  · simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Prod.snd_neg, Prod.smul_snd,
      smul_eq_mul, snd_triangleBaseOrbitCurve]
    ring

/-- **The orbit curves leave the source uniformly.** For `C ≥ 0`, near `t = 0` the orbit curves of
the times `σ ∈ [0, S]` lie, uniformly in `σ`, in any given neighbourhood of the source `(0, 0)`
within the triangle. -/
theorem eventually_forall_triangleBaseOrbitCurve_mem_of_mem_nhdsWithin_toLp_zero_zero
    (hC : 0 ≤ C) (S : ℝ) {U : Set (WithLp 2 (ℝ × ℝ))}
    (hU : U ∈ 𝓝[triangleBase] WithLp.toLp 2 (0, 0)) :
    ∀ᶠ t in 𝓝[>] 0, ∀ σ ∈ Icc 0 S, triangleBaseOrbitCurve C σ t ∈ U := by
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨ε, hε, hεV⟩ := WithLp.exists_pos_forall_toLp_mem_of_mem_nhds hV
  -- The flow for the longest time moves a small point furthest, and still close to `0`.
  have hcont : ContinuousAt (intervalBaseFlow C (max S 0)) 0 :=
    (contDiff_intervalBaseFlow_of_mul_nonneg (mul_nonneg hC (le_max_right S 0))
      (n := 0)).continuous.continuousAt
  have hS : intervalBaseFlow C (max S 0) ⁻¹' Iio ε ∈ 𝓝 0 :=
    hcont.preimage_mem_nhds (Iio_mem_nhds (by rwa [intervalBaseFlow_apply_zero]))
  filter_upwards [nhdsWithin_le_nhds hS, nhdsWithin_le_nhds (Iio_mem_nhds hε),
    Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t htS htε ht σ hσ
  have ht' : t ∈ Icc 0 1 := ⟨ht.1.le, ht.2.le⟩
  have h0 := (intervalBaseFlow_mem_Icc_zero_one C σ ht').1
  have h1 := intervalBaseFlow_le_intervalBaseFlow hC (hσ.2.trans (le_max_left S 0)) ht'
  refine hVU ⟨hεV _ _ ?_ ?_, triangleBaseOrbitCurve_mem_triangleBase (mul_nonneg hC hσ.1) ht'⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact h1.trans_lt htS
  · rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact htε

/-- **The orbit curves reach the sink uniformly.** For `C ≥ 0`, near `t = 1` the orbit curves of
all the times `σ ≥ 0` lie, uniformly in `σ`, in any given neighbourhood of the sink `(1, 1)`
within the triangle. -/
theorem eventually_forall_triangleBaseOrbitCurve_mem_of_mem_nhdsWithin_toLp_one_one
    (hC : 0 ≤ C) {U : Set (WithLp 2 (ℝ × ℝ))}
    (hU : U ∈ 𝓝[triangleBase] WithLp.toLp 2 (1, 1)) :
    ∀ᶠ t in 𝓝[<] 1, ∀ σ, 0 ≤ σ → triangleBaseOrbitCurve C σ t ∈ U := by
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hU
  obtain ⟨ε, hε, hεV⟩ := WithLp.exists_pos_forall_toLp_mem_of_mem_nhds hV
  filter_upwards [Ioo_mem_nhdsLT (show max (1 - ε) 0 < 1 from
    max_lt_iff.2 ⟨by linarith, zero_lt_one⟩)] with t ht σ hσ
  obtain ⟨htε, ht0⟩ := max_lt_iff.1 ht.1
  have ht' : t ∈ Icc 0 1 := ⟨ht0.le, ht.2.le⟩
  -- The first coordinate lies between `t` and `1`.
  have h0 := le_intervalBaseFlow (mul_nonneg hC hσ) ht'
  have h1 := (intervalBaseFlow_mem_Icc_zero_one C σ ht').2
  refine hVU ⟨hεV _ _ ?_ ?_, triangleBaseOrbitCurve_mem_triangleBase (mul_nonneg hC hσ) ht'⟩
  · rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  · rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.2]

end OrbitCurve

end TauCeti

end
