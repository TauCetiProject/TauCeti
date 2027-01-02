/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.CriticalValues
public import TauCeti.Algebra.Polynomial.Degree.Operations
public import TauCeti.Algebra.Polynomial.Reverse
public import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
public import TauCeti.Analysis.Polynomial.Order
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Topology.Compactification.OnePoint.Map
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.RiemannSurface.CriticalPoint

/-!
# Polynomial maps of the Riemann sphere

A nonconstant complex polynomial `p` of degree `d` extends to the Riemann sphere `OnePoint ℂ` by
sending `∞` to `∞`; this extension is Mathlib's `OnePoint.map`. In the affine chart it is
`z ↦ p(z)`. In the inverted chart at `∞` it is `w ↦ w ^ d / q(w)`, where `q = p.reverse` is the
reversed polynomial, `q(w) = w ^ d p(w⁻¹)` for `w ≠ 0`, whose value at `0` is the leading
coefficient of `p`.
So the extension is holomorphic, and its local multiplicity is `d` at `∞`. At a finite point `z`
the local multiplicity is the multiplicity of `z` as a root of `p - p(z)`, and it exceeds `1`
exactly when `z` is a critical point of `p`, a root of the derivative.

The fibre over `∞` is the single point `∞`, so the degree of the extension is `d`, and its branch
values lie in `∞` together with the critical values of `p`. When `d ≥ 2` they are exactly `∞`
together with the critical values; when `d = 1` the extension is a Möbius transformation and
has no branch values. These are the polynomial branched covers of the sphere, among them the
power maps `z ↦ z ^ n` and the polynomial Belyi maps.

## Main declarations

* `TauCeti.RiemannSurface.invChart_onePointMap_eval_invChart_symm`: the extension read in the
  inverted chart at `∞`.
* `TauCeti.RiemannSurface.continuous_onePointMap_eval` and
  `TauCeti.RiemannSurface.mdifferentiable_onePointMap_eval`: the extension is continuous and
  holomorphic.
* `TauCeti.RiemannSurface.localMultiplicity_onePointMap_eval_coe`: at a finite point `z` its local
  multiplicity is the root multiplicity of `p - p(z)` at `z`, and
  `TauCeti.RiemannSurface.one_lt_localMultiplicity_onePointMap_eval_coe_iff`: it exceeds `1`
  exactly at the critical points of `p`.
* `TauCeti.RiemannSurface.localMultiplicity_onePointMap_eval_coe_of_not_isRoot`: away from the
  critical points it is `1`.
* `TauCeti.RiemannSurface.localMultiplicity_onePointMap_eval_infty`: its local multiplicity at
  `∞` is the degree of `p`.
* `TauCeti.RiemannSurface.mfderiv_real_onePointMap_eval_coe_eq_zero_iff`,
  `TauCeti.RiemannSurface.mfderiv_real_onePointMap_eval_infty_eq_zero_iff` and
  `TauCeti.RiemannSurface.setOf_mfderiv_real_onePointMap_eval_eq_zero`: its critical points, where
  the real derivative vanishes, are the roots of `p'` and, for degree at least `2`, the point `∞`.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.spherePolynomial`: the extension as a finite
  holomorphic map of the Riemann sphere.
* `TauCeti.RiemannSurface.degree_onePointMap_eval`: its degree is the degree of `p`.
* `TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues_spherePolynomial_subset`: its branch
  values lie in `{∞}` together with the critical values of `p`, and
  `TauCeti.RiemannSurface.FiniteHolomorphicMap.branchValues_spherePolynomial`: for degree at
  least `2` they are exactly `∞` together with the critical values of `p`.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81,
  Springer, 1981, §1.5 (c) (the charts of the Riemann sphere) and §2 (the local behaviour of
  holomorphic maps).
* Rick Miranda, *Algebraic Curves and Riemann Surfaces*, Graduate Studies in Mathematics 5,
  American Mathematical Society, 1995, Chapter II §4 (multiplicities of polynomial maps of the
  sphere).
-/

public noncomputable section

open Filter Function OnePoint Polynomial Set Topology

open scoped Manifold

namespace TauCeti.RiemannSurface

variable {p : ℂ[X]}

/-- In the inverted chart at `∞`, the extension of a nonconstant polynomial `p` to the Riemann
sphere is `w ↦ w ^ d / p.reverse.eval w`, where `d` is the degree of `p`. -/
theorem invChart_onePointMap_eval_invChart_symm (hp : 0 < p.natDegree) (w : ℂ) :
    invChart (OnePoint.map (fun z : ℂ ↦ p.eval z) (invChart.symm w)) =
      w ^ p.natDegree / p.reverse.eval w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [zero_pow hp.ne']
  · rw [invChart_symm_of_ne_zero hw, map_some, invChart_coe, p.eval_reverse_of_ne_zero hw,
      div_mul_cancel_right₀ (pow_ne_zero _ hw)]

/-- **Polynomial maps of the Riemann sphere are continuous.** The extension of a nonconstant
polynomial to `OnePoint ℂ`, sending `∞` to `∞`, is continuous: a polynomial tends to infinity at
infinity. -/
theorem continuous_onePointMap_eval (hp : 0 < p.natDegree) :
    Continuous (OnePoint.map fun z : ℂ ↦ p.eval z) :=
  continuous_onePointMap_of_isProperMap (p.isProperMap_eval (natDegree_pos_iff_degree_pos.1 hp))

/-- Near `∞`, the extension of a nonconstant polynomial to the Riemann sphere is
`w ↦ w ^ d / p.reverse.eval w` read in the inverted chart. -/
private theorem onePointMap_eval_eventuallyEq_infty (hp : 0 < p.natDegree) :
    (OnePoint.map fun z : ℂ ↦ p.eval z) =ᶠ[𝓝 (∞ : OnePoint ℂ)]
      ((invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ).symm ∘
        (fun w : ℂ ↦ w ^ p.natDegree / p.reverse.eval w) ∘ invChart) := by
  have hsrc : ∀ᶠ x in 𝓝 (∞ : OnePoint ℂ), x ∈ invChart.source :=
    invChart.open_source.mem_nhds (by simp)
  have hmap : ∀ᶠ x in 𝓝 (∞ : OnePoint ℂ),
      OnePoint.map (fun z : ℂ ↦ p.eval z) x ∈ invChart.source :=
    (continuous_onePointMap_eval hp).continuousAt.preimage_mem_nhds
      (invChart.open_source.mem_nhds (by simp))
  filter_upwards [hsrc, hmap] with x hx hfx
  rw [comp_apply, comp_apply, ← invChart_onePointMap_eval_invChart_symm hp, invChart.left_inv hx,
    invChart.left_inv hfx]

/-- **Polynomial maps of the Riemann sphere are holomorphic.** The extension of a nonconstant
polynomial to `OnePoint ℂ`, sending `∞` to `∞`, is holomorphic. -/
theorem mdifferentiable_onePointMap_eval (hp : 0 < p.natDegree) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) := by
  intro x
  induction x using OnePoint.rec with
  | infty =>
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ (onePointMap_eval_eventuallyEq_infty hp)
    exact (mdifferentiableAt_atlas_symm (Or.inr rfl) (by simp)).comp _
      ((analyticAt_pow_div_eval_reverse p
        _).differentiableAt.mdifferentiableAt.comp_of_eq _
        (mdifferentiableAt_atlas (Or.inr rfl) (by simp)) (by simp))
  | coe z =>
    -- Off `∞`, the map is `z ↦ p(z)` read in the affine chart.
    have h : (OnePoint.map fun z : ℂ ↦ p.eval z) =ᶠ[𝓝 (z : OnePoint ℂ)]
        (((↑) : ℂ → OnePoint ℂ) ∘ (fun w : ℂ ↦ p.eval w) ∘ affineChart) := by
      filter_upwards [affineChart.open_source.mem_nhds
        (by simp : (z : OnePoint ℂ) ∈ affineChart.source)] with x hx
      induction x using OnePoint.rec with
      | infty => simp at hx
      | coe w => simp
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ h
    exact ((contMDiff_coe _).mdifferentiableAt (by simp)).comp _
      (p.differentiableAt.mdifferentiableAt.comp _
        (mdifferentiableAt_atlas (Or.inl rfl) (by simp)))

/-- At a finite point `z`, the local multiplicity of the extension of a polynomial `p` to the
Riemann sphere is the multiplicity of `z` as a root of `p - p(z)`. For constant `p` both sides
are `0`. -/
theorem localMultiplicity_onePointMap_eval_coe (z : ℂ) :
    localMultiplicity (OnePoint.map fun z : ℂ ↦ p.eval z) (z : OnePoint ℂ) =
      (p - C (p.eval z)).rootMultiplicity z := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
    rw [eval_C, sub_self, rootMultiplicity_zero]
    refine localMultiplicity_eq_zero_of_eventuallyConst
      (eventuallyConst_iff_exists_eventuallyEq.2 ⟨(c : OnePoint ℂ), ?_⟩)
    filter_upwards [(isOpenEmbedding_coe (X := ℂ)).isOpen_range.mem_nhds (mem_range_self z)]
      with x hx
    obtain ⟨w, rfl⟩ := hx
    simp
  · have h := analyticOrderAt_eval (sub_C_ne_zero hp (p.eval z)) z
    simp only [eval_sub, eval_C] at h
    simp [localMultiplicity_def, analyticOrderNatAt, h]

/-- At a finite point `z`, the extension of a nonconstant polynomial `p` to the Riemann sphere has
local multiplicity greater than `1` exactly when `z` is a critical point of `p`. -/
theorem one_lt_localMultiplicity_onePointMap_eval_coe_iff (hp : 0 < p.natDegree) {z : ℂ} :
    1 < localMultiplicity (OnePoint.map fun z : ℂ ↦ p.eval z) (z : OnePoint ℂ) ↔
      p.derivative.IsRoot z := by
  rw [localMultiplicity_onePointMap_eval_coe,
    one_lt_rootMultiplicity_iff_isRoot (sub_C_ne_zero hp (p.eval z))]
  simp

/-- Away from the critical points of a nonconstant polynomial `p`, its extension to the Riemann
sphere has local multiplicity `1`. -/
theorem localMultiplicity_onePointMap_eval_coe_of_not_isRoot {z : ℂ}
    (hz : ¬ p.derivative.IsRoot z) :
    localMultiplicity (OnePoint.map fun z : ℂ ↦ p.eval z) (z : OnePoint ℂ) = 1 := by
  -- A constant polynomial has derivative `0`, so `hz` forces `p` to be nonconstant.
  have hp : 0 < p.natDegree := by
    by_contra h
    exact hz (by simp [derivative_of_natDegree_zero (Nat.eq_zero_of_not_pos h)])
  have h1 := (one_lt_localMultiplicity_onePointMap_eval_coe_iff hp).not.2 hz
  have h0 : 0 < localMultiplicity (OnePoint.map fun z : ℂ ↦ p.eval z) (z : OnePoint ℂ) := by
    rw [localMultiplicity_onePointMap_eval_coe]
    exact (rootMultiplicity_pos (sub_C_ne_zero hp (p.eval z))).2 (by simp)
  omega

/-- The extension of a polynomial `p` to the Riemann sphere has local multiplicity the degree of
`p` at `∞`, where for nonconstant `p` it is `w ↦ w ^ d / p.reverse.eval w` in the inverted chart.
For constant `p` both sides are `0`. -/
@[simp]
theorem localMultiplicity_onePointMap_eval_infty :
    localMultiplicity (OnePoint.map fun z : ℂ ↦ p.eval z) (∞ : OnePoint ℂ) = p.natDegree := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · -- In the inverted chart a constant map is `0` at `0` and the constant `c⁻¹` elsewhere.
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
    rw [natDegree_C, localMultiplicity_def]
    have hg : (fun w : ℂ ↦ chartAt ℂ (OnePoint.map (fun z : ℂ ↦ (C c).eval z) (∞ : OnePoint ℂ))
        (OnePoint.map (fun z : ℂ ↦ (C c).eval z) ((chartAt ℂ (∞ : OnePoint ℂ)).symm w)) -
          chartAt ℂ (OnePoint.map (fun z : ℂ ↦ (C c).eval z) (∞ : OnePoint ℂ))
            (OnePoint.map (fun z : ℂ ↦ (C c).eval z) (∞ : OnePoint ℂ))) =
        fun w ↦ if w = 0 then 0 else c⁻¹ := by
      funext w
      rcases eq_or_ne w 0 with rfl | hw
      · simp
      · simp [hw, invChart_symm_of_ne_zero]
    rw [hg, chartAt_infty, invChart_infty, analyticOrderNatAt]
    by_cases hc : c = 0
    · have : analyticOrderAt (fun w : ℂ ↦ if w = 0 then (0 : ℂ) else c⁻¹) 0 = ⊤ := by
        simp [hc]
      simp [this]
    · have : analyticOrderAt (fun w : ℂ ↦ if w = 0 then (0 : ℂ) else c⁻¹) 0 = 0 := by
        rw [analyticOrderAt_eq_zero]
        refine Or.inl fun h ↦ ?_
        have h2 : Tendsto (fun w : ℂ ↦ if w = 0 then (0 : ℂ) else c⁻¹) (𝓝[≠] 0) (𝓝 c⁻¹) :=
          tendsto_const_nhds.congr'
            (eventually_nhdsWithin_of_forall fun w (hw : w ≠ 0) ↦ by simp [hw])
        have h3 := tendsto_nhds_unique (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h2
        simp at h3
        exact hc h3.symm
      simp [this]
  have h0 := eval_zero_reverse_ne_zero (ne_zero_of_natDegree_gt hp)
  have h : analyticOrderAt (fun w : ℂ ↦ w ^ p.natDegree / p.reverse.eval w) 0 = p.natDegree :=
    (analyticAt_pow_div_eval_reverse p _).analyticOrderAt_eq_natCast.2
      ⟨fun w ↦ (p.reverse.eval w)⁻¹, ((AnalyticOnNhd.eval_polynomial _) 0 (mem_univ _)).inv h0,
        inv_ne_zero h0,
        .of_forall fun w ↦ by simp [div_eq_mul_inv]⟩
  simp [localMultiplicity_def, invChart_onePointMap_eval_invChart_symm hp, analyticOrderNatAt, h]

/-- A finite point is a critical point of the extension of a nonconstant polynomial `p` to the
Riemann sphere exactly when it is a root of the derivative `p'`. -/
theorem mfderiv_real_onePointMap_eval_coe_eq_zero_iff (hp : 0 < p.natDegree) {z : ℂ} :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) (z : OnePoint ℂ) = 0 ↔
      p.derivative.IsRoot z := by
  rw [mfderiv_real_eq_zero_iff_localMultiplicity_ne_one
    (Eventually.of_forall (mdifferentiable_onePointMap_eval hp))]
  refine ⟨fun h ↦ ?_, fun hz ↦ ((one_lt_localMultiplicity_onePointMap_eval_coe_iff hp).2 hz).ne'⟩
  by_contra hz
  exact h (localMultiplicity_onePointMap_eval_coe_of_not_isRoot hz)

/-- The point `∞` is a critical point of the extension of a nonconstant polynomial `p` to the
Riemann sphere exactly when `p` has degree at least `2`: in the inverted chart at `∞` the
extension is `w ↦ w ^ d / p.reverse.eval w`, of order `d` at `0`. -/
theorem mfderiv_real_onePointMap_eval_infty_eq_zero_iff (hp : 0 < p.natDegree) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) (∞ : OnePoint ℂ) = 0 ↔
      1 < p.natDegree := by
  rw [mfderiv_real_eq_zero_iff_localMultiplicity_ne_one
    (Eventually.of_forall (mdifferentiable_onePointMap_eval hp)),
    localMultiplicity_onePointMap_eval_infty]
  omega

/-- **The critical points of a polynomial map of the Riemann sphere.** For a polynomial `p` of
degree at least `2`, the critical points of its extension to the Riemann sphere are `∞` and the
roots of the derivative `p'`. -/
theorem setOf_mfderiv_real_onePointMap_eval_eq_zero (hp : 1 < p.natDegree) :
    {x | mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (OnePoint.map fun z : ℂ ↦ p.eval z) x = 0} =
      insert ∞ (((↑) : ℂ → OnePoint ℂ) '' {z | p.derivative.IsRoot z}) := by
  ext x
  induction x using OnePoint.rec with
  | infty =>
    simpa using (mfderiv_real_onePointMap_eval_infty_eq_zero_iff (zero_lt_one.trans hp)).2 hp
  | coe z =>
    simpa using mfderiv_real_onePointMap_eval_coe_eq_zero_iff (zero_lt_one.trans hp) (z := z)

namespace FiniteHolomorphicMap

/-- The extension of a nonconstant polynomial `p` to the Riemann sphere, sending `∞` to `∞`, as a
finite holomorphic map. -/
def spherePolynomial (hp : 0 < p.natDegree) : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ) :=
  .ofMDifferentiable (mdifferentiable_onePointMap_eval hp) ⟨(0 : ℂ), ∞, by simp⟩

@[simp]
theorem coe_spherePolynomial (hp : 0 < p.natDegree) :
    ⇑(spherePolynomial hp) = OnePoint.map fun z : ℂ ↦ p.eval z :=
  coe_ofMDifferentiable _ _

/-- The branch values of the extension of a nonconstant polynomial `p` to the Riemann sphere lie
in `{∞}` together with the critical values of `p`. -/
theorem branchValues_spherePolynomial_subset (hp : 0 < p.natDegree) :
    (spherePolynomial hp).branchValues ⊆ insert ∞ ((↑) '' p.criticalValues ℂ) := by
  intro y hy
  obtain ⟨x, rfl, hx⟩ := (mem_branchValues_iff _ _).1 hy
  induction x using OnePoint.rec with
  | infty => simp
  | coe z =>
    rw [coe_spherePolynomial, one_lt_localMultiplicity_onePointMap_eval_coe_iff hp] at hx
    exact mem_insert_of_mem _
      ⟨_, (mem_criticalValues_self_iff (derivative_ne_zero.mpr hp.ne')).2 ⟨z, hx, rfl⟩, by simp⟩

/-- **The branch values of a polynomial map of the Riemann sphere.** For a polynomial `p` of
degree at least `2`, the branch values of its extension to the Riemann sphere are exactly `∞`,
where the local multiplicity is the degree, together with the critical values of `p`. -/
theorem branchValues_spherePolynomial (hp : 1 < p.natDegree) :
    (spherePolynomial (zero_lt_one.trans hp)).branchValues =
      insert ∞ ((↑) '' p.criticalValues ℂ) := by
  refine (branchValues_spherePolynomial_subset _).antisymm (insert_subset_iff.2 ⟨?_, ?_⟩)
  · refine (mem_branchValues_iff _ _).2 ⟨∞, by simp, ?_⟩
    rwa [coe_spherePolynomial, localMultiplicity_onePointMap_eval_infty]
  · rintro _ ⟨_, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ :=
      (mem_criticalValues_self_iff (derivative_ne_zero.mpr (zero_lt_one.trans hp).ne')).1 hy
    refine (mem_branchValues_iff _ _).2 ⟨z, by simp, ?_⟩
    rwa [coe_spherePolynomial,
      one_lt_localMultiplicity_onePointMap_eval_coe_iff (zero_lt_one.trans hp)]

end FiniteHolomorphicMap

open FiniteHolomorphicMap in
/-- The extension of a polynomial `p` to the Riemann sphere has degree the degree of `p`: for
nonconstant `p` its fibre over `∞` is the single point `∞`, of local multiplicity the degree of
`p`. For constant `p` every local multiplicity and the degree are `0`. -/
@[simp]
theorem degree_onePointMap_eval :
    degree (OnePoint.map fun z : ℂ ↦ p.eval z) = p.natDegree := by
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp
  · have hfib (y : OnePoint ℂ) :
        fiberMultiplicitySum (OnePoint.map fun z : ℂ ↦ p.eval z) y = 0 := by
      rw [fiberMultiplicitySum_def]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
      induction x using OnePoint.rec with
      | infty => rw [localMultiplicity_onePointMap_eval_infty, h0]
      | coe z =>
        obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, eq_C_of_natDegree_eq_zero h0⟩
        rw [localMultiplicity_onePointMap_eval_coe, eval_C, sub_self, rootMultiplicity_zero]
    simp [degree_def, hfib, h0]
  have hne : ∀ x, ¬ EventuallyConst (OnePoint.map fun z : ℂ ↦ p.eval z) (𝓝 x) := by
    simpa using (spherePolynomial hp).not_eventuallyConst
  rw [← fiberMultiplicitySum_eq_degree (mdifferentiable_onePointMap_eval hp) hne ∞,
    fiberMultiplicitySum_def, preimage_onePointMap_infty, finsum_mem_singleton,
    localMultiplicity_onePointMap_eval_infty]

end TauCeti.RiemannSurface
