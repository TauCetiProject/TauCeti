/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.Topology.ContinuousMap.Bounded.Normed

/-!
# Maps at finite `W^{1,p}` distance from a reference map

Let `ρ (ds² + dt²)` be a conformal metric of bounded geometry on an open set `U ⊆ ℝ × ℝ`, and let
`w` be a map from `U` to a Banach space `V`. Solutions of a nonlinear equation near `w` are often
written as `w + ξ` with `ξ` in the Sobolev space `W^{1,p}_0(U, V)`, which need not contain the maps
themselves. This file compares the topology of a space of such maps with that of `W^{1,p}_0(U, V)`.

* For a family of maps `u_x` at finite distance from `w`, the class of `u_x - w` depends
  continuously on `x` if `u_x - u_y` tends to zero in the `W^{1,p}` norm as `x → y`
  (`TauCeti.ConformalSobolev.continuous_toLp_orthonormalJet_sub`). The reference map does not
  enter into the condition.
* Conversely, `w + ξ`, read through the continuous representative of `ξ`, depends continuously on
  `ξ` in the topology of locally uniform convergence
  (`TauCeti.ConformalSobolev.exists_continuous_forall_apply_eq_add_continuousValue`).
* If the closure of `w(U)` is compact and lies in the interior of `B`, then `w + ξ` takes values in
  `B` for all `ξ` near zero (`TauCeti.ConformalSobolev.eventually_forall_add_continuousValue_mem`,
  and `TauCeti.ConformalSobolev.eventually_forall_add_continuousValue_mem_of_forall_apply_eq` for
  the range of a map agreeing with `w`).

Together these describe a neighbourhood of `w` in a space of solutions with values in `B` as a set
of weak solutions in `W^{1,p}_0(U, V)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on spaces of maps modelled on `W^{1,p}`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {w : ℝ × ℝ → V}

/-- **Continuous dependence of the class of `u_x - w`.** Let `u_x` be maps differentiable on the
open set `U`, depending on a point `x` of a topological space, for which the orthonormal jet of
`u_x - w` is in `Lᵖ`. If the orthonormal jets of `u_x - u_y` tend to zero in `Lᵖ` as `x → y`, for
every `y`, then the class in `Lᵖ` of the orthonormal jet of `u_x - w` is continuous in `x`. -/
theorem continuous_toLp_orthonormalJet_sub {X : Type*} [TopologicalSpace X] (hU : IsOpen U)
    {u : X → ℝ × ℝ → V} (hu : ∀ x, DifferentiableOn ℝ (u x) U) (hw : DifferentiableOn ℝ w U)
    (hj : ∀ x, MemLp (orthonormalJet ρ (u x - w)) p (areaMeasure U ρ))
    (h : ∀ y, Tendsto (fun x ↦ eLpNorm (orthonormalJet ρ (u x - u y)) p (areaMeasure U ρ)) (𝓝 y)
      (𝓝 0)) :
    Continuous fun x ↦ (hj x).toLp (orthonormalJet ρ (u x - w)) := by
  refine continuous_iff_continuousAt.2 fun y ↦
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hj _ (hj y)).2 ((h y).congr fun x ↦ eLpNorm_congr_ae ?_)
  filter_upwards [ae_areaMeasure_mem (ρ := ρ) hU.measurableSet] with z hz
  have hd (x) := (hu x).differentiableAt (hU.mem_nhds hz)
  simp only [Pi.sub_apply, orthonormalJet_apply, fderiv_sub (hd _) (hd _),
    fderiv_sub (hd _) (hw.differentiableAt (hU.mem_nhds hz)), sub_apply, Prod.mk_sub_mk,
    ← smul_sub, sub_sub_sub_cancel_right]

variable [CompleteSpace V]

variable (p) in
/-- **The map `x ↦ w + ξ` is continuous.** For a map `w` continuous on a set `s`, the map from
`W^{1,p}_0(U, V)` to `C(s, V)` that sends `x` to `w + ξ` on `s`, for the continuous representative
`ξ` of `x`, is continuous. -/
theorem exists_continuous_forall_apply_eq_add_continuousValue (hρ : HasBoundedGeometry U ρ)
    {s : Set (ℝ × ℝ)} (hw : ContinuousOn w s) :
    ∃ G : W1p V U ρ p → C(s, V), Continuous G ∧ ∀ x z, G x z = w z + continuousValue p hρ x z := by
  let w' : C(s, V) := ⟨_, hw.domRestrict⟩
  refine ⟨fun x ↦ w' + (continuousValue p hρ x).toContinuousMap.restrict _, ?_, fun _ _ ↦ rfl⟩
  exact continuous_const.add <| (ContinuousMap.continuous_restrict _).comp <|
    ContinuousMap.continuous_of_continuous_uncurry _
      (((continuousValue p hρ).continuous.comp continuous_fst).eval continuous_snd)

/-- **Small increments stay in the target set.** If the closure of `w(s)` is compact and lies in the
interior of `B`, then for all `x ∈ W^{1,p}_0(U, V)` near zero the map `w + ξ` takes values in `B` on
`s`, for the continuous representative `ξ` of `x`. -/
theorem eventually_forall_add_continuousValue_mem (hρ : HasBoundedGeometry U ρ) {s : Set (ℝ × ℝ)}
    {B : Set V} (hc : IsCompact (closure (w '' s))) (hB : closure (w '' s) ⊆ interior B) :
    ∀ᶠ x : W1p V U ρ p in 𝓝 0, ∀ z ∈ s, w z + continuousValue p hρ x z ∈ B := by
  -- Restrict the increments to `s` and apply the lemma for bounded continuous functions on `s`.
  have h : Tendsto (fun x : W1p V U ρ p ↦ (continuousValue p hρ x).compContinuous
      ⟨((↑) : s → ℝ × ℝ), continuous_subtypeVal⟩) (𝓝 0) (𝓝 0) :=
    ((BoundedContinuousFunction.continuous_compContinuous _).comp
      (continuousValue p hρ).continuous).tendsto' 0 0 (by ext; simp)
  filter_upwards [h.eventually (BoundedContinuousFunction.eventually_forall_add_mem hc
    (fun z : s ↦ subset_closure (mem_image_of_mem w z.property))
    (isOpen_interior.mem_nhdsSet.2 hB))] with x hx z hz
  exact interior_subset (hx ⟨z, hz⟩)

/-- **Small increments stay in the target set**, for a map `g` on `s` that agrees with `w`, such
as a point of a space of maps in `C(s, V)`. If the closure of the range of `g` is compact and lies
in the interior of `B`, then for all `x ∈ W^{1,p}_0(U, V)` near zero the map `w + ξ` takes values in
`B` on `s`, for the continuous representative `ξ` of `x`. -/
theorem eventually_forall_add_continuousValue_mem_of_forall_apply_eq
    (hρ : HasBoundedGeometry U ρ) {s : Set (ℝ × ℝ)} {B : Set V} {g : s → V}
    (hg : ∀ z, g z = w z) (hc : IsCompact (closure (range g)))
    (hB : closure (range g) ⊆ interior B) :
    ∀ᶠ x : W1p V U ρ p in 𝓝 0, ∀ z ∈ s, w z + continuousValue p hρ x z ∈ B := by
  have hr : w '' s = range g := by
    rw [image_eq_range]
    exact congrArg range (funext fun z ↦ (hg z).symm)
  rw [← hr] at hc hB
  exact eventually_forall_add_continuousValue_mem hρ hc hB

end TauCeti.ConformalSobolev
