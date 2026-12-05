/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.End
public import TauCeti.Geometry.Manifold.Morse.Boundary.Broken.Orientation
public import TauCeti.Geometry.Manifold.Morse.Boundary.OrientingCoordinates
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The orientation near a broken end, read through the leaving coordinate

Let `f` be a Morse function on a compact boundaryless manifold, `X` a Morse–Smale pseudo-gradient
adapted to `f`, and `p`, `q`, `r` critical points with `ind p = ind q + 1 = ind r + 2`, at which
`X` is linear in Morse charts `φp`, `φq`, `φr`, with orientations `op`, `oq`, `or` of their unstable
manifolds. The trajectories from `p` to `r` are recorded by their pairs of points `(y, z)` on two
levels `c₁ > c₂` (`TauCeti.IsAdaptedPseudoGradient.morseTrajectoryPairs`), and the level slice
`S = W^u(p) ∩ W^s(r) ∩ {f = c₁}` of their first points is oriented by `op` and `or`
(`TauCeti.IsAdaptedPseudoGradient.trajectorySpaceOrientation`). This file shows how the orientation
of `S` behaves near a broken pair `x = (x₁, x₂)`, with `x₁` on a trajectory `u` from `p` to `q` and
`x₂` on a trajectory `v` from `q` to `r`.

The comparison is made through the **leaving coordinate** `h y = ℓ (N(φq (Φ_a y)))`, which reads the
coordinates `N` of negative weight in the chart `φq` after a time `a` of linear forward flow of
`x₁`, for a linear form `ℓ` positive on the direction in which `v` leaves `q`. It vanishes at `x₁`
and is positive on the unbroken pairs near `x`
(`IsMorseSmale.eventually_pos_negativeCoord_toChart_flow_nhdsWithin_closure`, in the namespace
`TauCeti.IsAdaptedPseudoGradient`).

* **The derivative of the leaving coordinate along the orientation.** At the unbroken pairs `w` near
  `x`, some positive vector of the tangent line of `S` at `w.1` is one along which `ε h` increases,
  where `ε = ε(u) ε(v)` is the sign of the broken trajectory
  (`IsMorseSmale.eventually_exists_basis_orientation_eq_and_mul_mvfderiv_pos`). The tangent lines
  of `S` tend to the line spanned by the gluing direction `g`, which is oriented by `-ε g`
  (`TauCeti.IsAdaptedPseudoGradient.eventually_trajectorySpaceOrientation_eq_iff_of_broken`), and
  `h` decreases along `g`
  (`eventually_apply_negativeCoord_mvfderiv_unstableFrame_lt_zero_of_trajectoryComparison_eq`, in
  the namespace `TauCeti.IsAdaptedPseudoGradient`); the two are combined by
  `TauCeti.eventually_exists_basis_orientation_eq_and_pos`.
* **The leaving coordinate orders the arcs.** Consequently, near `w.1`, the function `ε h` orders
  `S` as any function increasing along the orientation does
  (`IsMorseSmale.eventually_eventually_mul_lt_iff_and_of_mvfderiv_pos`).

Since `h` is positive on the arcs and vanishes at the broken end, the orientation points into the
compactified space at a broken end of sign `1`, and out of it at a broken end of sign `-1`. This is
the comparison through which the integral Morse boundary squares to zero
(`TauCeti.Geometry.Manifold.Morse.Boundary.SignedDifferential`).

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale`:

* `eventually_exists_basis_orientation_eq_and_mul_mvfderiv_pos`: near a broken pair, positive
  tangent vectors of the arcs increase `ε h`.
* `eventually_eventually_mul_lt_iff_and_of_mvfderiv_pos`: near a broken pair, `ε h` orders the
  arcs as their orientation does.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (the orientation of the compactified space of index-two
  trajectories at its broken ends).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 4 (orientations and the integral Morse complex).
-/

public section

open Filter Function Module Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {p q r : M} {c₁ c₂ : ℝ}
  {φp : MorseChart E f p} {φq : MorseChart E f q} {φr : MorseChart E f r}

/-- The derivative of the leaving coordinate `y ↦ ℓ (N(φq (Φ_a y)))` at a point whose orbit lies in
the chart `φq` at time `a` is `ℓ ∘ N` applied to the derivative of `φq ∘ Φ_a`. -/
theorem mvfderiv_apply_negativeCoord_toChart_flow {a : ℝ} {y : M}
    (hy : hX.flow a y ∈ φq.toChart.source) (ℓ : ({i // φq.weight i < 0} → ℝ) →ₗ[ℝ] ℝ)
    (v : TangentSpace 𝓘(ℝ, E) y) :
    mvfderiv 𝓘(ℝ, E) (fun y ↦ ℓ (φq.negativeCoord (φq.toChart (hX.flow a y)))) y v =
      ℓ (φq.negativeCoord (mvfderiv 𝓘(ℝ, E) (φq.toChart ∘ hX.flow a) y v)) := by
  set L : E →L[ℝ] ℝ := (ℓ ∘ₗ φq.negativeCoord).toContinuousLinearMap
  have hL : (fun y ↦ ℓ (φq.negativeCoord (φq.toChart (hX.flow a y)))) =
      L ∘ (φq.toChart ∘ hX.flow a) := rfl
  have hG := (hX.contMDiffAt_toChart_comp_flow (φ := φq) hy).mdifferentiableAt (by simp)
  rw [hL, mvfderiv_comp_apply y L.mdifferentiableAt hG]
  simp only [mvfderiv_eq_fderiv, L.fderiv, ContinuousLinearMap.comp_apply,
    mvfderiv_apply_eq_mfderiv_apply, ContinuousLinearEquiv.coe_coe,
    NormedSpace.fromTangentSpace_apply]
  -- The argument lies in `TangentSpace 𝓘(ℝ, E) _`, which is `E` only by definition, so `simp`
  -- does not apply `Function.comp_apply` to it.
  simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp]
  exact Function.comp_apply

variable (hφp : ∀ y ∈ φp.toChart.source,
    φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source,
    φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
      fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (hφr : ∀ y ∈ φr.toChart.source,
    φr.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φr.toChart y (X y)) =
      fun i ↦ -(φr.weight i * φr.coord (φr.toChart y) i))
include hφp hφq hφr

namespace IsMorseSmale

/-- **Vectors of the limiting kernel are multiples of the gluing direction.** Let `y₀` lie on a
trajectory from `p` to `q` and `z₀` on one from `q` to `r`, with `ind p = ind q + 1 = ind r + 2`.
A nonzero vector `w` of the kernel of `(id × B₂) ∘ A`, where `A = C_{pq}(y₀)` and
`B = (B₁, B₂) = C_{qr}(z₀)`, is `μ` times a gluing direction `g`, with `A g = (0, w')` and
`B w' = (1, 0)`, for `μ = (B (A w).2).1 ≠ 0`. -/
private theorem exists_ne_zero_trajectoryComparison_eq_of_mem_ker (hMS : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1) {y₀ z₀ : M}
    (hy₀ : y₀ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (hz₀ : z₀ ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) {w : {i // φp.weight i < 0} → ℝ}
    (hw : (ContinuousLinearMap.id ℝ ℝ).prodMap
      ((hX.stableNormal φr z₀).comp (hX.unstableFrame φq z₀)) (hX.trajectoryComparison φp φq y₀ w) =
        0) (hw0 : w ≠ 0) :
    ∃ μ ≠ 0, hX.trajectoryComparison φp φq y₀ (μ⁻¹ • w) =
        (0, μ⁻¹ • (hX.trajectoryComparison φp φq y₀ w).2) ∧
      hX.trajectoryComparison φq φr z₀ (μ⁻¹ • (hX.trajectoryComparison φp φq y₀ w).2) = (1, 0) ∧
      (hX.trajectoryComparison φq φr z₀ (hX.trajectoryComparison φp φq y₀ w).2).1 = μ := by
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.mk_eq_zero] at hw
  set u := (hX.trajectoryComparison φp φq y₀ w).2
  have hA : hX.trajectoryComparison φp φq y₀ w = (0, u) := Prod.ext hw.1 rfl
  set μ := (hX.trajectoryComparison φq φr z₀ u).1
  have hBu : hX.trajectoryComparison φq φr z₀ u = (μ, 0) :=
    Prod.ext rfl (by rw [trajectoryComparison_apply]; exact hw.2)
  have hμ : μ ≠ 0 := by
    intro hμ
    have hu : u = 0 := (bijective_trajectoryComparison hφq hφr hMS hf hqr hz₀).1
      (by rw [hBu, hμ, map_zero, Prod.mk_zero_zero])
    exact hw0 ((bijective_trajectoryComparison hφp hφq hMS hf hpq hy₀).1
      (by rw [hA, hu, map_zero, Prod.mk_zero_zero]))
  refine ⟨μ, hμ, ?_, ?_, rfl⟩
  · rw [map_smul, hA, Prod.smul_mk, smul_zero]
  · rw [map_smul, hBu, Prod.smul_mk, smul_eq_mul, inv_mul_cancel₀ hμ, smul_zero]

variable (hMS : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
  (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
  (hqr : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) f r + 1)
  (h₂₁ : c₂ < c₁) {x : M × M} (hx₁ : x.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
  (hx₂ : x.2 ∈ hX.flow.unstableSet q ∩ hX.flow.stableSet r) {a b : ℝ}
  (ha : a ∈ hX.linearForwardTimes φq x.1) (hb : b ∈ hX.linearBackwardTimes φq x.2)
  (ℓ : ({i // φq.weight i < 0} → ℝ) →ₗ[ℝ] ℝ)
  (hℓ : 0 < ℓ (φq.negativeCoord (φq.toChart (hX.flow (-b) x.2))))
  (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
  (or : Orientation ℝ ({i // φr.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f r)))
include hMS hf hpq hqr h₂₁ hx₁ hx₂ ha hb hℓ

/-- **Positive tangent vectors of the arcs increase the signed leaving coordinate.** Near a broken
pair `x = (x₁, x₂)`, through a trajectory `u` from `p` to `q` and a trajectory `v` from `q` to `r`,
at the unbroken pairs `w` on the levels `c₁ > c₂`, some positive vector of the tangent line of the
space of trajectories at `w.1` is one along which `ε h` increases, where `h` is the leaving
coordinate `y ↦ ℓ (N(φq (Φ_a y)))` and `ε = ε(u) ε(v)` the sign of the broken trajectory. -/
theorem eventually_exists_basis_orientation_eq_and_mul_mvfderiv_pos :
    ∀ᶠ w in 𝓝[hX.morseTrajectoryPairs p r c₁ c₂] x,
      ∀ hC : Surjective (hX.trajectoryComparison φp φr w.1),
        ∃ e : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φr w.1).toLinearMap),
          e.orientation = hX.trajectorySpaceOrientation φp φr op or (by omega) w.1 hC ∧
          0 < ((hX.trajectorySign φp φq op oq hpq x.1 *
              hX.trajectorySign φq φr oq or hqr x.2 : ℤ) : ℝ) *
            mvfderiv 𝓘(ℝ, E) (fun y ↦ ℓ (φq.negativeCoord (φq.toChart (hX.flow a y)))) w.1
              (hX.unstableFrame φp w.1 (e 0)) := by
  have hpq' : p ≠ q := ne_of_manifoldMorseIndex_eq_add_one hpq
  have hqr' : q ≠ r := ne_of_manifoldMorseIndex_eq_add_one hqr
  set l := 𝓝[hX.morseTrajectoryPairs p r c₁ c₂] x
  set ε : ℝ := ((hX.trajectorySign φp φq op oq hpq x.1 *
    hX.trajectorySign φq φr oq or hqr x.2 : ℤ) : ℝ) with hε_def
  have hw : Tendsto (fun w : M × M ↦ w) l (𝓝 x) := nhdsWithin_le_nhds
  have hwP : ∀ᶠ w in l, w ∈ hX.morseTrajectoryPairs p r c₁ c₂ := self_mem_nhdsWithin
  have hw₁ : Tendsto (fun w : M × M ↦ w.1) l (𝓝 x.1) := (continuous_fst.tendsto x).comp hw
  have hw₁S : ∀ᶠ w in l, w.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r :=
    hwP.mono fun _ hw ↦ (hX.mem_morseTrajectoryPairs.1 hw).1
  -- The comparison maps tend to the onto map `G = (id × B₂) ∘ A`, whose kernel is a line.
  have hCL := tendsto_trajectoryComparison_of_tendsto_morseTrajectoryPairs hφq hφp hφr hf h₂₁ hx₁
    hx₂ hqr' ha hb hw hwP
  have hG := surjective_prodMap_comp_trajectoryComparison hφp hφq hφr hMS hf hpq' hqr' hx₁ hx₂
  have hGk := finrank_ker_prodMap_comp_trajectoryComparison hG (by omega)
  -- The times along which the nearby orbits cross the chart of `q`.
  obtain ⟨T, hT, hz⟩ :=
    exists_tendsto_atTop_tendsto_flow_of_tendsto_morseTrajectoryPairs h₂₁ hx₁.2 hx₂.2 hqr' hw hwP
  -- The orbits of the first points lie in the chart of `q` at time `a`.
  have hsrc : ∀ᶠ w in l, hX.flow a w.1 ∈ φq.toChart.source :=
    hw₁.eventually ((hX.flow.continuous continuous_const continuous_id).continuousAt
      |>.preimage_mem_nhds
        (φq.toChart.open_source.mem_nhds ((hX.mem_linearForwardTimes φq).1 ha).1))
  refine eventually_exists_basis_orientation_eq_and_pos hCL hG hGk _
    (fun w v ↦ ε * mvfderiv 𝓘(ℝ, E) (fun y ↦ ℓ (φq.negativeCoord (φq.toChart (hX.flow a y)))) w.1
      (hX.unstableFrame φp w.1 v)) fun e₀ {v} hv ↦ ?_
  -- The vector `e₀ 0` of the limiting kernel is `μ` times a gluing direction.
  obtain ⟨μ, hμ, hAg, hBw, hμdef⟩ := exists_ne_zero_trajectoryComparison_eq_of_mem_ker hφp hφq hφr
    hMS hf hpq hqr hx₁ hx₂ (LinearMap.mem_ker.1 (e₀ 0).property)
    fun h0 ↦ e₀.ne_zero 0 (Submodule.coe_eq_zero.1 h0)
  have hdir :=
    eventually_apply_negativeCoord_mvfderiv_unstableFrame_lt_zero_of_trajectoryComparison_eq hφq
      hφr hφp hf hqr' hx₁.1 ha hx₂ hb (bijective_trajectoryComparison hφq hφr hMS hf hqr hx₂).1
      hAg hBw ℓ hℓ hw₁ (hw₁S.mono fun _ h ↦ h.1)
      ((((continuous_apply 0).tendsto _).comp hv).const_smul μ⁻¹)
  have hor := eventually_trajectorySpaceOrientation_eq_iff_of_broken hφp hφq hφr hMS hf hpq hqr hx₁
    hx₂ op oq or e₀ hw₁ hw₁S hT hz hv
  filter_upwards [hdir, hor, hsrc] with w hdir hor hsrc hCn e he
  rw [hor hCn e he]
  -- The derivative of `h` along `v w 0` is `μ` times a negative number.
  have hD : mvfderiv 𝓘(ℝ, E) (fun y ↦ ℓ (φq.negativeCoord (φq.toChart (hX.flow a y)))) w.1
      (hX.unstableFrame φp w.1 (v w 0)) =
        μ * ℓ (φq.negativeCoord (mvfderiv 𝓘(ℝ, E) (φq.toChart ∘ hX.flow a) w.1
          (hX.unstableFrame φp w.1 (μ⁻¹ • v w 0)))) := by
    rw [mvfderiv_apply_negativeCoord_toChart_flow hsrc, map_smul, map_smul, map_smul, map_smul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hμ, one_mul]
  rw [hD, hμdef, hε_def, Int.cast_mul, ← mul_assoc, neg_mul, neg_pos]
  exact ⟨fun h ↦ mul_pos_of_neg_of_neg h hdir, fun h ↦ neg_of_mul_pos_left h hdir.le⟩

/-- **Near a broken pair, the signed leaving coordinate orders the arcs.** Let `g z` be functions
increasing along the orientation of the level slice `S = W^u(p) ∩ W^s(r) ∩ {f = c₁}` at each of its
points `z`. Near a broken pair `x = (x₁, x₂)` of sign `ε = ε(u) ε(v)`, at the unbroken pairs `w` on
the levels `c₁ > c₂`, the function `ε h`, `h` the leaving coordinate `y ↦ ℓ (N(φq (Φ_a y)))`, orders
`S` near `w.1` as `g w.1` does. -/
theorem eventually_eventually_mul_lt_iff_and_of_mvfderiv_pos {g : M → M → ℝ}
    (hg : ∀ z ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁},
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (g z) z ∧
      ∀ (hC : Surjective (hX.trajectoryComparison φp φr z))
        (e : Basis (Fin 1) ℝ (LinearMap.ker (hX.trajectoryComparison φp φr z).toLinearMap)),
        e.orientation = hX.trajectorySpaceOrientation φp φr op or (by omega) z hC →
        0 < mvfderiv 𝓘(ℝ, E) (g z) z (hX.unstableFrame φp z (e 0))) :
    ∀ᶠ w in 𝓝[hX.morseTrajectoryPairs p r c₁ c₂] x,
      ∀ᶠ y in 𝓝[hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁}] w.1,
        (((hX.trajectorySign φp φq op oq hpq x.1 * hX.trajectorySign φq φr oq or hqr x.2 : ℤ) :
              ℝ) * ℓ (φq.negativeCoord (φq.toChart (hX.flow a w.1))) <
            (hX.trajectorySign φp φq op oq hpq x.1 * hX.trajectorySign φq φr oq or hqr x.2 : ℤ) *
              ℓ (φq.negativeCoord (φq.toChart (hX.flow a y))) ↔ g w.1 w.1 < g w.1 y) ∧
        (((hX.trajectorySign φp φq op oq hpq x.1 * hX.trajectorySign φq φr oq or hqr x.2 : ℤ) :
              ℝ) * ℓ (φq.negativeCoord (φq.toChart (hX.flow a y))) <
            (hX.trajectorySign φp φq op oq hpq x.1 * hX.trajectorySign φq φr oq or hqr x.2 : ℤ) *
              ℓ (φq.negativeCoord (φq.toChart (hX.flow a w.1))) ↔ g w.1 y < g w.1 w.1) := by
  have hpr : p ≠ r := by rintro rfl; omega
  have hε : hX.trajectorySign φp φq op oq hpq x.1 * hX.trajectorySign φq φr oq or hqr x.2 = 1 ∨
      hX.trajectorySign φp φq op oq hpq x.1 * hX.trajectorySign φq φr oq or hqr x.2 = -1 := by
    rcases trajectorySign_eq_one_or_eq_neg_one hφp hφq hMS hf (op := op) (oq := oq) (hpq := hpq)
        hx₁ with h₁ | h₁ <;>
      rcases trajectorySign_eq_one_or_eq_neg_one hφq hφr hMS hf (op := oq) (oq := or)
        (hpq := hqr) hx₂ with h₂ | h₂ <;> simp [h₁, h₂]
  -- The orbits of the first points lie in the chart of `q` at time `a`.
  have hsrc : ∀ᶠ w in 𝓝[hX.morseTrajectoryPairs p r c₁ c₂] x,
      hX.flow a w.1 ∈ φq.toChart.source :=
    (((continuous_fst.tendsto x).mono_left nhdsWithin_le_nhds).eventually
      ((hX.flow.continuous continuous_const continuous_id).continuousAt.preimage_mem_nhds
        (φq.toChart.open_source.mem_nhds ((hX.mem_linearForwardTimes φq).1 ha).1)))
  filter_upwards [eventually_exists_basis_orientation_eq_and_mul_mvfderiv_pos hφp hφq hφr hMS hf
    hpq hqr h₂₁ hx₁ hx₂ ha hb ℓ hℓ op oq or, self_mem_nhdsWithin, hsrc] with w hA hwP hwa
  obtain ⟨hwS, hwc, -⟩ := hX.mem_morseTrajectoryPairs.1 hwP
  have hz : w.1 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet r ∩ {y | f y = c₁} := ⟨hwS, hwc⟩
  obtain ⟨e, he, hpos⟩ := hA (surjective_trajectoryComparison hφp hφr hMS hf hpr hwS)
  exact eventually_mul_lt_iff_and_of_mvfderiv_pos hφp hφr hMS hf (by omega) hz
    ((hX.contMDiffAt_toChart_comp_flow hwa).mdifferentiableAt (by simp)
      |> (ℓ ∘ₗ φq.negativeCoord).toContinuousLinearMap.mdifferentiableAt.comp _)
    (hg _ hz).1 (e 0).property hε hpos ((hg _ hz).2 _ e he)
    (.of_forall fun _ ↦ ⟨Iff.rfl, Iff.rfl⟩)

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
