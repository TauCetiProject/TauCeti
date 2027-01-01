/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Restricting the target of a partial diffeomorphism

`PartialDiffeomorph.restrOpen` cuts the source of a partial diffeomorphism down to an open set.
This file provides the same operation on the target: `PartialDiffeomorph.restrTarget` restricts a
partial diffeomorphism to the points of its source that it sends into an open set. It is used to
shrink a chart to a neighbourhood described in its coordinates; in particular, every point of a
manifold without boundary has a chart centred at it whose target is a ball.

## Main definitions

* `PartialDiffeomorph.restrTarget`: the restriction of a partial diffeomorphism to the points sent
  into an open set `t`. It has the same forward and inverse maps, source `Φ.source ∩ Φ ⁻¹' t` and
  target `Φ.target ∩ t`.

## Main results

* `TauCeti.exists_partialDiffeomorph_target_eq_ball`: on a manifold without boundary, every point
  has a chart with values in the model vector space which sends it to `0` and whose target is a ball
  around `0`.
-/

public section

open Set
open scoped Manifold

namespace PartialDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {n : WithTop ℕ∞}
  (Φ : PartialDiffeomorph I J M N n) {t : Set N}

/-- The restriction of a partial diffeomorphism to the points of its source that it sends into an
open set `t`: its target is `Φ.target ∩ t`. It is `PartialDiffeomorph.restrOpen` applied to the
inverse. -/
def restrTarget (t : Set N) (ht : IsOpen t) : PartialDiffeomorph I J M N n :=
  (Φ.symm.restrOpen t ht).symm

/-- The restriction to the points sent into `t` has the same forward map. -/
@[simp]
theorem coe_restrTarget (ht : IsOpen t) : ⇑(Φ.restrTarget t ht) = Φ :=
  Φ.symm.coe_restrOpen_symm ht

/-- The restriction to the points sent into `t` has the same inverse map. -/
@[simp]
theorem coe_restrTarget_toPartialEquiv_symm (ht : IsOpen t) :
    ⇑(Φ.restrTarget t ht).toPartialEquiv.symm = Φ.toPartialEquiv.symm :=
  Φ.symm.coe_restrOpen ht

/-- The inverse partial diffeomorphism of the restriction to the points sent into `t` has the
inverse map of `Φ`. Not `@[simp]`, like `PartialDiffeomorph.coe_restrOpen_symm`. -/
theorem coe_restrTarget_symm (ht : IsOpen t) :
    ⇑(Φ.restrTarget t ht).symm = Φ.symm :=
  Φ.symm.coe_restrOpen ht

/-- The source of the restriction to the points sent into `t` is `Φ.source ∩ Φ ⁻¹' t`. -/
@[simp]
theorem restrTarget_source (ht : IsOpen t) :
    (Φ.restrTarget t ht).source = Φ.source ∩ Φ ⁻¹' t :=
  Φ.symm.restrOpen_target ht

/-- The target of the restriction to the points sent into `t` is `Φ.target ∩ t`. -/
@[simp]
theorem restrTarget_target (ht : IsOpen t) :
    (Φ.restrTarget t ht).target = Φ.target ∩ t :=
  Φ.symm.restrOpen_source ht

end PartialDiffeomorph

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (n : WithTop ℕ∞) [IsManifold I n M]

/-- Every point `x` of a `C^n` manifold without boundary has a `C^n` chart with values in the model
vector space which sends `x` to `0` and whose target is a ball around `0`. -/
theorem exists_partialDiffeomorph_target_eq_ball (x : M) :
    ∃ κ : PartialDiffeomorph I 𝓘(𝕜, E) M E n,
      x ∈ κ.source ∧ κ x = 0 ∧ ∃ r > 0, κ.target = Metric.ball 0 r := by
  let φ := (chartAt H x).centeredPartialDiffeomorph (I := I) (n := n)
    (IsManifold.chart_mem_maximalAtlas x) x
  have hxφ : x ∈ φ.source := by simp [φ]
  have hφx : φ x = 0 := (chartAt H x).centeredPartialDiffeomorph_self _ x
  obtain ⟨r, hr, hrφ⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (hφx ▸ φ.map_source hxφ))
  refine ⟨φ.restrTarget (Metric.ball 0 r) Metric.isOpen_ball, ?_,
    by rw [φ.coe_restrTarget, hφx], r, hr, ?_⟩
  · rw [φ.restrTarget_source]
    exact ⟨hxφ, by simpa [hφx] using hr⟩
  · rw [φ.restrTarget_target, inter_eq_right.2 hrφ]

end TauCeti
