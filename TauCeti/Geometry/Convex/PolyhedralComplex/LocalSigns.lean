/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralComplex.AmbientSubdivision
import Mathlib.Topology.Instances.Sign
import TauCeti.Analysis.Convex.Polyhedron.SignCell.Interior
import TauCeti.LinearAlgebra.AffineSpace.Codimension
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Local signs at an arrangement wall

At a relative interior point of a wall of a finite affine arrangement, a row that vanishes
there vanishes on the whole wall. If the vanishing rows are oriented positively on a common
direction, they are positive multiples of any wall equation oriented along that direction.
Near the point, all nonzero row signs stay fixed, and the vanishing rows simultaneously take
the sign of the wall equation. In a bounded-degree arrangement for a positively graded Lie
algebra, the degree functional supplies the common direction. This determines how the three
sign factors change across the wall in scattering diagram reconstruction.
The same sign rule describes which closed sign cells meet the relative interior of the wall.

Adapted from `Mei/Geometry/ScatteringDiagram/KS/LocalSigns.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0). See Bridgeland,
*Scattering diagrams, Hall algebras and stability conditions*,
[§3.4](https://arxiv.org/html/1603.00416v4#S3.SS4).
-/

public section

namespace TauCeti.FinitePolyhedralComplex

open Set Filter Topology
open TauCeti.Convex

variable {N V ι : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} [Finite ι]
  {g : ι → (V →ᴬ[ℝ] ℝ)}
  {hg : ∀ j, Toric.IsRationalFunctional h (g j).toAffineMap.linear}
  {P : Set V} {x v : V} {f : V →ᴬ[ℝ] ℝ}

/-- A row that vanishes at a relative interior point of a wall is a positive multiple
of its wall equation if both linear parts are positive on the same direction. -/
theorem exists_pos_smul_eq_of_mem_intrinsicInterior_ofArrangement_wall
    (hP : P ∈ (ofArrangement g hg).walls) (hx : x ∈ intrinsicInterior ℝ P)
    (hf : ∀ y ∈ P, f y = 0) (hfv : 0 < f.toAffineMap.linear v)
    {j : ι} (hj : g j x = 0) (hjv : 0 < (g j).toAffineMap.linear v) :
    ∃ c : ℝ, 0 < c ∧ c • f = g j := by
  let := h.finiteDimensional
  obtain ⟨hcell, hdim⟩ := mem_cellsOfCodimension.mp hP
  obtain ⟨σ, _, rfl⟩ := mem_cells_ofArrangement.mp hcell
  have hjP := (row_eq_zero_iff_forall_of_mem_intrinsicInterior hx j).mp hj
  have hfne : f.toAffineMap.linear ≠ 0 := by
    rintro he
    simp [he] at hfv
  have hjne : (g j).toAffineMap.linear ≠ 0 := by
    rintro he
    simp [he] at hjv
  have hkerf := f.toAffineMap.direction_affineSpan_eq_ker_linear hfne hf hdim
  have hkerj := (g j).toAffineMap.direction_affineSpan_eq_ker_linear hjne hjP hdim
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (Module.Dual.mem_span_singleton_of_ker_le_ker (hkerf.symm.trans hkerj).le)
  have heval : c * f.toAffineMap.linear v = (g j).toAffineMap.linear v := by
    simpa only [LinearMap.smul_apply, smul_eq_mul] using
      congrArg (fun l : V →ₗ[ℝ] ℝ => l v) hc
  refine ⟨c, pos_of_mul_pos_left (heval ▸ hjv) hfv.le, ?_⟩
  apply ContinuousAffineMap.toAffineMap_injective
  apply AffineMap.ext_linear hc (p := x)
  simp [hf x (intrinsicInterior_subset hx), hj]

/-- Near a relative interior point of a wall, the signs of its vanishing rows are given
by the sign of a consistently oriented wall equation, and every other sign is constant. -/
theorem eventually_sign_eq_of_mem_intrinsicInterior_ofArrangement_wall
    (hP : P ∈ (ofArrangement g hg).walls) (hx : x ∈ intrinsicInterior ℝ P)
    (hf : ∀ y ∈ P, f y = 0) (hfv : 0 < f.toAffineMap.linear v)
    (hv : ∀ j, g j x = 0 → 0 < (g j).toAffineMap.linear v) :
    ∀ᶠ y in 𝓝 x, ∀ j, SignType.sign (g j y) =
      if g j x = 0 then SignType.sign (f y) else SignType.sign (g j x) := by
  apply eventually_all.mpr
  intro j
  by_cases hj : g j x = 0
  · obtain ⟨c, hc, heq⟩ :=
      exists_pos_smul_eq_of_mem_intrinsicInterior_ofArrangement_wall hP hx hf hfv hj (hv j hj)
    exact Eventually.of_forall fun y => by
      have hy : c * f y = g j y := by
        simpa only [ContinuousAffineMap.smul_apply, smul_eq_mul] using
          ContinuousAffineMap.congr_fun heq y
      rw [ite_eq_left hj, ← hy, sign_mul, sign_pos hc, one_mul]
  · have hcont := (continuousAt_sign_of_ne_zero hj).comp (g j).continuous.continuousAt
    simpa only [Function.comp_apply, nhds_discrete, tendsto_pure, ite_eq_right hj] using
      hcont.tendsto

/-- The closed sign cells through a relative interior point of a wall are obtained by
assigning a common sign to its vanishing rows and retaining all other row signs. The
common sign zero gives the wall itself, while the other signs give its two sides. -/
theorem mem_closure_signCell_iff_of_mem_intrinsicInterior_ofArrangement_wall
    (hP : P ∈ (ofArrangement g hg).walls) (hx : x ∈ intrinsicInterior ℝ P)
    (hf : ∀ y ∈ P, f y = 0) (hfv : 0 < f.toAffineMap.linear v)
    (hv : ∀ j, g j x = 0 → 0 < (g j).toAffineMap.linear v) (τ : ι → SignType) :
    x ∈ closure (signCell g τ) ↔
      ∃ s : SignType, ∀ j, τ j = if g j x = 0 then s else SignType.sign (g j x) := by
  have hnear := eventually_sign_eq_of_mem_intrinsicInterior_ofArrangement_wall hP hx hf hfv hv
  rw [mem_closure_iff_frequently]
  constructor
  · intro hxτ
    obtain ⟨y, hy, hsign⟩ := (hxτ.and_eventually hnear).exists
    exact ⟨SignType.sign (f y), fun j => (mem_signCell.mp hy j).symm.trans (hsign j)⟩
  · rintro ⟨s, hs⟩
    let γ (t : ℝ) := ((s : ℝ) * t) • v + x
    have hγ : Continuous γ := by fun_prop
    have hlim : Tendsto γ (𝓝[Ioi 0] 0) (𝓝 x) := by
      have hzero : γ 0 = x := by simp [γ]
      rw [← hzero]
      exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    apply hlim.frequently
    refine ((hlim.eventually hnear).and self_mem_nhdsWithin).frequently.mono ?_
    intro t ⟨ht, htpos⟩
    have hfγ : f (γ t) = ((s : ℝ) * t) * f.toAffineMap.linear v := by
      simpa [γ, hf x (intrinsicInterior_subset hx)] using
        f.toAffineMap.map_vadd x (((s : ℝ) * t) • v)
    have hsign : SignType.sign (f (γ t)) = s := by
      rw [hfγ, sign_mul, sign_pos hfv, mul_one, sign_mul, sign_pos htpos, mul_one]
      cases s <;> simp
    exact mem_signCell.mpr fun j => by simpa only [hsign, ← hs j] using ht j

end TauCeti.FinitePolyhedralComplex
