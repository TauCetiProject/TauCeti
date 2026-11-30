/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Interior
import TauCeti.Analysis.Convex.FeasibleDirection
import TauCeti.Analysis.Convex.Star
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Convexity
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FixedPoints
import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.Stabilizer

/-!
# Isotropy algebras and faces of the moment polytope

Let a torus `G`, a compact connected commutative Lie group with Lie algebra `𝔤`, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ : M → 𝔤*`, and suppose that `dim M = 2 dim G`; the results below only use
`dim M ≤ 2 dim G`. So `(M, σ, μ)` is a symplectic toric manifold, and its image `Δ = μ(M)` is a
convex polytope (`TauCeti.SmoothTwoForm.IsMomentMap.range_eq_convexHull_image_fixedPoints`).

At a point `x ∈ M`, call `v ∈ 𝔤*` a *two-sided direction* of `Δ` at `μ(x)` when
`μ(x) + ε v` and `μ(x) - ε v` both lie in `Δ` for some `ε > 0`. For a convex polytope these
directions form the direction of the face of `Δ` containing `μ(x)` in its relative interior, a
fact of polytope geometry that the statements below do not use. This file proves that they are
exactly the annihilator `𝔤_x⁰` of the isotropy algebra `𝔤_x = {ξ | ξ_M(x) = 0}`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_dualAnnihilator_isotropy_iff`). Dually, `𝔤_x` consists
of the `ξ` killed by every two-sided direction at `μ(x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.mem_isotropy_iff_forall`). Together with `G_x = exp(𝔤_x)`
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp`), this makes the
stabilizer of every point the subtorus of `G` whose Lie algebra annihilates the two-sided
directions of `Δ` at the image of that point
(`TauCeti.SmoothTwoForm.IsMomentMap.coe_stabilizer_eq_image_mulInvariantExp_setOf_forall`).

The two inclusions use different hypotheses.

* **Every direction in `𝔤_x⁰` is two-sided.** Here neither effectiveness nor the dimension bound
  is needed, only that `G` is connected, so that `Δ = conv μ(M^G)` is the convex hull of a finite
  set. By the characterization of feasible directions of a polytope
  (`Set.Finite.exists_pos_add_smul_mem_convexHull_iff`), `v` is feasible at `μ(x)` as soon as
  `v(ξ) ≥ 0` for every `ξ` such that `ν ↦ ν(ξ)` is minimized over `Δ` at `μ(x)`. Such a `ξ` makes
  `x` a minimum, hence a critical point, of the component `μ^ξ = ⟨μ, ξ⟩`, so `ξ ∈ 𝔤_x`, and
  `v(ξ) = 0` for `v ∈ 𝔤_x⁰`
  (`TauCeti.SmoothTwoForm.IsMomentMap.exists_pos_add_smul_mem_range_of_mem_dualAnnihilator`).
* **Every two-sided direction lies in `𝔤_x⁰`.** If `μ(x) ± v ∈ Δ` and `μ^ξ` is minimized at `x`,
  then `±v(ξ) ≥ 0`, so `v(ξ) = 0`. For an effective action with `dim M ≤ 2 dim G` the `ξ` with
  `μ^ξ` minimized at `x` span `𝔤_x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.span_setOf_isMinOn_eq_isotropy`), so `v` kills `𝔤_x`
  (`TauCeti.SmoothTwoForm.IsMomentMap.mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range`).

Both hypotheses of the second inclusion are needed. Let the circle rotate both factors of
`S² × S²`, with moment map the sum of the two heights and image `[-2, 2]`. The point
`x = (north, south)` is fixed, so `𝔤_x⁰ = 0`, but it maps to the midpoint `0` of the segment, at
which every direction along the segment is two-sided. This action is effective, with
`dim M = 4 > 2 dim G`. Letting `G = S¹ × S¹` act through its first factor instead satisfies the
dimension bound, but is not effective, and has the same fixed point over the midpoint of the
segment `[-2, 2] × {0}`.

## Main results

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsMomentMap`.

* `exists_pos_add_smul_mem_range_of_mem_dualAnnihilator`: every `v ∈ 𝔤_x⁰` points into `Δ` from
  `μ(x)`.
* `mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range`: if `μ(x) + v` and `μ(x) - v` lie in
  `Δ`, then `v ∈ 𝔤_x⁰`.
* `mem_dualAnnihilator_isotropy_iff`: the two-sided directions of `Δ` at `μ(x)` are `𝔤_x⁰`.
* `mem_isotropy_iff_forall`: `𝔤_x` is the annihilator of the two-sided directions of `Δ` at `μ(x)`.
* `coe_stabilizer_eq_image_mulInvariantExp_setOf_forall`: `G_x` is the image under the exponential
  map of the annihilator of the two-sided directions of `Δ` at `μ(x)`.

## References

* T. Delzant, *Hamiltoniens périodiques et images convexes de l'application moment*, Bull. Soc.
  Math. France 116 (1988), 315–339.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Sections 27–28.
* V. Guillemin, *Moment Maps and Combinatorial Invariants of Hamiltonian Tⁿ-spaces*, Progress in
  Mathematics 122, Birkhäuser, 1994, Chapter 1.
-/

public section

noncomputable section

open Module Set
open scoped ContDiff Manifold

namespace TauCeti.SmoothTwoForm.IsMomentMap

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [CommGroup G] [LieGroup I ∞ G] [T2Space G]
  [IsTopologicalGroup G] [CompactSpace G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {M : Type*} [TopologicalSpace M] [ChartedSpace E' M] [IsManifold 𝓘(ℝ, E') ∞ M] [T2Space M]
  [CompactSpace M] [PreconnectedSpace M] [MulAction G M] [ContMDiffSMul I 𝓘(ℝ, E') ∞ G M]
  {σ : SmoothTwoForm 𝓘(ℝ, E') M} {μ : M → Module.Dual ℝ (GroupLieAlgebra I G)}

omit [IsTopologicalGroup G] in
/-- **Directions annihilating the isotropy algebra point into the moment polytope.** Let a compact
connected commutative Lie group `G` act smoothly on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`. If `v ∈ 𝔤*` vanishes on the
isotropy algebra `𝔤_x`, then `μ(x) + ε v ∈ μ(M)` for some `ε > 0`. -/
theorem exists_pos_add_smul_mem_range_of_mem_dualAnnihilator [I.Boundaryless] [PreconnectedSpace G]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ) {x : M}
    {v : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hv : v ∈ Submodule.dualAnnihilator
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule) :
    ∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ := by
  have : ConnectedSpace M := { toNonempty := ⟨x⟩ }
  have hrange := h.range_eq_convexHull_image_fixedPoints hσ hG
  rw [hrange]
  refine (h.finite_image_fixedPoints.exists_pos_add_smul_mem_convexHull_iff
    (hrange ▸ mem_range_self x)).2 fun f hf ↦ ?_
  -- A functional on `𝔤*` is evaluation at some `ξ ∈ 𝔤`.
  obtain ⟨ξ, rfl⟩ := (Module.evalEquiv ℝ (GroupLieAlgebra I G)).surjective f
  simp only [Module.evalEquiv_apply, Module.Dual.eval_apply] at hf ⊢
  -- The component `μ^ξ` is minimized at `x`, so `ξ ∈ 𝔤_x` and `v ξ = 0`.
  have hmin : IsMinOn (fun y ↦ μ y ξ) univ x := isMinOn_iff.2 fun y _ ↦ by
    have hy : μ y ∈ convexHull ℝ (μ '' MulAction.fixedPoints G M) := hrange ▸ mem_range_self y
    exact convexHull_min (fun ν hν ↦ hf ν hν)
      (convex_halfSpace_ge (Module.Dual.eval ℝ _ ξ).isLinear (μ x ξ)) hy
  have hξ : ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x :=
    (h.mem_criticalPoints_iff_mem_isotropy (hσ.isNondegenerate.nondegenerate_bilinFormAt x) ξ).1
      (IsLocalMin.mem_criticalPoints (hmin.isLocalMin Filter.univ_mem)
        BoundarylessManifold.isInteriorPoint)
  exact ((Submodule.mem_dualAnnihilator v).1 hv ξ hξ).ge

/-- **Two-sided directions of the moment polytope annihilate the isotropy algebra.** Let a compact
commutative Lie group `G` act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. If
`μ(x) + v` and `μ(x) - v` both lie in `μ(M)`, then `v ∈ 𝔤*` vanishes on the isotropy algebra
`𝔤_x`. -/
theorem mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {v : Module.Dual ℝ (GroupLieAlgebra I G)}
    (hadd : μ x + v ∈ range μ) (hsub : μ x - v ∈ range μ) :
    v ∈ Submodule.dualAnnihilator
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule := by
  obtain ⟨y, hy⟩ := hadd
  obtain ⟨z, hz⟩ := hsub
  -- `v` kills every `ξ` whose component `μ^ξ` is minimized at `x`, and these span `𝔤_x`.
  refine (Submodule.mem_dualAnnihilator v).2 fun ξ hξ ↦ ?_
  rw [← h.span_setOf_isMinOn_eq_isotropy hσ hG hdim x] at hξ
  refine Submodule.span_le (p := LinearMap.ker v).2 (fun η hη ↦ ?_) hξ
  have hη' : IsMinOn (fun y ↦ μ y η) univ x := hη
  have hy' := isMinOn_iff.1 hη' y (mem_univ y)
  have hz' := isMinOn_iff.1 hη' z (mem_univ z)
  simp only [hy, hz, LinearMap.add_apply, LinearMap.sub_apply] at hy' hz'
  exact le_antisymm (by linarith) (by linarith)

/-- **The two-sided directions of a moment polytope.** Let a compact connected commutative Lie
group `G`, a torus, act smoothly and effectively on a compact connected symplectic manifold
`(M, σ)` without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. Then
`v ∈ 𝔤*` vanishes on the isotropy algebra `𝔤_x` exactly when `μ(x) + ε v` and `μ(x) - ε v` both
lie in `μ(M)` for some `ε > 0`. -/
theorem mem_dualAnnihilator_isotropy_iff [I.Boundaryless] [PreconnectedSpace G] [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {v : Module.Dual ℝ (GroupLieAlgebra I G)} :
    v ∈ Submodule.dualAnnihilator
      ((InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x).toSubmodule ↔
      ∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ ∧ μ x - ε • v ∈ range μ := by
  refine ⟨fun hv ↦ ?_, fun ⟨ε, hε, hadd, hsub⟩ ↦ ?_⟩
  · obtain ⟨ε₁, hε₁, h₁⟩ := h.exists_pos_add_smul_mem_range_of_mem_dualAnnihilator hσ hG hv
    obtain ⟨ε₂, hε₂, h₂⟩ :=
      h.exists_pos_add_smul_mem_range_of_mem_dualAnnihilator hσ hG (neg_mem hv)
    -- Shrink both steps to the smaller one, inside the convex image.
    have : ConnectedSpace M := { toNonempty := ⟨x⟩ }
    have hstar := (h.convex_range hσ hG).starConvex (mem_range_self x)
    have hm := (lt_min hε₁ hε₂).le
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
      hstar.add_smul_mem_of_le h₁ hm (min_le_left _ _), ?_⟩
    simpa [sub_eq_add_neg] using
      hstar.add_smul_mem_of_le h₂ hm (min_le_right _ _)
  · have h := h.mem_dualAnnihilator_of_add_mem_range_of_sub_mem_range hσ hG hdim hadd hsub
    exact (Submodule.smul_mem_iff _ hε.ne').1 h

/-- **The isotropy algebra is the annihilator of the two-sided directions of the moment
polytope.** Let a compact connected commutative Lie group `G`, a torus, act smoothly and
effectively on a compact connected symplectic manifold `(M, σ)` without boundary, preserving `σ`,
with moment map `μ`, and with `dim M ≤ 2 dim G`. Then `ξ ∈ 𝔤` lies in the isotropy algebra `𝔤_x`
exactly when `v(ξ) = 0` for every `v ∈ 𝔤*` such that `μ(x) + ε v` and `μ(x) - ε v` both lie in
`μ(M)` for some `ε > 0`. -/
theorem mem_isotropy_iff_forall [I.Boundaryless] [PreconnectedSpace G] [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) {x : M} {ξ : GroupLieAlgebra I G} :
    ξ ∈ (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M).isotropy x ↔
      ∀ v : Module.Dual ℝ (GroupLieAlgebra I G),
        (∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ ∧ μ x - ε • v ∈ range μ) → v ξ = 0 := by
  simp_rw [← h.mem_dualAnnihilator_isotropy_iff hσ hG hdim]
  rw [← LieSubalgebra.mem_toSubmodule]
  exact (SetLike.ext_iff.1 Subspace.dualAnnihilator_dualCoannihilator_eq ξ).symm.trans
    (Submodule.mem_dualCoannihilator ξ)

/-- **Isotropy subtori over the moment polytope.** Let a compact connected commutative Lie group
`G`, a torus, act smoothly and effectively on a compact connected symplectic manifold `(M, σ)`
without boundary, preserving `σ`, with moment map `μ`, and with `dim M ≤ 2 dim G`. The stabilizer
of `x` is the image under the exponential map of the `ξ ∈ 𝔤` killed by every `v ∈ 𝔤*` such that
`μ(x) + ε v` and `μ(x) - ε v` both lie in `μ(M)` for some `ε > 0`. -/
theorem coe_stabilizer_eq_image_mulInvariantExp_setOf_forall [I.Boundaryless]
    [PreconnectedSpace G] [FaithfulSMul G M]
    (h : σ.IsMomentMap (InfinitesimalAction.fundamental I G 𝓘(ℝ, E') M) μ)
    (hσ : σ.IsSymplectic)
    (hG : ∀ g : G, SmoothForm.mpullback (fun x : M ↦ g • x)
      (ContMDiffSMul.contMDiff_const_smul (I := I) g) σ = σ)
    (hdim : finrank ℝ E' ≤ 2 * finrank ℝ E) (x : M) :
    (MulAction.stabilizer G x : Set G) =
      mulInvariantExp '' {ξ : GroupLieAlgebra I G | ∀ v : Module.Dual ℝ (GroupLieAlgebra I G),
        (∃ ε : ℝ, 0 < ε ∧ μ x + ε • v ∈ range μ ∧ μ x - ε • v ∈ range μ) → v ξ = 0} := by
  rw [h.coe_stabilizer_eq_image_mulInvariantExp hσ hG hdim x]
  congr 1
  ext ξ
  exact h.mem_isotropy_iff_forall hσ hG hdim

end TauCeti.SmoothTwoForm.IsMomentMap
