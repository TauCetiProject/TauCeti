/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.Instances.Quotient
import TauCeti.Analysis.Complex.RiemannSurface.ComplexTorus

/-!
# The action of holomorphic maps of complex tori on first homology

Affine classification gives a lift `z ↦ a * z + b` for a holomorphic map from a full-lattice
torus to a discrete-submodule quotient of `ℂ`. Under the lattice equivalences, the induced map
on integral first homology is multiplication by `a`, by
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap_of_affine`. A holomorphic
self-map homotopic to the identity is therefore a translation.

## Main declarations

* `ContMDiff.exists_singularHomologyMap_eq_mul`: the affine multiplier gives the induced map
  on lattice displacements.
* `ContMDiff.exists_eq_add_of_homotopic_id`: a holomorphic self-map homotopic to the identity
  is a translation.

## References

* Imayoshi and Taniguchi, *An Introduction to Teichmüller Spaces*, §1.2.
* shuxuezhuyi's Lean Low-Dimensional Topology development:
  [TorusAffineLift](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusAffineLift.lean)
  and [TorusMarkedHomotopy](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Euclidean/TorusMarkedHomotopy.lean),
  released under the [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
  These formal sources motivate affine lifts and homotopy invariance of period displacements;
  the proofs here use Tau Ceti's affine classification and singular homology equivalence.
-/

public section

open TauCeti
open scoped Manifold ContDiff

/-- For a holomorphic map of lattice quotients of `ℂ`, its map on integral first homology
acts under the lattice equivalences by multiplication by its affine multiplier. -/
theorem ContMDiff.exists_singularHomologyMap_eq_mul
    {L L' : Submodule ℤ ℂ} [DiscreteTopology L] [DiscreteTopology L'] [IsZLattice ℝ L]
    {n : ℕ∞ω} {f : C(AddAction.orbitRel.Quotient L ℂ, AddAction.orbitRel.Quotient L' ℂ)}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n f) (hn : n ≠ 0) :
    ∃ a : ℂ,
      ∀ c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L ℂ))).homology 1,
      (L'.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1 f c) : ℂ) =
      a * (L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv c : ℂ) := by
  obtain ⟨a, b, -, hf_mk⟩ := hf.exists_apply_mk_eq_mul_add hn
  refine ⟨a, fun c ↦ ?_⟩
  simpa only [AddMonoidHom.coe_mulLeft] using
    L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap_of_affine
      L'.toAddSubgroup (AddMonoidHom.mulLeft a) (continuous_const.mul continuous_id) f b hf_mk c

/-- A holomorphic self-map of a full-lattice complex torus which is homotopic to the identity
is translation by a point of the torus. -/
theorem ContMDiff.exists_eq_add_of_homotopic_id
    {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L] {n : ℕ∞ω}
    {f : C(AddAction.orbitRel.Quotient L ℂ, AddAction.orbitRel.Quotient L ℂ)}
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) n f) (hn : n ≠ 0)
    (h : (ContinuousMap.id _).Homotopic f) :
    ∃ p : AddAction.orbitRel.Quotient L ℂ, ∀ x, f x = x + p := by
  obtain ⟨a, b, -, hfa⟩ := hf.exists_apply_mk_eq_mul_add hn
  have hL : L ≠ ⊥ := fun hL ↦ by
    simpa [hL] using (IsZLattice.span_top (K := ℝ) (L := L))
  obtain ⟨l, hl, hl0⟩ := L.ne_bot_iff.mp hL
  let e := L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
  have hmap := L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap_of_affine
    L.toAddSubgroup (AddMonoidHom.mulLeft a) (continuous_const.mul continuous_id) f b hfa
    (e.symm ⟨l, hl⟩)
  rw [← ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1 h,
    ContinuousMap.singularHomologyMap_id] at hmap
  have he : L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv (e.symm ⟨l, hl⟩) = ⟨l, hl⟩ :=
    e.apply_symm_apply ⟨l, hl⟩
  have ha : a = 1 := mul_right_cancel₀ hl0 (by
    simpa only [AddMonoidHom.coe_mulLeft, one_mul, he] using hmap.symm)
  refine ⟨_root_.Quotient.mk _ b, fun x ↦ ?_⟩
  induction x using Quotient.inductionOn with | h z =>
    simpa only [ha, one_mul, L.orbitRelQuotient_mk_add] using hfa z
