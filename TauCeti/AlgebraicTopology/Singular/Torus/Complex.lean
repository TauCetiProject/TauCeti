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
import TauCeti.Topology.Homotopy.Homotopic.Translation

/-!
# The action of holomorphic maps of complex tori on first homology

Under the lattice equivalence for integral first homology, a holomorphic map of complex tori acts
by the linear part of its affine lift. Translation on the target is homotopic to the identity,
so removing the translation reduces the result to the naturality of the lattice equivalence.

## Main declaration

* `ContinuousMap.singularHomologyMap_eq_mul_of_apply_mk_eq_mul_add`: the homology action of a
  specified affine lift.
* `ContMDiff.exists_singularHomologyMap_eq_mul`: the affine multiplier gives the induced map
  on lattice displacements.
-/

public section

open TauCeti
open scoped Manifold ContDiff

/-- The action on first homology of a continuous map with a specified affine lift is
multiplication by the linear part of that lift, under the lattice equivalences. -/
theorem ContinuousMap.singularHomologyMap_eq_mul_of_apply_mk_eq_mul_add
    {L L' : Submodule ℤ ℂ} [DiscreteTopology L] [DiscreteTopology L']
    (f : C(AddAction.orbitRel.Quotient L ℂ, AddAction.orbitRel.Quotient L' ℂ))
    {a b : ℂ} (hf_mk : ∀ z, f (Quotient.mk _ z) =
      Quotient.mk (AddAction.orbitRel L' ℂ) (a * z + b)) :
    ∀ c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient L ℂ))).homology 1,
      (L'.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1 f c) : ℂ) =
      a * (L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv c : ℂ) := by
  let p : AddAction.orbitRel.Quotient L' ℂ := Quotient.mk _ (-b)
  let g := (ContinuousMap.addRight p).comp f
  have hg z : g (Quotient.mk _ z) =
      Quotient.mk (AddAction.orbitRel L' ℂ) (a * z) := by
    simp only [g, p, ContinuousMap.comp_apply, ContinuousMap.coe_addRight, hf_mk,
      ← L'.orbitRelQuotient_mk_add, add_neg_cancel_right]
  have htranslation := ContinuousMap.singularHomologyMap_eq_of_homotopic ℤ 1
    (PathConnectedSpace.joined 0 p).homotopic_id_addRight
  have hgmap c : ContinuousMap.singularHomologyMap ℤ 1 g c =
      ContinuousMap.singularHomologyMap ℤ 1 f c := by
    dsimp only [g]
    rw [ContinuousMap.singularHomologyMap_comp, ← htranslation,
      ContinuousMap.singularHomologyMap_id]
  intro c
  rw [← hgmap]
  simpa only [AddMonoidHom.coe_mulLeft] using
    L.toAddSubgroup.orbitRelQuotientFirstHomologyEquiv_singularHomologyMap L'.toAddSubgroup
      (AddMonoidHom.mulLeft a) (continuous_const.mul continuous_id) g hg c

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
  exact ⟨a, f.singularHomologyMap_eq_mul_of_apply_mk_eq_mul_add hf_mk⟩
