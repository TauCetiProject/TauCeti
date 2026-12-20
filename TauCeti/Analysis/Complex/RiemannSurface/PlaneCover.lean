/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import TauCeti.Algebra.Group.Periods
public import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Fiber
import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import TauCeti.Topology.Algebra.Module.CompactQuotient
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Holomorphic coverings by the complex plane

Deck transformations of a holomorphic covering by `ℂ` are translations. Indeed, they are
injective entire maps and hence affine. If its linear coefficient differs from `1`, a deck
transformation has a fixed point. Uniqueness of lifts then makes it the identity. The translation
periods thus describe the fibers. For any plane covering, the periods form a discrete subgroup
because they lie in the fiber over the image of zero. For a surjective holomorphic covering,
`IsLocalDiffeomorph.diffeomorphOfSameFibers` gives a biholomorphism from the quotient by the periods
to the base. If the base is also compact, the periods span `ℂ` over `ℝ`.

## Main declarations

* `IsCoveringMap.discreteTopology_periods` supplies discreteness for the period subgroup.
* `IsCoveringMap.apply_eq_add_apply_zero_of_comp_eq` expresses a deck transformation as
  translation by its value at zero.
* `IsCoveringMap.apply_eq_iff_sub_mem_periods` characterizes the fibers in terms of periods.
* `IsCoveringMap.periodsBiholomorph` gives a biholomorphism from the quotient by the
  translation periods of a surjective holomorphic plane covering to the base.
* `IsCoveringMap.periodsBiholomorph_mk` sends the class of a point to its image under the covering.
* `IsCoveringMap.periodsBiholomorph_symm_apply` sends the image of a point back to its class.
* `IsCoveringMap.isZLattice_periods` gives the lattice property when the base is compact.

## References

The plane deck, quotient and compactness arguments follow the contributors to
[lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/tree/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85),
released under the [Apache 2.0 license](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
See [PlaneUniversalDeck](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Covering/PlaneUniversalDeck.lean#L288),
[PlaneCoverQuotient](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Covering/PlaneCoverQuotient.lean#L114),
and [CompactCoverModels](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Uniformization/CompactCoverModels.lean#L62).
-/

public noncomputable section

open Function Set
open scoped ContDiff Manifold Topology

namespace IsCoveringMap

variable {X : Type*} [TopologicalSpace X] {p : ℂ → X}

/-- The translation period subgroup of a plane covering is discrete. -/
theorem discreteTopology_periods (hp : IsCoveringMap p) :
    DiscreteTopology (Function.periods p).toIntSubmodule := by
  refine DiscreteTopology.of_subset (hp (p 0)).discreteTopology_fiber ?_
  rw [AddSubgroup.coe_toIntSubmodule]
  exact fun _ h ↦ (Function.mem_periods.mp h).eq

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- A deck transformation of a holomorphic plane covering is translation by its value at zero. -/
theorem apply_eq_add_apply_zero_of_comp_eq (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) {f : ℂ ≃ₜ ℂ} (hpf : p ∘ f = p) (z : ℂ) :
    f z = z + f 0 := by
  have hlocal := ha.isLocalDiffeomorph_of_isLocallyInjective hp.isLocalHomeomorph.isLocallyInjective
  have hf := (hlocal.comp_contMDiff_iff f.continuous).1 (by
    rw [hpf]
    exact hlocal.contMDiff)
  obtain ⟨a, b, ha0, hab⟩ :=
    ((contMDiff_iff_contDiff.mp hf).differentiable one_ne_zero).exists_eq_mul_add_of_injective
      f.injective
  have ha1 : a = 1 := by
    by_contra hne
    let g : TauCeti.AffineGroup ℂ := ⟨Multiplicative.ofAdd b, Units.mk0 a ha0⟩
    have hg : g.right ≠ 1 := fun h ↦ hne (by
      simpa only [g, Units.val_mk0, Units.val_one] using congrArg Units.val h)
    have hgf (u : ℂ) : g • u = f u := by
      simp only [TauCeti.AffineGroup.smul_def, g, toAdd_ofAdd, Units.val_mk0, hab u]
      exact add_comm _ _
    obtain ⟨q, hq, -⟩ := TauCeti.AffineGroup.existsUnique_smul_eq_self hg
    have hid : (f : ℂ → ℂ) = id := hp.eq_of_comp_eq f.continuous continuous_id
      (by rwa [Function.comp_id]) q ((hgf q).symm.trans hq)
    have hg1 : g = 1 := eq_of_smul_eq_smul (α := ℂ) fun u ↦ by
      rw [hgf, hid, id_eq, one_smul]
    exact hg (by simpa only [SemidirectProduct.one_right] using congrArg (·.right) hg1)
  simp only [hab, ha1, one_mul, zero_add]

/-- Two points of a holomorphic plane covering have the same image exactly when their difference
is a translation period. -/
theorem apply_eq_iff_sub_mem_periods (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) {z w : ℂ} :
    p z = p w ↔ z - w ∈ Function.periods p := by
  rw [Function.mem_periods]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [add_sub_cancel] using h w⟩
  obtain ⟨f, hfw, hpf⟩ := hp.exists_homeomorph_comp_eq_of_simplyConnectedSpace hp (e₀ := w) rfl h
  have hform := hp.apply_eq_add_apply_zero_of_comp_eq ha hpf
  have hb : f 0 = z - w := by rw [← hfw, hform w, add_sub_cancel_left]
  intro u
  rw [← hb, ← hform u]
  exact congrFun hpf u

/-- The given surjective holomorphic covering by the plane induces a biholomorphism from the
orbit quotient by its translation periods to the base. -/
def periodsBiholomorph (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hs : Surjective p) :
    letI := hp.discreteTopology_periods
    AddAction.orbitRel.Quotient (Function.periods p).toIntSubmodule ℂ ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ X := by
  letI := hp.discreteTopology_periods
  let L := (Function.periods p).toIntSubmodule
  let q : ℂ → AddAction.orbitRel.Quotient L ℂ := Quotient.mk _
  have hfiber (z w : ℂ) : p z = p w ↔ q z = q w := by
    dsimp only [q]
    rw [L.orbitRelQuotient_mk_eq_mk_iff]
    dsimp only [L]
    rw [← SetLike.mem_coe, AddSubgroup.coe_toIntSubmodule, SetLike.mem_coe]
    exact hp.apply_eq_iff_sub_mem_periods ha
  have hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 q :=
    TauCeti.isLocalDiffeomorph_addQuotientMk (G := L)
  have hp' := ha.isLocalDiffeomorph_of_isLocallyInjective hp.isLocalHomeomorph.isLocallyInjective
  exact IsLocalDiffeomorph.diffeomorphOfSameFibers Quotient.mk_surjective hfiber hs hq hp'

/-- The period quotient biholomorphism sends the class of `z` to its covering image `p z`. -/
@[simp]
theorem periodsBiholomorph_mk (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hs : Surjective p) (z : ℂ) :
    letI := hp.discreteTopology_periods
    hp.periodsBiholomorph ha hs (Quotient.mk _ z) = p z := by
  let := hp.discreteTopology_periods
  rw [periodsBiholomorph, IsLocalDiffeomorph.diffeomorphOfSameFibers_apply]

/-- The inverse period quotient biholomorphism sends `p z` to the class of `z`. -/
@[simp]
theorem periodsBiholomorph_symm_apply (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hs : Surjective p) (z : ℂ) :
    letI := hp.discreteTopology_periods
    (hp.periodsBiholomorph ha hs).symm (p z) = Quotient.mk _ z := by
  let := hp.discreteTopology_periods
  rw [periodsBiholomorph, IsLocalDiffeomorph.diffeomorphOfSameFibers_symm_apply]

/-- The translation periods of a surjective holomorphic plane covering of a compact surface
form a lattice spanning `ℂ` over `ℝ`. -/
theorem isZLattice_periods [CompactSpace X] (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hs : Surjective p) :
    letI := hp.discreteTopology_periods
    IsZLattice ℝ (Function.periods p).toIntSubmodule := by
  let := hp.discreteTopology_periods
  let L := (Function.periods p).toIntSubmodule
  let e := hp.periodsBiholomorph ha hs
  -- The quotients by `L` and `L.toAddSubgroup` have definitionally equal types and topologies.
  let eQuot : AddAction.orbitRel.Quotient L ℂ ≃ₜ (ℂ ⧸ L.toAddSubgroup) :=
    L.orbitRelQuotientContinuousAddEquiv.toHomeomorph
  let : CompactSpace (ℂ ⧸ L.toAddSubgroup) := (e.symm.toHomeomorph.trans eQuot).compactSpace
  refine ⟨?_⟩
  simpa only [Submodule.coe_toAddSubgroup] using
    AddSubgroup.span_eq_top_of_compactSpace_quotient (𝕜 := ℝ) L.toAddSubgroup

end IsCoveringMap
