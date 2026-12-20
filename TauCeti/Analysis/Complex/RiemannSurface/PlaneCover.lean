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
import TauCeti.Data.Setoid.Basic
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import TauCeti.Topology.Algebra.Module.CompactQuotient
import TauCeti.Topology.Algebra.Module.Quotient

/-!
# Holomorphic coverings by the complex plane

Deck transformations of a holomorphic covering by `ℂ` are translations. Indeed, they are
injective entire maps and hence affine. An affine map with linear coefficient different from
`1` has a fixed point, and uniqueness of lifts then makes it the identity. The translation
periods thus describe the fibers and form a discrete subgroup. A surjective covering induces a
biholomorphism from the quotient by this subgroup. If the covering is surjective and the base is
compact, the subgroup spans `ℂ` over `ℝ` and is a full lattice.

## Main declarations

* `IsCoveringMap.apply_eq_iff_sub_mem_periods`: the translation periods describe the fibers.
* `IsCoveringMap.exists_biholomorph_periods`: the quotient by the translation
  periods of a surjective holomorphic plane covering is biholomorphic to the base.
* `IsCoveringMap.exists_biholomorph_full_lattice`: the translation periods of such a covering
  of a compact surface form a full lattice, and the covering induces a biholomorphism.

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

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {p : ℂ → X}

/-- Two points of a holomorphic plane covering have the same image exactly when their difference
is a translation period. -/
theorem apply_eq_iff_sub_mem_periods (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) {z w : ℂ} :
    p z = p w ↔ z - w ∈ Function.periods p := by
  rw [Function.mem_periods]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [add_sub_cancel] using h w⟩
  have hlocal := ha.isLocalDiffeomorph_of_isLocallyInjective hp.isLocalHomeomorph.isLocallyInjective
  obtain ⟨f, hfw, hpf⟩ := hp.exists_homeomorph_comp_eq_of_simplyConnectedSpace hp (e₀ := w) rfl h
  have hf := (hlocal.comp_contMDiff_iff f.continuous).1 (by
    rw [hpf]
    exact hlocal.contMDiff)
  obtain ⟨a, b, ha0, hab⟩ :=
    ((contMDiff_iff_contDiff.mp hf).differentiable one_ne_zero).exists_eq_mul_add_of_injective
      f.injective
  have ha1 : a = 1 := by
    by_contra hne
    let g : TauCeti.AffineGroup ℂ := ⟨Multiplicative.ofAdd b, Units.mk0 a ha0⟩
    have hg : g.right ≠ 1 := ne_of_apply_ne (fun u : ℂˣ ↦ (u : ℂ)) hne
    have hgf (u : ℂ) : g • u = f u := by
      rw [TauCeti.AffineGroup.smul_def, hab, add_comm]
      rfl
    obtain ⟨q, hq, -⟩ := TauCeti.AffineGroup.existsUnique_smul_eq_self hg
    have hid : (f : ℂ → ℂ) = id := hp.eq_of_comp_eq f.continuous continuous_id
      (by rwa [Function.comp_id]) q ((hgf q).symm.trans hq)
    have hg1 : g = 1 := eq_of_smul_eq_smul (α := ℂ) fun u ↦ by
      rw [hgf, hid, id_eq, one_smul]
    exact hg (by simpa only [SemidirectProduct.one_right] using congrArg (·.right) hg1)
  have hform (u : ℂ) : f u = u + b := by simp [hab, ha1]
  have hb : b = z - w := eq_sub_iff_add_eq.mpr (by simpa [add_comm, ← hform] using hfw)
  intro u
  rw [← hb, ← hform]
  exact congrFun hpf u

/-- The given surjective holomorphic covering by the plane induces a biholomorphism from the
quotient by its translation periods. -/
theorem exists_biholomorph_periods (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hs : Surjective p) :
    ∃ (_ : DiscreteTopology (Function.periods p).toIntSubmodule)
      (e : AddAction.orbitRel.Quotient (Function.periods p).toIntSubmodule ℂ ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ X),
      ∀ z : ℂ, e (Quotient.mk _ z) = p z := by
  let L := (Function.periods p).toIntSubmodule
  -- Each period lies in the discrete fiber over `p 0`.
  have hsub : (L : Set ℂ) ⊆ p ⁻¹' {p 0} := by
    rw [AddSubgroup.coe_toIntSubmodule]
    exact fun _ hb ↦ (Function.mem_periods.mp hb).eq
  let : DiscreteTopology L := DiscreteTopology.of_subset (hp (p 0)).discreteTopology_fiber hsub
  let q : ℂ → AddAction.orbitRel.Quotient L ℂ := Quotient.mk _
  have hfiber (z w : ℂ) : q z = q w ↔ p z = p w :=
    (L.orbitRelQuotient_mk_eq_mk_iff).trans (hp.apply_eq_iff_sub_mem_periods ha).symm
  let f : AddAction.orbitRel.Quotient L ℂ ≃ X :=
    (Quotient.congrRight fun z w ↦ Quotient.eq.symm.trans
      ((hfiber z w).trans Setoid.ker_def.symm)).trans (Setoid.quotientKerEquivOfSurjective p hs)
  have hcomp : (f : AddAction.orbitRel.Quotient L ℂ → X) ∘ q = p := by
    funext z
    simp only [Function.comp_apply, q, f, Equiv.trans_apply, Quotient.congrRight_mk,
      Setoid.quotientKerEquivOfSurjective, Setoid.quotientKerEquivOfRightInverse_apply,
      Setoid.kerLift_mk]
  have hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 q :=
    TauCeti.isLocalDiffeomorph_addQuotientMk (G := L)
  have hp' := ha.isLocalDiffeomorph_of_isLocallyInjective hp.isLocalHomeomorph.isLocallyInjective
  rw [← hcomp] at hp'
  have hf : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 f := by
    intro u
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective u
    exact (IsLocalDiffeomorphAt.comp_iff_right (f := f) (hq z)).1 (hp' z)
  exact ⟨inferInstance, hf.diffeomorphOfBijective f.bijective, fun z ↦ by
    rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
    exact congrFun hcomp z⟩

/-- A surjective holomorphic covering of a compact Riemann surface by the plane induces a
biholomorphism from the complex torus of its translation periods. The periods form a full lattice
in `ℂ`. -/
theorem exists_biholomorph_full_lattice [CompactSpace X] (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hs : Surjective p) :
    ∃ (_ : DiscreteTopology (Function.periods p).toIntSubmodule),
      IsZLattice ℝ (Function.periods p).toIntSubmodule ∧
      ∃ e : AddAction.orbitRel.Quotient (Function.periods p).toIntSubmodule ℂ ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ X,
        ∀ z : ℂ, e (Quotient.mk _ z) = p z := by
  let L := (Function.periods p).toIntSubmodule
  obtain ⟨hL, e, he⟩ := hp.exists_biholomorph_periods ha hs
  let : CompactSpace (ℂ ⧸ L.toAddSubgroup) :=
    (e.symm.toHomeomorph.trans L.orbitRelQuotientContinuousAddEquiv.toHomeomorph).compactSpace
  exact ⟨hL, ⟨AddSubgroup.span_eq_top_of_compactSpace_quotient L.toAddSubgroup⟩,
    e, he⟩

end IsCoveringMap
