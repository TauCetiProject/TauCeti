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
import TauCeti.Analysis.Complex.Conformal.EntireInjection
import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Manifold.Instances.Quotient
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Covering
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

open Filter Function Set
open scoped ContDiff Manifold Topology

open TauCeti.RiemannSurface

namespace IsCoveringMap

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  {p : ℂ → X}

private theorem isLocalDiffeomorph_planeCover (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 p := by
  intro z
  obtain ⟨U, hU, hz, hinj⟩ := hp.isLocalHomeomorph.isLocallyInjective z
  have hnear : ∀ᶠ w in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p w := .of_forall ha
  exact (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt hnear).1
    ((localMultiplicity_eq_one_iff hnear).2 ⟨U, hU.mem_nhds hz, hinj⟩)

/-- Two points of a holomorphic plane covering have the same image exactly when their difference
is a translation period. -/
theorem apply_eq_iff_sub_mem_periods (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) {z w : ℂ} :
    p z = p w ↔ z - w ∈ Function.periods p := by
  rw [Function.mem_periods]
  refine ⟨fun h ↦ ?_, fun h ↦ by simpa only [add_sub_cancel] using h w⟩
  -- Lift the covering through itself with the two choices of starting point.
  have hlocal := isLocalDiffeomorph_planeCover hp ha
  obtain ⟨f, hf, hpf, hfw⟩ := hp.exists_contMDiff_lift hlocal hlocal.contMDiff w h
  obtain ⟨g, ⟨hgz, hpg⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ z w h.symm
  change p ∘ g = p at hpg
  have hgf : g ∘ f = id :=
    hp.eq_of_comp_eq (g.continuous.comp hf.continuous) continuous_id
      (by rw [← Function.comp_assoc, hpg, hpf, Function.comp_id]) w
      (by rw [Function.comp_apply, hfw, hgz, id_eq])
  have hfinj : Injective f := (show LeftInverse g f from congrFun hgf).injective
  obtain ⟨a, b, -, hab⟩ :=
    ((contMDiff_iff_contDiff.mp hf).differentiable one_ne_zero).exists_eq_mul_add_of_injective hfinj
  have ha1 : a = 1 := by
    by_contra hne
    -- An affine lift with linear coefficient different from one has a fixed point.
    let q := b / (1 - a)
    have hq : f q = q := by
      rw [hab]
      dsimp only [q]
      field_simp [sub_ne_zero.mpr (Ne.symm hne)]
      ring
    have hid : f = id := hp.eq_of_comp_eq hf.continuous continuous_id
      (by rwa [Function.comp_id]) q hq
    have hb : b = 0 := by simpa [hab] using congrFun hid 0
    exact hne (by simpa [hab, hb] using congrFun hid 1)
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
    intro b hb
    simpa only [mem_preimage, mem_singleton_iff, zero_add] using (Function.mem_periods.mp hb) 0
  let : DiscreteTopology L := isDiscrete_iff_discreteTopology.mp
    ((isDiscrete_iff_discreteTopology.mpr (hp (p 0)).discreteTopology_fiber).mono hsub)
  let q : ℂ → AddAction.orbitRel.Quotient L ℂ := Quotient.mk _
  have hfiber (z w : ℂ) : q z = q w ↔ p z = p w :=
    (L.orbitRelQuotient_mk_eq_mk_iff).trans (hp.apply_eq_iff_sub_mem_periods ha).symm
  let f := Quotient.lift p fun z w h ↦ (hfiber z w).1 (Quotient.sound h)
  have hq : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 q :=
    TauCeti.isLocalDiffeomorph_addQuotientMk (G := L)
  have hp' := isLocalDiffeomorph_planeCover hp ha
  have hf : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) 1 f := by
    intro u
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective u
    exact (IsLocalDiffeomorphAt.comp_iff_right (f := f) (hq z)).1 (hp' z)
  have hbij : Bijective f :=
    ⟨fun u v h ↦ Quotient.inductionOn₂ u v (fun z w hw ↦ (hfiber z w).2 hw) h,
      fun x ↦ let ⟨z, hz⟩ := hs x; ⟨q z, hz⟩⟩
  exact ⟨inferInstance, hf.diffeomorphOfBijective hbij, fun z ↦ by
    rw [IsLocalDiffeomorph.coe_diffeomorphOfBijective]
    rfl⟩

/-- A surjective holomorphic covering of a compact Riemann surface by the plane induces a
biholomorphism from the complex torus of its translation periods. The periods form a full lattice
in `ℂ`. -/
theorem exists_biholomorph_full_lattice [CompactSpace X] (hp : IsCoveringMap p)
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) p) (hs : Surjective p) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∃ e : AddAction.orbitRel.Quotient L ℂ ≃ₘ^1⟮𝓘(ℂ), 𝓘(ℂ)⟯ X,
        ∀ z : ℂ, e (Quotient.mk _ z) = p z := by
  let L := (Function.periods p).toIntSubmodule
  obtain ⟨hL, e, he⟩ := hp.exists_biholomorph_periods ha hs
  let : CompactSpace (ℂ ⧸ L.toAddSubgroup) :=
    (e.symm.toHomeomorph.trans L.orbitRelQuotientContinuousAddEquiv.toHomeomorph).compactSpace
  exact ⟨L, hL, ⟨AddSubgroup.span_eq_top_of_compactSpace_quotient L.toAddSubgroup⟩,
    e, he⟩

end IsCoveringMap
