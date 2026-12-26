/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import TauCeti.RepresentationTheory.GroupAlgebra.CharIdempotent
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Character components and character projectors of continuous representations

Let `π` be a continuous representation of a monoid `G` on a topological module `V` over a
commutative ring `k`, let `ι : Δ →* G` be a homomorphism and `ω : Δ →* kˣ` a character. The
`ω`-component of `π` along `ι` is the joint eigenspace
`Representation.charEigenspace (π.toRepresentation.comp ι) ω` of the vectors `v` with
`π (ι d) v = ω(d) v` for every `d ∈ Δ`.

This file shows that the `ω`-component is closed when `V` is T₀. For a finite group `Δ` it defines
the **character projector** `e_ω = (#Δ)⁻¹ ∑_{d ∈ Δ} ω(d)⁻¹ π(ι d)` as a continuous `k`-linear
map (`ContRepresentation.charProjector`), through which the character idempotent
`TauCeti.charIdempotent ω` acts. It is idempotent, takes values in the `ω`-component, has image
the `ω`-component and fixes it as soon as `#Δ` is a unit of `k`, kills the components of the
other characters when `k` is a domain, and commutes with every element of `G` commuting with the
image of `ι`. Here `(#Δ)⁻¹` is `Ring.inverse (#Δ)`, so `e_ω` is `0` unless `#Δ` is a unit.

When `V` carries the `k`-module topology and `#Δ` is a unit of `k`, the character idempotent is a
linear retraction onto the `ω`-component, so the subspace topology of the `ω`-component is its
module topology.

## Main definitions

* `ContRepresentation.charProjector`: the character projector `e_ω` of a continuous
  representation, as a continuous linear map.

## Main results

* `ContRepresentation.isClosed_charEigenspace`: the `ω`-component is closed.
* `ContRepresentation.coe_charProjector`: `e_ω` is the action of `TauCeti.charIdempotent ω`.
* `ContRepresentation.charProjector_charProjector` and `ContRepresentation.range_charProjector`:
  `e_ω` is an idempotent with image the `ω`-component.
* `ContRepresentation.charProjector_apply_of_forall_commute`: `e_ω` commutes with the elements
  commuting with the image of `ι`.
* `Representation.isModuleTopology_charEigenspace`: when `#Δ` is a unit, the joint eigenspaces of
  a representation of `Δ` on a module with the module topology carry the module topology.
-/

public section

noncomputable section

open TauCeti

/-- **Eigenspaces carry the module topology** when the order of the group is a unit: the subspace
topology of the `χ`-eigenspace is its module topology, since the character idempotent of `χ` is a
linear retraction onto it. -/
theorem Representation.isModuleTopology_charEigenspace {k Δ V : Type*} [CommRing k]
    [TopologicalSpace k] [Group Δ] [AddCommGroup V] [Module k V] [TopologicalSpace V]
    [IsModuleTopology k V] (ρ : Representation k Δ V) (χ : Δ →* kˣ)
    (hΔ : IsUnit (Nat.card Δ : k)) : IsModuleTopology k (ρ.charEigenspace χ) := by
  cases finite_or_infinite Δ with
  | inr _ =>
    -- The order of `Δ` is `0`, so `k` is the zero ring and the eigenspace is trivial.
    rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero, isUnit_zero_iff] at hΔ
    have := subsingleton_of_zero_eq_one hΔ
    have := Module.subsingleton k (ρ.charEigenspace χ)
    exact IsModuleTopology.submodule_of_retraction _ 0 fun _ ↦ Subsingleton.elim _ _
  | inl _ =>
    have := Fintype.ofFinite Δ
    exact IsModuleTopology.submodule_of_retraction _
      ((ρ.asAlgebraHom (charIdempotent χ)).codRestrict _
        (asAlgebraHom_charIdempotent_apply_mem ρ χ))
      fun x ↦ Subtype.ext (asAlgebraHom_charIdempotent_apply_of_mem ρ hΔ x.property)

namespace ContRepresentation

variable {k G Δ V : Type*} [CommRing k] [Monoid G] [AddCommGroup V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [Module k V] [ContinuousConstSMul k V] (π : ContRepresentation k G V)

/-- **Character components are closed.** On a T₀ space, the `ω`-component of a continuous
representation along `ι` is closed. -/
theorem isClosed_charEigenspace [T0Space V] [Monoid Δ] (ι : Δ →* G) (ω : Δ →* kˣ) :
    IsClosed (Representation.charEigenspace (π.toRepresentation.comp ι) ω : Set V) := by
  rw [Representation.charEigenspace_def, Submodule.coe_iInf]
  exact isClosed_iInter fun d ↦ ContinuousLinearMap.isClosed_eigenspace (π (ι d)) (ω d)

variable [Group Δ] [Fintype Δ] (ι : Δ →* G) (ω : Δ →* kˣ)

/-- **The character projector** `e_ω = (#Δ)⁻¹ ∑_{d ∈ Δ} ω(d)⁻¹ π(ι d)` of a continuous
representation `π` along `ι : Δ →* G`, as a continuous linear map. It is the action of the
character idempotent `TauCeti.charIdempotent ω` (`ContRepresentation.coe_charProjector`). Here
`(#Δ)⁻¹` is `Ring.inverse (#Δ)`, so `e_ω` is `0` unless `#Δ` is a unit of `k`. -/
def charProjector : V →L[k] V :=
  Ring.inverse (Nat.card Δ : k) • ∑ d : Δ, (((ω d)⁻¹ : kˣ) : k) • π (ι d)

/-- The character projector maps `v` to `(#Δ)⁻¹ ∑_{d ∈ Δ} ω(d)⁻¹ π(ι d) v`. -/
theorem charProjector_apply (v : V) :
    π.charProjector ι ω v =
      Ring.inverse (Nat.card Δ : k) • ∑ d : Δ, (((ω d)⁻¹ : kˣ) : k) • π (ι d) v := by
  simp [charProjector]

/-- The character projector is the action of the character idempotent `e_ω ∈ k[Δ]` through the
restriction of `π` along `ι`. -/
theorem coe_charProjector :
    (π.charProjector ι ω : V →ₗ[k] V) =
      Representation.asAlgebraHom (π.toRepresentation.comp ι) (charIdempotent ω) := by
  rw [Representation.asAlgebraHom_charIdempotent]
  ext v
  simp [charProjector_apply, toMonoidHom_apply]

/-- The character projector takes values in the `ω`-component. -/
theorem charProjector_apply_mem (v : V) :
    π.charProjector ι ω v ∈ Representation.charEigenspace (π.toRepresentation.comp ι) ω := by
  rw [← ContinuousLinearMap.coe_coe, coe_charProjector]
  exact Representation.asAlgebraHom_charIdempotent_apply_mem _ ω v

/-- When `#Δ` is a unit of `k`, the character projector fixes the `ω`-component. -/
theorem charProjector_apply_of_mem (hΔ : IsUnit (Nat.card Δ : k)) {v : V}
    (hv : v ∈ Representation.charEigenspace (π.toRepresentation.comp ι) ω) :
    π.charProjector ι ω v = v := by
  rw [← ContinuousLinearMap.coe_coe, coe_charProjector]
  exact Representation.asAlgebraHom_charIdempotent_apply_of_mem _ hΔ hv

/-- **The character projector is idempotent.** This needs no hypothesis on `#Δ`: when `#Δ` is not
a unit of `k`, the projector is `0`. -/
@[simp]
theorem charProjector_charProjector (v : V) :
    π.charProjector ι ω (π.charProjector ι ω v) = π.charProjector ι ω v := by
  simp only [← ContinuousLinearMap.coe_coe, coe_charProjector]
  rw [← mul_apply_eq_comp, ← map_mul, (isIdempotentElem_charIdempotent ω).eq]

/-- When `#Δ` is a unit of `k`, the image of the character projector is the `ω`-component. -/
theorem range_charProjector (hΔ : IsUnit (Nat.card Δ : k)) :
    LinearMap.range (π.charProjector ι ω).toLinearMap =
      Representation.charEigenspace (π.toRepresentation.comp ι) ω := by
  rw [coe_charProjector]
  exact Representation.range_asAlgebraHom_charIdempotent _ hΔ ω

/-- **Character projectors of distinct characters kill each other's components.** Over a domain,
the character projector of `ω` vanishes on the `η`-component of every character `η ≠ ω`. -/
theorem charProjector_apply_of_mem_of_ne [IsDomain k] {ω η : Δ →* kˣ} (hωη : ω ≠ η) {v : V}
    (hv : v ∈ Representation.charEigenspace (π.toRepresentation.comp ι) η) :
    π.charProjector ι ω v = 0 := by
  rw [← ContinuousLinearMap.coe_coe, coe_charProjector]
  exact Representation.asAlgebraHom_charIdempotent_apply_of_mem_of_ne _ hωη hv

/-- **The character projector commutes with the elements commuting with `Δ`.** If `g` commutes
with every `ι d`, then `e_ω (π g v) = π g (e_ω v)`; for commutative `G` this is every `g`. -/
theorem charProjector_apply_of_forall_commute {g : G} (hg : ∀ d, Commute g (ι d)) (v : V) :
    π.charProjector ι ω (π g v) = π g (π.charProjector ι ω v) := by
  have h := Representation.commute_asAlgebraHom_of_forall_commute (π.toRepresentation.comp ι)
    (fun d ↦ (hg d).map π.toRepresentation) (charIdempotent ω)
  rw [← coe_charProjector] at h
  exact (LinearMap.congr_fun h.eq v).symm

end ContRepresentation
