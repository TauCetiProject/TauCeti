/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Commutator.Heisenberg
public import TauCeti.GroupTheory.FixedSubgroup
public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Unitary.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.ClosedImmersion

/-!
# Twisted root groups of classes of roots of type `A₂`

Let `D` be a Chevalley datum, `A` a commutative ring, and `F` an endomorphism of `D.points A`
acting on root elements by `F (x_δ(u)) = x_{ρ δ}(ε_δ φ(u))`, for a permutation `ρ` of the roots, a
ring endomorphism `φ` of `A` and scalars `ε_δ`. The Steinberg endomorphisms composed of a graph
automorphism and a Frobenius map are of this kind.

Let `α` and `β` be roots exchanged by `ρ` whose sum `γ = α + β` is a root fixed by `ρ`, while
`2α + β` and `α + 2β` are not roots. The root subgroups of the class `{α, β, γ}` do not commute:
they generate the image of the Heisenberg group over `A` under

  `Θ (x, y, z) = x_β(y) * x_α(x) * x_γ(N z)`,

with `N = N_{α,β}` the structure constant
(`TauCeti.DynkinType.ChevalleyDatum.heisenbergHom`). This file computes `F` on that image and
determines the **twisted root group** `fixedSubgroup F ⊓ D.subsystemPoints {α, β, γ} A` of the
class. These are the classes of type `A₂` of the twisted groups of type `²A₂ₙ`, and their twisted
root groups have the shape of the root groups of the unitary group `SU₃`.

## Main results

* `mul_structureConstant_eq_neg_of_map_ofAdd`: compatibility of `F` with the commutator formula
  forces `ε_γ N = -ε_α ε_β N`.
* `map_heisenbergHom`: `F (Θ (x, y, z)) = Θ (ε_β φ(y), ε_α φ(x), ε_α ε_β (φ(x) φ(y) - φ(z)))`.
* `heisenbergHom_mem_fixedSubgroup_iff`: the fixed points of `F` in the image of `Θ`, in
  coordinates.
* `heisenbergHom_scale_mem_fixedSubgroup_iff`: if `ε_α ε_β = 1` and `φ` fixes `ε_α`, the element
  `Θ (x, ε_α y, ε_α z)` is fixed by `F` if and only if `(x, y, z)` lies in the unitary subgroup
  `TauCeti.HeisenbergGroup.unitarySubgroup φ` of the Heisenberg group, that is, `y = φ(x)`,
  `x = φ(y)` and `z + φ(z) = x y`.
* `fixedSubgroup_inf_subsystemPoints_eq_map_unitarySubgroup`: if moreover `N` is invertible in
  `A`, the twisted root group of the class is the image of the unitary subgroup under the
  homomorphism `(x, y, z) ↦ Θ (x, ε_α y, ε_α z)`. This homomorphism is injective, by
  `TauCeti.DynkinType.ChevalleyDatum.heisenbergHom_injective` and
  `TauCeti.HeisenbergGroup.scale_injective`, so the twisted root group is isomorphic to the
  unitary subgroup.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, AMS University Lecture Series 66 (2016),
  Chapter 11.
* R. W. Carter, *Simple Groups of Lie Type*, Wiley (1972), Chapter 13.
-/

public section

open Multiplicative
open scoped commutatorElement

namespace TauCeti.DynkinType.ChevalleyDatum

universe v

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
  {F : D.points A →* D.points A} {ρ : Equiv.Perm (Fin t.numRoots)} {φ : A →+* A}
  {ε : Fin t.numRoots → A} {α β γ : Fin t.numRoots}
  (hF : ∀ (δ : Fin t.numRoots) (u : A), F (D.rootSubgroupPoints δ A (ofAdd u)) =
    D.rootSubgroupPoints (ρ δ) A (ofAdd (ε δ * φ u)))
  (hγ : (t.simplyConnectedRootDatum ht).root γ =
    (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β)
  (hα : 2 • (t.simplyConnectedRootDatum ht).root α + (t.simplyConnectedRootDatum ht).root β ∉
    Set.range (t.simplyConnectedRootDatum ht).root)
  (hβ : (t.simplyConnectedRootDatum ht).root α + 2 • (t.simplyConnectedRootDatum ht).root β ∉
    Set.range (t.simplyConnectedRootDatum ht).root)
  (hρα : ρ α = β) (hρβ : ρ β = α) (hργ : ρ γ = γ)
include hF hγ hα hβ hρα hρβ hργ

/-- **The scalar of an endomorphism at the sum of two exchanged roots.** Let
`F (x_δ(u)) = x_{ρ δ}(ε_δ φ(u))` for all roots `δ`, and let `ρ` exchange the roots `α` and `β` and
fix their sum `γ`, where `2α + β` and `α + 2β` are not roots. Since `F` preserves the commutator
`⁅x_α(1), x_β(1)⁆ = x_γ(N)`, the scalars satisfy `ε_γ N = -ε_α ε_β N`. -/
theorem mul_structureConstant_eq_neg_of_map_ofAdd :
    ε γ * ((t.structureConstant ht α β : ℤ) : A) =
      -(ε α * ε β * ((t.structureConstant ht α β : ℤ) : A)) := by
  have h := congrArg F (D.commutatorElement_rootSubgroup_of_root_eq_add hγ hα hβ A 1 1)
  rw [map_commutatorElement, hF, hF, hF, hρα, hρβ, hργ, ← commutatorElement_inv,
    D.commutatorElement_rootSubgroup_of_root_eq_add hγ hα hβ, ← map_inv, ← ofAdd_neg,
    (D.rootSubgroupPoints_injective γ A).eq_iff, ofAdd.injective.eq_iff] at h
  simp only [map_one, mul_one, map_intCast] at h
  linear_combination -h

/-- **An endomorphism exchanging two roots on their Heisenberg group.** Let
`F (x_δ(u)) = x_{ρ δ}(ε_δ φ(u))` for all roots `δ`, and let `ρ` exchange the roots `α` and `β` and
fix their sum `γ`, where `2α + β` and `α + 2β` are not roots. On the elements
`Θ (x, y, z) = x_β(y) * x_α(x) * x_γ(N z)` the endomorphism `F` acts by
`(x, y, z) ↦ (ε_β φ(y), ε_α φ(x), ε_α ε_β (φ(x) φ(y) - φ(z)))`. -/
theorem map_heisenbergHom (a : HeisenbergGroup A) :
    F (D.heisenbergHom hγ hα hβ A a) = D.heisenbergHom hγ hα hβ A
      ⟨ε β * φ a.y, ε α * φ a.x, ε α * ε β * (φ a.x * φ a.y - φ a.z)⟩ := by
  have hsign := D.mul_structureConstant_eq_neg_of_map_ofAdd hF hγ hα hβ hρα hρβ hργ
  have hx (s : A) : D.rootSubgroupPoints α A (ofAdd s) =
      D.heisenbergHom hγ hα hβ A ⟨s, 0, 0⟩ := by simp [heisenbergHom_apply]
  have hy (s : A) : D.rootSubgroupPoints β A (ofAdd s) =
      D.heisenbergHom hγ hα hβ A ⟨0, s, 0⟩ := by simp [heisenbergHom_apply]
  have hz (s : A) : D.rootSubgroupPoints γ A (ofAdd ((t.structureConstant ht α β : A) * s)) =
      D.heisenbergHom hγ hα hβ A ⟨0, 0, s⟩ := by simp [heisenbergHom_apply]
  have hNz : ε γ * φ ((t.structureConstant ht α β : A) * a.z) =
      (t.structureConstant ht α β : A) * -(ε α * ε β * φ a.z) := by
    rw [map_mul, map_intCast]
    linear_combination φ a.z * hsign
  rw [D.heisenbergHom_apply, map_mul, map_mul, hF, hF, hF, hρα, hρβ, hργ, hNz, hx, hy, hz,
    ← map_mul, ← map_mul]
  congr 1
  ext <;> simp
  ring

variable (hN : IsLeftRegular ((t.structureConstant ht α β : ℤ) : A))
  (degree : (Fin t.rank → ℤ) →+ ℚ)
  (hdα : 0 < degree ((t.simplyConnectedRootDatum ht).root α))
  (hdβ : 0 < degree ((t.simplyConnectedRootDatum ht).root β))
include hN hdα hdβ

/-- **Fixed points on the Heisenberg group of two exchanged roots.** Let
`F (x_δ(u)) = x_{ρ δ}(ε_δ φ(u))` for all roots `δ`, and let `ρ` exchange the roots `α` and `β`, of
positive degree, and fix their sum `γ`, where `2α + β` and `α + 2β` are not roots and the
structure constant `N = N_{α,β}` is not a zero divisor. The element
`x_β(y) * x_α(x) * x_γ(N z)` is fixed by `F` if and only if `x = ε_β φ(y)`, `y = ε_α φ(x)` and
`z = ε_α ε_β (φ(x) φ(y) - φ(z))`. -/
theorem heisenbergHom_mem_fixedSubgroup_iff {a : HeisenbergGroup A} :
    D.heisenbergHom hγ hα hβ A a ∈ fixedSubgroup F ↔
      a.x = ε β * φ a.y ∧ a.y = ε α * φ a.x ∧
        a.z = ε α * ε β * (φ a.x * φ a.y - φ a.z) := by
  rw [mem_fixedSubgroup, D.map_heisenbergHom hF hγ hα hβ hρα hρβ hργ,
    (D.heisenbergHom_injective hγ hα hβ A hN degree hdα hdβ).eq_iff, HeisenbergGroup.ext_iff]
  simp only [eq_comm]

variable (hφ : φ (ε α) = ε α) (hε : ε α * ε β = 1)
include hφ hε

/-- **The fixed points on the Heisenberg group of two exchanged roots form a unitary group.** Let
`F (x_δ(u)) = x_{ρ δ}(ε_δ φ(u))` for all roots `δ`, and let `ρ` exchange the roots `α` and `β`, of
positive degree, and fix their sum `γ`, where `2α + β` and `α + 2β` are not roots and the
structure constant `N = N_{α,β}` is not a zero divisor. If `ε_α ε_β = 1` and `φ` fixes `ε_α`, the
element `x_β(ε_α y) * x_α(x) * x_γ(N ε_α z)` is fixed by `F` if and only if `(x, y, z)` lies in
the unitary subgroup of the Heisenberg group for `φ`: `y = φ(x)`, `x = φ(y)` and
`z + φ(z) = x y`. -/
theorem heisenbergHom_scale_mem_fixedSubgroup_iff {a : HeisenbergGroup A} :
    D.heisenbergHom hγ hα hβ A (HeisenbergGroup.scale 1 (ε α) a) ∈ fixedSubgroup F ↔
      a ∈ HeisenbergGroup.unitarySubgroup φ := by
  rw [D.heisenbergHom_mem_fixedSubgroup_iff hF hγ hα hβ hρα hρβ hργ hN degree hdα hdβ,
    HeisenbergGroup.mem_unitarySubgroup_iff]
  simp only [HeisenbergGroup.scale_x, HeisenbergGroup.scale_y, HeisenbergGroup.scale_z, one_mul,
    map_mul, hφ]
  constructor
  · rintro ⟨hx, hy, hz⟩
    have hx' : a.x = φ a.y := by linear_combination hx + φ a.y * hε
    have hy' : a.y = φ a.x := by linear_combination ε β * hy - (a.y - φ a.x) * hε
    refine ⟨hy', hx', ?_⟩
    linear_combination ε β * hz - a.z * hε +
      (φ a.x * φ a.y - φ a.z) * (ε α * ε β + 1) * hε - a.y * hx' - φ a.y * hy'
  · rintro ⟨hy, hx, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · linear_combination hx - φ a.y * hε
    · rw [← hy]
    · linear_combination ε α * hz + ε α * a.y * hx + ε α * φ a.y * hy -
        ε α * (φ a.x * φ a.y - φ a.z) * hε

omit hN in
/-- **The twisted root group of a class of roots of type `A₂`.** Let
`F (x_δ(u)) = x_{ρ δ}(ε_δ φ(u))` for all roots `δ`, and let `ρ` exchange the roots `α` and `β`, of
positive degree, and fix their sum `γ`, where `2α + β` and `α + 2β` are not roots and the
structure constant `N = N_{α,β}` is invertible. If `ε_α ε_β = 1` and `φ` fixes `ε_α`, the
`F`-fixed points of the subgroup generated by the root subgroups of `α`, `β` and `γ` are the
elements `x_β(ε_α y) * x_α(x) * x_γ(N ε_α z)` with `y = φ(x)`, `x = φ(y)` and `z + φ(z) = x y`:
the image of the unitary subgroup of the Heisenberg group for `φ`. -/
theorem fixedSubgroup_inf_subsystemPoints_eq_map_unitarySubgroup
    (hN : IsUnit ((t.structureConstant ht α β : ℤ) : A)) :
    fixedSubgroup F ⊓ D.subsystemPoints {α, β, γ} A =
      (HeisenbergGroup.unitarySubgroup φ).map
        ((D.heisenbergHom hγ hα hβ A).comp (HeisenbergGroup.scale 1 (ε α))) := by
  have hiff {a : HeisenbergGroup A} := D.heisenbergHom_scale_mem_fixedSubgroup_iff hF hγ hα hβ
    hρα hρβ hργ hN.isRegular.left degree hdα hdβ hφ hε (a := a)
  ext g
  rw [Subgroup.mem_inf, ← D.range_heisenbergHom hγ hα hβ A hN, Subgroup.mem_map]
  constructor
  · rintro ⟨hfix, b, rfl⟩
    have hb : HeisenbergGroup.scale 1 (ε α) ⟨b.x, ε β * b.y, ε β * b.z⟩ = b := by
      ext <;> simp [← mul_assoc, hε]
    rw [← hb] at hfix ⊢
    exact ⟨_, hiff.mp hfix, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨hiff.mpr ha, ⟨_, rfl⟩⟩

end TauCeti.DynkinType.ChevalleyDatum
