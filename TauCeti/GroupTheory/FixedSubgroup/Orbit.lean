/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.GroupTheory.FixedSubgroup
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Tactic.Group

/-!
# Orbits of the fixed subgroup on the fixed points of an equivariant map

Let a group `H` act on a set `X`, let `σ` be an endomorphism of `H`, and let `φ : X → X` be
`σ`-equivariant: `φ (h • x) = σ h • φ x`. The subgroup `H^σ` of elements fixed by `σ` then acts on
the set `X^φ` of points fixed by `φ` (`MulActionHom.fixedPoints`), and `φ` permutes the `H`-orbits
(`MulActionHom.orbitRelQuotientMap`). This file compares the orbits of `H^σ` on `X^φ` with the
`H`-orbits fixed by `φ`, through the map

```text
H^σ \ X^φ → (H \ X)^φ
```

sending the `H^σ`-orbit of a fixed point to its `H`-orbit. Everything is governed by the *Lang
map* `g ↦ g⁻¹ * σ g` of `σ`.

* A translate `g • x` is fixed by `φ` exactly when the Lang value `g⁻¹ * σ g` carries `φ x` back
  to `x` (`MulActionHom.map_smul_eq_smul_iff`); for a fixed point `x` this says that
  `g⁻¹ * σ g` lies in the stabilizer of `x`
  (`MulActionHom.map_smul_eq_smul_iff_mem_stabilizer`).
* If the Lang map is surjective on `H`, every orbit that `φ` maps to itself contains a fixed
  point (`MulActionHom.exists_map_smul_eq_smul`), so the map above is surjective
  (`MulActionHom.range_orbitRelQuotientMap_fixedPoints`). In particular a transitive action on
  a nonempty set has a fixed point (`MulActionHom.nonempty_fixedPoints`).
* Two translates `g • x` and `h • x` lie in one orbit of `H^σ` exactly when the Lang values of
  `g` and `h` are `σ`-conjugate under the stabilizer of `x`, that is
  `n⁻¹ * (h⁻¹ * σ h) * σ n = g⁻¹ * σ g` for some `n` fixing `x`
  (`MonoidHom.exists_mem_fixedSubgroup_smul_smul_eq_iff`). So the fixed points in the `H`-orbit
  of a fixed point `x` are classified, up to `H^σ`, by the `σ`-conjugacy classes under the
  stabilizer of `x` of the Lang values that lie in this stabilizer; these are all its elements
  when the Lang map is surjective on `H`.
* Consequently, if the Lang map sends the stabilizer of a fixed point `x` onto itself, the fixed
  points in the `H`-orbit of `x` form a single orbit of `H^σ`
  (`MulActionHom.exists_mem_fixedSubgroup_smul_eq`). The map above is injective exactly when
  every Lang value lying in the stabilizer of a fixed point is the Lang value of an element of
  that stabilizer (`MulActionHom.orbitRelQuotientMap_fixedPoints_injective_iff`).
* When the Lang map is surjective on `H` and sends the stabilizer of every fixed point onto
  itself, the map above is a bijection (`MulActionHom.fixedPointsOrbitEquiv`).

The hypothesis on the stabilizers cannot be dropped. Let `K` be an algebraic closure of a finite
field with `q` elements, `q` odd, let `H = Kˣ` act on `X = Kˣ` by `h • x = h ^ 2 * x`, and let `σ`
and `φ` both be the `q`-th power map. The action is transitive and the Lang map
`g ↦ g ^ (q - 1)` is surjective on `H`, but it is trivial on the stabilizer `{1, -1}`. The fixed
points are the nonzero elements of the field with `q` elements, on which the fixed subgroup acts
through multiplication by squares, with two orbits: the squares and the non-squares.

If a fixed point `x` has trivial stabilizer, the translate `g • x` is fixed exactly when `σ` fixes
`g` (`MulActionHom.map_smul_eq_smul_iff_of_stabilizer_eq_bot`). For a transitive action, `x` is
then the only fixed point exactly when `σ` fixes no element other than the identity
(`MulActionHom.existsUnique_map_eq_self_iff_fixedSubgroup_eq_bot`).

The intended application has `H` the group of points of a connected algebraic group over an
algebraic closure of a finite field, acting on the points of a variety, with `σ` and `φ` the
Frobenius maps. The Lang map is then surjective on `H` by the Lang–Steinberg theorem, and on each
connected stabilizer: a Frobenius-stable orbit contains a rational point, and the rational points
of an orbit with connected stabilizers form a single orbit of the group of rational points. For
`X` a coset space, the bijection with the cosets of fixed elements is
`MonoidHom.fixedSubgroupQuotientEquivFixedPoints`.

## Main declarations

* `MulActionHom.fixedPoints`: the fixed points of a `σ`-equivariant self-map, as a subset stable
  under the fixed subgroup of `σ`.
* `MulActionHom.exists_map_smul_eq_smul`, `MulActionHom.nonempty_fixedPoints`: existence of fixed
  points when the Lang map is surjective.
* `MonoidHom.exists_mem_fixedSubgroup_smul_smul_eq_iff`: translates of a point in one orbit of
  the fixed subgroup.
* `MulActionHom.exists_mem_fixedSubgroup_smul_eq`,
  `MulActionHom.isPretransitive_fixedPoints`: transitivity of the fixed subgroup on the fixed
  points of an orbit.
* `MulActionHom.fixedPointsOrbitEquiv`: the bijection `H^σ \ X^φ ≃ (H \ X)^φ`.
* `MulActionHom.existsUnique_map_eq_self_iff_fixedSubgroup_eq_bot`: a criterion for the fixed
  point of an equivariant map of a regular action to be unique.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), Propositions 7.5 and 7.7, pp. 25–26, of which the results here are the forms for
  abstract groups.
-/

public section

open TauCeti

namespace MonoidHom

variable {H X : Type*} [Group H] [MulAction H X] (σ : H →* H)

/-- Two translates `g • x` and `h • x` of a point lie in one orbit of the subgroup of elements
fixed by the endomorphism `σ` exactly when the Lang values `g⁻¹ * σ g` and `h⁻¹ * σ h` are
`σ`-conjugate under the stabilizer of `x`. -/
theorem exists_mem_fixedSubgroup_smul_smul_eq_iff (x : X) (g h : H) :
    (∃ k ∈ fixedSubgroup σ, k • h • x = g • x) ↔
      ∃ n ∈ MulAction.stabilizer H x, n⁻¹ * (h⁻¹ * σ h) * σ n = g⁻¹ * σ g := by
  constructor
  · rintro ⟨k, hk, hkx⟩
    refine ⟨h⁻¹ * k⁻¹ * g, ?_, ?_⟩
    · rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, ← hkx, inv_smul_smul, inv_smul_smul]
    · simp only [map_mul, map_inv, mem_fixedSubgroup.mp hk]
      group
  · rintro ⟨n, hn, hLang⟩
    have hσ : σ g = g * (n⁻¹ * (h⁻¹ * σ h) * σ n) := by rw [hLang, mul_inv_cancel_left]
    refine ⟨g * n⁻¹ * h⁻¹, ?_, ?_⟩
    · simp only [mem_fixedSubgroup, map_mul, map_inv, hσ]
      group
    · rw [mul_smul, inv_smul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp
        ((MulAction.stabilizer H x).inv_mem hn)]

/-- A translate `g • x` of a point lies in the orbit of `x` under the subgroup of elements fixed
by the endomorphism `σ` exactly when the Lang value `g⁻¹ * σ g` is the Lang value of an element
of the stabilizer of `x`. -/
theorem exists_mem_fixedSubgroup_smul_eq_iff (x : X) (g : H) :
    (∃ k ∈ fixedSubgroup σ, k • x = g • x) ↔
      ∃ n ∈ MulAction.stabilizer H x, n⁻¹ * σ n = g⁻¹ * σ g := by
  simpa using σ.exists_mem_fixedSubgroup_smul_smul_eq_iff x g 1

end MonoidHom

namespace MulActionHom

open MulAction

variable {H X : Type*} [Group H] [MulAction H X] {σ : H →* H} (φ : X →ₑ[σ] X)

/-! ### Fixed points in an orbit -/

/-- For a `σ`-equivariant map `φ`, the translate `g • x` is fixed by `φ` exactly when the Lang
value `g⁻¹ * σ g` carries `φ x` back to `x`. -/
theorem map_smul_eq_smul_iff (g : H) (x : X) :
    φ (g • x) = g • x ↔ (g⁻¹ * σ g) • φ x = x := by
  rw [map_smulₛₗ, mul_smul, inv_smul_eq_iff]

/-- For a `σ`-equivariant map `φ` and a point `x` with `φ x = h • x`, the translate `g • x` is
fixed by `φ` exactly when `g⁻¹ * σ g * h` fixes `x`. -/
theorem map_smul_eq_smul_iff_of_map_eq_smul {x : X} {h : H} (hx : φ x = h • x) (g : H) :
    φ (g • x) = g • x ↔ g⁻¹ * σ g * h ∈ stabilizer H x := by
  rw [φ.map_smul_eq_smul_iff, hx, ← mul_smul, mem_stabilizer_iff]

/-- For a `σ`-equivariant map `φ` and a point `x` fixed by `φ`, the translate `g • x` is fixed by
`φ` exactly when the Lang value `g⁻¹ * σ g` fixes `x`. -/
theorem map_smul_eq_smul_iff_mem_stabilizer {x : X} (hx : φ x = x) (g : H) :
    φ (g • x) = g • x ↔ g⁻¹ * σ g ∈ stabilizer H x := by
  rw [φ.map_smul_eq_smul_iff, hx, mem_stabilizer_iff]

/-- **Fixed points in stable orbits.** If the Lang map `g ↦ g⁻¹ * σ g` is surjective, every orbit
that a `σ`-equivariant map `φ` sends to itself contains a point fixed by `φ`. -/
theorem exists_map_smul_eq_smul (hσ : Function.Surjective fun g : H ↦ g⁻¹ * σ g) {x : X}
    (hx : φ x ∈ orbit H x) : ∃ g : H, φ (g • x) = g • x := by
  obtain ⟨h, hh⟩ := mem_orbit_iff.mp hx
  obtain ⟨g, hg⟩ := hσ h⁻¹
  refine ⟨g, (φ.map_smul_eq_smul_iff_of_map_eq_smul hh.symm g).mpr ?_⟩
  dsimp only at hg
  rw [hg, inv_mul_cancel]
  exact one_mem _

/-- If the Lang map `g ↦ g⁻¹ * σ g` is surjective, a `σ`-equivariant self-map of a nonempty set
with a transitive action has a fixed point. -/
theorem nonempty_fixedPoints [IsPretransitive H X] [Nonempty X]
    (hσ : Function.Surjective fun g : H ↦ g⁻¹ * σ g) : (Function.fixedPoints φ).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g, hg⟩ := φ.exists_map_smul_eq_smul hσ (x := x) (by simp [orbit_eq_univ])
  exact ⟨g • x, hg⟩

/-! ### Orbits of the fixed subgroup -/

/-- **Fixed points in one orbit.** Let `x` and `y` be points of one orbit fixed by a
`σ`-equivariant map `φ`. If the Lang map `s ↦ s⁻¹ * σ s` sends the stabilizer of `x` onto itself,
some element fixed by `σ` carries `x` to `y`. -/
theorem exists_mem_fixedSubgroup_smul_eq {x y : X} (hx : φ x = x) (hy : φ y = y)
    (hxy : y ∈ orbit H x)
    (hLang : Set.SurjOn (fun s ↦ s⁻¹ * σ s) (stabilizer H x : Set H) (stabilizer H x)) :
    ∃ k ∈ fixedSubgroup σ, k • x = y := by
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp hxy
  exact (σ.exists_mem_fixedSubgroup_smul_eq_iff x g).mpr
    (hLang ((φ.map_smul_eq_smul_iff_mem_stabilizer hx g).mp hy))

/-- The points fixed by a `σ`-equivariant self-map `φ` of `X`, as a subset of `X` stable under
the subgroup of elements fixed by `σ`. -/
def fixedPoints : SubMulAction (fixedSubgroup σ) X where
  carrier := Function.fixedPoints φ
  smul_mem' k x hx := by
    rw [Function.mem_fixedPoints_iff] at hx ⊢
    rw [Subgroup.smul_def, map_smulₛₗ, hx, mem_fixedSubgroup.mp k.property]

/-- A point lies in `φ.fixedPoints` exactly when `φ` fixes it. -/
@[simp]
theorem mem_fixedPoints {x : X} : x ∈ φ.fixedPoints ↔ φ x = x :=
  Iff.rfl

/-- The underlying set of `φ.fixedPoints` is the set of fixed points of `φ`. -/
@[simp]
theorem coe_fixedPoints : (φ.fixedPoints : Set X) = Function.fixedPoints φ :=
  (rfl)

/-- If the action is transitive and the Lang map `s ↦ s⁻¹ * σ s` sends the stabilizer of a point
`x` fixed by `φ` onto itself, the subgroup of elements fixed by `σ` acts transitively on the
points fixed by `φ`. -/
theorem isPretransitive_fixedPoints [IsPretransitive H X] {x : X} (hx : φ x = x)
    (hLang : Set.SurjOn (fun s ↦ s⁻¹ * σ s) (stabilizer H x : Set H) (stabilizer H x)) :
    IsPretransitive (fixedSubgroup σ) φ.fixedPoints := by
  refine (isPretransitive_iff_base (⟨x, hx⟩ : φ.fixedPoints)).mpr fun y ↦ ?_
  rw [← quotientMk_eq_quotientMk_iff_exists_smul_eq,
    φ.fixedPoints.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq]
  exact φ.exists_mem_fixedSubgroup_smul_eq hx y.property (by simp [orbit_eq_univ]) hLang

/-! ### Fixed points of a free action -/

/-- For a `σ`-equivariant map `φ` and a point `x` fixed by `φ` with trivial stabilizer, the
translate `g • x` is fixed by `φ` exactly when `σ` fixes `g`. -/
theorem map_smul_eq_smul_iff_of_stabilizer_eq_bot {x : X} (hx : φ x = x)
    (hstab : stabilizer H x = ⊥) (g : H) : φ (g • x) = g • x ↔ σ g = g := by
  rw [φ.map_smul_eq_smul_iff_mem_stabilizer hx, hstab, Subgroup.mem_bot, inv_mul_eq_one, eq_comm]

/-- **When the fixed point of a regular action is unique.** Let `H` act transitively on `X`, and
let `x` be a point fixed by the `σ`-equivariant map `φ` whose stabilizer is trivial, so that
`g ↦ g • x` identifies `H` with `X`. Then `x` is the only point fixed by `φ` exactly when the
identity is the only element of `H` fixed by `σ`. -/
theorem existsUnique_map_eq_self_iff_fixedSubgroup_eq_bot [IsPretransitive H X] {x : X}
    (hx : φ x = x) (hstab : stabilizer H x = ⊥) : (∃! y, φ y = y) ↔ fixedSubgroup σ = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  constructor
  · rintro ⟨y, -, hy⟩ g hg
    have hgx : g • x = x := (hy _ ((φ.map_smul_eq_smul_iff_of_stabilizer_eq_bot hx hstab g).mpr
      (mem_fixedSubgroup.mp hg))).trans (hy x hx).symm
    simpa [hstab] using (mem_stabilizer_iff.mpr hgx : g ∈ stabilizer H x)
  · intro h
    refine ⟨x, hx, fun y hy ↦ ?_⟩
    obtain ⟨g, rfl⟩ := exists_smul_eq H x y
    have hg := (φ.map_smul_eq_smul_iff_of_stabilizer_eq_bot hx hstab g).mp hy
    rw [h g (mem_fixedSubgroup.mpr hg), one_smul]

/-! ### Fixed orbits and orbits of fixed points -/

/-- The orbit of `x` is fixed by the map that `φ` induces on orbits exactly when `φ x` lies in
the orbit of `x`. -/
theorem mk_mem_fixedPoints_orbitRelQuotientMap_iff {x : X} :
    Quotient.mk (orbitRel H X) x ∈ Function.fixedPoints φ.orbitRelQuotientMap ↔
      φ x ∈ orbit H x := by
  rw [Function.mem_fixedPoints_iff, orbitRelQuotientMap_mk, Quotient.eq, orbitRel_apply]

/-- The orbit of `x` is the orbit of a point fixed by `φ` exactly when a translate of `x` is
fixed by `φ`. -/
theorem mk_mem_range_orbitRelQuotientMap_fixedPoints_iff {x : X} :
    Quotient.mk (orbitRel H X) x ∈ Set.range φ.fixedPoints.orbitRelQuotientMap ↔
      ∃ g : H, φ (g • x) = g • x := by
  rw [SubMulAction.range_orbitRelQuotientMap]
  constructor
  · rintro ⟨y, hy, hyx⟩
    obtain ⟨g, rfl⟩ := quotientMk_eq_quotientMk_iff_exists_smul_eq.mp hyx.symm
    exact ⟨g, hy⟩
  · rintro ⟨g, hg⟩
    exact ⟨g • x, hg, orbitRel.Quotient.quotient_smul_eq⟩

/-- The orbit of a point fixed by `φ` is fixed by the map that `φ` induces on orbits. -/
theorem range_orbitRelQuotientMap_fixedPoints_subset :
    Set.range φ.fixedPoints.orbitRelQuotientMap ⊆ Function.fixedPoints φ.orbitRelQuotientMap := by
  rintro _ ⟨q, rfl⟩
  induction q using Quotient.inductionOn with
  | h x =>
    rw [SubMulAction.orbitRelQuotientMap_mk, mk_mem_fixedPoints_orbitRelQuotientMap_iff,
      φ.mem_fixedPoints.mp x.property]
    exact mem_orbit_self _

/-- If the Lang map `g ↦ g⁻¹ * σ g` is surjective, the orbits fixed by the map that `φ` induces
on orbits are exactly the orbits of the points fixed by `φ`. -/
theorem range_orbitRelQuotientMap_fixedPoints
    (hσ : Function.Surjective fun g : H ↦ g⁻¹ * σ g) :
    Set.range φ.fixedPoints.orbitRelQuotientMap = Function.fixedPoints φ.orbitRelQuotientMap := by
  refine φ.range_orbitRelQuotientMap_fixedPoints_subset.antisymm fun q hq ↦ ?_
  induction q using Quotient.inductionOn with
  | h x =>
    exact φ.mk_mem_range_orbitRelQuotientMap_fixedPoints_iff.mpr
      (φ.exists_map_smul_eq_smul hσ (φ.mk_mem_fixedPoints_orbitRelQuotientMap_iff.mp hq))

/-- Sending an orbit of the fixed subgroup of `σ` on the points fixed by `φ` to the orbit
containing it is injective exactly when, for every point `x` fixed by `φ`, each Lang value
`g⁻¹ * σ g` fixing `x` is the Lang value of an element fixing `x`. -/
theorem orbitRelQuotientMap_fixedPoints_injective_iff :
    Function.Injective φ.fixedPoints.orbitRelQuotientMap ↔
      ∀ x : X, φ x = x → ∀ g : H, g⁻¹ * σ g ∈ stabilizer H x →
        ∃ n ∈ stabilizer H x, n⁻¹ * σ n = g⁻¹ * σ g := by
  constructor
  · intro hinj x hx g hg
    have hgx : φ (g • x) = g • x := (φ.map_smul_eq_smul_iff_mem_stabilizer hx g).mpr hg
    have h : Quotient.mk (orbitRel (fixedSubgroup σ) φ.fixedPoints) ⟨x, hx⟩ =
        Quotient.mk _ ⟨g • x, hgx⟩ :=
      hinj (by
        rw [SubMulAction.orbitRelQuotientMap_mk, SubMulAction.orbitRelQuotientMap_mk]
        exact orbitRel.Quotient.quotient_smul_eq.symm)
    exact (σ.exists_mem_fixedSubgroup_smul_eq_iff x g).mp
      (φ.fixedPoints.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq.mp h)
  · intro hstab q₁ q₂ h
    induction q₁ using Quotient.inductionOn with | h x =>
    induction q₂ using Quotient.inductionOn with | h y =>
    rw [SubMulAction.orbitRelQuotientMap_mk, SubMulAction.orbitRelQuotientMap_mk] at h
    obtain ⟨g, hg⟩ := quotientMk_eq_quotientMk_iff_exists_smul_eq.mp h
    have hgx : φ (g • (x : X)) = g • (x : X) := by
      rw [hg]
      exact φ.mem_fixedPoints.mp y.property
    obtain ⟨k, hk, hkx⟩ := (σ.exists_mem_fixedSubgroup_smul_eq_iff (x : X) g).mpr
      (hstab x x.property g ((φ.map_smul_eq_smul_iff_mem_stabilizer x.property g).mp hgx))
    exact φ.fixedPoints.quotientMk_eq_quotientMk_iff_exists_mem_smul_eq.mpr ⟨k, hk, hkx.trans hg⟩

/-- If the Lang map `s ↦ s⁻¹ * σ s` sends the stabilizer of every point fixed by `φ` onto itself,
points fixed by `φ` that lie in one orbit lie in one orbit of the fixed subgroup of `σ`. -/
theorem orbitRelQuotientMap_fixedPoints_injective
    (hstab : ∀ x : X, φ x = x →
      Set.SurjOn (fun s ↦ s⁻¹ * σ s) (stabilizer H x : Set H) (stabilizer H x)) :
    Function.Injective φ.fixedPoints.orbitRelQuotientMap :=
  φ.orbitRelQuotientMap_fixedPoints_injective_iff.mpr fun x hx _ hg ↦ hstab x hx hg

/-- **Orbits of fixed points are fixed orbits.** Let `φ` be a `σ`-equivariant self-map of a set
with an action of `H`. If the Lang map `g ↦ g⁻¹ * σ g` is surjective on `H` and sends the
stabilizer of every point fixed by `φ` onto itself, the orbits of the fixed subgroup of `σ` on the
points fixed by `φ` correspond to the orbits of `H` fixed by the map that `φ` induces on orbits. -/
noncomputable def fixedPointsOrbitEquiv (hσ : Function.Surjective fun g : H ↦ g⁻¹ * σ g)
    (hstab : ∀ x : X, φ x = x →
      Set.SurjOn (fun s ↦ s⁻¹ * σ s) (stabilizer H x : Set H) (stabilizer H x)) :
    orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints ≃
      Function.fixedPoints φ.orbitRelQuotientMap :=
  (Equiv.ofInjective _ (φ.orbitRelQuotientMap_fixedPoints_injective hstab)).trans
    (Set.equivOfEq (φ.range_orbitRelQuotientMap_fixedPoints hσ))

/-- The bijection `φ.fixedPointsOrbitEquiv` sends an orbit of the fixed subgroup of `σ` to the
orbit containing it. -/
@[simp]
theorem coe_fixedPointsOrbitEquiv_apply (hσ : Function.Surjective fun g : H ↦ g⁻¹ * σ g)
    (hstab : ∀ x : X, φ x = x →
      Set.SurjOn (fun s ↦ s⁻¹ * σ s) (stabilizer H x : Set H) (stabilizer H x))
    (q : orbitRel.Quotient (fixedSubgroup σ) φ.fixedPoints) :
    (φ.fixedPointsOrbitEquiv hσ hstab q : orbitRel.Quotient H X) =
      φ.fixedPoints.orbitRelQuotientMap q :=
  (rfl)

/-- The inverse of `φ.fixedPointsOrbitEquiv` sends an orbit fixed by the map that `φ` induces on
orbits to an orbit of the fixed subgroup of `σ` contained in it. -/
@[simp]
theorem orbitRelQuotientMap_fixedPointsOrbitEquiv_symm_apply
    (hσ : Function.Surjective fun g : H ↦ g⁻¹ * σ g)
    (hstab : ∀ x : X, φ x = x →
      Set.SurjOn (fun s ↦ s⁻¹ * σ s) (stabilizer H x : Set H) (stabilizer H x))
    (q : Function.fixedPoints φ.orbitRelQuotientMap) :
    φ.fixedPoints.orbitRelQuotientMap ((φ.fixedPointsOrbitEquiv hσ hstab).symm q) = q := by
  rw [← coe_fixedPointsOrbitEquiv_apply φ hσ hstab, Equiv.apply_symm_apply]

end MulActionHom
