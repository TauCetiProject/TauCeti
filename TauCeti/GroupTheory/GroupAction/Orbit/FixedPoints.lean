/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# The fixed points of an orbit

Let a monoid `G` act on a set `X`, and let a monoid `B` act on `X` through a homomorphism
`φ : B →* H` to a monoid `H` acting on `X`. For a point `x₀`, this file studies the `G`-fixed
points of the orbit `{φ b • x₀}` of `x₀`.

Let `G` also act on `B` by endomorphisms, compatibly: `g • (φ b • x) = φ (g • b) • (g • x)`. Then
the fixed points `Bᴳ` act on the `G`-fixed points of the orbit. Let `B` be a group and `x₀` be
fixed by `G`, with stabilizer `S`, that is, `φ b • x₀ = x₀` exactly when `b ∈ S`. Then
`φ b • x₀` is fixed by `G` exactly when `b⁻¹ * g • b` lies in `S` for every `g`. These are the
points and the condition of the connecting map of nonabelian cohomology for the subgroup `S`.

For the action of `B` on itself by conjugation, the points are the `G`-fixed conjugates of an
element `δ`, and the stabilizer is the centralizer of `δ`
(`ConjAct.toConjAct_smul_eq_self_iff_mem_centralizer`).

## Main definitions

* `TauCeti.MulAction.orbitFixedPoints`: the `G`-fixed points of the orbit of `x₀`.
* `TauCeti.MulAction.orbitFixedPointsMulAction`: the action of `Bᴳ` on these points, for a monoid
  `B` and the submonoid `Bᴳ`.
* `TauCeti.MulAction.orbitFixedPointsSubgroupMulAction`: the same action for a group `B` and the
  subgroup `Bᴳ`.

## Main results

* `TauCeti.MulAction.smul_eq_smul_iff_inv_mul_mem`: `φ b • x₀ = φ b' • x₀` exactly when
  `b⁻¹ * b'` lies in the stabilizer `S` of `x₀`.
* `TauCeti.MulAction.smul_mem_fixedPoints_iff_inv_mul_smul_mem`: `φ b • x₀` is fixed by `G`
  exactly when `b⁻¹ * g • b` lies in `S` for every `g`.
* `TauCeti.MulAction.mem_orbitFixedPoints_toConjAct_iff`: for conjugation, the points are the
  `G`-fixed conjugates of `δ`.

## References

* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5.4, Corollary 1.
-/

public section

namespace TauCeti

namespace MulAction

open _root_.MulAction

section Orbit

variable {G B H X : Type*} [Monoid G] [MulAction G X] [Monoid H] [MulAction H X]

section Monoid

variable [Monoid B]

variable (G) in
/-- The **`G`-fixed points of the orbit** of `x₀` under a monoid `B` acting through `φ : B →* H`:
the points `x` fixed by `G` with `x = φ b • x₀` for some `b`. -/
def orbitFixedPoints (φ : B →* H) (x₀ : X) : Set X :=
  {x | x ∈ fixedPoints G X ∧ ∃ b : B, φ b • x₀ = x}

/-- Membership in the `G`-fixed points of the orbit of `x₀`. -/
@[simp]
theorem mem_orbitFixedPoints_iff {φ : B →* H} {x₀ x : X} :
    x ∈ orbitFixedPoints G φ x₀ ↔ x ∈ fixedPoints G X ∧ ∃ b : B, φ b • x₀ = x :=
  Iff.rfl

/-- A `G`-fixed point lies in the `G`-fixed points of its own orbit. -/
theorem mem_orbitFixedPoints_self {φ : B →* H} {x₀ : X} (hx₀ : x₀ ∈ fixedPoints G X) :
    x₀ ∈ orbitFixedPoints G φ x₀ :=
  mem_orbitFixedPoints_iff.mpr ⟨hx₀, 1, by rw [map_one, one_smul]⟩

variable [MulDistribMulAction G B] {φ : B →* H} {x₀ : X}

/-- The action of the fixed points `Bᴳ`, through `φ`, on the `G`-fixed points of the orbit of
`x₀`, for an action of `G` with `g • (φ b • x) = φ (g • b) • (g • x)`. It is the action of the
sub-`MulAction` of `X`, for the action of `Bᴳ` on `X` through `φ`. For a group `B`, use
`TauCeti.MulAction.orbitFixedPointsSubgroupMulAction`. -/
-- Reducible: it is a local instance (`letI`) in the statements that use it.
@[reducible] def orbitFixedPointsMulAction
    (hφ : ∀ (g : G) (b : B) (x : X), g • (φ b • x) = φ (g • b) • (g • x)) :
    MulAction (FixedPoints.submonoid G B) (orbitFixedPoints G φ x₀) :=
  letI := MulAction.compHom X (φ.comp (FixedPoints.submonoid G B).subtype)
  SubMulAction.mulAction
    { carrier := orbitFixedPoints G φ x₀
      smul_mem' := fun t x hx ↦ by
        obtain ⟨hx, b, hb⟩ := mem_orbitFixedPoints_iff.mp hx
        rw [mem_orbitFixedPoints_iff, MulAction.compHom_smul_def, MonoidHom.comp_apply,
          Submonoid.coe_subtype]
        refine ⟨mem_fixedPoints.mpr fun g ↦ ?_, t * b, by rw [_root_.map_mul, mul_smul, hb]⟩
        rw [hφ, (FixedPoints.mem_submonoid G B _).mp t.property g, mem_fixedPoints.mp hx g] }

variable (hφ : ∀ (g : G) (b : B) (x : X), g • (φ b • x) = φ (g • b) • (g • x))

/-- The action of `t ∈ Bᴳ` on a fixed point `x` of the orbit is `φ t • x`. -/
@[simp]
theorem coe_orbitFixedPointsMulAction_smul (t : FixedPoints.submonoid G B)
    (x : orbitFixedPoints G φ x₀) :
    letI := orbitFixedPointsMulAction hφ (x₀ := x₀)
    ((t • x : orbitFixedPoints G φ x₀) : X) = φ t • (x : X) :=
  (rfl)

end Monoid

variable [Group B] {φ : B →* H} {x₀ : X} {S : Set B} (hstab : ∀ b : B, φ b • x₀ = x₀ ↔ b ∈ S)

include hstab in
/-- Two points `φ b • x₀` and `φ b' • x₀` of the orbit agree exactly when `b⁻¹ * b'` lies in the
stabilizer `S` of `x₀`. -/
theorem smul_eq_smul_iff_inv_mul_mem {b b' : B} :
    φ b • x₀ = φ b' • x₀ ↔ b⁻¹ * b' ∈ S := by
  -- `B` acts on `X` through `φ`; `MulAction.compHom_smul_def` turns `b • x₀` into `φ b • x₀`.
  let _ : MulAction B X := MulAction.compHom X φ
  rw [← hstab]
  simpa only [MulAction.compHom_smul_def] using
    (smul_eq_smul_iff_inv_mul_mem_stabilizer x₀ b b').trans mem_stabilizer_iff

variable [MulDistribMulAction G B]

/-- For a group `B`, the action of the subgroup `Bᴳ`, through `φ`, on the `G`-fixed points of the
orbit of `x₀`. It is `TauCeti.MulAction.orbitFixedPointsMulAction` for the subgroup
`FixedPoints.subgroup G B`, so the orbits of `Bᴳ` have a quotient `MulAction.orbitRel.Quotient`. -/
-- Reducible: it is a local instance (`letI`) in the statements that use it.
@[reducible] def orbitFixedPointsSubgroupMulAction
    (hφ : ∀ (g : G) (b : B) (x : X), g • (φ b • x) = φ (g • b) • (g • x)) :
    MulAction (FixedPoints.subgroup G B) (orbitFixedPoints G φ x₀) :=
  orbitFixedPointsMulAction hφ

variable (hφ : ∀ (g : G) (b : B) (x : X), g • (φ b • x) = φ (g • b) • (g • x))

/-- The action of `t` in the subgroup `Bᴳ` on a fixed point `x` of the orbit is `φ t • x`. -/
@[simp]
theorem coe_orbitFixedPointsSubgroupMulAction_smul (t : FixedPoints.subgroup G B)
    (x : orbitFixedPoints G φ x₀) :
    letI := orbitFixedPointsSubgroupMulAction hφ (x₀ := x₀)
    ((t • x : orbitFixedPoints G φ x₀) : X) = φ t • (x : X) :=
  (rfl)

variable (hx₀ : x₀ ∈ fixedPoints G X)

include hφ hx₀ hstab in
/-- A point `φ b • x₀` of the orbit of the `G`-fixed point `x₀` is fixed by `G` exactly when
`b⁻¹ * g • b` lies in the stabilizer `S` of `x₀` for every `g`. -/
theorem smul_mem_fixedPoints_iff_inv_mul_smul_mem {b : B} :
    φ b • x₀ ∈ fixedPoints G X ↔ ∀ g : G, b⁻¹ * g • b ∈ S := by
  refine mem_fixedPoints.trans (forall_congr' fun g ↦ ?_)
  rw [← smul_eq_smul_iff_inv_mul_mem hstab, hφ, mem_fixedPoints.mp hx₀ g, eq_comm]

include hφ hx₀ hstab in
/-- If `φ b • x₀ = x` for a `G`-fixed point `x` of the orbit, then `b⁻¹ * g • b` lies in the
stabilizer `S` of `x₀` for every `g`. -/
theorem inv_mul_smul_mem_of_smul_eq {x : orbitFixedPoints G φ x₀} {b : B}
    (hbx : φ b • x₀ = x) (g : G) : b⁻¹ * g • b ∈ S :=
  (smul_mem_fixedPoints_iff_inv_mul_smul_mem hstab hφ hx₀).mp
    (hbx ▸ (mem_orbitFixedPoints_iff.mp x.property).left) g

end Orbit

section Conj

variable {G B : Type*} [Monoid G] [Group B]

/-- The `G`-fixed points of the orbit of `δ` under conjugation are the `G`-fixed conjugates of
`δ`. -/
-- Not `@[simp]`: `simp` rewrites the left-hand side by `mem_orbitFixedPoints_iff`.
theorem mem_orbitFixedPoints_toConjAct_iff [MulAction G B] {δ x : B} :
    x ∈ orbitFixedPoints G ((ConjAct.toConjAct : B ≃* ConjAct B) : B →* ConjAct B) δ ↔
      x ∈ fixedPoints G B ∧ IsConj δ x := by
  simp [isConj_iff, ConjAct.toConjAct_smul]

end Conj

end MulAction

end TauCeti
