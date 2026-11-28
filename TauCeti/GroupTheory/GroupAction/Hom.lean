/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Algebra.Pointwise.Stabilizer
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.GroupAction.Pointwise
public import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Elementary equivariant maps and the existence of equivariant maps

Two elementary equivariant maps which `Mathlib/GroupTheory/GroupAction/Hom.lean` leaves
unrecorded: the unique equivariant map to the one-point space `PUnit`, and the constant equivariant
map whose value is a fixed point. The range of an equivariant map is an invariant subset of the
target.

For group actions, the stabilizer of the preimage of a set of values of an equivariant map is the
stabilizer of the set; in particular the stabilizer of the image of a point is the stabilizer of
the fibre through that point. An injective equivariant map preserves and reflects the orbit
relation. An injective map, equivariant at a point, preserves its stabilizer and, already for
monoid actions, whether it is fixed; no `MulActionHom` structure is needed. Dually, along a
surjection preserving an action, the target stabilizers are the images of the source stabilizers and
the fixed points coincide.

An equivariant map `X →[G] Y` sends each point to a point whose stabilizer contains the
stabilizer of the first. Conversely, if every point of `X` has such a point in `Y`, an equivariant
map exists: choose a representative of each orbit of `X`, send it to a point of `Y` fixed by its
stabilizer, and extend along the orbit. More generally, an equivariant map `f : X →[G] Z` lifts
along an equivariant map `π : Y →[G] Z` exactly when every point `x` of `X` has a point over `f x`
whose stabilizer contains the stabilizer of `x`; the existence of an equivariant map `X →[G] Y` is
the case where `Z` is the point.

## Main declarations

* `MulActionHom.toPUnit`: the equivariant map from any space to the point.
* `MulActionHom.constOfMemFixedPoints`: the constant equivariant map at a fixed point.
* `MulActionHom.range`: the range of an equivariant map, as an invariant subset.
* `TauCeti.MulAction.stabilizer_preimage_of_subset_range`: the stabilizer of the preimage of a set
  of values is the stabilizer of the set.
* `TauCeti.MulAction.stabilizer_eq_of_injective`,
  `TauCeti.MulAction.image_fixedPoints_of_bijective`: an injective equivariant map preserves
  stabilizers, and a bijective one carries the fixed points onto the fixed points.
* `Function.Surjective.stabilizer_eq_map`, `Function.Surjective.fixedPoints_eq` (with additive
  counterparts `addStabilizer_eq_map`, `addFixedPoints_eq`): stabilizer and fixed-point transfer
  along surjections preserving the action.
* `TauCeti.MulAction.orbitRel_apply_iff_of_injective`: an injective equivariant map preserves and
  reflects the orbit relation.
* `MulActionHom.exists_comp_eq_iff`: an equivariant map lifts along an equivariant map exactly
  when every stabilizer of `X` is contained in the stabilizer of a point over the image.
* `TauCeti.MulAction.nonempty_mulActionHom_iff`: an equivariant map exists exactly when every
  stabilizer of `X` is contained in a stabilizer of `Y`.
-/

public section

open MulAction

universe w

namespace MulActionHom

variable {M N X Y : Type*} [SMul M X] {φ : M → N}

variable (X φ) in
/-- The equivariant map from `X` to the point. -/
def toPUnit : X →ₑ[φ] PUnit.{w + 1} :=
  ⟨fun _ ↦ PUnit.unit, fun _ _ ↦ rfl⟩

variable (X φ) in
theorem coe_toPUnit : ⇑(toPUnit.{w} X φ) = Function.const X PUnit.unit :=
  (rfl)

variable [Monoid N] [MulAction N Y]

/-- The equivariant map from `X` with constant value a fixed point `y` of `Y`. -/
def constOfMemFixedPoints {y : Y} (hy : y ∈ fixedPoints N Y) : X →ₑ[φ] Y :=
  ⟨fun _ ↦ y, fun m _ ↦ (hy (φ m)).symm⟩

@[simp]
theorem constOfMemFixedPoints_apply {y : Y} (hy : y ∈ fixedPoints N Y) (x : X) :
    constOfMemFixedPoints (φ := φ) hy x = y :=
  (rfl)

theorem coe_constOfMemFixedPoints {y : Y} (hy : y ∈ fixedPoints N Y) :
    ⇑(constOfMemFixedPoints (X := X) (φ := φ) hy) = Function.const X y :=
  (rfl)

section Range

variable {G : Type*} [SMul G X] [SMul G Y] (f : X →[G] Y)

/-- The range of an equivariant map, as an invariant subset of the target. -/
def range : SubMulAction G Y where
  carrier := Set.range f
  smul_mem' g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨g • x, map_smul f g x⟩

@[simp]
theorem coe_range : (f.range : Set Y) = Set.range f :=
  Set.ext fun _ => Iff.rfl

@[simp]
theorem mem_range {y : Y} : y ∈ f.range ↔ ∃ x, f x = y :=
  Iff.rfl

end Range

end MulActionHom

namespace TauCeti

/-- Iterating a map compatible with a twisted scalar action iterates the scalar twist as well. -/
theorem iterate_map_smulₛₗ {R F M : Type*} {σ : R → R} [SMul R M] [FunLike F M M]
    [MulActionSemiHomClass F σ M M] (f : F) (n : ℕ) (r : R) (x : M) :
    f^[n] (r • x) = σ^[n] r • f^[n] x := by
  have h : Function.Semiconj (fun z : R × M => z.1 • z.2) (Prod.map σ f) f :=
    fun z => (map_smulₛₗ f z.1 z.2).symm
  simpa only [Prod.map_iterate, Prod.map_fst, Prod.map_snd] using
    ((h.iterate_right n) (r, x)).symm

/-- The iterates of an equivariant map preserve scalar multiplication. -/
theorem iterate_map_smul {R F M : Type*} [SMul R M] [FunLike F M M]
    [MulActionHomClass F R M M]
    (f : F) (n : ℕ) (r : R) (x : M) : f^[n] (r • x) = r • f^[n] x := by
  simpa only [Function.iterate_id, id_eq] using iterate_map_smulₛₗ (σ := id) f n r x

open MulAction

open scoped Pointwise

variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

section Stabilizer

variable {F : Type*} [FunLike F X Y] [MulActionHomClass F G X Y]

/-- The stabilizer of the preimage of a set of values of an equivariant map is the stabilizer of
the set. -/
theorem MulAction.stabilizer_preimage_of_subset_range (f : F) {s : Set Y}
    (hs : s ⊆ Set.range f) : stabilizer G (f ⁻¹' s) = stabilizer G s := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← Group.preimage_smul_set]
  refine Set.preimage_eq_preimage' ?_ hs
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, rfl⟩ := hs hy
  exact ⟨g • x, map_smul f g x⟩

/-- The stabilizer of the preimage of a set under a surjective equivariant map is the stabilizer
of the set. -/
theorem MulAction.stabilizer_preimage_of_surjective {f : F} (hf : Function.Surjective f)
    (s : Set Y) : stabilizer G (f ⁻¹' s) = stabilizer G s :=
  stabilizer_preimage_of_subset_range f (hf.range_eq ▸ Set.subset_univ s)

/-- The stabilizer of the image of a point under an equivariant map is the stabilizer of the
fibre through that point. -/
theorem MulAction.stabilizer_apply_eq_stabilizer_preimage (f : F) (x : X) :
    stabilizer G (f x) = stabilizer G (f ⁻¹' {f x}) := by
  rw [stabilizer_preimage_of_subset_range f (Set.singleton_subset_iff.mpr ⟨x, rfl⟩),
    stabilizer_singleton]

end Stabilizer

section OrbitRel

variable {F : Type*} [FunLike F X Y] [MulActionHomClass F G X Y]

/-- An injective equivariant map preserves and reflects the orbit relation. -/
theorem MulAction.orbitRel_apply_iff_of_injective {f : F} (hf : Function.Injective f)
    {x x' : X} : orbitRel G Y (f x) (f x') ↔ orbitRel G X x x' := by
  simp only [orbitRel_apply, mem_orbit_iff, ← map_smul, hf.eq_iff]

end OrbitRel

section Injective

/-- An injective map that is equivariant at `x` sends `x` to a point with the same stabilizer. -/
theorem MulAction.stabilizer_eq_of_injective (f : X → Y) (hf : Function.Injective f) {x : X}
    (he : ∀ g : G, f (g • x) = g • f x) : stabilizer G (f x) = stabilizer G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, ← he g, hf.eq_iff]

end Injective

section FixedPoints

variable {M : Type*} [Monoid M] [MulAction M X] [MulAction M Y]

/-- An injective map that is equivariant at `x` sends `x` to a fixed point exactly when `x` is a
fixed point. -/
theorem MulAction.apply_mem_fixedPoints_iff_of_injective {f : X → Y} (hf : Function.Injective f)
    {x : X} (hx : ∀ m : M, f (m • x) = m • f x) :
    f x ∈ fixedPoints M Y ↔ x ∈ fixedPoints M X := by
  simp only [mem_fixedPoints, ← hx, hf.eq_iff]

/-- A bijective equivariant map carries the fixed points onto the fixed points. -/
theorem MulAction.image_fixedPoints_of_bijective {f : X → Y} (hf : Function.Bijective f)
    (hfM : ∀ (m : M) (x : X), f (m • x) = m • f x) : f '' fixedPoints M X = fixedPoints M Y := by
  ext y
  obtain ⟨x, rfl⟩ := hf.2 y
  rw [hf.1.mem_set_image, apply_mem_fixedPoints_iff_of_injective hf.1 (hfM · x)]

end FixedPoints

/-- An equivariant map `f : X →[G] Z` lifts along an equivariant map `π : Y →[G] Z` exactly when
every point `x` of `X` has a point over `f x` whose stabilizer contains the stabilizer of `x`. -/
theorem _root_.MulActionHom.exists_comp_eq_iff {Z : Type*} [MulAction G Z] (π : Y →[G] Z)
    (f : X →[G] Z) : (∃ f' : X →[G] Y, π.comp f' = f) ↔
      ∀ x : X, ∃ y : Y, stabilizer G x ≤ stabilizer G y ∧ π y = f x := by
  refine ⟨fun ⟨f', hf'⟩ x => ⟨f' x, fun g hg => ?_, by rw [← hf', MulActionHom.comp_apply]⟩,
    fun h => ?_⟩
  · rw [mem_stabilizer_iff, ← map_smul f', mem_stabilizer_iff.mp hg]
  choose w hw hπw using h
  -- `r x` is the chosen representative of the orbit of `x`, and `c x • r x = x`.
  let r : X → X := fun x => (Quotient.mk (orbitRel G X) x).out
  have hr (x : X) : ∃ g : G, g • r x = x := by
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.mk_out (s := orbitRel G X) x))
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩
  choose c hc using hr
  have hr_smul (g : G) (x : X) : r (g • x) = r x :=
    congrArg Quotient.out (Quotient.sound (orbitRel_apply.mpr (mem_orbit x g)))
  refine ⟨{ toFun := fun x => c x • w (r x), map_smul' := fun g x => ?_ }, ?_⟩
  · -- The two choices of a group element carrying `r x` to `g • x` differ by a stabilizer
    -- element.
    have h1 : c (g • x) • r x = g • x := by simpa only [hr_smul] using hc (g • x)
    have key : (g * c x)⁻¹ * c (g • x) ∈ stabilizer G (r x) := by
      rw [mem_stabilizer_iff, mul_smul, h1, mul_inv_rev, mul_smul, inv_smul_smul, inv_smul_eq_iff,
        hc]
    have hfix := mem_stabilizer_iff.mp (hw (r x) key)
    rw [mul_smul, inv_smul_eq_iff] at hfix
    -- `MulActionHom` states equivariance for the identity of `G`, written `id g`.
    change c (g • x) • w (r (g • x)) = g • c x • w (r x)
    rw [hr_smul, hfix, mul_smul]
  · ext x
    -- Unfold the coercion of the map just built to its defining formula.
    change π (c x • w (r x)) = f x
    rw [map_smul, hπw, ← map_smul, hc]

/-- There is an equivariant map `X →[G] Y` exactly when the stabilizer of every point of `X` is
contained in the stabilizer of some point of `Y`. -/
theorem MulAction.nonempty_mulActionHom_iff :
    Nonempty (X →[G] Y) ↔ ∀ x : X, ∃ y : Y, stabilizer G x ≤ stabilizer G y := by
  -- An equivariant map to `Y` is the same as a lift of the map from `X` to the point.
  have h := (MulActionHom.toPUnit.{0} Y (@id G)).exists_comp_eq_iff (MulActionHom.toPUnit X id)
  exact ⟨fun ⟨f⟩ x => (h.mp ⟨f, MulActionHom.ext fun _ => rfl⟩ x).imp fun _ => And.left,
    fun h' => (h.mpr fun x => (h' x).imp fun _ hy => ⟨hy, rfl⟩).nonempty⟩

end TauCeti

namespace Function.Surjective

/-- Stabilizers under a `Q`-action coinciding with a `P`-action at `x` along a surjective group
homomorphism `f : P →* Q` are the images under `f` of the `P`-stabilizers. -/
@[to_additive addStabilizer_eq_map
  /-- Stabilizers under an additive `Q`-action coinciding with an additive `P`-action at `x` along
  a surjective additive group homomorphism `f : P →+ Q` are the images under `f` of the
  `P`-stabilizers. -/]
theorem stabilizer_eq_map {P Q X : Type*} [Group P] [Group Q] [MulAction P X] [MulAction Q X]
    {f : P →* Q} (hf : Function.Surjective f) (x : X) (hsmul : ∀ p : P, f p • x = p • x) :
    _root_.MulAction.stabilizer Q x = (_root_.MulAction.stabilizer P x).map f := by
  rw [← Subgroup.map_comap_eq_self_of_surjective hf (_root_.MulAction.stabilizer Q x)]
  congr 1
  ext p
  simp only [Subgroup.mem_comap, _root_.MulAction.mem_stabilizer_iff]
  exact iff_of_eq (congrArg (· = x) (hsmul p))

/-- Fixed points of a `Q`-action coinciding with a `P`-action along a surjection `f : P → Q`
coincide with the `P`-fixed points. -/
@[to_additive addFixedPoints_eq
  /-- Fixed points of an additive `Q`-action coinciding with an additive `P`-action along a
  surjection `f : P → Q` coincide with the `P`-fixed points. -/]
theorem fixedPoints_eq {P Q X : Type*} [Monoid P] [Monoid Q] [MulAction P X] [MulAction Q X]
    {f : P → Q} (hf : Function.Surjective f) (hsmul : ∀ (p : P) (x : X), f p • x = p • x) :
    _root_.MulAction.fixedPoints Q X = _root_.MulAction.fixedPoints P X := by
  ext x
  simp only [_root_.MulAction.mem_fixedPoints]
  exact hf.forall.trans (forall_congr' fun p ↦ iff_of_eq (congrArg (· = x) (hsmul p x)))

end Function.Surjective
