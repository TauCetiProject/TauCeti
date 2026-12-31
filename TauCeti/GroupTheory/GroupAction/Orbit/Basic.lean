/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.GroupAction.IterateAct
public import TauCeti.Algebra.Group.Action.Basic
public import TauCeti.Dynamics.ForwardOrbit
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Invariant-and-witness orbit criteria

To certify that the orbit `MulAction.orbit H a` of a point `a` under a subset-like structure `H`
(such as a subgroup or submonoid acting via `[SetLike S G] [SMul G α]`) equals a target set `s`, it
suffices to bound the orbit from above and below independently:

* **Upper bound (`MulAction.orbit_subset_of_invariant`):** an invariant function `f : α → β` taking
  the constant value `f a` along the orbit confines the orbit inside `s`, provided every point with
  `f x = f a` lies in `s`.
* **Lower bound (`MulAction.image_smul_subset_orbit`):** any witness set `W ⊆ (H : Set G)` maps
  into `MulAction.orbit H a` under `g ↦ g • a`.

Combining the two gives `MulAction.orbit_eq_of_invariant` for an arbitrary witness set `W : Set G`,
and `MulAction.orbit_eq_of_invariant_list` for an explicit witness list `ws : List G`. Separating
the witness membership condition (`∀ g ∈ ws, g ∈ H`) from the covering check
(`∀ x ∈ s, x ∈ ws.map (· • a)`) lets computational proofs discharge the covering check on concrete
ambient elements without packing subgroup-membership proofs into the witness list.

The file also identifies two orbits of cyclic actions: the orbit of `x` under the `ℕ`-action of
`IterateMulAct f` is its forward orbit `Function.forwardOrbit f x = range fun n ↦ f^[n] x`, and
the orbit under `Subgroup.zpowers g` consists of the points `g ^ n • x`, `n : ℤ`.

## Main results

* `MulAction.smul_mem_orbit_iff`: a group element preserves and reflects membership in an orbit.
* `MulAction.orbit_subset_of_invariant`: a function constant along the `M`-orbit of `a` confines
  `orbit M a` inside any set containing its fiber through `a`.
* `MulAction.image_smul_subset_orbit`: the translates of `a` by elements of `W ⊆ H` lie in
  `orbit H a`.
* `MulAction.orbit_eq_of_invariant`: `orbit H a = s` from a function constant along the `H`-orbit
  of `a` whose fiber lies in `s`, together with a witness set `W ⊆ H` covering `s`.
* `MulAction.orbit_eq_of_invariant_list`: specialization of `MulAction.orbit_eq_of_invariant` to an
  explicit witness list `ws : List G`.
* `MulAction.orbit_bot`: the orbit of a point under the trivial subgroup is its singleton.
* `MulAction.orbit_eq_of_eq_top`: a subgroup equal to `⊤` has the same orbits as the ambient
  group.
* `MulAction.exists_mem_smul_eq_iff_orbit_eq`: an element of a subgroup `H` carries `a` to `b`
  iff `a` and `b` have the same `H`-orbit.
* `MulAction.exists_smul_eq_smul_and_smul_eq_smul`: translating a pair of points by a group
  element does not change whether some element carries `x` and `y` to the two points.
* `MulAction.exists_smul_smul_eq_and_smul_smul_eq`: translating `x` and `y` by a group element does
  not change whether some element carries them to two given points.
* `MulAction.orbit_submonoid_mono`, `MulAction.orbit_subgroup_mono`: orbits grow with the
  acting submonoid or subgroup.
* `MulAction.orbit_subgroupOf`: the orbit under `H.subgroupOf K` is the orbit under `H ⊓ K`.
* `MulAction.orbit_subgroup_map`: the orbit under the image `Γ.map f` of a subgroup is the orbit
  under `Γ` acting through `f`.
* `MulAction.minimalPeriod_conj_smul`: minimal periods of actions are invariant under
  simultaneous conjugation of the acting element and translation of the basepoint.
* `MulAction.orbit_iterateMulAct`: the orbit under `IterateMulAct f` is the forward orbit of `f`.
* `MulAction.mem_orbit_zpowers_iff`: membership in the orbit under `Subgroup.zpowers g`.
* `MulAction.instFiniteOrbit`: every orbit of a finite acting type is finite.
-/

public section

namespace MulAction

/-- Acting by a group element preserves and reflects membership in any orbit. -/
@[to_additive (attr := simp) /-- Translating by an additive group element preserves and reflects
membership in any orbit. -/]
theorem smul_mem_orbit_iff {G α : Type*} [Group G] [MulAction G α] (g : G) (x y : α) :
    g • y ∈ orbit G x ↔ y ∈ orbit G x := by
  rw [← orbit_eq_iff, orbit_smul, orbit_eq_iff]

/-- If `f` takes the constant value `f a` along the `M`-orbit of `a`, and every point with
`f x = f a` lies in `s`, then `orbit M a ⊆ s`. -/
@[to_additive /-- If `f` takes the constant value `f a` along the additive `M`-orbit of `a`, and
every point with `f x = f a` lies in `s`, then `orbit M a ⊆ s`. -/]
theorem orbit_subset_of_invariant {M α : Type*} {β : Sort*} [SMul M α] {a : α} {s : Set α}
    (f : α → β) (hf : ∀ m : M, f (m • a) = f a) (hs : ∀ x, f x = f a → x ∈ s) :
    orbit M a ⊆ s := by
  rintro _ ⟨m, rfl⟩
  exact hs _ (hf m)

/-- The translates `(· • a) '' W` of `a` by elements of a subset `W ⊆ H` lie in `orbit H a`. -/
@[to_additive /-- The translates `(· +ᵥ a) '' W` of `a` by elements of a subset `W ⊆ H` lie in
`orbit H a`. -/]
theorem image_smul_subset_orbit {G α S : Type*} [SetLike S G] [SMul G α] {H : S} {a : α}
    {W : Set G} (hW : W ⊆ (H : Set G)) :
    (· • a) '' W ⊆ orbit H a := by
  rintro _ ⟨g, hg, rfl⟩
  exact mem_orbit_iff.mpr ⟨⟨g, hW hg⟩, rfl⟩

/-- The `H`-orbit of `a` equals `s` when a function `f` takes the constant value `f a` along the
orbit, every point with `f x = f a` lies in `s`, and a witness set `W ⊆ H` reaches every point of
`s` from `a`. -/
@[to_additive /-- The additive `H`-orbit of `a` equals `s` when a function `f` takes the constant
value `f a` along the orbit, every point with `f x = f a` lies in `s`, and a witness set `W ⊆ H`
reaches every point of `s` from `a`. -/]
theorem orbit_eq_of_invariant {G α S : Type*} {β : Sort*} [SetLike S G] [SMul G α]
    {H : S} {a : α} {s : Set α} (f : α → β) (W : Set G)
    (hf : ∀ g ∈ H, f (g • a) = f a) (hs : ∀ x, f x = f a → x ∈ s)
    (hW : W ⊆ (H : Set G)) (hcov : s ⊆ (· • a) '' W) :
    orbit H a = s :=
  Set.Subset.antisymm
    (orbit_subset_of_invariant f (fun g : H ↦ hf g g.property) hs)
    (hcov.trans (image_smul_subset_orbit hW))

/-- The `H`-orbit of `a` equals `s` when a function `f` takes the constant value `f a` along the
orbit, every point with `f x = f a` lies in `s`, and a list `ws` of elements of `H` reaches every
point of `s` from `a`. -/
@[to_additive /-- The additive `H`-orbit of `a` equals `s` when a function `f` takes the constant
value `f a` along the orbit, every point with `f x = f a` lies in `s`, and a list `ws` of elements
of `H` reaches every point of `s` from `a`. -/]
theorem orbit_eq_of_invariant_list {G α S : Type*} {β : Sort*} [SetLike S G] [SMul G α]
    {H : S} {a : α} {s : Set α} (f : α → β) (ws : List G)
    (hf : ∀ g ∈ H, f (g • a) = f a) (hs : ∀ x, f x = f a → x ∈ s)
    (hws : ∀ g ∈ ws, g ∈ H) (hcov : ∀ x ∈ s, x ∈ ws.map (· • a)) :
    orbit H a = s :=
  orbit_eq_of_invariant f {g | g ∈ ws} hf hs hws fun x hx ↦ by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (hcov x hx)
    exact ⟨g, hg, rfl⟩

/-- The orbit of a point under the trivial subgroup is the singleton containing it. -/
@[to_additive (attr := simp) /-- The orbit of a point under the trivial additive subgroup is
the singleton containing it. -/]
theorem orbit_bot (G : Type*) {α : Type*} [Group G] [MulAction G α] (a : α) :
    orbit (⊥ : Subgroup G) a = {a} := by
  ext b
  rw [mem_orbit_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl⟩
    rw [Subsingleton.elim g 1, one_smul]
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

/-- If a subgroup `H` equals `⊤`, its orbits coincide with those of the ambient group. -/
@[to_additive /-- If an additive subgroup `H` equals `⊤`, its orbits coincide with those of the
ambient group. -/]
theorem orbit_eq_of_eq_top {G α : Type*} [Group G] [MulAction G α] {H : Subgroup G}
    (hH : H = ⊤) (a : α) : orbit H a = orbit G a :=
  Set.Subset.antisymm (orbit_subgroup_subset H a) fun _ ⟨g, hg⟩ ↦
    ⟨⟨g, hH ▸ Subgroup.mem_top g⟩, hg⟩

/-- Some element of a subgroup `H` carries `a` to `b` if and only if `a` and `b` have the same
`H`-orbit. -/
@[to_additive /-- Some element of an additive subgroup `H` carries `a` to `b` if and only if `a`
and `b` have the same `H`-orbit. -/]
theorem exists_mem_smul_eq_iff_orbit_eq {G α : Type*} [Group G] [MulAction G α] {H : Subgroup G}
    {a b : α} : (∃ g ∈ H, g • a = b) ↔ orbit H a = orbit H b := by
  rw [orbit_eq_iff, mem_orbit_symm, mem_orbit_iff, Subtype.exists]
  simp only [exists_prop, Subgroup.mk_smul]

/-- Some group element carries `x` to `g • a` and `y` to `g • b` if and only if some group element
carries `x` to `a` and `y` to `b`: the orbits on pairs are invariant under translation. -/
@[to_additive /-- Some element of an additive group carries `x` to `g +ᵥ a` and `y` to `g +ᵥ b` if
and only if some element carries `x` to `a` and `y` to `b`: the orbits on pairs are invariant under
translation. -/]
theorem exists_smul_eq_smul_and_smul_eq_smul {G α β : Type*} [Group G] [MulAction G α]
    [MulAction G β] (g : G) {x a : α} {y b : β} :
    (∃ k : G, k • x = g • a ∧ k • y = g • b) ↔ ∃ k : G, k • x = a ∧ k • y = b := by
  rw [(Group.mulLeft_bijective g).surjective.exists]
  simp only [mul_smul, smul_left_cancel_iff]

/-- Some group element carries `g • x` to `a` and `g • y` to `b` if and only if some group element
carries `x` to `a` and `y` to `b`: a pair and its translates have the same orbit. -/
@[to_additive /-- Some element of an additive group carries `g +ᵥ x` to `a` and `g +ᵥ y` to `b` if
and only if some element carries `x` to `a` and `y` to `b`: a pair and its translates have the same
orbit. -/]
theorem exists_smul_smul_eq_and_smul_smul_eq {G α β : Type*} [Group G] [MulAction G α]
    [MulAction G β] (g : G) {x a : α} {y b : β} :
    (∃ k : G, k • g • x = a ∧ k • g • y = b) ↔ ∃ k : G, k • x = a ∧ k • y = b := by
  conv_rhs => rw [(Group.mulRight_bijective g).surjective.exists]
  simp only [mul_smul]

/-- The orbit of a point under a submonoid lies in its orbit under any larger submonoid. -/
@[to_additive /-- The orbit of a point under an additive submonoid lies in its orbit under any
larger additive submonoid. -/]
theorem orbit_submonoid_mono {M α : Type*} [Monoid M] [MulAction M α] {S T : Submonoid M}
    (hST : S ≤ T) (a : α) : orbit S a ⊆ orbit T a := by
  rintro _ ⟨g, rfl⟩
  exact ⟨⟨g, hST g.property⟩, rfl⟩

/-- The orbit of a point under a subgroup lies in its orbit under any larger subgroup. -/
@[to_additive /-- The orbit of a point under an additive subgroup lies in its orbit under any
larger additive subgroup. -/]
theorem orbit_subgroup_mono {G α : Type*} [Group G] [MulAction G α] {L H : Subgroup G}
    (hLH : L ≤ H) (a : α) : orbit L a ⊆ orbit H a :=
  orbit_submonoid_mono (S := L.toSubmonoid) (T := H.toSubmonoid) hLH a

/-- The orbit of a point under `H.subgroupOf K` is its orbit under `H ⊓ K`. -/
@[to_additive /-- The orbit of a point under `H.addSubgroupOf K` is its orbit under `H ⊓ K`. -/]
theorem orbit_subgroupOf {G α : Type*} [Group G] [MulAction G α] (H K : Subgroup G) (a : α) :
    orbit (H.subgroupOf K) a = orbit (H ⊓ K : Subgroup G) a := by
  ext b
  rw [← orbitRel_apply, ← orbitRel_apply, orbitRel_subgroupOf]

/-- The orbit of a point under the image `Γ.map f` of a subgroup is its orbit under `Γ` acting
through `f`. -/
@[to_additive /-- The orbit of a point under the image `Γ.map f` of an additive subgroup is its
orbit under `Γ` acting through `f`. -/]
theorem orbit_subgroup_map {M N α : Type*} [Group M] [Group N] [MulAction N α] (f : M →* N)
    (Γ : Subgroup M) (a : α) : orbit (Γ.map f) a = Set.range fun γ : Γ ↦ f γ • a := by
  ext b
  constructor
  · rintro ⟨⟨_, γ, hγ, rfl⟩, rfl⟩
    exact ⟨⟨γ, hγ⟩, rfl⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨⟨f γ, γ, γ.property, rfl⟩, rfl⟩

/-- **Conjugation invariance of minimal period.** Conjugating an acting group element by `c`
and translating the point by `c` preserves the minimal period of the action. -/
theorem minimalPeriod_conj_smul {G α : Type*} [Group G] [MulAction G α] (g c : G) (x : α) :
    Function.minimalPeriod ((c * g * c⁻¹) • ·) (c • x) = Function.minimalPeriod (g • ·) x := by
  have hsc : Function.Semiconj (c • · : α → α) (g • ·) ((c * g * c⁻¹) • ·) :=
    TauCeti.smul_smul_eq_mul_mul_inv_smul_smul c g
  refine Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun n ↦ ?_
  simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← (hsc.iterate_right n).eq]
  exact (MulAction.injective c).eq_iff

/-- The orbit of `x` under the `ℕ`-action of `IterateMulAct f` is its forward orbit. -/
@[to_additive (attr := simp) /-- The orbit of `x` under the `ℕ`-action of `IterateAddAct f` is its
forward orbit. -/]
theorem orbit_iterateMulAct {α : Type*} (f : α → α) (x : α) :
    orbit (IterateMulAct f) x = Function.forwardOrbit f x := by
  ext y
  rw [Function.mem_forwardOrbit]
  constructor
  · rintro ⟨⟨n⟩, rfl⟩
    exact ⟨n, (IterateMulAct.mk_smul n x).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n⟩, IterateMulAct.mk_smul n x⟩

/-- The orbit of `x` under `Subgroup.zpowers g` consists of the points `g ^ n • x`, `n : ℤ`. -/
@[to_additive /-- The orbit of `x` under `AddSubgroup.zmultiples g` consists of the
points `n • g +ᵥ x`, `n : ℤ`. -/]
theorem mem_orbit_zpowers_iff {G α : Type*} [Group G] [MulAction G α] {g : G} {x y : α} :
    y ∈ orbit (Subgroup.zpowers g) x ↔ ∃ n : ℤ, g ^ n • x = y := by
  simp only [mem_orbit_iff, Subgroup.exists_zpowers, Subgroup.smul_def]

/-- Every orbit of a finite acting type is finite. Low priority so `Subtype.finite` is tried first
when the ambient type `α` is already finite. -/
@[to_additive /-- Every additive orbit of a finite acting type is finite. Low priority so
`Subtype.finite` is tried first when the ambient type `α` is already finite. -/]
instance (priority := low) instFiniteOrbit {M α : Type*} [SMul M α] [Finite M] (a : α) :
    Finite (orbit M a) :=
  (Set.finite_range fun m : M ↦ m • a).to_subtype

end MulAction
