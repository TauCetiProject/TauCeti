/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Fintype.Order

/-!
# Directed colimits of monoids, rings and algebras

Basic API for Mathlib's generic `DirectLimit G f` of a directed system of monoids or groups `G i`
with monoid homomorphisms as transition maps, of a directed system of rings with ring
homomorphisms as transition maps, and of a directed system of `A`-algebras with `A`-algebra
transition maps.

Mathlib equips `DirectLimit G f` with its monoid and group structures and bundles the canonical
maps from the components as linear maps and ring homomorphisms. Here they are bundled as monoid
homomorphisms `TauCeti.DirectLimit.Monoid.of G f i : G i →* DirectLimit G f`, with the universal
property `TauCeti.DirectLimit.Monoid.lift`. The canonical map, its universal property, their
compatibility lemmas and `TauCeti.DirectLimit.Monoid.hom_ext` follow Mathlib's
`DirectLimit.Ring.of`, `DirectLimit.Ring.lift` and `DirectLimit.Ring.hom_ext` in
`Mathlib/Algebra/Colimit/DirectLimit.lean`, with monoid homomorphisms in place of ring
homomorphisms. Every element of the direct limit comes from some component, and the index set is
directed, so every finite subset of the direct limit lies in the image of a single component
(`TauCeti.DirectLimit.Monoid.exists_subset_range_of`). This is how properties defined by finitely
many elements at a time pass to direct limits.

## Main declarations

* `TauCeti.DirectLimit.Monoid.of`: the canonical map from a component, as a monoid homomorphism.
* `TauCeti.DirectLimit.Monoid.lift`: the universal property of the direct limit of monoids.
* `TauCeti.DirectLimit.Monoid.hom_ext`: monoid homomorphisms out of the direct limit agree when
  they agree on every component.
* `TauCeti.DirectLimit.Monoid.exists_subset_range_of`: every finite subset of the direct limit lies
  in the image of a single component.
* `TauCeti.DirectLimit.Monoid.of_injective`: the canonical maps into a direct limit of monoids are
  injective when the transition maps are.
* `TauCeti.DirectLimit.Monoid.monotone_range_of`,
  `TauCeti.DirectLimit.Monoid.iSup_range_of_eq_top`: a direct limit of groups is the increasing
  union of the images of its components.
* `TauCeti.DirectLimit.Algebra.of_comp_f`: the canonical maps into a direct limit of algebras are
  compatible with the transition maps. This is the algebra version of
  `TauCeti.Ring.DirectLimit.of_comp_f` in `TauCeti/Algebra/Colimit/Ring/Basic.lean`.
* `TauCeti.DirectLimit.Algebra.toLinearMap_of`: the canonical maps into a direct limit of algebras
  and into the direct limit of the underlying modules agree.
* `TauCeti.DirectLimit.Algebra.of_eq_zero_iff`, `TauCeti.DirectLimit.Algebra.of_injective`: an
  element of a stage vanishes in the direct limit of algebras if and only if it vanishes at a later
  stage, and the canonical maps are injective when the transition maps are.
* `TauCeti.DirectLimit.Algebra.exists_lift`: finitely many elements of a direct limit of algebras
  come from a common stage.
* `TauCeti.DirectLimit.Ring.of_comp_f`: the same compatibility for Mathlib's generic direct limit
  of rings, with canonical maps `DirectLimit.Ring.of`.
* `TauCeti.DirectedSystem.ringHom_self`, `TauCeti.DirectedSystem.ringHom_comp`: the axioms of a
  directed system of ring homomorphisms, stated as equalities of ring homomorphisms.
-/

public section

namespace TauCeti

namespace DirectLimit.Monoid

open _root_.DirectLimit

variable {ι : Type*} [Preorder ι] {G : ι → Type*} {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*}
  {f : ∀ _ _ h, T h} [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)] [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι] [∀ i, MulOneClass (G i)]
  [∀ i j h, MonoidHomClass (T h) (G i) (G j)]

variable (G f) in
/-- The canonical map from a component to the direct limit, as a monoid homomorphism. -/
def of (i : ι) : G i →* DirectLimit G f where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (one_def i).symm
  map_mul' x y := (mul_def i x y).symm

@[simp]
theorem of_apply (i : ι) (x : G i) : of G f i x = ⟦⟨i, x⟩⟧ := (rfl)

theorem of_f {i j : ι} (hij : i ≤ j) (x : G i) : of G f j (f i j hij x) = of G f i x :=
  .symm <| eq_of_le ..

variable {P : Type*} [MulOneClass P]

variable (G f) in
/-- The universal property of the direct limit of monoids: monoid homomorphisms from the components
which are compatible with the transition maps induce a monoid homomorphism out of the direct
limit. -/
-- `MonoidHom` is spelled out because the source dot-notation lint reads a `→*` result as a
-- function arrow taking an explicit `DirectLimit` argument, which `lift` does not have.
def lift (g : ∀ i, G i →* P) (Hg : ∀ i j hij x, g j (f i j hij x) = g i x) :
    MonoidHom (DirectLimit G f) P where
  toFun := _root_.DirectLimit.lift _ (g · ·) fun i j h x ↦ (Hg i j h x).symm
  map_one' := lift_one _ _
  map_mul' := lift_mul _ _

variable (g : ∀ i, G i →* P) (Hg : ∀ i j hij x, g j (f i j hij x) = g i x)

@[simp]
theorem lift_mk (i : ι) (x : G i) : lift G f g Hg ⟦⟨i, x⟩⟧ = g i x := (rfl)

theorem lift_of (i : ι) (x : G i) : lift G f g Hg (of G f i x) = g i x := (rfl)

@[simp]
theorem lift_comp_of (i : ι) : (lift G f g Hg).comp (of G f i) = g i :=
  MonoidHom.ext (lift_of g Hg i)

@[ext]
theorem hom_ext {g₁ g₂ : DirectLimit G f →* P}
    (h : ∀ i, g₁.comp (of G f i) = g₂.comp (of G f i)) : g₁ = g₂ := by
  ext x
  induction x using DirectLimit.induction with | _ i x
  exact DFunLike.congr_fun (h i) x

/-- Every finite subset of the direct limit of a directed system of monoids lies in the image of a
single component. -/
theorem exists_subset_range_of (s : Finset (DirectLimit G f)) :
    ∃ i, (s : Set (DirectLimit G f)) ⊆ Set.range (of G f i) := by
  refine Directed.exists_mem_subset_of_finset_subset_biUnion
    (directed_of_isDirected_le fun i j hij => ?_) fun z _ => ?_
  · -- The images increase along the index set, by compatibility with the transitions.
    rintro _ ⟨x, rfl⟩
    exact ⟨f i j hij x, of_f hij x⟩
  · obtain ⟨i, x, rfl⟩ := exists_eq_mk f z
    exact Set.mem_iUnion.2 ⟨i, x, rfl⟩

/-- If the transition maps of a directed system of monoids are injective, then so are the canonical
maps into its direct limit. -/
theorem of_injective (hf : ∀ i j h, Function.Injective (f i j h)) (i : ι) :
    Function.Injective (of G f i) := by
  intro x y hxy
  rw [of_apply, of_apply] at hxy
  exact mk_injective (f · · ·) hf i hxy

section Group

variable {ι : Type*} [Preorder ι] {G : ι → Type*} {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*}
  {f : ∀ _ _ h, T h} [∀ i j (h : i ≤ j), FunLike (T h) (G i) (G j)] [DirectedSystem G (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι] [∀ i, Group (G i)]
  [∀ i j h, MonoidHomClass (T h) (G i) (G j)]

/-- The images of the components in a direct limit of groups increase with the index. -/
theorem monotone_range_of : Monotone fun i ↦ (of G f i).range := by
  rintro i j hij _ ⟨x, rfl⟩
  exact ⟨f i j hij x, of_f hij x⟩

/-- A direct limit of groups is the union of the images of its components. -/
theorem iSup_range_of_eq_top : ⨆ i, (of G f i).range = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨i, x, rfl⟩ := exists_eq_mk f x
  exact Subgroup.mem_iSup_of_mem i ⟨x, of_apply i x⟩

end Group

end DirectLimit.Monoid

namespace DirectLimit.Algebra

variable {A ι : Type*} [CommSemiring A] [Preorder ι] {B : ι → Type*} [∀ i, Semiring (B i)]
  [∀ i, Algebra A (B i)] {f : ∀ i j, i ≤ j → B i →ₐ[A] B j} [DirectedSystem B (f · · ·)]
  [IsDirectedOrder ι] [Nonempty ι]

open _root_.DirectLimit.Algebra

/-- The canonical maps into a direct limit of algebras are compatible with the transition
maps. -/
@[simp]
theorem of_comp_f {i j : ι} (hij : i ≤ j) : (of B f j).comp (f i j hij) = of B f i :=
  AlgHom.ext fun _ ↦ of_f _ _

/-- The linear map underlying the canonical map into a direct limit of algebras is the canonical map
into the direct limit of the underlying modules. The transition maps can be bundled algebra
homomorphisms of any kind, for example bialgebra homomorphisms. -/
theorem toLinearMap_of {T : ∀ ⦃i j : ι⦄, i ≤ j → Type*} {g : ∀ i j (h : i ≤ j), T h}
    [∀ i j (h : i ≤ j), FunLike (T h) (B i) (B j)] [DirectedSystem B (g · · ·)]
    [∀ i j (h : i ≤ j), AlgHomClass (T h) A (B i) (B j)] (i : ι) :
    (of B g i).toLinearMap = _root_.DirectLimit.Module.of A ι B g i :=
  LinearMap.ext fun x ↦ by
    rw [AlgHom.toLinearMap_apply, of_apply, _root_.DirectLimit.Module.of_apply]

/-- An element of a stage vanishes in a direct limit of algebras if and only if it vanishes at
some later stage. -/
theorem of_eq_zero_iff {i : ι} (x : B i) : of B f i x = 0 ↔ ∃ j, ∃ h : i ≤ j, f i j h x = 0 := by
  rw [of_apply]
  exact _root_.DirectLimit.exists_eq_zero ⟨i, x⟩

/-- If the transition maps of a directed system of algebras are injective, then so are the
canonical maps into its direct limit. -/
theorem of_injective (hf : ∀ i j h, Function.Injective (f i j h)) (i : ι) :
    Function.Injective (of B f i) := by
  intro x y hxy
  rw [of_apply, of_apply] at hxy
  exact _root_.DirectLimit.mk_injective (f · · ·) hf i hxy

/-- Finitely many elements of a direct limit of algebras come from a common stage. -/
theorem exists_lift {κ : Type*} [Finite κ] (x : κ → _root_.DirectLimit B f) :
    ∃ i, ∃ y : κ → B i, ∀ k, of B f i (y k) = x k := by
  choose j y hy using fun k ↦ _root_.DirectLimit.exists_eq_mk _ (x k)
  obtain ⟨i, hi⟩ := Finite.exists_le j
  exact ⟨i, fun k ↦ f _ i (hi k) (y k), fun k ↦ by rw [of_f, of_apply, hy k]⟩

end DirectLimit.Algebra

section Ring

variable {ι : Type*} [Preorder ι] {G : ι → Type*} [∀ i, NonAssocSemiring (G i)]
  {f : ∀ i j, i ≤ j → G i →+* G j} [DirectedSystem G (f · · ·)]

variable (f) in
/-- The transition map of a directed system of ring homomorphisms from a stage to itself is the
identity. -/
theorem DirectedSystem.ringHom_self (i : ι) : f i i le_rfl = RingHom.id (G i) :=
  RingHom.ext fun x ↦ _root_.DirectedSystem.map_self' f x

/-- The transition maps of a directed system of ring homomorphisms compose. -/
theorem DirectedSystem.ringHom_comp {i j k : ι} (hij : i ≤ j) (hjk : j ≤ k) :
    (f j k hjk).comp (f i j hij) = f i k (hij.trans hjk) :=
  RingHom.ext fun x ↦ _root_.DirectedSystem.map_map' f hij hjk x

variable [IsDirectedOrder ι] [Nonempty ι]

open _root_.DirectLimit.Ring in
/-- The canonical maps into a direct limit of rings are compatible with the transition maps. -/
@[simp]
theorem DirectLimit.Ring.of_comp_f {i j : ι} (hij : i ≤ j) :
    (of G f j).comp (f i j hij) = of G f i :=
  RingHom.ext fun _ ↦ of_f _ _

end Ring

end TauCeti
