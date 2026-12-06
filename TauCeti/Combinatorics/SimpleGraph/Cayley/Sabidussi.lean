/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Order.Group.Action.End
public import TauCeti.GroupTheory.GroupAction.Regular.Basic

/-!
# The left regular action and Sabidussi's theorem

Left multiplication by `g` is an automorphism of the Cayley graph `SimpleGraph.mulCayley S` of a
group `Γ`, and `g ↦ (x ↦ g * x)` is a homomorphism from `Γ` to the automorphism group whose action
on the vertices is regular. Conversely, by Sabidussi's theorem, a graph `G` on which a group `Γ`
acts regularly by automorphisms is the Cayley graph of `Γ` with respect to the set of group
elements moving a fixed vertex `v` to a neighbour of `v`; the isomorphism is `g ↦ g • v`. Hence a
graph on a nonempty vertex type is a Cayley graph exactly when its automorphism group has a
subgroup acting regularly on the vertices.

## Main definitions

* `TauCeti.mulLeftIso S g`: left multiplication by `g` as an automorphism of `mulCayley S`.
* `TauCeti.mulLeftHom S`: the homomorphism `Γ →* (mulCayley S ≃g mulCayley S)`.
* `TauCeti.cayleySet Γ G v`: the set of `g : Γ` with `g • v` adjacent to `v`.

## Main results

* `TauCeti.existsUnique_mulLeftHom_apply_eq`: the left regular action is regular.
* `SimpleGraph.inv_cayleySet`, `SimpleGraph.one_notMem_cayleySet`,
  `SimpleGraph.mulCayley_cayleySet_adj`: for an action by automorphisms, `cayleySet Γ G v` is
  symmetric and avoids `1`, and `g`, `h` are adjacent in its Cayley graph exactly when `g • v`
  and `h • v` are adjacent in `G`.
* `SimpleGraph.nonempty_iso_mulCayley_of_regular` (Sabidussi's theorem): a graph with a regular
  group `Γ` of automorphisms is isomorphic to `mulCayley (cayleySet Γ G v)` by `g ↦ g • v`, and
  `cayleySet Γ G v` is symmetric and avoids `1`.
* `SimpleGraph.exists_iso_mulCayley_iff`: a graph on a nonempty vertex type is a Cayley graph of
  a group in its universe exactly when its automorphism group has a subgroup acting regularly.

The definitions and the proofs of `existsUnique_mulLeftHom_apply_eq`,
`nonempty_iso_mulCayley_of_regular` and `exists_iso_mulCayley_iff` are adapted from the file
`ASGT/GraphSymmetryAndCayleyGraphs/Cayley.lean` of the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer (2001), Theorem 3.1.2, p. 35, and
  Lemmas 3.7.1 and 3.7.2, p. 48.
* B. Alspach, *Cayley graphs*, in L. W. Beineke, R. J. Wilson (eds.), *Topics in Algebraic Graph
  Theory*, Cambridge University Press (2004), Theorem 2.2, p. 158.
-/

public section

open SimpleGraph
open scoped Pointwise

universe u

variable {Γ : Type*} [Group Γ]

namespace TauCeti

/-! ### The left regular action -/

/-- Left multiplication by `g` as an automorphism of the Cayley graph `mulCayley S`. -/
def mulLeftIso (S : Set Γ) (g : Γ) : mulCayley S ≃g mulCayley S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := mulCayley_adj_mul_iff_right

@[simp]
theorem mulLeftIso_apply (S : Set Γ) (g x : Γ) : mulLeftIso S g x = g * x := (rfl)

@[simp]
theorem mulLeftIso_symm_apply (S : Set Γ) (g x : Γ) :
    (mulLeftIso S g).symm x = g⁻¹ * x := (rfl)

/-- Left multiplication as a homomorphism from `Γ` into the automorphism group of the Cayley
graph `mulCayley S`. -/
def mulLeftHom (S : Set Γ) : Γ →* (mulCayley S ≃g mulCayley S) where
  toFun := mulLeftIso S
  map_one' := RelIso.ext fun x ↦ one_mul x
  map_mul' g h := RelIso.ext fun x ↦ mul_assoc g h x

@[simp]
theorem mulLeftHom_apply (S : Set Γ) (g x : Γ) : mulLeftHom S g x = g * x := (rfl)

/-- **The left regular action** is regular: for any two vertices `x`, `y` of a Cayley graph,
exactly one group element `g` carries `x` to `y` by left multiplication. -/
theorem existsUnique_mulLeftHom_apply_eq (S : Set Γ) (x y : Γ) :
    ∃! g : Γ, mulLeftHom S g x = y := by
  simp only [mulLeftHom_apply]
  exact ⟨y * x⁻¹, inv_mul_cancel_right y x, fun g hg ↦ eq_mul_inv_of_mul_eq hg⟩

/-- Left multiplication is injective as a homomorphism into the automorphism group: `g` moves
`1` to `g`. -/
theorem mulLeftHom_injective (S : Set Γ) : Function.Injective (mulLeftHom S) := fun g h hgh ↦ by
  simpa using DFunLike.congr_fun hgh 1

/-! ### Sabidussi's theorem -/

/-- The connection set of an action of `Γ` on the vertices of `G` at the vertex `v`: the group
elements moving `v` to a neighbour of `v`. -/
def cayleySet (Γ : Type*) [Group Γ] {V : Type*} (G : SimpleGraph V) [MulAction Γ V]
    (v : V) : Set Γ :=
  {g | G.Adj (g • v) v}

end TauCeti

namespace SimpleGraph

open TauCeti

@[simp]
theorem mem_cayleySet_iff {V : Type*} (G : SimpleGraph V) [MulAction Γ V] (v : V) (g : Γ) :
    g ∈ cayleySet Γ G v ↔ G.Adj (g • v) v :=
  Iff.rfl

/-- The connection set `cayleySet Γ G v` never contains `1`, since `G` has no loops. -/
theorem one_notMem_cayleySet {V : Type*} (G : SimpleGraph V) [MulAction Γ V] (v : V) :
    (1 : Γ) ∉ cayleySet Γ G v := by
  simp

/-- If `Γ` acts on the vertices of `G` by automorphisms, the connection set `cayleySet Γ G v` is
symmetric. -/
theorem inv_cayleySet {V : Type*} (G : SimpleGraph V) [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y)) (v : V) :
    (cayleySet Γ G v)⁻¹ = cayleySet Γ G v := by
  ext g
  simp only [Set.mem_inv, mem_cayleySet_iff]
  exact ⟨fun h ↦ by simpa [adj_comm] using hact g h, fun h ↦ by simpa [adj_comm] using hact g⁻¹ h⟩

/-- If `Γ` acts on the vertices of `G` by automorphisms, two group elements are adjacent in the
Cayley graph `mulCayley (cayleySet Γ G v)` exactly when they move `v` to adjacent vertices. -/
theorem mulCayley_cayleySet_adj {V : Type*} (G : SimpleGraph V) [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y)) (v : V) (g h : Γ) :
    (mulCayley (cayleySet Γ G v)).Adj g h ↔ G.Adj (g • v) (h • v) := by
  have hmem (g h : Γ) : g⁻¹ * h ∈ cayleySet Γ G v ↔ G.Adj (h • v) (g • v) := by
    rw [mem_cayleySet_iff, mul_smul]
    exact ⟨fun hadj ↦ by simpa using hact g hadj, fun hadj ↦ by simpa using hact g⁻¹ hadj⟩
  simp only [mulCayley_adj, hmem]
  exact ⟨fun ⟨_, h'⟩ ↦ h'.elim Adj.symm id,
    fun hadj ↦ ⟨fun hgh ↦ hadj.ne (by rw [hgh]), Or.inr hadj⟩⟩

/-- **Sabidussi's theorem.** If `Γ` acts regularly on the vertices of `G` by automorphisms, then
for every vertex `v` the set `cayleySet Γ G v` is symmetric and avoids `1`, and `g ↦ g • v` is
an isomorphism from the Cayley graph `mulCayley (cayleySet Γ G v)` to `G`. -/
theorem nonempty_iso_mulCayley_of_regular {V : Type*} (G : SimpleGraph V) [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y))
    [MulAction.IsPretransitive Γ V] [IsCancelSMul Γ V] (v : V) :
    (cayleySet Γ G v)⁻¹ = cayleySet Γ G v ∧ (1 : Γ) ∉ cayleySet Γ G v ∧
      ∃ e : mulCayley (cayleySet Γ G v) ≃g G, ∀ g, e g = g • v :=
  ⟨inv_cayleySet G hact v, one_notMem_cayleySet G v,
    ⟨MulAction.regularEquiv Γ v, fun {g h} ↦ by
      simpa only [MulAction.regularEquiv_apply] using (mulCayley_cayleySet_adj G hact v g h).symm⟩,
    fun g ↦ MulAction.regularEquiv_apply v g⟩

/-- **Recognition of Cayley graphs.** A graph on a nonempty vertex type is isomorphic to a Cayley
graph of some group in the same universe exactly when its automorphism group has a subgroup
acting regularly on the vertices. -/
theorem exists_iso_mulCayley_iff {V : Type u} [Nonempty V] (G : SimpleGraph V) :
    (∃ (Γ' : Type u) (_ : Group Γ') (S : Set Γ'), Nonempty (mulCayley S ≃g G)) ↔
      ∃ H : Subgroup (G ≃g G), ∀ x y : V, ∃! h : H, (h : G ≃g G) x = y := by
  constructor
  · rintro ⟨Γ', _, S, ⟨e⟩⟩
    let f : Γ' →* (G ≃g G) :=
      { toFun := fun g ↦ (e.symm.trans (mulLeftIso S g)).trans e
        map_one' := RelIso.ext fun x ↦ by simp
        map_mul' := fun g h ↦ RelIso.ext fun x ↦ by simp [mul_assoc] }
    have hf (g : Γ') (x : V) : f g x = e (g * e.symm x) := by simp [f]
    refine ⟨f.range, fun x y ↦ ?_⟩
    obtain ⟨g, hg, huniq⟩ := existsUnique_mulLeftHom_apply_eq S (e.symm x) (e.symm y)
    rw [mulLeftHom_apply] at hg
    refine ⟨⟨f g, MonoidHom.mem_range.2 ⟨g, rfl⟩⟩,
      (hf g x).trans (by rw [hg, RelIso.apply_symm_apply]), ?_⟩
    rintro ⟨_, ht'⟩ ht
    obtain ⟨t, rfl⟩ := MonoidHom.mem_range.1 ht'
    refine Subtype.ext (congrArg f (huniq t ?_))
    apply e.injective
    rw [mulLeftHom_apply, ← hf]
    exact ht.trans (e.apply_symm_apply y).symm
  · rintro ⟨H, hH⟩
    have hsmul (h : H) (x : V) : h • x = (h : G ≃g G) x := by
      simp only [Subgroup.smul_def, RelIso.smul_def]
    have : MulAction.IsPretransitive H V :=
      ⟨fun x y ↦ by simpa only [hsmul] using (hH x y).exists⟩
    have : IsCancelSMul H V :=
      { left_cancel' := fun h x y hxy ↦
          (h : G ≃g G).injective (by simpa only [hsmul] using hxy)
        right_cancel' := fun g h x hgh ↦
          (hH x ((h : G ≃g G) x)).unique (by simpa only [hsmul] using hgh) rfl }
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨-, -, e, -⟩ := nonempty_iso_mulCayley_of_regular (Γ := H) G
      (fun h _ _ hxy ↦ by simpa only [hsmul] using (h : G ≃g G).map_adj_iff.2 hxy) v
    exact ⟨H, inferInstance, cayleySet H G v, ⟨e⟩⟩

end SimpleGraph
