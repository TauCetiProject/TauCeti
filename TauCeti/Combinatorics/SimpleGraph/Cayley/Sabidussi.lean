/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Order.Group.Action.End

/-!
# The left regular action and Sabidussi's theorem

Left multiplication by `g` is an automorphism of the Cayley graph `SimpleGraph.mulCayley S` of a
group `Γ`, and `g ↦ (x ↦ g * x)` is a homomorphism from `Γ` to the automorphism group whose action
on the vertices is regular. Conversely, by Sabidussi's theorem, a graph `G` on which a group `Γ`
acts regularly by automorphisms is the Cayley graph of `Γ` with respect to the set of group
elements moving a fixed vertex `v` to a neighbour of `v`; the isomorphism is `g ↦ g • v`. Hence a
graph on a nonempty vertex type is a Cayley graph exactly when its automorphism group has a
subgroup acting regularly on the vertices.

When `S` is closed under conjugation, right multiplications are automorphisms of the Cayley graph
as well. On an additive commutative group, Mathlib's circulant graph `circulantGraph s` is the
additive Cayley graph `addCayley s`, and the Cayley graph of a product `Γ₁ × Γ₂` with respect to
`S₁ × {1} ∪ {1} × S₂` is the box product of the two Cayley graphs.

## Main definitions

* `SimpleGraph.mulLeftIso S g`: left multiplication by `g` as an automorphism of `mulCayley S`.
* `SimpleGraph.mulLeftHom S`: the homomorphism `Γ →* (mulCayley S ≃g mulCayley S)`.
* `SimpleGraph.cayleySet Γ G v`: the set of `g : Γ` with `g • v` adjacent to `v`.

## Main results

* `SimpleGraph.existsUnique_mulLeftHom_apply_eq`: the left regular action is regular.
* `SimpleGraph.nonempty_iso_mulCayley_of_regular` (Sabidussi's theorem): a graph with a regular
  group `Γ` of automorphisms is isomorphic to `mulCayley (cayleySet Γ G v)` by `g ↦ g • v`, and
  `cayleySet Γ G v` is symmetric and avoids `1`.
* `SimpleGraph.exists_iso_mulCayley_iff`: a graph on a nonempty vertex type is a Cayley graph of
  a group in its universe exactly when its automorphism group has a subgroup acting regularly.
* `SimpleGraph.mulCayley_adj_mul_right_iff`: for `S` closed under conjugation, right
  multiplications preserve adjacency.
* `SimpleGraph.circulantGraph_eq_addCayley`: circulant graphs are the additive Cayley graphs of
  commutative groups.
* `SimpleGraph.mulCayley_prod_eq_boxProd`: the Cayley graph of a product group with respect to
  `S₁ × {1} ∪ {1} × S₂` is the box product of the Cayley graphs.

The results on normal Cayley graphs and on products have additive forms
(`SimpleGraph.addCayley_adj_add_right_iff`, `SimpleGraph.addCayley_prod_eq_boxProd`).

The definitions and the proofs of the first five results are adapted from the file
`ASGT/GraphSymmetryAndCayleyGraphs/Cayley.lean` of the project lean-ASGT
(https://github.com/bjbraams/lean-ASGT).

## References

* C. Godsil, G. Royle, *Algebraic Graph Theory*, Springer (2001), Theorem 3.1.2, p. 35, and
  Lemmas 3.7.1 and 3.7.2, p. 48.
* B. Alspach, *Cayley graphs*, in L. W. Beineke, R. J. Wilson (eds.), *Topics in Algebraic Graph
  Theory*, Cambridge University Press (2004), Theorem 2.2, p. 158.
-/

public section

open scoped Pointwise

namespace SimpleGraph

universe u

variable {Γ : Type*} [Group Γ]

/-! ### The left regular action -/

/-- Left multiplication by `g` as an automorphism of the Cayley graph `mulCayley S`. -/
def mulLeftIso (S : Set Γ) (g : Γ) : mulCayley S ≃g mulCayley S where
  toEquiv := Equiv.mulLeft g
  map_rel_iff' := mulCayley_adj_mul_iff_right

@[simp]
theorem mulLeftIso_apply (S : Set Γ) (g x : Γ) : mulLeftIso S g x = g * x := (rfl)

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

@[simp]
theorem mem_cayleySet_iff {V : Type*} (G : SimpleGraph V) [MulAction Γ V] (v : V) (g : Γ) :
    g ∈ cayleySet Γ G v ↔ G.Adj (g • v) v :=
  Iff.rfl

/-- **Sabidussi's theorem.** If `Γ` acts regularly on the vertices of `G` by automorphisms, then
for every vertex `v` the set `cayleySet Γ G v` is symmetric and avoids `1`, and `g ↦ g • v` is
an isomorphism from the Cayley graph `mulCayley (cayleySet Γ G v)` to `G`. -/
theorem nonempty_iso_mulCayley_of_regular {V : Type*} (G : SimpleGraph V) [MulAction Γ V]
    (hact : ∀ (g : Γ) ⦃x y : V⦄, G.Adj x y → G.Adj (g • x) (g • y))
    [MulAction.IsPretransitive Γ V] [IsCancelSMul Γ V] (v : V) :
    (cayleySet Γ G v)⁻¹ = cayleySet Γ G v ∧ (1 : Γ) ∉ cayleySet Γ G v ∧
      ∃ e : mulCayley (cayleySet Γ G v) ≃g G, ∀ g, e g = g • v := by
  have hiff (g : Γ) (x y : V) : G.Adj (g • x) (g • y) ↔ G.Adj x y :=
    ⟨fun h ↦ by simpa using hact g⁻¹ h, fun h ↦ hact g h⟩
  have hmem (g h : Γ) : g⁻¹ * h ∈ cayleySet Γ G v ↔ G.Adj (h • v) (g • v) := by
    rw [mem_cayleySet_iff, ← hiff g, smul_smul, mul_inv_cancel_left]
  refine ⟨?_, fun h1 ↦ by simp at h1, ?_⟩
  · ext g
    rw [Set.mem_inv, mem_cayleySet_iff, mem_cayleySet_iff, ← hiff g, smul_inv_smul, adj_comm]
  have hbij : Function.Bijective fun g : Γ ↦ g • v :=
    ⟨fun g h hgh ↦ IsCancelSMul.right_cancel g h v hgh, fun x ↦ MulAction.exists_smul_eq Γ v x⟩
  refine ⟨⟨Equiv.ofBijective _ hbij, fun {g h} ↦ ?_⟩, fun _ ↦ rfl⟩
  simp only [Equiv.ofBijective_apply, mulCayley_adj, hmem]
  exact ⟨fun hadj ↦ ⟨fun hgh ↦ hadj.ne (by rw [hgh]), Or.inr hadj⟩,
    fun ⟨_, h'⟩ ↦ h'.elim Adj.symm id⟩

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
    have hf (g : Γ') (x : V) : f g x = e (g * e.symm x) := rfl
    refine ⟨f.range, fun x y ↦ ?_⟩
    obtain ⟨g, hg, huniq⟩ := existsUnique_mulLeftHom_apply_eq S (e.symm x) (e.symm y)
    rw [mulLeftHom_apply] at hg
    refine ⟨⟨f g, MonoidHom.mem_range.2 ⟨g, rfl⟩⟩,
      (hf g x).trans (by rw [hg, RelIso.apply_symm_apply]), ?_⟩
    rintro ⟨-, t, rfl⟩ ht
    refine Subtype.ext (congrArg f (huniq t ?_))
    apply e.injective
    rw [mulLeftHom_apply, ← hf]
    exact ht.trans (e.apply_symm_apply y).symm
  · rintro ⟨H, hH⟩
    have : MulAction.IsPretransitive H V := ⟨fun x y ↦ (hH x y).exists⟩
    have : IsCancelSMul H V :=
      { left_cancel' := fun h x y hxy ↦ (h : G ≃g G).injective hxy
        right_cancel' := fun g h x hgh ↦ (hH x ((h : G ≃g G) x)).unique hgh rfl }
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨-, -, e, -⟩ := nonempty_iso_mulCayley_of_regular (Γ := H) G
      (fun h _ _ hxy ↦ (h : G ≃g G).map_adj_iff.2 hxy) v
    exact ⟨H, inferInstance, cayleySet H G v, ⟨e⟩⟩

/-! ### Normal Cayley graphs, circulants and products -/

/-- **Normal Cayley graphs.** When the connection set `S` is closed under conjugation, right
multiplication by every `g` is an automorphism of the Cayley graph `mulCayley S`. -/
@[to_additive /-- When the connection set `S` is closed under conjugation, right addition of
every `g` is an automorphism of the additive Cayley graph `addCayley S`. -/]
theorem mulCayley_adj_mul_right_iff {S : Set Γ} (hconj : ∀ g, ∀ s ∈ S, g * s * g⁻¹ ∈ S)
    (g x y : Γ) : (mulCayley S).Adj (x * g) (y * g) ↔ (mulCayley S).Adj x y := by
  have hmem (t : Γ) : g⁻¹ * t * g ∈ S ↔ t ∈ S :=
    ⟨fun h ↦ by simpa [mul_assoc] using hconj g _ h, fun h ↦ by simpa using hconj g⁻¹ t h⟩
  have e1 : (x * g)⁻¹ * (y * g) = g⁻¹ * (x⁻¹ * y) * g := by simp [mul_assoc]
  have e2 : (y * g)⁻¹ * (x * g) = g⁻¹ * (y⁻¹ * x) * g := by simp [mul_assoc]
  rw [mulCayley_adj, mulCayley_adj, e1, e2, hmem, hmem, ne_eq, mul_left_inj]

/-- **Circulant graphs** are the additive Cayley graphs of commutative groups:
`circulantGraph s = addCayley s`. -/
theorem circulantGraph_eq_addCayley {A : Type*} [AddCommGroup A] (s : Set A) :
    circulantGraph s = addCayley s := by
  ext u v
  simp [circulantGraph_adj, addCayley_adj, neg_add_eq_sub, or_comm]

/-- **Cayley graphs of products.** The Cayley graph of `Γ₁ × Γ₂` with respect to
`S₁ × {1} ∪ {1} × S₂` is the box product of the Cayley graphs of `S₁` and `S₂`. -/
@[to_additive addCayley_prod_eq_boxProd /-- The additive Cayley graph of `Γ₁ × Γ₂` with respect
to `S₁ × {0} ∪ {0} × S₂` is the box product of the additive Cayley graphs of `S₁` and `S₂`. -/]
theorem mulCayley_prod_eq_boxProd {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂] (S₁ : Set Γ₁)
    (S₂ : Set Γ₂) : mulCayley (S₁ ×ˢ {1} ∪ {1} ×ˢ S₂) = mulCayley S₁ □ mulCayley S₂ := by
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [mulCayley_adj, boxProd_adj, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff,
    Prod.inv_mk, Prod.mk_mul_mk, ne_eq, Prod.mk.injEq, inv_mul_eq_one]
  by_cases h₁ : x₁ = y₁ <;> by_cases h₂ : x₂ = y₂ <;> subst_vars <;> simp_all [eq_comm]

end SimpleGraph
