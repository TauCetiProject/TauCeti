/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi

/-!
# Matching conditions along a tree of components

A genus-zero nodal curve is a tree of spheres. Write its components as `Option ι`: the component
`none` is a distinguished *root* component (the core of a stable map, or any chosen component),
and every other component `some i` is attached to its *parent* component `parent i` at one node.
A section of a bundle over the curve is a family of sections `ξ a` over the components that agree
at every node. Abstractly, for modules `X a` of sections over the components and, at the node of
`i`, a module `E i` (the fibre at the node) with two linear evaluations

* `evChild i : X (some i) → E i`, at the point of the component `some i` lying on the node, and
* `evParent i : X (parent i) → E i`, at the point of the parent component lying on the node,

the **matching map** (`TauCeti.treeMatching`) is

`(∀ a, X a) → (∀ i, E i),  ξ ↦ (i ↦ evChild i (ξ (some i)) - evParent i (ξ (parent i)))`,

and the families that agree at every node form its kernel.

**Surjectivity.** If the relation "`j` is the parent of `i`" is well founded, as it is when the
components form a finite tree, and every `evChild i` is surjective, then the matching map is
surjective (`TauCeti.treeMatching_surjective`): given the prescribed jumps `f i`, the components
are chosen one after another away from the root, each one so that it has the jump `f i` relative
to its already chosen parent. For a tree of curves with components `C a` and a holomorphic bundle
`V`, take `X a = H⁰(C a, V)` with the evaluations at the nodes. The matching map is then the
middle map `⨁ₐ H⁰(C a, V) → ⨁_nodes V_node` of the normalization sequence

`0 → H⁰(C, V) → ⨁ₐ H⁰(C a, V) → ⨁_nodes V_node → H¹(C, V) → ⨁ₐ H¹(C a, V) → 0`,

which is not constructed here; its surjectivity is what makes `H¹(C, V)` vanish once every
`H¹(C a, V)` does. The hypothesis on `evChild` asks for the sections of `V` over each non-root
component to reach every vector of the fibre at its node. For the pullback `V = u* TX` along a
genus-zero stable map with one nonconstant component, choose that component as the root: every
other component is contracted, `u* TX` is trivial on it, and its constant sections evaluate
bijectively onto the fibre. On a finite tree with finite-dimensional `X a` the matched families
have dimension `∑ₐ dim X a - ∑ᵢ dim E i` (`TauCeti.finrank_ker_treeMatching_add_sum_finrank`).

**Regularity of the nodal problem.** The same argument works for operators. Let
`D a : X a → Y a` be linear maps, such as the linearized Cauchy–Riemann operators on the
components of a nodal pseudoholomorphic map, with `evChild` and `evParent` evaluations of sections
at the nodes. If every `D a` is surjective and the evaluation `evChild i` restricted to the kernel
of `D (some i)` is surjective, then the nodal operator, `ξ ↦ (a ↦ D a (ξ a))` on the families that
agree at every node, is surjective (`TauCeti.exists_treeMatching_eq_zero_and_apply_eq`): a nodal
map whose components are regular, and whose kernels evaluate onto the tangent space at each node,
is regular. Its kernel consists of the families in the kernels `ker (D a)` that agree at every
node, the kernel of the matching map of the restrictions of the evaluations to `ker (D a)`, to
which the dimension count above applies.

## Main definitions

* `TauCeti.treeMatching parent evChild evParent`: the matching map of a tree of components.

## Main results

* `TauCeti.treeMatching_surjective`: on a well-founded tree with surjective evaluations at the
  nodes, the matching map is surjective.
* `TauCeti.finrank_ker_treeMatching_add_sum_finrank`: the dimension count of the matched
  families.
* `TauCeti.exists_treeMatching_eq_zero_and_apply_eq`: regular components whose kernels evaluate
  onto the fibres at the nodes give a regular nodal operator.

## References

* W. Fulton and R. Pandharipande, *Notes on stable maps and quantum cohomology*, Proc. Sympos.
  Pure Math. 62, Part 2 (1997), proof of Lemma 10, for the normalization sequence of a tree of
  rational curves.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), §6.2, on the linearized operators of stable maps.
-/

public section

open Function LinearMap Module

namespace TauCeti

variable {R ι : Type*} {X : Option ι → Type*} {E : ι → Type*}

/-- The value at the parent component of `i` of a family defined on the components `some j`
with `parent i = some j`; it is `0` when the parent is the root `none`. -/
private def parentValue [∀ a, Zero (X a)] :
    (a : Option ι) → (∀ j, a = some j → X (some j)) → X a
  | none, _ => 0
  | some j, g => g j rfl

private theorem parentValue_eq [∀ a, Zero (X a)] (g : ∀ j, X (some j)) :
    ∀ a : Option ι, parentValue a (fun j _ ↦ g j) = Option.rec (motive := X) 0 g a
  | none => rfl
  | some _ => rfl

section Ring

variable [Ring R] [∀ a, AddCommGroup (X a)] [∀ a, Module R (X a)] [∀ i, AddCommGroup (E i)]
  [∀ i, Module R (E i)] (parent : ι → Option ι) (evChild : ∀ i, X (some i) →ₗ[R] E i)
  (evParent : ∀ i, X (parent i) →ₗ[R] E i)

/-- The **matching map** of a tree of components: the components are `Option ι`, the component
`some i` is attached to `parent i` at a node with fibre `E i`, and the map sends a family of
sections `ξ` to its jumps `evChild i (ξ (some i)) - evParent i (ξ (parent i))` at the nodes. Its
kernel consists of the families that agree at every node. -/
def treeMatching : (∀ a, X a) →ₗ[R] ∀ i, E i :=
  LinearMap.pi fun i ↦ evChild i ∘ₗ proj (some i) - evParent i ∘ₗ proj (parent i)

variable {parent evChild evParent}

@[simp]
theorem treeMatching_apply (ξ : ∀ a, X a) (i : ι) :
    treeMatching parent evChild evParent ξ i =
      evChild i (ξ (some i)) - evParent i (ξ (parent i)) := by
  simp [treeMatching]

/-- A family lies in the kernel of the matching map exactly when it agrees at every node. -/
theorem mem_ker_treeMatching {ξ : ∀ a, X a} :
    ξ ∈ ker (treeMatching parent evChild evParent) ↔
      ∀ i, evChild i (ξ (some i)) = evParent i (ξ (parent i)) := by
  simp [funext_iff, sub_eq_zero]

/-- **The matching map of a tree is surjective.** If the parent relation is well founded, as on a
finite tree, and the evaluation `evChild i` of every non-root component at its node is surjective,
then every family of jumps at the nodes is attained: the components can be chosen one after
another away from the root so that each has the prescribed jump relative to its parent. -/
theorem treeMatching_surjective (hwf : WellFounded fun j i : ι ↦ parent i = some j)
    (hchild : ∀ i, Surjective (evChild i)) : Surjective (treeMatching parent evChild evParent) := by
  intro f
  -- Choose the component `some i` after its parent, with jump `f i` relative to it.
  let F : ∀ i, (∀ j, parent i = some j → X (some j)) → X (some i) := fun i g ↦
    surjInv (hchild i) (f i + evParent i (parentValue (parent i) g))
  let ξ : ∀ i, X (some i) := hwf.fix F
  refine ⟨Option.rec (motive := X) 0 ξ, funext fun i ↦ ?_⟩
  have hξ : ξ i = surjInv (hchild i) (f i + evParent i (parentValue (parent i) fun j _ ↦ ξ j)) :=
    hwf.fix_eq F i
  rw [treeMatching_apply, ← parentValue_eq ξ (parent i)]
  -- `Option.rec 0 ξ (some i)` reduces to `ξ i`.
  dsimp only
  rw [hξ, surjInv_eq (hchild i), add_sub_cancel_right]

end Ring

section DivisionRing

variable [DivisionRing R] [∀ a, AddCommGroup (X a)] [∀ a, Module R (X a)]
  [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)] {parent : ι → Option ι}
  {evChild : ∀ i, X (some i) →ₗ[R] E i} {evParent : ∀ i, X (parent i) →ₗ[R] E i}

/-- **The dimension count of a tree of components.** On a finite well-founded tree with
finite-dimensional sections and surjective evaluations at the nodes, the families that agree at
every node have dimension `∑ₐ dim X a - ∑ᵢ dim E i`: each node imposes `dim E i` independent
conditions. -/
theorem finrank_ker_treeMatching_add_sum_finrank [Fintype ι] [∀ a, FiniteDimensional R (X a)]
    (hwf : WellFounded fun j i : ι ↦ parent i = some j)
    (hchild : ∀ i, Surjective (evChild i)) :
    finrank R (ker (treeMatching parent evChild evParent)) + ∑ i, finrank R (E i) =
      ∑ a, finrank R (X a) := by
  have (i : ι) : FiniteDimensional R (E i) := .of_surjective (evChild i) (hchild i)
  rw [← Module.finrank_pi_fintype, ← Module.finrank_pi_fintype,
    ← (treeMatching parent evChild evParent).finrank_range_add_finrank_ker,
    range_eq_top.2 (treeMatching_surjective hwf hchild), finrank_top, add_comm]

end DivisionRing

section Operator

variable [Ring R] [∀ a, AddCommGroup (X a)] [∀ a, Module R (X a)] [∀ i, AddCommGroup (E i)]
  [∀ i, Module R (E i)] {Y : Option ι → Type*} [∀ a, AddCommGroup (Y a)] [∀ a, Module R (Y a)]
  {parent : ι → Option ι} {evChild : ∀ i, X (some i) →ₗ[R] E i}
  {evParent : ∀ i, X (parent i) →ₗ[R] E i}

/-- **Regular components give a regular nodal operator.** Let `D a : X a → Y a` be surjective
linear maps on the components of a well-founded tree, and suppose that on every non-root component
the evaluation at its node is surjective on the kernel of `D`. Then every family `y` of targets is
the image under the componentwise operator of a family of sections agreeing at every node: the
operator `ξ ↦ (a ↦ D a (ξ a))` on the kernel of the matching map is surjective. -/
theorem exists_treeMatching_eq_zero_and_apply_eq (D : ∀ a, X a →ₗ[R] Y a)
    (hwf : WellFounded fun j i : ι ↦ parent i = some j) (hD : ∀ a, Surjective (D a))
    (hchild : ∀ i, Surjective ((evChild i).domRestrict (ker (D (some i))))) (y : ∀ a, Y a) :
    ∃ ξ : ∀ a, X a, treeMatching parent evChild evParent ξ = 0 ∧ ∀ a, D a (ξ a) = y a := by
  -- Solve the equations componentwise, then remove the jumps at the nodes with kernel elements.
  let η : ∀ a, X a := fun a ↦ surjInv (hD a) (y a)
  obtain ⟨κ, hκ⟩ := treeMatching_surjective (X := fun a ↦ ker (D a))
    (evChild := fun i ↦ (evChild i).domRestrict _)
    (evParent := fun i ↦ (evParent i).domRestrict _) hwf hchild
    (treeMatching parent evChild evParent η)
  refine ⟨fun a ↦ η a - κ a, funext fun i ↦ ?_, fun a ↦ ?_⟩
  · have hi := congrFun hκ i
    simp only [treeMatching_apply, domRestrict_apply] at hi
    simp only [treeMatching_apply, map_sub, Pi.zero_apply, hi, sub_sub_sub_comm, sub_self]
  · simp [η, surjInv_eq]

end Operator

end TauCeti
