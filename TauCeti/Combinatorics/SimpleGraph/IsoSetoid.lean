/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Perm
import TauCeti.Algebra.GroupAction.OrbitRelQuotient
import TauCeti.Combinatorics.SimpleGraph.Finite
import TauCeti.GroupTheory.GroupAction.Burnside

/-!
# Isomorphism classes of graphs on a fixed vertex type

Isomorphism is an equivalence relation on the graphs with vertex type `V`; its classes are the
unlabelled graphs on `V`. The permutations of `V` act on these graphs by relabelling: `σ • G` joins
`σ v` to `σ w` exactly when `G` joins `v` to `w`. Two graphs are isomorphic exactly when they lie in
one orbit, and the stabilizer of `G` consists of the automorphisms of `G`. For finite `V`,
Burnside's lemma therefore counts the isomorphism classes.

## Main definitions

* `SimpleGraph.isoSetoid`: isomorphism of graphs on a fixed vertex type, as a setoid.
* `SimpleGraph.instMulActionPerm`: the action of `Equiv.Perm V` on `SimpleGraph V` by relabelling.

## Main results

* `SimpleGraph.perm_smul_eq_iff`: `σ • G = H` exactly when `σ` is an isomorphism from `G` to `H`.
* `SimpleGraph.isoSetoid_eq_orbitRel`: isomorphism is the orbit relation of relabelling.
* `SimpleGraph.stabilizer_perm_ne_bot_iff`: the stabilizer of `G` is nontrivial exactly when `G`
  has a nontrivial automorphism.
* `SimpleGraph.card_quotient_isoSetoid_mul_factorial`: the number of isomorphism classes on `n`
  vertices, times `n!`, is the sum over all permutations of the number of graphs they fix.
* `SimpleGraph.card_simpleGraph_le_card_quotient_isoSetoid_mul_factorial`: the number of graphs on
  `n` vertices is at most `n!` times the number of isomorphism classes.
* `SimpleGraph.card_quotient_isoSetoid_exists_iso_ne_one_mul_factorial_le`: the number of classes
  containing a graph with a nontrivial automorphism, times `n!`, is at most twice the sum over the
  nonidentity permutations of the number of graphs they fix.

As an example, there are `11` isomorphism classes of graphs on `4` vertices, and every graph on `4`
vertices has a nontrivial automorphism.

## References

* P. J. Cameron, *Automorphisms of graphs*, in L. W. Beineke and R. J. Wilson (eds.), *Topics in
  Algebraic Graph Theory*, Encyclopedia of Mathematics and its Applications 102, Cambridge
  University Press, 2004, Theorem 3.1, p. 140: the theorem on isomorphism classes for which these
  counts are made.
-/

public section

open Equiv Finset MulAction
open scoped Nat

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V}

/-- Isomorphism of graphs on a fixed vertex type `V`, as an equivalence relation. Its classes are
the unlabelled graphs on `V`. -/
def isoSetoid (V : Type*) : Setoid (SimpleGraph V) where
  r G H := Nonempty (G ≃g H)
  iseqv := ⟨fun _ ↦ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

/-- Two graphs on `V` are related by `isoSetoid V` exactly when they are isomorphic. -/
theorem isoSetoid_r : (isoSetoid V).r G H ↔ Nonempty (G ≃g H) := Iff.rfl

/-! ### The action of the permutations of the vertices -/

/-- The permutations of the vertices act on the graphs on `V` by relabelling: `σ • G` is the image
of `G` under `σ`. -/
instance instMulActionPerm : MulAction (Perm V) (SimpleGraph V) where
  smul σ G := G.map σ
  -- As functions, `1` is `id` and `σ * τ` is `σ ∘ τ` by definition.
  one_smul G := G.map_id
  mul_smul σ τ G := (G.map_map τ σ).symm

/-- Relabelling by `σ` is the image under `σ`. -/
theorem perm_smul_eq_map (σ : Perm V) (G : SimpleGraph V) : σ • G = G.map σ := (rfl)

/-- Two vertices are joined in `σ • G` exactly when their preimages under `σ` are joined in `G`. -/
@[simp]
theorem perm_smul_adj {σ : Perm V} {v w : V} :
    (σ • G).Adj v w ↔ G.Adj (σ⁻¹ v) (σ⁻¹ w) := by
  rw [perm_smul_eq_map, ← Equiv.coe_toEmbedding, ← comap_symm, comap_adj, Equiv.coe_toEmbedding,
    Perm.inv_def]

/-- `σ` relabels `G` to `H` exactly when it is an isomorphism from `G` to `H`. In particular `σ`
fixes `G` exactly when it is an automorphism of `G`. -/
theorem perm_smul_eq_iff {σ : Perm V} :
    σ • G = H ↔ ∀ v w, H.Adj (σ v) (σ w) ↔ G.Adj v w := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro rfl v w
    simp
  · ext v w
    simp [← h]

/-- **Isomorphism classes are orbits**: two graphs on `V` are isomorphic exactly when a permutation
of `V` relabels one to the other. -/
theorem isoSetoid_eq_orbitRel : isoSetoid V = orbitRel (Perm V) (SimpleGraph V) := by
  refine Setoid.ext fun G H ↦ ((isoSetoid V).comm'.trans isoSetoid_r).trans ?_
  rw [orbitRel_apply, mem_orbit_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.toEquiv, perm_smul_eq_iff.2 fun _ _ ↦ e.map_adj_iff⟩,
    fun ⟨σ, h⟩ ↦ ⟨⟨σ, perm_smul_eq_iff.1 h _ _⟩⟩⟩

/-- The stabilizer of `G` under relabelling is nontrivial exactly when `G` has a nontrivial
automorphism. -/
theorem stabilizer_perm_ne_bot_iff :
    stabilizer (Perm V) G ≠ ⊥ ↔ ∃ φ : G ≃g G, φ ≠ 1 := by
  rw [Subgroup.ne_bot_iff_exists_ne_one]
  constructor
  · rintro ⟨⟨σ, hσ⟩, h⟩
    refine ⟨⟨σ, perm_smul_eq_iff.1 (mem_stabilizer_iff.1 hσ) _ _⟩, fun h' ↦ h ?_⟩
    exact Subtype.ext (Equiv.ext fun v ↦ by simpa using DFunLike.congr_fun h' v)
  · rintro ⟨φ, h⟩
    refine ⟨⟨φ.toEquiv, mem_stabilizer_iff.2 (perm_smul_eq_iff.2 fun _ _ ↦ φ.map_adj_iff)⟩,
      fun h' ↦ h ?_⟩
    exact RelIso.ext fun v ↦ by simpa using Equiv.congr_fun (congrArg Subtype.val h') v

/-! ### Counting isomorphism classes -/

variable (V)

/-- **Burnside's lemma for graphs**: the number of isomorphism classes of graphs on `n` vertices,
times `n!`, is the sum over the permutations `σ` of the vertices of the number of graphs fixed
by `σ`. -/
theorem card_quotient_isoSetoid_mul_factorial [Fintype V] [DecidableEq V] :
    Nat.card (Quotient (isoSetoid V)) * (Nat.card V)! =
      ∑ σ : Perm V, Nat.card (fixedBy (SimpleGraph V) σ) := by
  rw [isoSetoid_eq_orbitRel, ← Nat.card_perm, ← Nat.card_prod,
    ← Nat.card_congr (sigmaFixedByEquivOrbitsProdGroup _ _), Nat.card_sigma]

/-- The number of graphs on `n` vertices is at most `n!` times the number of their isomorphism
classes. On an infinite vertex type the left side is `0`. -/
theorem card_simpleGraph_le_card_quotient_isoSetoid_mul_factorial :
    Nat.card (SimpleGraph V) ≤ Nat.card (Quotient (isoSetoid V)) * (Nat.card V)! := by
  rcases finite_or_infinite V with hV | hV
  · rw [isoSetoid_eq_orbitRel, ← Nat.card_perm]
    exact TauCeti.MulAction.natCard_le_natCard_orbitRelQuotient_mul_natCard _ _
  · simp

/-- The number of isomorphism classes on `n` vertices containing a graph with a nontrivial
automorphism, times `n!`, is at most twice the sum over the permutations `σ ≠ 1` of the vertices of
the number of graphs fixed by `σ`. -/
theorem card_quotient_isoSetoid_exists_iso_ne_one_mul_factorial_le [Fintype V] [DecidableEq V] :
    Nat.card {c : Quotient (isoSetoid V) // ∃ G, ⟦G⟧ = c ∧ ∃ φ : G ≃g G, φ ≠ 1} *
      (Nat.card V)! ≤
        2 * ∑ σ ∈ univ.erase (1 : Perm V), Nat.card (fixedBy (SimpleGraph V) σ) := by
  simp only [← stabilizer_perm_ne_bot_iff]
  rw [isoSetoid_eq_orbitRel, ← Nat.card_perm]
  exact TauCeti.natCard_orbitRelQuotient_stabilizer_ne_bot_mul_natCard_le

/-! ### Small vertex types -/

variable {V}

/-- On at most one vertex there is one isomorphism class. -/
example [Subsingleton V] : Nat.card (Quotient (isoSetoid V)) = 1 := Nat.card_unique

/-- On at most one vertex no graph has a nontrivial automorphism. -/
example [Subsingleton V] : ¬∃ φ : G ≃g G, φ ≠ 1 := fun ⟨_, h⟩ ↦
  h (RelIso.ext fun _ ↦ Subsingleton.elim _ _)

/-- The graph on `Fin 4` whose edges among `01, 02, 03, 12, 13, 23` are selected by `b`. -/
private def graphFour (b : Fin 6 → Bool) : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ b (![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]] x y) = true
  symm := ⟨by decide +revert +kernel⟩
  loopless := ⟨fun _ h ↦ h.left rfl⟩

private instance (b : Fin 6 → Bool) : DecidableRel (graphFour b).Adj := fun _ _ ↦
  inferInstanceAs (Decidable (_ ∧ _))

private theorem graphFour_bijective : Function.Bijective graphFour := by
  refine Function.Injective.bijective_of_nat_card_le (fun b c h ↦ ?_) ?_
  · have h' (x y) : (graphFour b).Adj x y ↔ (graphFour c).Adj x y := by rw [h]
    clear h
    decide +revert +kernel
  · rw [card_simpleGraph]
    simp [Nat.choose]

/-- Every graph on four vertices has a nontrivial automorphism. -/
example (G : SimpleGraph (Fin 4)) : ∃ φ : G ≃g G, φ ≠ 1 := by
  obtain ⟨b, rfl⟩ := graphFour_bijective.surjective G
  have h : ∀ b, ∃ σ : Perm (Fin 4), σ ≠ 1 ∧
    ∀ x y, (graphFour b).Adj (σ x) (σ y) ↔ (graphFour b).Adj x y := by decide +kernel
  obtain ⟨σ, hσ, h⟩ := h b
  exact stabilizer_perm_ne_bot_iff.1 (Subgroup.ne_bot_iff_exists_ne_one.2
    ⟨⟨σ, mem_stabilizer_iff.2 (perm_smul_eq_iff.2 h)⟩, fun h' ↦ hσ (congrArg Subtype.val h')⟩)

/-- There are `11` isomorphism classes of graphs on four vertices: the `24` permutations fix
`264 = 11 * 24` graphs in all. -/
example : Nat.card (Quotient (isoSetoid (Fin 4))) = 11 := by
  have hfix (σ : Perm (Fin 4)) : Nat.card (fixedBy (SimpleGraph (Fin 4)) σ) =
      Fintype.card {b // ∀ x y, (graphFour b).Adj (σ x) (σ y) ↔ (graphFour b).Adj x y} := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.card_congr ((Equiv.ofBijective _ graphFour_bijective).subtypeEquiv fun b ↦
      perm_smul_eq_iff.symm)).symm
  have hsum : ∑ σ : Perm (Fin 4), Fintype.card {b // ∀ x y,
      (graphFour b).Adj (σ x) (σ y) ↔ (graphFour b).Adj x y} = 11 * 24 := by decide +kernel
  have h := card_quotient_isoSetoid_mul_factorial (Fin 4)
  simp only [hfix, hsum, Nat.card_fin, Nat.factorial] at h
  omega

end SimpleGraph
