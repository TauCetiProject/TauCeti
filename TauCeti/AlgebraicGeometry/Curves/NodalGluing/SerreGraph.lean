/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Iso
public import TauCeti.Combinatorics.Graph.Serre.Aut

/-!
# The Serre graph of a nodal curve

A nodal curve presented by flag-pair data `d : FlagPairData ι Flag X` has a dual graph whose
vertices are the normalization components and whose edges are the nodes. As a Serre graph
(`TauCeti.SerreGraph`), it has the components `ι` as vertices and the *branches* `Flag × Bool` as
darts: the branch `(f, b)` is the flag point `flagPoint d (f, b)`, its source is the component
carrying that point, and its reverse is the other branch `(f, !b)` of the same node
(`NodalGluing.serreGraph d`). A self-node gives a loop, and two nodes joining the same pair of
components give parallel darts; the darts issuing from a component are the flag points on it, so
the degree of a component in this graph is its number of flag points.

An isomorphism of nodal curves with connected components permutes the components and the branches
compatibly with sources and with the exchange of the two branches of a node, so every automorphism
of the curve acts on its Serre graph (`NodalGluing.Aut.toSerreGraphAut`). This makes the
combinatorics of trees of Serre graphs available for curves, such as genus-zero curves with
rational components, whose dual graph is a tree.

## Main definitions

* `NodalGluing.serreGraph d`: the Serre graph of the curve presented by `d`, with the components as
  vertices and the branches of the nodes as darts.
* `NodalGluing.Aut.toSerreGraphAut`: the action of the automorphisms of the curve on its Serre
  graph, through the component map `Iso.vertexEquiv` and the branch map `Iso.branchEquiv`.

## Main results

* `NodalGluing.Marking.encard_specialPoints_le_degree_add`: a component has at most as many special
  points as its degree in the Serre graph plus the number of marks on it.
* `NodalGluing.Marking.encard_specialPoints_le_degree`: a component carrying no mark has at most as
  many special points as its degree in the Serre graph.

## References

* J.-P. Serre, *Trees*, Chapter I, §2.1, for graphs with darts and reversal.
* E. Arbarello, M. Cornalba and P. A. Griffiths, *Geometry of Algebraic Curves, Volume II*
  (Grundlehren der mathematischen Wissenschaften 331, Springer, 2011), Chapter X, §2, for the dual
  graph of a nodal curve, whose edges carry two half-edges.
-/

public noncomputable section

open Set
open scoped Manifold ContDiff

namespace TauCeti

namespace NodalGluing

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {ι Flag : Type*} {X : ι → Type*}

variable (d : FlagPairData ι Flag X) in
/-- **The Serre graph of a nodal curve.** Its vertices are the normalization components, its darts
are the branches of the nodes, the source of a branch is the component carrying its flag point,
and the reverse of a branch is the other branch of the same node. -/
@[expose] def serreGraph : SerreGraph where
  V := ι
  E := Flag × Bool
  src p := (flagPoint d p).1
  rev p := (p.1, !p.2)
  rev_rev p := by simp
  rev_ne p := by simp [Prod.ext_iff]

variable {d : FlagPairData ι Flag X}

instance [Finite ι] : Finite (serreGraph d).V :=
  inferInstanceAs (Finite ι)

/-- The source of a branch is the component carrying its flag point. -/
@[simp]
theorem serreGraph_src (p : Flag × Bool) : (serreGraph d).src p = (flagPoint d p).1 :=
  (rfl)

/-- The reverse of a branch is the other branch of the same node. -/
@[simp]
theorem serreGraph_rev (p : Flag × Bool) : (serreGraph d).rev p = (p.1, !p.2) :=
  (rfl)

/-- The degree of a component in the Serre graph is its number of branches: the branches whose flag
point lies on it. -/
theorem serreGraph_degree (i : ι) :
    (serreGraph d).degree i = {p : Flag × Bool | (flagPoint d p).1 = i}.encard :=
  (SerreGraph.degree_def (serreGraph d) i).trans (rfl)

/-- **Curves without nodes.** The Serre graph of a curve without flag pairs has no darts, so it is
a tree exactly when the curve has exactly one component. -/
theorem isTree_serreGraph_iff_of_isEmpty [IsEmpty Flag] :
    (serreGraph d).IsTree ↔ Nonempty ι ∧ Subsingleton ι :=
  haveI : IsEmpty (serreGraph d).E := inferInstanceAs (IsEmpty (Flag × Bool))
  SerreGraph.isTree_iff_of_isEmpty_dart _

/-- **Marked components.** A component has at most as many special points as darts issuing from
it in the Serre graph plus marks on it: its special points are flag points, each the flag point of
one branch, and marks. -/
theorem Marking.encard_specialPoints_le_degree_add {L : Type*} (m : Marking d L) (i : ι) :
    (m.specialPoints i).encard ≤ (serreGraph d).degree i + {l | (m.point l).1 = i}.encard := by
  have hsub : Sigma.mk i '' m.specialPoints i ⊆
      flagPoint d '' {p | (serreGraph d).src p = i} ∪ m.point '' {l | (m.point l).1 = i} := by
    rintro _ ⟨x, hx, rfl⟩
    rcases Marking.mem_specialPoints_iff.mp hx with hx | ⟨l, hl⟩
    · rw [flagPointSet_eq_range] at hx
      obtain ⟨p, hp⟩ := hx
      exact .inl ⟨p, congrArg Sigma.fst hp, hp⟩
    · exact .inr ⟨l, congrArg Sigma.fst hl, hl⟩
  calc (m.specialPoints i).encard = (Sigma.mk i '' m.specialPoints i).encard :=
        (sigma_mk_injective.encard_image _).symm
    _ ≤ (flagPoint d '' {p | (serreGraph d).src p = i}).encard +
          (m.point '' {l | (m.point l).1 = i}).encard :=
        (encard_le_encard hsub).trans (encard_union_le _ _)
    _ = (serreGraph d).degree i + {l | (m.point l).1 = i}.encard := by
      rw [(flagPoint_injective d).encard_image, m.point_injective.encard_image]
      exact congrArg (· + _) (SerreGraph.degree_def (serreGraph d) i).symm

/-- **Unmarked components.** A component carrying no mark has at most as many special points as
darts issuing from it in the Serre graph: its special points are flag points, and each flag point
is the flag point of one branch. -/
theorem Marking.encard_specialPoints_le_degree {L : Type*} {m : Marking d L} {i : ι}
    (hm : ∀ l, (m.point l).1 ≠ i) : (m.specialPoints i).encard ≤ (serreGraph d).degree i := by
  have h : {l | (m.point l).1 = i} = ∅ := eq_empty_of_forall_notMem hm
  simpa [h] using m.encard_specialPoints_le_degree_add i

/-! ### Automorphisms act on the Serre graph -/

namespace Aut

variable [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace H (X i)] [∀ i, ConnectedSpace (X i)]

variable (I n d) in
/-- **Automorphisms of a curve act on its Serre graph**, by the component map on the vertices and
the branch map on the darts. -/
def toSerreGraphAut : Aut I n d →* (serreGraph d).Aut where
  toFun e :=
    { equivV := e.vertexEquiv
      equivE := e.branchEquiv
      map_src := e.fst_flagPoint_branchEquiv
      map_rev := e.branchEquiv_swap }
  map_one' := SerreGraph.Iso.ext
    (fun i : ι ↦ congrArg (· i) (Iso.vertexEquiv_refl (I := I) (n := n) (d := d)))
    fun p : Flag × Bool ↦ congrArg (· p) (Iso.branchEquiv_refl (I := I) (n := n) (d := d))
  map_mul' e e' := SerreGraph.Iso.ext (fun i : ι ↦ congrArg (· i) (Iso.vertexEquiv_trans e' e))
    fun p : Flag × Bool ↦ congrArg (· p) (Iso.branchEquiv_trans e' e)

/-- An automorphism of the curve acts on the vertices of its Serre graph by its component map. -/
@[simp]
theorem toSerreGraphAut_equivV (e : Aut I n d) : (toSerreGraphAut I n d e).equivV = e.vertexEquiv :=
  (rfl)

/-- An automorphism of the curve acts on the darts of its Serre graph by its branch map. -/
@[simp]
theorem toSerreGraphAut_equivE (e : Aut I n d) : (toSerreGraphAut I n d e).equivE = e.branchEquiv :=
  (rfl)

/-- An automorphism of the curve moves a component of its Serre graph by its component map. -/
@[simp]
theorem toSerreGraphAut_smul_vertex (e : Aut I n d) (i : (serreGraph d).V) :
    toSerreGraphAut I n d e • i = e.vertexEquiv i :=
  (rfl)

/-- An automorphism of the curve moves a branch by its branch map. -/
@[simp]
theorem toSerreGraphAut_smul_dart (e : Aut I n d) (p : (serreGraph d).E) :
    toSerreGraphAut I n d e • p = e.branchEquiv p :=
  (rfl)

end Aut

end NodalGluing

end TauCeti
