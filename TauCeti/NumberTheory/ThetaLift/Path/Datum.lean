/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.ThetaLift.FirstPath

/-!
# Path data on the edges of a graph of theta lifts

Let `V` be a set of nodes, with a rank `r v` at each node, and let `R` be a ring. A tuple
`S` (`TauCeti.ThetaLift.EdgeTuple`) assigns to each ordered pair `e = (p, q)` of nodes a
matrix `S e` from `R ^ r p` to `R ^ r q`; a family `g` of invertible matrices at the nodes changes
it to `(g q)⁻¹ * S e * g p` (`TauCeti.ThetaLift.changeEdgeBases`). Fix a group of admissible
families, a multiplicative character `χ e` of `R` for each edge and a set of vertical edges.

A function `Ψ` of tuples is a *path datum* with bound `N` on a finite set `w` of edges if it
depends only on the matrices on `w`, if admissible families fix it up to the product of the
edge characters at `det (g q) / det (g p)` over the edges of `w`
(`TauCeti.ThetaLift.edgeCharProd`), if it vanishes unless the matrices on the vertical edges
of `w` have left inverses, and if its values are sums of at most `N` roots of unity.

The representation `TauCeti.ThetaLift.pathDatumRepresentation` acts on data indexed by the
chosen edges. The relative norm of an indicator fixed by a finite-index seed level, pulled back
to full tuples, is a path datum when the seed has left-invertible vertical matrices.

## Main definitions

* `TauCeti.ThetaLift.edgeCharProd`: the product of the edge characters of `w` at a family.
* `TauCeti.ThetaLift.IsPathDatum`: path data with bound `N` on the edges `w`.
* `TauCeti.ThetaLift.pathDatumRepresentation`: the weighted action on tuples indexed by `w`.

## Main results

* `TauCeti.ThetaLift.edgeCharProd_def`: the product of the edge characters as a product over
  the edges of `w`.
* `TauCeti.ThetaLift.edgeCharProd_insert`: adding an edge multiplies by its character.
* `TauCeti.ThetaLift.IsPathDatum.mono`: a path datum with bound `N` has every larger bound.
* `TauCeti.ThetaLift.isPathDatum_one_empty`: the constant `1` is a path datum on no edges.
* `TauCeti.ThetaLift.pathDatumRepresentation_def`: the edge representation on the chosen edges.
* `TauCeti.ThetaLift.edgeDetCharacter_subtype_apply`: the edge determinant character on the
  chosen edges equals their product of edge characters.
* `TauCeti.ThetaLift.pathDatumRepresentation_apply`: the action evaluated on a tuple on `w`.
* `TauCeti.ThetaLift.isPathDatum_relNorm_indicator`: the path datum from a finite-index seed
  level and its fixed indicator, supported on left-invertible vertical matrices.

## References

Adapted from `New.Data.IsPathDatum`, `New.Data.edgeCharProd` and `New.Data.edgeCharProd_mul` in
`src/New/Determinant/AuxiliaryForms/PathData.lean` of
[leanprover-community/riemann-hypothesis][source] at `bc0e48a9c6` (Apache 2.0), which descends
from [lsernau/grh-lean](https://github.com/lsernau/grh-lean). There the nodes, ranks, admissible
families and edge characters are those of two grids of theta lifts; here they are parameters.
The relative norm construction follows `New.Data.isPathDatum_firstPathDatum` in
`src/New/Determinant/AuxiliaryForms/GridFirstColumns.lean` of [grh-lean][first-path].

[source]: https://github.com/leanprover-community/riemann-hypothesis/blob/bc0e48a9c669ade0e5ddea93cbacb03a83c353d5/src/New/Determinant/AuxiliaryForms/PathData.lean
[first-path]: https://github.com/lsernau/grh-lean/tree/72fead102f
-/

public section

open Matrix Finset Function

namespace TauCeti.ThetaLift

variable {R C V : Type*} [CommRing R] [CommSemiring C] {r : V → ℕ}

/-- The product over the edges `e = (p, q)` of `w` of the characters `χ e` at
`det (g q) / det (g p)`, for a family `g` of invertible matrices at the nodes: the edge
determinant character (`TauCeti.ThetaLift.edgeDetCharacter`) of the edges of `w`. -/
noncomputable def edgeCharProd (χ : V × V → MulChar R C) (g : ∀ v, GL (Fin (r v)) R)
    (w : Finset (V × V)) : C :=
  edgeDetCharacter (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2) (MonoidHom.id _)
    (fun e ↦ (χ e.val).toMonoidHom.comp (Units.coeHom R)) g

/-- The product of the edge characters of `w` at the family `g`. -/
theorem edgeCharProd_def (χ : V × V → MulChar R C) (g : ∀ v, GL (Fin (r v)) R)
    (w : Finset (V × V)) :
    edgeCharProd χ g w = ∏ e ∈ w, χ e ↑((g e.2).det * (g e.1).det⁻¹) := by
  rw [edgeCharProd, edgeDetCharacter_apply, ← prod_coe_sort w]
  simp only [MonoidHom.id_apply, MonoidHom.coe_comp, Function.comp_apply, Units.coeHom_apply,
    MulChar.coe_toMonoidHom]

/-- The product of the edge characters is multiplicative in the family. -/
theorem edgeCharProd_mul (χ : V × V → MulChar R C) (g h : ∀ v, GL (Fin (r v)) R)
    (w : Finset (V × V)) :
    edgeCharProd χ (g * h) w = edgeCharProd χ g w * edgeCharProd χ h w :=
  map_mul _ g h

/-- The identity family has trivial edge characters. -/
@[simp]
theorem edgeCharProd_one (χ : V × V → MulChar R C) (w : Finset (V × V)) :
    edgeCharProd χ (1 : ∀ v, GL (Fin (r v)) R) w = 1 :=
  map_one _

/-- On no edges the product of the edge characters is `1`. -/
@[simp]
theorem edgeCharProd_empty (χ : V × V → MulChar R C) (g : ∀ v, GL (Fin (r v)) R) :
    edgeCharProd χ g ∅ = 1 := by
  simp [edgeCharProd_def]

/-- Adding an edge `e` to `w` multiplies the product of the edge characters by the character
of `e`. -/
theorem edgeCharProd_insert [DecidableEq V] (χ : V × V → MulChar R C)
    (g : ∀ v, GL (Fin (r v)) R) {w : Finset (V × V)} {e : V × V} (he : e ∉ w) :
    edgeCharProd χ g (insert e w) = χ e ↑((g e.2).det * (g e.1).det⁻¹) * edgeCharProd χ g w := by
  rw [edgeCharProd_def, edgeCharProd_def, prod_insert he]

variable (R r) in
/-- The tuples of matrices on all ordered pairs of nodes: `S (p, q)` is a matrix from
`R ^ r p` to `R ^ r q`. -/
abbrev PairTuple := EdgeTuple R r (Prod.fst : V × V → V) Prod.snd

/-- A function `Ψ` of tuples is a path datum with bound `N` on the finite set `w` of edges, for
the group `G` of admissible families, the edge characters `χ` and the vertical edges
`vertical`, if it depends only on the matrices on `w`, if every admissible family fixes it up to
`edgeCharProd χ g w`, if it vanishes unless the matrices on the vertical edges of `w` have left
inverses, and if its values are sums of at most `N` roots of unity. -/
structure IsPathDatum (G : Subgroup (∀ v, GL (Fin (r v)) R)) (χ : V × V → MulChar R C)
    (vertical : Set (V × V)) (N : ℕ) (w : Finset (V × V)) (Ψ : PairTuple R r → C) : Prop where
  /-- `Ψ` is a function of the matrices on the edges of `w`. -/
  dependsOn : DependsOn Ψ (w : Set (V × V))
  /-- Admissible families fix `Ψ` up to the product of the edge characters. -/
  edgeCharProd_mul_apply_changeEdgeBases (g : ∀ v, GL (Fin (r v)) R) (hg : g ∈ G)
    (S : PairTuple R r) :
    edgeCharProd χ g w * Ψ (changeEdgeBases Prod.fst Prod.snd g S) = Ψ S
  /-- `Ψ` vanishes unless the matrices on the vertical edges of `w` have left inverses. -/
  exists_mul_eq_one (S : PairTuple R r) (hS : Ψ S ≠ 0) (e : V × V) (he : e ∈ w)
    (hv : e ∈ vertical) : ∃ L : Matrix (Fin (r e.1)) (Fin (r e.2)) R, L * S e = 1
  /-- The values of `Ψ` are sums of at most `N` roots of unity. -/
  isSumOfRootsOfUnity (S : PairTuple R r) : IsSumOfRootsOfUnity N (Ψ S)

variable {G : Subgroup (∀ v, GL (Fin (r v)) R)} {χ : V × V → MulChar R C}
  {vertical : Set (V × V)} {N N' : ℕ} {w : Finset (V × V)} {Ψ : PairTuple R r → C}

/-- A path datum with bound `N` is a path datum with every larger bound. -/
theorem IsPathDatum.mono (hΨ : IsPathDatum G χ vertical N w Ψ) (hN : N ≤ N') :
    IsPathDatum G χ vertical N' w Ψ :=
  { hΨ with isSumOfRootsOfUnity := fun S ↦ (hΨ.isSumOfRootsOfUnity S).mono hN }

/-- The constant function `1` is a path datum with bound `1` on no edges. -/
theorem isPathDatum_one_empty : IsPathDatum G χ vertical 1 ∅ (1 : PairTuple R r → C) where
  dependsOn _ _ _ := by simp
  edgeCharProd_mul_apply_changeEdgeBases _ _ _ := by simp
  exists_mul_eq_one _ _ _ he := by simp at he
  isSumOfRootsOfUnity _ := by simpa using IsSumOfRootsOfUnity.natCast (R := C) 1

/-- The admissible basis-change representation on functions of the edges in `w`, weighted by
the product of those edges' determinant characters. -/
noncomputable def pathDatumRepresentation (G : Subgroup (∀ v, GL (Fin (r v)) R))
    (χ : V × V → MulChar R C) (w : Finset (V × V)) :
    Representation C G (EdgeTuple R r (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2) → C) :=
  edgeDatumRepresentation _ _ G.subtype
    (fun e ↦ (χ e.val).toMonoidHom.comp (Units.coeHom R))

/-- The path datum representation is the edge datum representation on `w`, with the admissible
families acting by the corresponding edge characters. -/
theorem pathDatumRepresentation_def (G : Subgroup (∀ v, GL (Fin (r v)) R))
    (χ : V × V → MulChar R C) (w : Finset (V × V)) :
    pathDatumRepresentation G χ w =
      edgeDatumRepresentation (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2) G.subtype
        (fun e ↦ (χ e.val).toMonoidHom.comp (Units.coeHom R)) := (rfl)

/-- The determinant character restricted to the edges in `w` is `edgeCharProd` evaluated at
the underlying admissible family. -/
theorem edgeDetCharacter_subtype_apply (g : G) :
    edgeDetCharacter (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2) G.subtype
      (fun e ↦ (χ e.val).toMonoidHom.comp (Units.coeHom R)) g = edgeCharProd χ g.val w := by
  simp only [edgeCharProd, edgeDetCharacter_apply, Subgroup.subtype_apply, MonoidHom.id_apply]

/-- On a tuple indexed by `w`, the representation changes the node bases and multiplies by
the product of the edge characters. -/
@[simp] theorem pathDatumRepresentation_apply (g : G)
    (f : EdgeTuple R r (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2) → C)
    (S : EdgeTuple R r (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2)) :
    pathDatumRepresentation G χ w g f S =
      edgeCharProd χ g.val w *
        f (changeEdgeBases (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2) g.val S) := by
  simp only [pathDatumRepresentation_def, edgeDatumRepresentation_apply,
    edgeDetCharacter_subtype_apply, Subgroup.subtype_apply]

/-- Let a finite-index seed level fix an indicator under the weighted action on `w`. If the seed
has left-invertible vertical matrices, its relative norm, pulled back to full tuples, is a path
datum with bound the number of seed-level cosets. -/
theorem isPathDatum_relNorm_indicator (J : Subgroup G) [Fintype (G ⧸ J)]
    (A : Set (EdgeTuple R r (fun e : w ↦ e.val.1) (fun e : w ↦ e.val.2)))
    (hfix : ∀ j : J, pathDatumRepresentation G χ w j (A.indicator 1) = A.indicator 1)
    (hsupport : ∀ S ∈ A, ∀ e : w, (e : V × V) ∈ vertical →
      ∃ L : Matrix (Fin (r e.val.1)) (Fin (r e.val.2)) R, L * S e = 1) :
    IsPathDatum G χ vertical (Fintype.card (G ⧸ J)) w
      (fun S ↦ (pathDatumRepresentation G χ w).relNorm J (A.indicator 1) (w.restrict S)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S T h
    exact congrArg _ (w.dependsOn_restrict h)
  · intro g hg S
    let k : G := ⟨g, hg⟩
    have h := congrFun ((pathDatumRepresentation G χ w).relNorm_apply_eq_self hfix k)
      (w.restrict S)
    rw [pathDatumRepresentation_apply, changeEdgeBases_restrict Prod.fst Prod.snd] at h
    simpa only [k] using h
  · intro S hS e he hv
    rw [pathDatumRepresentation_def] at hS
    have h := exists_mul_eq_one_of_relNorm_ne_zero (e := ⟨e, he⟩)
      (fun T hT ↦ hsupport T (Set.mem_of_indicator_ne_zero hT) ⟨e, he⟩ hv) hS
    simpa only [Finset.restrict_def] using h
  · intro S
    rw [pathDatumRepresentation_def] at hfix ⊢
    exact isSumOfRootsOfUnity_relNorm_indicator_of_fixed A hfix (w.restrict S)

end TauCeti.ThetaLift
