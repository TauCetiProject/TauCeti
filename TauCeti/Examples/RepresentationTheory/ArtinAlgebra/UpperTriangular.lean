/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.ValuedQuiver
public import TauCeti.RepresentationTheory.Quiver.AuslanderReiten.A2.Basic
public import TauCeti.RepresentationTheory.Quiver.Kronecker.UpperTriangular.Representation
import TauCeti.CategoryTheory.Preadditive.Radical.IrreducibleMorphismQuiver.Equivalence
import TauCeti.RepresentationTheory.Quiver.AuslanderReiten.A2.Translation
import TauCeti.RepresentationTheory.Quiver.AuslanderReiten.Realization

/-!
# The valued Auslander–Reiten quiver of upper-triangular `2 × 2` matrices

Over any field, the upper-triangular algebra has exactly three isomorphism classes of finitely
generated indecomposable modules. In the order given by the two simples of the one-arrow quiver
and the source projective, its valued Auslander–Reiten quiver is `1 ⟶ 2 ⟶ 0`, with valuations
`(1, 1)` and with `τ 0 = 1` the only defined translate.

Nothing is computed afresh for the matrix algebra: every statement is transported from the
one-arrow quiver along the equivalence `TauCeti.upperTriangularRepEquivalence` between modules
over the upper-triangular algebra and representations of the one-arrow quiver, which is built
from the algebra identification `TauCeti.Quiver.Kronecker.upperTriangularAlgEquiv`. The inputs on
the quiver side are the following.

* `TauCeti.IrreducibleMorphismQuiver.a2VertexEquiv`, the classification of the indecomposable
  pointwise finite-dimensional representations into three classes. The vertex correspondence
  `CategoryTheory.Equivalence.irreducibleMorphismQuiverVertexEquiv` carries it to the
  classification `TauCeti.upperTriangularARVertexEquiv` of the finitely generated indecomposable
  modules up to isomorphism.
* `TauCeti.IrreducibleMorphismQuiver.card_arrows_a2VertexEquiv`, the count of arrows between the
  three classes. The equivalence preserves the dimension of each space of irreducible morphisms,
  hence the `Nat.card` of each set of arrows
  (`CategoryTheory.Equivalence.card_arrows_irreducibleMorphismQuiverVertexEquiv`), and dimensions
  one and zero determine the valuation
  (`TauCeti.irreducibleMorphismValuation_eq_one_one_of_finrank_eq_one`,
  `TauCeti.IrreducibleMorphismQuiver.isSome_valuationMatrix_iff`).
* `TauCeti.IrreducibleMorphismQuiver.translate_a2VertexEquiv`, the partial translation of the
  one-arrow quiver, which is read off the almost-split sequence
  `TauCeti.isAlmostSplit_kroneckerARSequence`. The equivalence commutes with the two translations
  (`CategoryTheory.Equivalence.map_irreducibleMorphismQuiverVertexEquiv_translate`), since both are
  realized by almost-split sequences (`ModuleCat.exists_isAlmostSplit_arTranslate`,
  `TauCeti.QuiverRep.exists_isAlmostSplit_arTranslate`).

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Proposition III.2.2 for the triangular module description and
  Section VII.1 for the valued quiver and its translation.
-/

public section

namespace TauCeti

open CategoryTheory ModuleCat IrreducibleMorphismQuiver Quiver.Kronecker
open scoped ModuleCat.Algebra

universe u

variable (k : Type u) [Field k]

local notation "T₂" => Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)
local notation "Q" => Quiver.Kronecker Unit
local notation "IsFiniteModule" => (fun M : ModuleCat.{_} T₂ ↦ Module.Finite T₂ M)

local notation "e" => upperTriangularRepEquivalence k
local notation "vertex" => IrreducibleMorphismQuiver.of
local notation "translate" =>
  ModuleCat.arTranslation k T₂ k (length_quotient_linearMap_self_eq_one k)

/-- The correspondence between the classes of indecomposable finitely generated modules and the
classes of indecomposable pointwise finite-dimensional representations of the one-arrow
quiver. -/
private noncomputable def upperTriangularRepVertex :
    IrreducibleMorphismQuiver k IsFiniteModule ≃
      IrreducibleMorphismQuiver k (IsFinDim.{u, 0, 0, u} k Q) :=
  (e).irreducibleMorphismQuiverVertexEquiv k
    (isFinDim_upperTriangularRepEquivalence_functor_obj_iff k)

/-- The three isomorphism classes of finitely generated indecomposable modules over the
upper-triangular algebra, ordered as the source simple, target simple and source projective
under the one-arrow representation equivalence. -/
noncomputable def upperTriangularARVertexEquiv :
    Fin 3 ≃ IrreducibleMorphismQuiver k IsFiniteModule :=
  (a2VertexEquiv k Unit).trans (upperTriangularRepVertex k).symm

private theorem upperTriangularRepVertex_vertexEquiv (i : Fin 3) :
    upperTriangularRepVertex k (upperTriangularARVertexEquiv k i) = a2VertexEquiv k Unit i :=
  (upperTriangularRepVertex k).apply_symm_apply _

/-- A finitely generated indecomposable module `M` belongs to the class with index `i` exactly
when its image under the one-arrow representation equivalence is isomorphic to the chosen
representative of the `i`-th class of indecomposable representations of the one-arrow quiver. -/
theorem upperTriangularARVertexEquiv_eq_of_iff (i : Fin 3) {M : ModuleCat.{u} T₂}
    (hM : Module.Finite T₂ M) (hI : Indecomposable M) :
    upperTriangularARVertexEquiv k i = vertex k (M := M) hM hI ↔
      Nonempty ((a2VertexEquiv k Unit i).representative ≅ (e).functor.obj M) := by
  rw [← (upperTriangularRepVertex k).injective.eq_iff, upperTriangularRepVertex_vertexEquiv,
    upperTriangularRepVertex, Equivalence.irreducibleMorphismQuiverVertexEquiv_of]
  conv_lhs => rw [← of_representative (a2VertexEquiv k Unit i)]
  exact of_eq_of_iff _ _ _ _

/-- The complete valuation matrix for upper-triangular `2 × 2` matrices. The arrows `1 ⟶ 2`
and `2 ⟶ 0` carry valuation `(1, 1)`, and all other entries are empty. -/
@[simp↓]
theorem valuationMatrix_upperTriangularARVertexEquiv (i j : Fin 3) :
    valuationMatrix k IsFiniteModule
      (upperTriangularARVertexEquiv k i) (upperTriangularARVertexEquiv k j) =
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then some (1, 1) else none := by
  have h : Nat.card (upperTriangularRepVertex k (upperTriangularARVertexEquiv k i) ⟶
      upperTriangularRepVertex k (upperTriangularARVertexEquiv k j)) =
        Nat.card (upperTriangularARVertexEquiv k i ⟶ upperTriangularARVertexEquiv k j) :=
    (e).card_arrows_irreducibleMorphismQuiverVertexEquiv k _ _ _
  rw [upperTriangularRepVertex_vertexEquiv, upperTriangularRepVertex_vertexEquiv,
    card_arrows_a2VertexEquiv, card_arrows] at h
  split_ifs at h ⊢
  · exact valuationMatrix_eq_some_iff.mpr
      (irreducibleMorphismValuation_eq_one_one_of_finrank_eq_one h.symm)
  · rw [← Option.not_isSome_iff_eq_none, isSome_valuationMatrix_iff,
      ← finrank_irreducibleMorphismSpace_pos_iff k, ← h]
    exact lt_irrefl 0

/-- The partial translation sends the source simple to the target simple and is undefined on
the two projective vertices. -/
@[simp↓]
theorem translate_upperTriangularARVertexEquiv (i : Fin 3) :
    (translate).translate (upperTriangularARVertexEquiv k i) =
      if i = 0 then some (upperTriangularARVertexEquiv k 1) else none := by
  have h : ((translate).translate (upperTriangularARVertexEquiv k i)).map
      (upperTriangularRepVertex k) = (TauCeti.arTranslation.{u, 0, 0, u} k Q).translate
        (upperTriangularRepVertex k (upperTriangularARVertexEquiv k i)) :=
    (e).map_irreducibleMorphismQuiverVertexEquiv_translate k
      (isFinDim_upperTriangularRepEquivalence_functor_obj_iff k) (translate)
      (TauCeti.arTranslation.{u, 0, 0, u} k Q)
      (fun M hM hiM hpM ↦ by
        obtain ⟨Y, i, p, hip, -, hS⟩ := ModuleCat.exists_isAlmostSplit_arTranslate k k
          (length_quotient_linearMap_self_eq_one k) M hiM hpM
        exact ⟨_, hS, ⟨Iso.refl _⟩, ⟨eqToIso (ModuleCat.arTranslation_obj k T₂ k _ M hM).symm⟩⟩)
      (fun N hN hiN hpN ↦ by
        obtain ⟨B, i, p, hip, -, hS⟩ := QuiverRep.exists_isAlmostSplit_arTranslate N hN hiN hpN
        exact ⟨_, hS, ⟨Iso.refl _⟩, ⟨eqToIso (TauCeti.arTranslation_obj k Q N hN).symm⟩⟩)
      (upperTriangularARVertexEquiv k i)
  rw [upperTriangularRepVertex_vertexEquiv, translate_a2VertexEquiv] at h
  apply Option.map_injective (upperTriangularRepVertex k).injective
  rw [h]
  split_ifs
  · rw [Option.map_some, upperTriangularRepVertex_vertexEquiv]
  · rfl

end TauCeti
