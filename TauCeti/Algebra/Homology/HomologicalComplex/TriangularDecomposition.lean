/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.CategoryTheory.Preadditive.Projective.Basic

/-!
# Complexes with a block triangular differential

Let `G p` be a family of homological complexes in a preadditive category, indexed by a finite
type with a relation `<`. A triangular decomposition of a complex `F` with pieces `G p` identifies
each term `Fₙ` with the direct sum of the `(G p)ₙ`, such that the block of the differential from
`G p` to itself is the differential of `G p` and the block from `G p` to `G q` is zero for `p < q`.
When the index type is linearly ordered, the differential of `F` lowers the index or preserves it.
If the biproducts over all initial segments exist in each degree, these sums form a finite
filtration of `F` by subcomplexes that splits in each degree, with graded pieces `G p`.

The direct sum is given by inclusions and projections, so that decompositions can be extended one
piece at a time without reindexing biproducts. The degreewise biproduct exists by
`HomologicalComplex.TriangularDecomposition.hasBiproduct`. The comparison is
`HomologicalComplex.TriangularDecomposition.XIso`.

## Main definitions

* `HomologicalComplex.TriangularDecomposition`: triangular decompositions of a complex.
* `HomologicalComplex.TriangularDecomposition.XIso`: the terms are biproducts of the terms of the
  pieces.
* `HomologicalComplex.TriangularDecomposition.d_eq_sum`: the differential is the sum of its blocks.
* `HomologicalComplex.TriangularDecomposition.projective_X`: the terms are projective if those of
  the pieces are.
* `HomologicalComplex.TriangularDecomposition.single`: a complex as its own only piece.
* `HomologicalComplex.TriangularDecomposition.ofIsEmpty`: a zero complex with no pieces.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] {ι J : Type*} {c : ComplexShape ι}

/-- A decomposition of the terms of a complex `F` as direct sums of the terms of the complexes
`G p`, for which the differential of `F` is block triangular with the differentials of the `G p` on
the diagonal. -/
structure TriangularDecomposition [Fintype J] [LT J] (F : HomologicalComplex C c)
    (G : J → HomologicalComplex C c) where
  /-- The inclusion of a piece in each degree. It need not be a chain map. -/
  inc (p : J) (n : ι) : (G p).X n ⟶ F.X n
  /-- The projection to a piece in each degree. It need not be a chain map. -/
  proj (p : J) (n : ι) : F.X n ⟶ (G p).X n
  /-- Projecting an included piece back to itself gives the identity. -/
  inc_proj_self (p : J) (n : ι) : inc p n ≫ proj p n = 𝟙 _
  /-- Projecting an included piece to a different piece gives zero. -/
  inc_proj_of_ne {p q : J} (h : p ≠ q) (n : ι) : inc p n ≫ proj q n = 0
  /-- The sum of the coordinate endomorphisms is the identity. -/
  sum_proj_inc (n : ι) : ∑ p, proj p n ≫ inc p n = 𝟙 (F.X n)
  /-- Each diagonal block is the differential of the corresponding piece. -/
  inc_d_proj_self (p : J) (i j : ι) : inc p i ≫ F.d i j ≫ proj p j = (G p).d i j
  /-- Blocks from a smaller index to a larger one vanish. -/
  inc_d_proj_of_lt {p q : J} (h : p < q) (i j : ι) : inc p i ≫ F.d i j ≫ proj q j = 0

namespace TriangularDecomposition

attribute [simp] sum_proj_inc
attribute [reassoc (attr := simp)] inc_proj_self inc_d_proj_self
attribute [reassoc (attr := simp)] inc_proj_of_ne inc_d_proj_of_lt

section

variable [Fintype J] [LT J] {F : HomologicalComplex C c} {G : J → HomologicalComplex C c}
  (D : TriangularDecomposition F G)

private def bicone (n : ι) : Bicone (fun p ↦ (G p).X n) where
  pt := F.X n
  π p := D.proj p n
  ι p := D.inc p n
  ι_π p q := by
    split
    · subst q
      simp
    · rename_i h
      exact D.inc_proj_of_ne h n

include D in
/-- The terms of the pieces admit a biproduct in every degree. -/
lemma hasBiproduct (n : ι) : HasBiproduct fun p ↦ (G p).X n :=
  hasBiproduct_of_total (D.bicone n) (D.sum_proj_inc n)

/-- The comparison of a term of the complex with the chosen biproduct of the terms of the
pieces. -/
def XIso (n : ι) [HasBiproduct fun p ↦ (G p).X n] : F.X n ≅ ⨁ fun p ↦ (G p).X n :=
  biproduct.uniqueUpToIso _ (isBilimitOfTotal (D.bicone n) (D.sum_proj_inc n))

/-- The biproduct inclusions correspond to the inclusions of the decomposition. -/
@[reassoc (attr := simp)]
lemma ι_XIso_inv (n : ι) [HasBiproduct fun p ↦ (G p).X n] (p : J) :
    biproduct.ι (fun p ↦ (G p).X n) p ≫ (D.XIso n).inv = D.inc p n := by
  simp [XIso, bicone]

/-- The biproduct projections correspond to the projections of the decomposition. -/
@[reassoc (attr := simp)]
lemma XIso_hom_π (n : ι) [HasBiproduct fun p ↦ (G p).X n] (p : J) :
    (D.XIso n).hom ≫ biproduct.π (fun p ↦ (G p).X n) p = D.proj p n := by
  simp [XIso, bicone]

/-- The comparison carries each inclusion to the corresponding biproduct inclusion. -/
@[reassoc (attr := simp)]
lemma inc_XIso_hom (n : ι) [HasBiproduct fun p ↦ (G p).X n] (p : J) :
    D.inc p n ≫ (D.XIso n).hom = biproduct.ι (fun p ↦ (G p).X n) p := by
  rw [← D.ι_XIso_inv n p, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The inverse comparison carries each projection to the biproduct projection. -/
@[reassoc (attr := simp)]
lemma XIso_inv_proj (n : ι) [HasBiproduct fun p ↦ (G p).X n] (p : J) :
    (D.XIso n).inv ≫ D.proj p n = biproduct.π (fun p ↦ (G p).X n) p := by
  rw [← D.XIso_hom_π n p, Iso.inv_hom_id_assoc]

/-- The differential is the sum of its blocks. -/
lemma d_eq_sum (i j : ι) :
    F.d i j = ∑ p, ∑ q, D.proj p i ≫ (D.inc p i ≫ F.d i j ≫ D.proj q j) ≫ D.inc q j := by
  have := congr($(D.sum_proj_inc i) ≫ F.d i j ≫ $(D.sum_proj_inc j))
  rw [Finset.sum_comm]
  simpa only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc, Category.id_comp,
    Category.comp_id] using this.symm

include D in
/-- If the terms of the pieces in a degree are projective, so is the term of the complex. -/
lemma projective_X (n : ι) [∀ p, Projective ((G p).X n)] : Projective (F.X n) :=
  have := D.hasBiproduct n
  -- The point of the cofan in `biproduct.isColimit _` is `⨁ fun p ↦ (G p).X n` by definition.
  Projective.of_iso (D.XIso n).symm (Projective.of_isColimit_cofan (biproduct.isColimit _))

end

section

variable [Fintype J] [Subsingleton J] [LT J] [Std.Irrefl (α := J) (· < ·)]

/-- A complex has a triangular decomposition with itself as the only piece. -/
def single (G : J → HomologicalComplex C c) (j : J) :
    TriangularDecomposition (G j) G where
  inc p n := (eqToHom (congrArg G (Subsingleton.elim p j))).f n
  proj p n := (eqToHom (congrArg G (Subsingleton.elim j p))).f n
  inc_proj_self p n := by simp
  inc_proj_of_ne h := (h (Subsingleton.elim _ _)).elim
  sum_proj_inc n := by simp [Fintype.sum_subsingleton _ j]
  inc_d_proj_self p i j' := by
    obtain rfl := Subsingleton.elim p j
    simp
  inc_d_proj_of_lt h := (not_rel_of_subsingleton (· < ·) _ _ h).elim

/-- The inclusion of the only piece in a complex is the identity. -/
@[simp]
lemma single_inc_self (G : J → HomologicalComplex C c)
    (j : J) (n : ι) : (single G j).inc j n = 𝟙 _ :=
  by simp [single, HomologicalComplex.eqToHom_f]

/-- The projection of a complex to its only piece is the identity. -/
@[simp]
lemma single_proj_self (G : J → HomologicalComplex C c)
    (j : J) (n : ι) : (single G j).proj j n = 𝟙 _ :=
  by simp [single, HomologicalComplex.eqToHom_f]

end

/-- The zero complex has a triangular decomposition without pieces. -/
def ofIsEmpty [Fintype J] [IsEmpty J] [LT J] {F : HomologicalComplex C c} (hF : IsZero F)
    (G : J → HomologicalComplex C c) : TriangularDecomposition F G where
  inc p := isEmptyElim p
  proj p := isEmptyElim p
  inc_proj_self p := isEmptyElim p
  inc_proj_of_ne {p} := isEmptyElim p
  sum_proj_inc n := ((eval C c n).map_isZero hF).eq_of_src _ _
  inc_d_proj_self p := isEmptyElim p
  inc_d_proj_of_lt {p} := isEmptyElim p

end TriangularDecomposition

end HomologicalComplex
