/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.TotalComplex.UpNat
import TauCeti.Algebra.Homology.TotalComplex.Basic

/-!
# The two edges of a first-quadrant bicomplex

Let `K` be a first-quadrant bicomplex with cohomological differentials. A coaugmentation of its
row `0`, that is a cochain map `ε : B ⟶ K.flip.X 0` killed by the vertical differential
`K.flip.d 0 1`, induces a cochain map
`HomologicalComplex₂.totalRowCoaugmentation : B ⟶ K.total (ComplexShape.up ℕ)`, which is `ε`
followed by the inclusion of the summands `(K.X p).X 0`. It is the counterpart for rows of
`HomologicalComplex₂.totalCoaugmentation`, which coaugments the column `0`, and is obtained from it
by the symmetry `HomologicalComplex₂.totalFlipIso` of total complexes. That symmetry is the identity
on the summands of the row `0`, so with the total differential `d₁ + (-1)ᵖ d₂` neither of the two
edge maps carries a sign. For homological differentials the counterpart, dualized here, is
`HomologicalComplex₂.totalRowAugmentation`, the map from the total complex to an augmentation of its
row `0`.

If the coaugmented columns `0 ⟶ B.X p ⟶ (K.X p).X 0 ⟶ (K.X p).X 1 ⟶ ⋯` are exact, the edge map from
`B` is a quasi-isomorphism. If moreover the edge map from a coaugmentation `E ⟶ K.X 0` of the
column `0` is a quasi-isomorphism, for instance because the coaugmented rows are exact, then `E` and
`B` have the same cohomology. The comparison in degree `n` (`HomologicalComplex₂.edgeHomologyIso`)
only needs both edge maps to be quasi-isomorphisms in degree `n`. This is the form of the
comparison of de Rham and Čech cohomology, where `K` is the bicomplex of Čech cochains with values
in differential forms, `E` is the complex of global forms and `B` is the complex of Čech cochains
with locally constant values.

## Main definitions and results

* `HomologicalComplex₂.flipXIso`: the row `q` of a bicomplex as the evaluation in degree `q` of its
  columns.
* `HomologicalComplex₂.totalRowCoaugmentation`: the cochain map induced by a coaugmentation of the
  row `0`.
* `HomologicalComplex₂.totalRowCoaugmentation_total_map`: its naturality in the bicomplex.
* `HomologicalComplex₂.quasiIso_totalRowCoaugmentation`: exact coaugmented columns make it a
  quasi-isomorphism.
* `HomologicalComplex₂.edgeHomologyIso`: the isomorphism between the cohomology of the two edges.
* `HomologicalComplex₂.edgeHomologyIso_hom_naturality`: its naturality.

## References

* R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*, Graduate Texts in Mathematics 82,
  Springer, 1982, Theorem 8.9 and the discussion before it.
-/

public section

noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex₂

variable {C : Type*} [Category* C]

/-! ### The rows of a bicomplex

The row `q` of `K` is the term `K.flip.X q` of the flipped bicomplex. It is also the complex
obtained by applying the evaluation functor in degree `q` to the columns of `K`, and in this form
it is compatible with functorial constructions. -/

section Rows

variable [HasZeroMorphisms C] {I₁ I₂ : Type*} {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  (K L : HomologicalComplex₂ C c₁ c₂)

/-- The complex of the terms of degree `q` of the columns of `K` is the row `q` of `K`.

For the rows of `K.flip`, which are the columns of `K`, see also `flipRowIso` on bicomplexes indexed
by `down ℕ`. -/
def flipXIso (q : I₂) :
    ((HomologicalComplex.eval C c₂ q).mapHomologicalComplex c₁).obj K ≅ K.flip.X q :=
  Iso.refl _

/-- The components of `flipXIso` are identities. -/
@[simp]
lemma flipXIso_hom_f (q : I₂) (p : I₁) : (K.flipXIso q).hom.f p = 𝟙 ((K.X p).X q) := (rfl)

/-- The components of the inverse of `flipXIso` are identities. -/
@[simp]
lemma flipXIso_inv_f (q : I₂) (p : I₁) : (K.flipXIso q).inv.f p = 𝟙 ((K.X p).X q) := (rfl)

/-- The differential between the rows of `K` is the vertical differential of its columns. -/
@[reassoc]
lemma flipXIso_hom_comp_flip_d (q q' : I₂) :
    (K.flipXIso q).hom ≫ K.flip.d q q' =
      (NatTrans.mapHomologicalComplex (HomologicalComplex.dNatTrans C c₂ q q') c₁).app K ≫
        (K.flipXIso q').hom := by
  ext p
  exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {K L} in
/-- `flipXIso` is natural in the bicomplex. -/
@[reassoc]
lemma flipXIso_hom_naturality (φ : K ⟶ L) (q : I₂) :
    (K.flipXIso q).hom ≫ ((flipFunctor C c₁ c₂).map φ).f q =
      ((HomologicalComplex.eval C c₂ q).mapHomologicalComplex c₁).map φ ≫ (L.flipXIso q).hom := by
  ext p
  exact (Category.id_comp _).trans (Category.comp_id _).symm

end Rows

section Preadditive

variable [Preadditive C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
  [K.HasTotal (ComplexShape.up ℕ)] {B : CochainComplex C ℕ} (ε : B ⟶ K.flip.X 0)
  (hε : ε ≫ K.flip.d 0 1 = 0)

/-- The cochain map from a cochain complex `B` to the total complex of a first-quadrant bicomplex
`K` induced by a coaugmentation `ε : B ⟶ K.flip.X 0` of the row `0` killed by the vertical
differential: it is `ε` followed by the inclusion of the summands `(K.X p).X 0`. -/
def totalRowCoaugmentation : B ⟶ K.total (ComplexShape.up ℕ) :=
  K.flip.totalCoaugmentation ε hε ≫ (K.totalFlipIso (ComplexShape.up ℕ)).hom

/-- In degree `n`, the coaugmentation of the total complex along the row `0` is the component of
`ε` followed by the inclusion of the summand of bidegree `(n, 0)`, without a sign. -/
@[simp]
lemma totalRowCoaugmentation_f (n : ℕ) :
    (K.totalRowCoaugmentation ε hε).f n =
      ε.f n ≫ K.ιTotal (ComplexShape.up ℕ) n 0 n (add_zero n) := by
  rw [totalRowCoaugmentation, HomologicalComplex.comp_f, totalCoaugmentation_f, Category.assoc,
    ιTotal_totalFlipIso_f_hom, ComplexShape.σ_up_ℕ, mul_zero, pow_zero, one_smul]

/-- Precomposing the coaugmentation of the total complex along the row `0` with a cochain map `g`
gives the coaugmentation induced by `g ≫ ε`. -/
lemma comp_totalRowCoaugmentation {B' : CochainComplex C ℕ} (g : B' ⟶ B) :
    g ≫ K.totalRowCoaugmentation ε hε =
      K.totalRowCoaugmentation (g ≫ ε) (by rw [Category.assoc, hε, comp_zero]) := by
  ext n
  simp

/-- Taking total complexes commutes with pushing a coaugmentation of the row `0` forward along a
bicomplex map. -/
@[reassoc (attr := simp)]
lemma totalRowCoaugmentation_total_map
    {L : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    [L.HasTotal (ComplexShape.up ℕ)] (φ : K ⟶ L) :
    K.totalRowCoaugmentation ε hε ≫ total.map φ (ComplexShape.up ℕ) =
      L.totalRowCoaugmentation (ε ≫ ((flipFunctor C _ _).map φ).f 0)
        (by
          have h := ((flipFunctor C _ _).map φ).comm 0 1
          simp only [flipFunctor_obj] at h
          rw [Category.assoc, h, reassoc_of% hε, zero_comp]) := by
  ext n
  simp

end Preadditive

section Abelian

variable [Abelian C] (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
  {B : CochainComplex C ℕ}

/-- **Exact coaugmented columns give a quasi-isomorphism to the total complex.** If for every `p`
the coaugmented column `0 ⟶ B.X p ⟶ (K.X p).X 0 ⟶ (K.X p).X 1 ⟶ ⋯` is exact, that is
`K.flip.rowCoaugmentation ε hε p` is a quasi-isomorphism, then so is the coaugmentation
`B ⟶ Tot K` along the row `0`. -/
theorem quasiIso_totalRowCoaugmentation (ε : B ⟶ K.flip.X 0) (hε : ε ≫ K.flip.d 0 1 = 0)
    (h : ∀ p, QuasiIso (K.flip.rowCoaugmentation ε hε p)) :
    QuasiIso (K.totalRowCoaugmentation ε hε) := by
  have := K.flip.quasiIso_totalCoaugmentation ε hε h
  rw [totalRowCoaugmentation]
  infer_instance

end Abelian

/-! ### Comparing the two edges -/

section Edge

variable [Preadditive C] [CategoryWithHomology C]
  (K : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ))
  [K.HasTotal (ComplexShape.up ℕ)] {E B : CochainComplex C ℕ}
  (η : E ⟶ K.X 0) (hη : η ≫ K.d 0 1 = 0)
  (ε : B ⟶ K.flip.X 0) (hε : ε ≫ K.flip.d 0 1 = 0) (n : ℕ)
  [QuasiIsoAt (K.totalCoaugmentation η hη) n] [QuasiIsoAt (K.totalRowCoaugmentation ε hε) n]

/-- **The two edges of a first-quadrant bicomplex have the same cohomology.** Let `E` coaugment the
column `0` and `B` the row `0` of `K`, such that both edge maps `E ⟶ Tot K` and `B ⟶ Tot K` are
quasi-isomorphisms in degree `n`. The isomorphism `Hⁿ(E) ≅ Hⁿ(B)` sends a class to the one with the
same image in `Hⁿ(Tot K)` (`edgeHomologyIso_hom_comp_homologyMap`). -/
def edgeHomologyIso : E.homology n ≅ B.homology n :=
  isoOfQuasiIsoAt (K.totalCoaugmentation η hη) n ≪≫
    (isoOfQuasiIsoAt (K.totalRowCoaugmentation ε hε) n).symm

/-- The comparison of the two edges is characterised by their maps to the cohomology of the total
complex. -/
@[reassoc (attr := simp)]
lemma edgeHomologyIso_hom_comp_homologyMap :
    (K.edgeHomologyIso η hη ε hε n).hom ≫
        HomologicalComplex.homologyMap (K.totalRowCoaugmentation ε hε) n =
      HomologicalComplex.homologyMap (K.totalCoaugmentation η hη) n := by
  simp [edgeHomologyIso]

/-- The inverse comparison of the two edges is characterised by their maps to the cohomology of the
total complex. -/
@[reassoc (attr := simp)]
lemma edgeHomologyIso_inv_comp_homologyMap :
    (K.edgeHomologyIso η hη ε hε n).inv ≫
        HomologicalComplex.homologyMap (K.totalCoaugmentation η hη) n =
      HomologicalComplex.homologyMap (K.totalRowCoaugmentation ε hε) n := by
  rw [Iso.inv_comp_eq, edgeHomologyIso_hom_comp_homologyMap]

/-- **The comparison of the two edges is natural** in maps of bicomplexes together with compatible
maps of their edges. -/
@[reassoc]
theorem edgeHomologyIso_hom_naturality
    {L : HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    [L.HasTotal (ComplexShape.up ℕ)] {E' B' : CochainComplex C ℕ} (η' : E' ⟶ L.X 0)
    (hη' : η' ≫ L.d 0 1 = 0)
    (ε' : B' ⟶ L.flip.X 0) (hε' : ε' ≫ L.flip.d 0 1 = 0)
    [QuasiIsoAt (L.totalCoaugmentation η' hη') n] [QuasiIsoAt (L.totalRowCoaugmentation ε' hε') n]
    (φ : K ⟶ L) (e : E ⟶ E') (b : B ⟶ B') (he : η ≫ φ.f 0 = e ≫ η')
    (hb : ε ≫ ((flipFunctor C _ _).map φ).f 0 = b ≫ ε') :
    HomologicalComplex.homologyMap e n ≫ (L.edgeHomologyIso η' hη' ε' hε' n).hom =
      (K.edgeHomologyIso η hη ε hε n).hom ≫ HomologicalComplex.homologyMap b n := by
  rw [← cancel_mono (HomologicalComplex.homologyMap (L.totalRowCoaugmentation ε' hε') n)]
  simp only [Category.assoc, edgeHomologyIso_hom_comp_homologyMap,
    ← HomologicalComplex.homologyMap_comp, comp_totalCoaugmentation, comp_totalRowCoaugmentation,
    ← he, ← hb]
  rw [← totalCoaugmentation_total_map _ _ hη, ← totalRowCoaugmentation_total_map _ _ hε,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
    edgeHomologyIso_hom_comp_homologyMap_assoc]

end Edge

end HomologicalComplex₂
