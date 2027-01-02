/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import TauCeti.Algebra.Homology.TotalComplex.Basic
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.Algebra.Homology.TotalComplex.RowAugmentation

/-!
# The total complex of a simplicial chain complex

Let `Y` be a simplicial object in the category of chain complexes, indexed by `ℕ`, of an abelian
category. Its alternating face map complex is a bicomplex with columns `Y _⦋0⦌, Y _⦋1⦌, …`; we flip
it, so that `Y _⦋t⦌` is the row `t`. Suppose that `Y` is constant up to quasi-isomorphism: there is
a morphism `φ` to `Y` from the constant simplicial object at a chain complex `E`, which is a
quasi-isomorphism in every simplicial degree. Then the total complex of the bicomplex computes the
homology of `E`: the composite

`E ⟶ Y _⦋0⦌ ⟶ Tot`

of `φ` in degree `0` and of the inclusion of the row `0` is a quasi-isomorphism.

For `Y` constant the differentials between the rows are alternately `0` and the identity, so that
the rows `≥ 1` cancel in pairs; the general case follows by comparing the rows.

## Main definitions and results

* `CategoryTheory.SimplicialObject.alternatingFaceMapComplex_obj_d_f`: the differential of the
  alternating face map complex of a simplicial chain complex, degree by degree.
* `CategoryTheory.SimplicialObject.alternatingFaceMapComplexIsoFlip`: the comparison of the
  bicomplexes of two simplicial chain complexes with the two directions exchanged.
* `CategoryTheory.SimplicialObject.constTotalι`: the map from `E` to the total complex.
* `CategoryTheory.SimplicialObject.quasiIso_constTotalι`: it is a quasi-isomorphism if `φ` is one in
  every simplicial degree.
* `CategoryTheory.SimplicialObject.quasiIso_rowZeroι_of_quasiIso_σ_zero`: the inclusion of the row
  `0` is a quasi-isomorphism if the degeneracies `σ 0` of `Y` are.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  Sections 5.6 and 8.3.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology

open scoped Simplicial

namespace CategoryTheory.SimplicialObject

/-- In each degree `q`, the differential of the alternating face map complex of a simplicial chain
complex is the alternating sum of the face maps in degree `q`. -/
lemma alternatingFaceMapComplex_obj_d_f {C : Type*} [Category* C] [Preadditive C] {ι : Type*}
    {c : ComplexShape ι} (Y : SimplicialObject (HomologicalComplex C c)) (p : ℕ) (q : ι) :
    (((alternatingFaceMapComplex (HomologicalComplex C c)).obj Y).d (p + 1) p).f q =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) • (Y.δ i).f q := by
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD]
  simp only [HomologicalComplex.sum_f, HomologicalComplex.zsmul_f_apply]

/-- An isomorphism between the bicomplex of a simplicial chain complex `Y`, with columns `Y _⦋s⦌`,
and that of a simplicial chain complex `Z` with the directions exchanged, with rows `Z _⦋t⦌`. It is
given by isomorphisms `e s t` in every bidegree `(s, t)` which identify the differentials of the
complexes `Y _⦋s⦌` with the alternating sums of the faces of `Z`, and the alternating sums of the
faces of `Y` with the differentials of the complexes `Z _⦋t⦌`. -/
def alternatingFaceMapComplexIsoFlip {C : Type*} [Category* C] [Preadditive C]
    (Y Z : SimplicialObject (ChainComplex C ℕ)) (e : ∀ s t : ℕ, (Y _⦋s⦌).X t ≅ (Z _⦋t⦌).X s)
    (hY : ∀ s t : ℕ, (e s (t + 1)).hom ≫ ∑ i : Fin (t + 2), (-1 : ℤ) ^ (i : ℕ) • (Z.δ i).f s =
      (Y _⦋s⦌).d (t + 1) t ≫ (e s t).hom)
    (hZ : ∀ s t : ℕ, (e (s + 1) t).hom ≫ (Z _⦋t⦌).d (s + 1) s =
      (∑ i : Fin (s + 2), (-1 : ℤ) ^ (i : ℕ) • (Y.δ i).f t) ≫ (e s t).hom) :
    (alternatingFaceMapComplex (ChainComplex C ℕ)).obj Y ≅
      HomologicalComplex₂.flip ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj Z) :=
  -- The differentials of the flipped bicomplex are the components of the faces of `Z` only by
  -- unfolding `flip`, so `rw` does not find the left-hand side of
  -- `alternatingFaceMapComplex_obj_d_f` in the goals. The two compatibilities are `hY` and `hZ`
  -- composed with this lemma, which agrees with the goals by definition.
  HomologicalComplex.Hom.isoOfComponents
    (fun s ↦ HomologicalComplex.Hom.isoOfComponents (fun t ↦ e s t) (by
      rintro _ t rfl
      exact (congrArg (_ ≫ ·) (alternatingFaceMapComplex_obj_d_f Z t s)).trans (hY s t)))
    (by
      rintro _ s rfl
      ext t : 1
      exact (hZ s t).trans (congrArg (· ≫ _) (alternatingFaceMapComplex_obj_d_f Y s t)).symm)

@[simp]
lemma alternatingFaceMapComplexIsoFlip_hom_f_f {C : Type*} [Category* C] [Preadditive C]
    (Y Z : SimplicialObject (ChainComplex C ℕ)) (e : ∀ s t : ℕ, (Y _⦋s⦌).X t ≅ (Z _⦋t⦌).X s)
    (hY hZ) (s t : ℕ) :
    ((alternatingFaceMapComplexIsoFlip Y Z e hY hZ).hom.f s).f t = (e s t).hom :=
  (rfl)

@[simp]
lemma alternatingFaceMapComplexIsoFlip_inv_f_f {C : Type*} [Category* C] [Preadditive C]
    (Y Z : SimplicialObject (ChainComplex C ℕ)) (e : ∀ s t : ℕ, (Y _⦋s⦌).X t ≅ (Z _⦋t⦌).X s)
    (hY hZ) (s t : ℕ) :
    ((alternatingFaceMapComplexIsoFlip Y Z e hY hZ).inv.f s).f t = (e s t).inv :=
  (rfl)

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteCoproducts C] {E : ChainComplex C ℕ}
  {Y : SimplicialObject (ChainComplex C ℕ)}

/-- For a morphism `φ` from the constant simplicial object at a chain complex `E` to a simplicial
chain complex `Y`, the map from `E` to the total complex of the bicomplex with rows `Y _⦋t⦌`, given
by `φ` in simplicial degree `0` followed by the inclusion of the row `0`. -/
def constTotalι (φ : (SimplicialObject.const _).obj E ⟶ Y) :
    E ⟶ HomologicalComplex₂.total
      (HomologicalComplex₂.flip ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj Y))
      (ComplexShape.down ℕ) :=
  φ.app (op ⦋0⦌) ≫ HomologicalComplex₂.rowZeroι
    (HomologicalComplex₂.flip ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj Y))

/-- In degree `n`, the map to the total complex is the component of `φ` in simplicial degree `0`
followed by the inclusion of the summand of bidegree `(n, 0)`. -/
@[simp]
lemma constTotalι_f (φ : (SimplicialObject.const _).obj E ⟶ Y) (n : ℕ) :
    (constTotalι φ).f n = (φ.app (op ⦋0⦌)).f n ≫
      HomologicalComplex₂.ιTotal
        (HomologicalComplex₂.flip ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj Y))
        (ComplexShape.down ℕ) n 0 n (add_zero n) := by
  rw [constTotalι, HomologicalComplex.comp_f, HomologicalComplex₂.rowZeroι_f]

end Preadditive

variable {C : Type*} [Category* C] [Abelian C] {E : ChainComplex C ℕ}
  {Y : SimplicialObject (ChainComplex C ℕ)}

/-- For the constant simplicial object at `E`, the inclusion of the row `0` in the total complex is
a quasi-isomorphism: it is a section of the augmentation by the identity of `E`, and the augmented
rows are contracted by the extra degeneracy of a constant simplicial object. -/
private lemma quasiIso_rowZeroι_const (E : ChainComplex C ℕ) :
    QuasiIso (HomologicalComplex₂.rowZeroι (HomologicalComplex₂.flip
      ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj
        ((SimplicialObject.const _).obj E)))) := by
  let L : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
    (alternatingFaceMapComplex (ChainComplex C ℕ)).obj ((SimplicialObject.const _).obj E)
  let K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) := L.flip
  let e : HomotopyEquiv L ((ChainComplex.single₀ (ChainComplex C ℕ)).obj E) :=
    (SimplicialObject.Augmented.ExtraDegeneracy.const E).homotopyEquiv
  -- `K.flip` is `L` by definition, and its column `0` is the term of the constant simplicial object
  -- at `⦋0⦌`, which is `E` by definition; so the augmentation is the identity of `E`. These
  -- identifications only hold by unfolding `flip` and `Functor.const`, so `ε` and `hε` below are
  -- stated through them as terms rather than by rewriting.
  let ε : K.flip.X 0 ⟶ E := 𝟙 E
  have hL : L.d 1 0 = 0 := by
    rw [alternatingFaceMapComplex_obj_d]
    simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_two, SimplicialObject.δ]
  -- the differential of `K.flip` from the column `1` to the column `0` is that of `L`
  have hε : K.flip.d 1 0 ≫ ε = 0 := (Category.comp_id _).trans hL
  have h : QuasiIso (K.totalRowAugmentation ε hε) := by
    rw [HomologicalComplex₂.quasiIso_totalRowAugmentation_iff]
    refine HomologicalComplex₂.quasiIso_totalAugmentation_of_quasiIso_rows L ε hε fun q ↦ ?_
    rw [← HomologicalComplex₂.map_eval_toSingle₀Equiv_symm, quasiIso_iff_comp_right]
    exact ((HomologicalComplex.eval C (ComplexShape.down ℕ) q).mapHomotopyEquiv e).quasiIso_hom
  have h' : K.rowZeroι ≫ K.totalRowAugmentation ε hε = 𝟙 E := by
    ext n
    rw [HomologicalComplex.comp_f, K.rowZeroι_f]
    exact K.ιTotal_totalRowAugmentation_f_zero ε hε n
  have : QuasiIso (K.rowZeroι ≫ K.totalRowAugmentation ε hε) := by
    rw [h']
    exact (inferInstance : QuasiIso (𝟙 E))
  exact quasiIso_of_comp_right _ (K.totalRowAugmentation ε hε)

/-- **The total complex of a simplicial chain complex which is constant up to quasi-isomorphism.**
If a morphism `φ` from the constant simplicial object at a chain complex `E` to `Y` is a
quasi-isomorphism in every simplicial degree, then the map from `E` to the total complex of `Y` is a
quasi-isomorphism. -/
theorem quasiIso_constTotalι (φ : (SimplicialObject.const _).obj E ⟶ Y)
    (h : ∀ n : ℕ, QuasiIso (φ.app (op ⦋n⦌))) : QuasiIso (constTotalι φ) := by
  -- the map of flipped bicomplexes induced by `φ`: its map of rows `n` is `φ.app (op ⦋n⦌)`, by the
  -- definitions of `flip` and of the alternating face map complex of a morphism
  let ψ := (HomologicalComplex₂.flipFunctor C (ComplexShape.down ℕ) (ComplexShape.down ℕ)).map
    ((alternatingFaceMapComplex (ChainComplex C ℕ)).map φ)
  -- the hypothesis `h` is therefore, by definition, that the maps of rows of `ψ` are
  -- quasi-isomorphisms
  have hψ : QuasiIso (HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ)) :=
    HomologicalComplex₂.quasiIso_total_map_of_rows ψ h
  -- the map of rows `0` of `ψ` is `φ.app (op ⦋0⦌)`, so `rowZeroι_naturality` is the factorization
  -- of `constTotalι φ` up to unfolding its definition
  have hφ : constTotalι φ =
      HomologicalComplex₂.rowZeroι _ ≫ HomologicalComplex₂.total.map ψ (ComplexShape.down ℕ) :=
    HomologicalComplex₂.rowZeroι_naturality ψ
  rw [hφ, quasiIso_iff_comp_right _ _ (hφ' := hψ)]
  exact quasiIso_rowZeroι_const E

/-- If the degeneracies `σ 0` of a simplicial chain complex `Y` are quasi-isomorphisms, then so is
the inclusion of `Y _⦋0⦌`, the row `0`, in the total complex of `Y`. -/
theorem quasiIso_rowZeroι_of_quasiIso_σ_zero (Y : SimplicialObject (ChainComplex C ℕ))
    (h : ∀ n : ℕ, QuasiIso (Y.σ (0 : Fin (n + 1)))) :
    QuasiIso (HomologicalComplex₂.rowZeroι
      (HomologicalComplex₂.flip ((alternatingFaceMapComplex (ChainComplex C ℕ)).obj Y))) := by
  let t := initialOpOfTerminal SimplexCategory.isTerminalZero
  let φ : (SimplicialObject.const _).obj (Y _⦋0⦌) ⟶ Y := (coneOfDiagramInitial t Y).π
  -- The terms of the constant simplicial object are `Y _⦋0⦌` by definition.
  have hφ' (n : ℕ) : φ.app (op ⦋n⦌) = Y.map (t.to (op ⦋n⦌)) := coneOfDiagramInitial_π_app t Y _
  have h₀ : φ.app (op ⦋0⦌) = 𝟙 (Y _⦋0⦌) := by
    rw [hφ', t.hom_ext (t.to _) (𝟙 _), Y.map_id]
  have hφ (n : ℕ) : QuasiIso (φ.app (op ⦋n⦌)) := by
    induction n with
    | zero =>
      rw [h₀]
      exact (inferInstance : QuasiIso (𝟙 (Y _⦋0⦌)))
    | succ n ih =>
      have hσ : φ.app (op ⦋n + 1⦌) = φ.app (op ⦋n⦌) ≫ Y.σ 0 := by
        rw [hφ', hφ', SimplicialObject.σ, ← Y.map_comp,
          t.hom_ext (t.to _) (t.to _ ≫ (SimplexCategory.σ 0).op)]
      have := h n
      rw [hσ]
      exact quasiIso_comp _ _
  have := quasiIso_constTotalι φ hφ
  rwa [constTotalι, h₀, Category.id_comp] at this

end CategoryTheory.SimplicialObject
