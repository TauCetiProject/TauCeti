/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Data.Fintype.Pi
public import TauCeti.CategoryTheory.Preadditive.Deviation

import TauCeti.Algebra.BigOperators.AlternatingSum
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.Data.Fin.SuccAbove

/-!
# Mac Lane's cubical construction

Let `F : C ⥤ D` be a functor between preadditive categories which is not assumed additive; the
example to keep in mind is `A ↦ ℤ[A]`, the free abelian group on the set underlying an abelian
group.
Mac Lane's *cubical construction* of `F`, in its unnormalized form, is the chain complex
`CategoryTheory.Functor.macLaneComplex`

`Q(F)(A) : ⋯ ⟶ F(A⁸) ⟶ F(A⁴) ⟶ F(A²) ⟶ F(A)`,

functorial in `A`. In degree `n` it is `F(A^(2ⁿ))`, the factors of the power being indexed by the
vertices of the `n`-cube. The `i`-th coordinate of the cube gives two restrictions
`r, s : A^(2ⁿ⁺¹) ⟶ A^(2ⁿ)` to opposite faces, and the differential is the alternating sum over `i`
of the deviations `F(r + s) - F(r) - F(s)` from additivity
(`CategoryTheory.Functor.macLaneFace`). So the differentials are finite integral combinations,
independent of `A` and `F`, of maps induced by matrices with entries `0` and `1`.

The main result is that `Q(F)` is additive up to homotopy, even though `F` is not: there is a
homotopy between `Q(F)(f + g)` and `Q(F)(f) + Q(F)(g)`
(`CategoryTheory.Functor.macLaneComplexMapAdd`). Consequently

* the functor to the homotopy category and all the homology functors of `Q(F)` are additive;
* for `m : ℤ`, the map induced by multiplication by `m` on `A` is homotopic to multiplication by `m`
  (`CategoryTheory.Functor.macLaneComplexMapZSMul`);
* `Q(F)(A)` is contractible if `A` is zero, although its terms need not be zero
  (`CategoryTheory.Functor.macLaneComplexHomotopyIdZero`).

The construction is natural in `F` (`CategoryTheory.NatTrans.macLaneComplex`), and it
commutes with additive functors applied after `F` (`CategoryTheory.Functor.macLaneComplexCompIso`)
and with functors preserving finite products applied before `F`
(`CategoryTheory.Functor.compMacLaneComplexIso`).

## References

* S. Eilenberg and S. Mac Lane, *Homology theories for multiplicative systems*, Trans. Amer. Math.
  Soc. 71 (1951), 294–330.
* S. Mac Lane, *Homologie des anneaux et des modules*, Colloque de topologie algébrique, Louvain,
  1956, 55–80.
* D. Clausen and P. Scholze, *Lectures on condensed mathematics*, Lecture IV and its appendix, for
  the role of such complexes in computing derived maps between condensed abelian groups.
* The Lean 3 *Liquid Tensor Experiment* (J. Commelin, A. Topaz et al.) uses this complex, together
  with its additivity homotopy, in place of a Breen–Deligne resolution.
-/

public section

open CategoryTheory Limits

namespace TauCeti

variable {C : Type*} [Category* C] [HasFiniteProducts C]

/-- The power `A^(2ⁿ)` of an object, with factors indexed by the vertices `Fin n → Bool` of the
`n`-cube. -/
noncomputable abbrev cubePower (A : C) (n : ℕ) : C := ∏ᶜ fun _ : Fin n → Bool ↦ A

/-- The map `A^(2ⁿ) ⟶ B^(2ⁿ)` given by `f : A ⟶ B` on each factor. -/
noncomputable abbrev cubePowerMap {A B : C} (f : A ⟶ B) (n : ℕ) : cubePower A n ⟶ cubePower B n :=
  Limits.Pi.map fun _ ↦ f

/-- The restriction `A^(2ⁿ⁺¹) ⟶ A^(2ⁿ)` to the face of the cube on which the `i`-th coordinate is
`ε`. -/
noncomputable def cubePowerFace (A : C) {n : ℕ} (i : Fin (n + 1)) (ε : Bool) :
    cubePower A (n + 1) ⟶ cubePower A n :=
  Limits.Pi.map' (fun x ↦ i.insertNth (α := fun _ ↦ Bool) ε x) fun _ ↦ 𝟙 A

@[reassoc (attr := simp)]
theorem cubePowerFace_π (A : C) {n : ℕ} (i : Fin (n + 1)) (ε : Bool) (x : Fin n → Bool) :
    cubePowerFace A i ε ≫ Pi.π _ x =
      Pi.π (fun _ : Fin (n + 1) → Bool ↦ A) (i.insertNth (α := fun _ ↦ Bool) ε x) := by
  simp [cubePowerFace]

/-- The restriction to a face is natural in the object. -/
@[reassoc]
theorem cubePowerMap_comp_cubePowerFace {A B : C} (f : A ⟶ B) {n : ℕ} (i : Fin (n + 1)) (ε : Bool) :
    cubePowerMap f (n + 1) ≫ cubePowerFace B i ε = cubePowerFace A i ε ≫ cubePowerMap f n := by
  ext x
  simp

/-- Restricting to the faces `i` and then `j` is restricting to the faces `i.succAbove j` and
then `j.predAbove i`. -/
@[reassoc]
theorem cubePowerFace_comp_cubePowerFace (A : C) {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (ε η : Bool) :
    cubePowerFace A i ε ≫ cubePowerFace A j η =
      cubePowerFace A (i.succAbove j) η ≫ cubePowerFace A (j.predAbove i) ε := by
  ext x
  simp [Fin.insertNth_insertNth i j]

/-- The map `A^(2ⁿ) ⟶ B^(2ⁿ⁺¹)` which is `f` on the face of the cube on which the coordinate `0` is
`false`, and `g` on the opposite face. -/
noncomputable def cubePowerPair {A B : C} (f g : A ⟶ B) (n : ℕ) :
    cubePower A n ⟶ cubePower B (n + 1) :=
  Limits.Pi.map' Fin.tail fun x ↦ bif x 0 then g else f

@[reassoc (attr := simp)]
theorem cubePowerPair_π {A B : C} (f g : A ⟶ B) (n : ℕ) (x : Fin (n + 1) → Bool) :
    cubePowerPair f g n ≫ Pi.π _ x =
      Pi.π (fun _ : Fin n → Bool ↦ A) (Fin.tail x) ≫ bif x 0 then g else f := by
  simp [cubePowerPair]

/-- On the faces with coordinate `0` equal to `false` and `true`, the pair of `f` and `g` is `f` and
`g`. -/
@[reassoc (attr := simp)]
theorem cubePowerPair_comp_cubePowerFace_zero {A B : C} (f g : A ⟶ B) (n : ℕ) (ε : Bool) :
    cubePowerPair f g n ≫ cubePowerFace B 0 ε = cubePowerMap (bif ε then g else f) n := by
  ext x
  simp

/-- In the coordinates other than `0`, restricting to a face commutes with forming the pair. -/
@[reassoc]
theorem cubePowerPair_comp_cubePowerFace_succ {A B : C} (f g : A ⟶ B) {n : ℕ} (i : Fin (n + 1))
    (ε : Bool) :
    cubePowerPair f g (n + 1) ≫ cubePowerFace B i.succ ε =
      cubePowerFace A i ε ≫ cubePowerPair f g n := by
  ext x
  have h : (i.succ.insertNth (α := fun _ ↦ Bool) ε x) =
      Fin.cons (x 0) (i.insertNth (α := fun _ ↦ Bool) ε (Fin.tail x)) := by
    rw [← Fin.insertNth_succ_cons, Fin.cons_self_tail]
  simp [h]

end TauCeti

namespace CategoryTheory.Functor

open TauCeti

section Map

variable {C E : Type*} [Category* C] [HasFiniteProducts C] [Category* E] [HasFiniteProducts E]
  (H : C ⥤ E) [PreservesFiniteProducts H]

/-- The comparison `H(A^(2ⁿ)) ≅ H(A)^(2ⁿ)` for a functor `H` preserving finite products. -/
noncomputable def mapCubePowerIso (A : C) (n : ℕ) :
    H.obj (cubePower A n) ≅ cubePower (H.obj A) n :=
  PreservesProduct.iso H _

@[reassoc (attr := simp)]
theorem mapCubePowerIso_hom_π (A : C) (n : ℕ) (x : Fin n → Bool) :
    (H.mapCubePowerIso A n).hom ≫ Pi.π _ x = H.map (Pi.π _ x) := by
  simp [mapCubePowerIso]

@[reassoc (attr := simp)]
theorem mapCubePowerIso_inv_map_π (A : C) (n : ℕ) (x : Fin n → Bool) :
    (H.mapCubePowerIso A n).inv ≫ H.map (Pi.π _ x) = Pi.π _ x := by
  rw [Iso.inv_comp_eq, mapCubePowerIso_hom_π]

/-- The comparison of powers is compatible with the restrictions to the faces of the cube. -/
@[reassoc]
theorem mapCubePowerIso_hom_comp_cubePowerFace (A : C) {n : ℕ} (i : Fin (n + 1)) (ε : Bool) :
    (H.mapCubePowerIso A (n + 1)).hom ≫ cubePowerFace (H.obj A) i ε =
      H.map (cubePowerFace A i ε) ≫ (H.mapCubePowerIso A n).hom := by
  ext x
  simp [← H.map_comp]

/-- The comparison of powers is natural in the object. -/
@[reassoc]
theorem mapCubePowerIso_hom_naturality {A B : C} (f : A ⟶ B) (n : ℕ) :
    H.map (cubePowerMap f n) ≫ (H.mapCubePowerIso B n).hom =
      (H.mapCubePowerIso A n).hom ≫ cubePowerMap (H.map f) n := by
  ext x
  simp only [Category.assoc, mapCubePowerIso_hom_π, mapCubePowerIso_hom_π_assoc, ← H.map_comp,
    Pi.map_π]

end Map

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Preadditive C]
  [HasFiniteProducts C] [Preadditive D] [Preadditive E] (F : C ⥤ D)

/-- The contribution `F(r + s) - F(r) - F(s)` of the `i`-th coordinate of the cube to the
differential of the cubical construction, where `r` and `s` are the restrictions to the two opposite
faces on which the `i`-th coordinate is constant. -/
noncomputable def macLaneFace (A : C) {n : ℕ} (i : Fin (n + 1)) :
    F.obj (cubePower A (n + 1)) ⟶ F.obj (cubePower A n) :=
  F.deviation (cubePowerFace A i false) (cubePowerFace A i true)

theorem macLaneFace_def (A : C) {n : ℕ} (i : Fin (n + 1)) :
    F.macLaneFace A i = F.deviation (cubePowerFace A i false) (cubePowerFace A i true) :=
  (rfl)

/-- The maps `macLaneFace` satisfy the simplicial identities. -/
@[reassoc]
theorem macLaneFace_comp_macLaneFace (A : C) {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    F.macLaneFace A i ≫ F.macLaneFace A j =
      F.macLaneFace A (i.succAbove j) ≫ F.macLaneFace A (j.predAbove i) := by
  simp only [macLaneFace_def]
  simp only [deviation_def, Preadditive.sub_comp, Preadditive.comp_sub, ← F.map_comp,
    Preadditive.add_comp, Preadditive.comp_add, cubePowerFace_comp_cubePowerFace A i j]
  -- `abel` treats each `F.map (…)` as an atom, so the four-term sum inside the leading `F.map` on
  -- the left must first be put into the order used inside the leading `F.map` on the right.
  rw [add_add_add_comm
    (cubePowerFace A (i.succAbove j) false ≫ cubePowerFace A (j.predAbove i) false)
    (cubePowerFace A (i.succAbove j) false ≫ cubePowerFace A (j.predAbove i) true)]
  abel

/-- The maps `macLaneFace` are natural in the object. -/
@[reassoc]
theorem map_comp_macLaneFace {A B : C} (f : A ⟶ B) {n : ℕ} (i : Fin (n + 1)) :
    F.map (cubePowerMap f (n + 1)) ≫ F.macLaneFace B i =
      F.macLaneFace A i ≫ F.map (cubePowerMap f n) := by
  simp only [macLaneFace_def, map_comp_deviation, deviation_comp_map,
    cubePowerMap_comp_cubePowerFace]

private theorem macLane_d_comp_d (A : C) (n : ℕ) :
    (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace A i) ≫
      (∑ j : Fin (n + 1), (-1 : ℤ) ^ (j : ℕ) • F.macLaneFace A j) = 0 := by
  rw [Preadditive.sum_comp]
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    (TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ F.macLaneFace A i ≫ F.macLaneFace A j) fun i j hij ↦ ?_)
  · rw [Preadditive.zsmul_comp, Preadditive.comp_sum]
    simp only [Preadditive.comp_zsmul]
  · rw [F.macLaneFace_comp_macLaneFace A i.castSucc j, Fin.succAbove_castSucc_of_le _ _ hij,
      Fin.predAbove_castSucc_of_le _ _ hij]

/-- **Mac Lane's cubical construction** `Q(F)` of a functor `F : C ⥤ D` between preadditive
categories, in its unnormalized form: the chain complex with `F(A^(2ⁿ))` in degree `n`, whose
differential is the alternating sum of the maps `macLaneFace` over the coordinates of the cube. -/
@[expose] noncomputable def macLaneComplex : C ⥤ ChainComplex D ℕ where
  obj A := ChainComplex.of (fun n ↦ F.obj (cubePower A n))
    (fun n ↦ ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace A i)
    (by exact macLane_d_comp_d F A)
  map f := ChainComplex.ofHom (fun n ↦ F.map (cubePowerMap f n)) fun n ↦ by
    simp only [ChainComplex.of_d, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp, map_comp_macLaneFace]
  map_id A := by ext n; simp [Limits.Pi.map_id]
  map_comp f g := by ext n; simp [← F.map_comp, Limits.Pi.map_comp_map]

@[simp]
theorem macLaneComplex_obj_X (A : C) (n : ℕ) :
    (F.macLaneComplex.obj A).X n = F.obj (cubePower A n) :=
  (rfl)

/-- The differential is the alternating sum of the maps `macLaneFace`. -/
theorem macLaneComplex_obj_d (A : C) (n : ℕ) :
    (F.macLaneComplex.obj A).d (n + 1) n =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace A i := by
  simp [macLaneComplex]

/-- The differential from degree `1` to degree `0` is the only map `macLaneFace` there. -/
theorem macLaneComplex_obj_d_one_zero (A : C) :
    (F.macLaneComplex.obj A).d 1 0 = F.macLaneFace A (0 : Fin 1) := by
  rw [macLaneComplex_obj_d, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]

@[simp]
theorem macLaneComplex_map_f {A B : C} (f : A ⟶ B) (n : ℕ) :
    (F.macLaneComplex.map f).f n = F.map (cubePowerMap f n) :=
  (rfl)

/-- In the coordinate `0`, the pair of `f` and `g` gives the deviation of `F` at `f` and `g`. -/
@[reassoc]
theorem map_cubePowerPair_comp_macLaneFace_zero {A B : C} (f g : A ⟶ B) (n : ℕ) :
    F.map (cubePowerPair f g n) ≫ F.macLaneFace B 0 =
      F.deviation (cubePowerMap f n) (cubePowerMap g n) := by
  simp [macLaneFace_def, map_comp_deviation]

/-- In the coordinates other than `0`, the pair of `f` and `g` commutes with `macLaneFace`. -/
@[reassoc]
theorem map_cubePowerPair_comp_macLaneFace_succ {A B : C} (f g : A ⟶ B) {n : ℕ}
    (i : Fin (n + 1)) :
    F.map (cubePowerPair f g (n + 1)) ≫ F.macLaneFace B i.succ =
      F.macLaneFace A i ≫ F.map (cubePowerPair f g n) := by
  simp only [macLaneFace_def, map_comp_deviation, deviation_comp_map,
    cubePowerPair_comp_cubePowerFace_succ]

/-- The homotopy identity for `macLaneComplexMapAdd` in positive degrees. -/
private theorem d_comp_map_cubePowerPair_add {A B : C} (f g : A ⟶ B) (n : ℕ) :
    (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace A i) ≫ F.map (cubePowerPair f g n) +
      F.map (cubePowerPair f g (n + 1)) ≫
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace B i =
      F.deviation (cubePowerMap f (n + 1)) (cubePowerMap g (n + 1)) := by
  rw [Fin.sum_univ_succ (n := n + 1), Preadditive.comp_add, Preadditive.comp_sum,
    Preadditive.sum_comp]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul,
    Preadditive.comp_neg, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    map_cubePowerPair_comp_macLaneFace_zero, map_cubePowerPair_comp_macLaneFace_succ,
    Finset.sum_neg_distrib]
  abel

/-- In each degree, the failure of `Q(F)` to be additive on maps is a deviation of `F`. -/
private theorem map_sub_f_eq_deviation {A B : C} (f g : A ⟶ B) (n : ℕ) :
    (F.macLaneComplex.map (f + g) - (F.macLaneComplex.map f + F.macLaneComplex.map g)).f n =
      F.deviation (cubePowerMap f n) (cubePowerMap g n) := by
  have h : cubePowerMap (f + g) n = cubePowerMap f n + cubePowerMap g n := by
    ext x
    simp
  rw [HomologicalComplex.sub_f_apply, HomologicalComplex.add_f_apply, macLaneComplex_map_f,
    macLaneComplex_map_f, macLaneComplex_map_f, h, deviation_def]
  -- The terms of the complexes are the objects `F.obj (cubePower _ n)` by `macLaneComplex_obj_X`.
  exact (sub_sub _ _ _).symm

/-- **The cubical construction is additive up to homotopy**: `Q(F)(f + g)` is homotopic to
`Q(F)(f) + Q(F)(g)`. In degree `n` the homotopy is `F` applied to the map `A^(2ⁿ) ⟶ B^(2ⁿ⁺¹)`
which is `f` and `g` on two opposite faces of the `(n + 1)`-cube. -/
noncomputable def macLaneComplexMapAdd {A B : C} (f g : A ⟶ B) :
    Homotopy (F.macLaneComplex.map (f + g)) (F.macLaneComplex.map f + F.macLaneComplex.map g) :=
  Homotopy.equivSubZero.symm <| Homotopy.mkChainComplex _ (fun n ↦ F.map (cubePowerPair f g n))
    (by
      rw [map_sub_f_eq_deviation, macLaneComplex_obj_d_one_zero]
      exact (F.map_cubePowerPair_comp_macLaneFace_zero f g 0).symm)
    fun n ↦ by
      rw [map_sub_f_eq_deviation, macLaneComplex_obj_d, macLaneComplex_obj_d]
      exact (F.d_comp_map_cubePowerPair_add f g n).symm

@[simp]
theorem macLaneComplexMapAdd_hom {A B : C} (f g : A ⟶ B) (n : ℕ) :
    (F.macLaneComplexMapAdd f g).hom n (n + 1) = F.map (cubePowerPair f g n) :=
  Homotopy.mkChainComplex_hom_succ ..

/-- The cubical construction is an additive functor to the homotopy category. -/
instance additive_macLaneComplex_comp_quotient :
    (F.macLaneComplex ⋙ HomotopyCategory.quotient D (ComplexShape.down ℕ)).Additive where
  map_add {_ _ f g} := by
    rw [comp_map, comp_map, comp_map, ← Functor.map_add]
    exact HomotopyCategory.eq_of_homotopy _ _ (F.macLaneComplexMapAdd f g)

/-- The homology functors of the cubical construction are additive. -/
instance additive_macLaneComplex_comp_homologyFunctor [CategoryWithHomology D] (n : ℕ) :
    (F.macLaneComplex ⋙ HomologicalComplex.homologyFunctor D (ComplexShape.down ℕ) n).Additive :=
  additive_of_iso (associator _ _ _ ≪≫
    isoWhiskerLeft F.macLaneComplex (HomotopyCategory.homologyFunctorFactors D _ n))

/-- For an integer `m`, the map induced by `m • f` is homotopic to `m` times the map induced by `f`.
For `f = 𝟙 A` this compares the map induced by multiplication by `m` on `A` with multiplication by
`m` on `Q(F)(A)`. -/
noncomputable def macLaneComplexMapZSMul {A B : C} (m : ℤ) (f : A ⟶ B) :
    Homotopy (F.macLaneComplex.map (m • f)) (m • F.macLaneComplex.map f) :=
  HomotopyCategory.homotopyOfEq _ _ <|
    ((F.macLaneComplex ⋙ HomotopyCategory.quotient D (ComplexShape.down ℕ)).map_zsmul ..).trans
      ((HomotopyCategory.quotient D (ComplexShape.down ℕ)).map_zsmul ..).symm

/-- The cubical construction is contractible at a zero object. -/
noncomputable def macLaneComplexHomotopyIdZero {A : C} (hA : IsZero A) :
    Homotopy (𝟙 (F.macLaneComplex.obj A)) 0 :=
  HomotopyCategory.homotopyOfEq _ _ <|
    ((F.macLaneComplex ⋙ HomotopyCategory.quotient D (ComplexShape.down ℕ)).map_isZero
      hA).eq_of_src _ _

section Naturality

variable {F} {G H : C ⥤ D}

/-- The maps `macLaneFace` are natural in the functor. -/
@[reassoc]
theorem macLaneFace_comp_app (α : F ⟶ G) (A : C) {n : ℕ} (i : Fin (n + 1)) :
    F.macLaneFace A i ≫ α.app (cubePower A n) = α.app (cubePower A (n + 1)) ≫ G.macLaneFace A i :=
  deviation_comp_app α _ _

private theorem map_d_aux (α : F ⟶ G) (A : C) (n : ℕ) :
    α.app (cubePower A (n + 1)) ≫ ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • G.macLaneFace A i =
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace A i) ≫ α.app (cubePower A n) := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, macLaneFace_comp_app]

/-- The map of cubical constructions induced by a natural transformation. -/
noncomputable def _root_.CategoryTheory.NatTrans.macLaneComplex (α : F ⟶ G) :
    F.macLaneComplex ⟶ G.macLaneComplex where
  app A := ChainComplex.ofHom (fun n ↦ α.app (cubePower A n)) fun n ↦ by
    simp only [macLaneComplex_obj_d]
    exact map_d_aux α A n
  naturality A B f := by
    ext n
    exact α.naturality (cubePowerMap f n)

@[simp]
theorem _root_.CategoryTheory.NatTrans.macLaneComplex_app_f (α : F ⟶ G) (A : C) (n : ℕ) :
    (α.macLaneComplex.app A).f n = α.app (cubePower A n) :=
  (rfl)

@[simp]
theorem _root_.CategoryTheory.NatTrans.macLaneComplex_id :
    NatTrans.macLaneComplex (𝟙 F) = 𝟙 F.macLaneComplex := by
  ext A n
  rfl

@[reassoc (attr := simp)]
theorem _root_.CategoryTheory.NatTrans.macLaneComplex_comp (α : F ⟶ G) (β : G ⟶ H) :
    α.macLaneComplex ≫ β.macLaneComplex = (α ≫ β).macLaneComplex := by
  ext A n
  rfl

end Naturality

section Composition

/-- An additive functor `G` sends the maps `macLaneFace` of `F` to those of `F ⋙ G`. -/
theorem map_macLaneFace (G : D ⥤ E) [G.Additive] (A : C) {n : ℕ} (i : Fin (n + 1)) :
    G.map (F.macLaneFace A i) = (F ⋙ G).macLaneFace A i :=
  F.map_deviation G _ _

private theorem map_d (G : D ⥤ E) [G.Additive] (A : C) (n : ℕ) :
    G.map (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace A i) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (F ⋙ G).macLaneFace A i := by
  simp only [G.map_sum, G.map_zsmul, map_macLaneFace]

/-- Applying an additive functor `G` to the cubical construction of `F` gives that of `F ⋙ G`. -/
noncomputable def macLaneComplexCompIso (G : D ⥤ E) [G.Additive] :
    F.macLaneComplex ⋙ G.mapHomologicalComplex _ ≅ (F ⋙ G).macLaneComplex :=
  NatIso.ofComponents
    (fun A ↦ HomologicalComplex.Hom.isoOfComponents (fun n ↦ Iso.refl (G.obj (F.obj _))) <| by
      rintro _ n rfl
      simp only [Iso.refl_hom, comp_obj, mapHomologicalComplex_obj_d, macLaneComplex_obj_d]
      -- `rw` cannot remove the identities: their source and target are terms of complexes, which
      -- agree with `G.obj (F.obj (cubePower A _))` only by unfolding `macLaneComplex`.
      exact (Category.id_comp _).trans ((F.map_d G A n).symm.trans (Category.comp_id _).symm))
    fun {A B} f ↦ by
      ext n
      -- The components of the isomorphism are identities by definition of `isoOfComponents`. The
      -- projection lemma `HomologicalComplex.Hom.isoOfComponents_hom_f` does not fire here: the
      -- family `Iso.refl (G.obj (F.obj _))` has the type its pattern needs only after unfolding
      -- `macLaneComplex`, so `rw` and `simp` cannot match it.
      change G.map (F.map (cubePowerMap f n)) ≫ 𝟙 (G.obj (F.obj (cubePower B n))) =
        𝟙 (G.obj (F.obj (cubePower A n))) ≫ G.map (F.map (cubePowerMap f n))
      rw [Category.comp_id, Category.id_comp]

@[simp]
theorem macLaneComplexCompIso_hom_app_f (G : D ⥤ E) [G.Additive] (A : C) (n : ℕ) :
    ((F.macLaneComplexCompIso G).hom.app A).f n = 𝟙 (G.obj (F.obj (cubePower A n))) :=
  (rfl)

@[simp]
theorem macLaneComplexCompIso_inv_app_f (G : D ⥤ E) [G.Additive] (A : C) (n : ℕ) :
    ((F.macLaneComplexCompIso G).inv.app A).f n = 𝟙 (G.obj (F.obj (cubePower A n))) :=
  (rfl)

variable [HasFiniteProducts E] (H : E ⥤ C) [PreservesFiniteProducts H]

/-- The comparison of powers is compatible with the maps `macLaneFace`. -/
@[reassoc]
theorem map_mapCubePowerIso_hom_comp_macLaneFace (A : E) {n : ℕ} (i : Fin (n + 1)) :
    F.map (H.mapCubePowerIso A (n + 1)).hom ≫ F.macLaneFace (H.obj A) i =
      (H ⋙ F).macLaneFace A i ≫ F.map (H.mapCubePowerIso A n).hom := by
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := C)
  have := HasFiniteBiproducts.of_hasFiniteProducts (C := E)
  have := H.additive_of_preserves_binary_products
  simp only [macLaneFace_def, F.comp_deviation, map_comp_deviation, deviation_comp_map,
    mapCubePowerIso_hom_comp_cubePowerFace]

omit [Preadditive E] in
/-- The comparison of powers carries the deviation of `F` at the images under `H` of two projections
of `A^(2ⁿ)` to its deviation at the corresponding projections of `H(A)^(2ⁿ)`. -/
@[reassoc (attr := simp)]
theorem map_mapCubePowerIso_inv_comp_deviation (A : E) (n : ℕ) (x y : Fin n → Bool) :
    F.map (H.mapCubePowerIso A n).inv ≫ F.deviation (H.map (Pi.π _ x)) (H.map (Pi.π _ y)) =
      F.deviation (Pi.π _ x) (Pi.π _ y) := by
  rw [map_comp_deviation, mapCubePowerIso_inv_map_π, mapCubePowerIso_inv_map_π]

private theorem map_mapCubePowerIso_hom_comp_d (A : E) (n : ℕ) :
    F.map (H.mapCubePowerIso A (n + 1)).hom ≫
        ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • F.macLaneFace (H.obj A) i =
      (∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (H ⋙ F).macLaneFace A i) ≫
        F.map (H.mapCubePowerIso A n).hom := by
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, map_mapCubePowerIso_hom_comp_macLaneFace]

/-- The cubical construction of `H ⋙ F`, for a functor `H` preserving finite products, is the
cubical construction of `F` evaluated at the objects `H(A)`. -/
noncomputable def compMacLaneComplexIso :
    (H ⋙ F).macLaneComplex ≅ H ⋙ F.macLaneComplex :=
  NatIso.ofComponents
    (fun A ↦ HomologicalComplex.Hom.isoOfComponents
      (fun n ↦ F.mapIso (H.mapCubePowerIso A n)) <| by
        rintro _ n rfl
        simp only [mapIso_hom, comp_obj, macLaneComplex_obj_d]
        exact F.map_mapCubePowerIso_hom_comp_d H A n)
    fun {A B} f ↦ by
      ext n
      -- The components of the isomorphism are `F.map (H.mapCubePowerIso _ n).hom` by definition of
      -- `isoOfComponents`. As above, `HomologicalComplex.Hom.isoOfComponents_hom_f` cannot match
      -- the family `F.mapIso (H.mapCubePowerIso _ n)`, whose type agrees with the one its pattern
      -- needs only after unfolding `macLaneComplex`.
      change F.map (H.map (cubePowerMap f n)) ≫ F.map (H.mapCubePowerIso B n).hom =
        F.map (H.mapCubePowerIso A n).hom ≫ F.map (cubePowerMap (H.map f) n)
      rw [← F.map_comp, ← F.map_comp, mapCubePowerIso_hom_naturality]

@[simp]
theorem compMacLaneComplexIso_hom_app_f (A : E) (n : ℕ) :
    ((F.compMacLaneComplexIso H).hom.app A).f n = F.map (H.mapCubePowerIso A n).hom :=
  (rfl)

@[simp]
theorem compMacLaneComplexIso_inv_app_f (A : E) (n : ℕ) :
    ((F.compMacLaneComplexIso H).inv.app A).f n = F.map (H.mapCubePowerIso A n).inv :=
  (rfl)

end Composition

end CategoryTheory.Functor
