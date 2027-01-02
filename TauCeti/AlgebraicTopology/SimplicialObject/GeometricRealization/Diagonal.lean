/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialObject.Bisimplicial
public import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.Topology.Homotopy.Extension.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.AlgebraicTopology.SimplicialObject.GeometricRealization.WeakEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Counit
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Diagonal
import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj.Counit

/-!
# The diagonal singular model of the realization of a simplicial space

Let `X` be a simplicial space. Its **diagonal singular complex**
`CategoryTheory.SimplicialObject.singularDiagonal` is the simplicial set whose `n`-simplices are the
singular simplices `Δⁿ → X _⦋n⦌`: the diagonal of the bisimplicial set `(p, q) ↦ Sing_q (X _⦋p⦌)`.
There is a simplicial map

`ε₀ : singularDiagonal X ⟶ Sing |X|`, which sends `σ : Δⁿ → X _⦋n⦌` to `t ↦ [σ t, t]`

(`CategoryTheory.SimplicialObject.singularDiagonalToSing`). This file proves that `|ε₀|` is a weak
homotopy equivalence when `X` is proper, that is, when its levels are `T1`, its degeneracies are
closed embeddings and its sets of degenerate simplices have the homotopy extension property. So the
realization of `singularDiagonal X` is a CW complex which is a functorial model of the weak homotopy
type of `|X|`, although `|X|` itself need not be a CW complex. For the nerve of an étale groupoid
presenting an orbifold, it is the diagonal model of the classifying space of the orbifold.

The adjoint `|singularDiagonal X| ⟶ |X|` of `ε₀` is the composite of two maps. The first is the
homeomorphism between the realization of the diagonal and the realization of `p ↦ |Sing (X _⦋p⦌)|`
(`SSet.toTopDiagIso`). The second is the realization of the levelwise counits
`|Sing (X _⦋p⦌)| ⟶ X _⦋p⦌`. These are weak equivalences
(`TopCat.isWeakHomotopyEquivalence_sSetTopAdj_counit_app`), and the realization of a proper
simplicial space preserves levelwise weak equivalences
(`CategoryTheory.SimplicialObject.geometricRealization.isWeakHomotopyEquivalence_map`). The
simplicial space `p ↦ |Sing (X _⦋p⦌)|` is always proper
(`CategoryTheory.SimplicialObject.hasHomotopyExtensionProperty_degenerate_toTop`).

## Main definitions and results

* `CategoryTheory.SimplicialObject.singularDiagonal`: the diagonal singular complex, as a functor.
  Its simplices are identified with continuous maps `Δⁿ → X _⦋n⦌` by
  `CategoryTheory.SimplicialObject.singularDiagonal.objEquiv`.
* `CategoryTheory.SimplicialObject.singularDiagonalToSing`: the simplicial map `ε₀`, which is
  natural (`CategoryTheory.SimplicialObject.singularDiagonalToSing_naturality`), and
  `CategoryTheory.SimplicialObject.singularDiagonalToGeometricRealization`, its adjoint.
* `CategoryTheory.SimplicialObject.isWeakHomotopyEquivalence_toTop_map_singularDiagonalToSing`:
  `|ε₀|` is a weak homotopy equivalence for proper `X`; it is then a homotopy equivalence
  (`CategoryTheory.SimplicialObject.exists_homotopyEquiv_toTop_map_singularDiagonalToSing`).
* `CategoryTheory.SimplicialObject.singZeroToSingularDiagonal_comp_singularDiagonalToSing`: on the
  `0`-simplices, `ε₀` is induced by the inclusion `X _⦋0⦌ ⟶ |X|`.
* `CategoryTheory.SimplicialObject.singularDiagonalToSing_comp_toSSet_map_augment`: `ε₀` is
  compatible with augmentations of `X`.

## References

* G. Segal, *Categories and cohomology theories*, Topology **13** (1974), 293–312, Appendix A.
* P. G. Goerss and J. F. Jardine, *Simplicial homotopy theory*, Progress in Mathematics 174,
  Birkhäuser, 1999, Chapter IV, Section 1.
* B. van den Berg and I. Moerdijk, *Univalent completion*, Math. Ann. **371** (2018), 1337–1350,
  Section 2.3.
-/

public noncomputable section

open CategoryTheory Opposite Simplicial Topology Convexity TauCeti

universe u

namespace CategoryTheory.SimplicialObject

/-- The **diagonal singular complex** of a simplicial space `X`: the simplicial set whose
`n`-simplices are the singular `n`-simplices `Δⁿ → X _⦋n⦌`. It is the diagonal of the bisimplicial
set `(p, q) ↦ Sing_q (X _⦋p⦌)`. -/
def singularDiagonal : SimplicialObject TopCat.{u} ⥤ SSet.{u} :=
  (SimplicialObject.whiskering _ _).obj TopCat.toSSet ⋙ diag (Type u)

variable (X : SimplicialObject TopCat.{u})

/-- `TopCat.toSSetObjEquiv_naturality_apply` for a morphism of the opposite category. -/
private theorem toSSetObjEquiv_map_apply {T : TopCat.{u}} {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (s : (TopCat.toSSet.obj T).obj n) (w : StdSimplex ℝ (Fin (m.unop.len + 1))) :
    T.toSSetObjEquiv m ((TopCat.toSSet.obj T).map f s) w =
      T.toSSetObjEquiv n s (w.map f.unop) :=
  TopCat.toSSetObjEquiv_naturality_apply f.unop s w

/-- The `n`-simplices of the diagonal singular complex of `X` are the continuous maps
`Δⁿ → X _⦋n⦌`. -/
def singularDiagonal.objEquiv (n : SimplexCategoryᵒᵖ) :
    (singularDiagonal.obj X).obj n ≃ C(StdSimplex ℝ (Fin (n.unop.len + 1)), X.obj n) :=
  TopCat.toSSetObjEquiv (X.obj n) n

/-- A simplicial operator acts on a simplex `σ : Δⁿ → X _⦋n⦌` of the diagonal singular complex in
both directions at once: on the coordinates and on the values of `σ`. -/
@[simp]
theorem singularDiagonal.objEquiv_map_apply {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (σ : (singularDiagonal.obj X).obj n) (w : StdSimplex ℝ (Fin (m.unop.len + 1))) :
    objEquiv X m ((singularDiagonal.obj X).map f σ) w =
      X.map f (objEquiv X n σ (w.map f.unop)) :=
  -- the simplicial operators of `diag` are defined as composites of those in the two directions
  (rfl)

/-- A morphism of simplicial spaces acts on the simplices of the diagonal singular complex by
composition. -/
@[simp]
theorem singularDiagonal.objEquiv_map_app_apply {X Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y)
    (n : SimplexCategoryᵒᵖ) (σ : (singularDiagonal.obj X).obj n)
    (w : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    objEquiv Y n ((singularDiagonal.map φ).app n σ) w = φ.app n (objEquiv X n σ w) :=
  (rfl)

/-- The map from the realization of the diagonal singular complex of `X` to the thin realization of
`X`. It sends the point with coordinates `w` of a singular simplex `σ : Δⁿ → X _⦋n⦌` to
`[σ w, w]`. -/
def singularDiagonalToGeometricRealization : |singularDiagonal.obj X| ⟶ X.geometricRealization :=
  (SSet.toTopDiagIso (X ⋙ TopCat.toSSet)).hom ≫
    geometricRealization.map (Functor.whiskerLeft X sSetTopAdj.counit)

@[simp]
theorem singularDiagonalToGeometricRealization_toTopObjMk {n : ℕ}
    (σ : (singularDiagonal.obj X) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    singularDiagonalToGeometricRealization X (SSet.toTopObjMk σ w) =
      geometricRealization.ι X n (singularDiagonal.objEquiv X (op ⦋n⦌) σ w, ULift.up w) := by
  refine (congrArg (geometricRealization.map (Functor.whiskerLeft X sSetTopAdj.counit))
    (SSet.toTopDiagIso_hom_toTopObjMk (X ⋙ TopCat.toSSet) σ w)).trans ?_
  refine (geometricRealization.map_ι (Functor.whiskerLeft X sSetTopAdj.counit) n _ _).trans ?_
  exact congrArg (fun x ↦ geometricRealization.ι X n (x, ULift.up w))
    (TopCat.sSetTopAdj_counit_app_toTopObjMk (X _⦋n⦌) σ w)

/-- The map `singularDiagonal X ⟶ Sing |X|` which sends a singular simplex `σ : Δⁿ → X _⦋n⦌` to
`t ↦ [σ t, t]`. -/
def singularDiagonalToSing :
    singularDiagonal.obj X ⟶ TopCat.toSSet.obj X.geometricRealization :=
  sSetTopAdj.homEquiv _ _ (singularDiagonalToGeometricRealization X)

@[simp]
theorem toSSetObjEquiv_singularDiagonalToSing_app {n : ℕ} (σ : (singularDiagonal.obj X) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((singularDiagonalToSing X).app (op ⦋n⦌) σ) w =
      geometricRealization.ι X n (singularDiagonal.objEquiv X (op ⦋n⦌) σ w, ULift.up w) :=
  (SSet.apply_toTopObjMk (singularDiagonalToGeometricRealization X) σ w).symm.trans
    (singularDiagonalToGeometricRealization_toTopObjMk X σ w)

/-- The realization of `singularDiagonalToSing X`, followed by the counit `|Sing |X|| ⟶ |X|`, is
`singularDiagonalToGeometricRealization X`. -/
@[reassoc]
theorem toTop_map_singularDiagonalToSing_comp_counit :
    SSet.toTop.map (singularDiagonalToSing X) ≫ sSetTopAdj.counit.app X.geometricRealization =
      singularDiagonalToGeometricRealization X :=
  (sSetTopAdj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

section WeakEquivalence

variable [∀ n : ℕ, T1Space (X _⦋n⦌)]
  (hσ : ∀ {n : ℕ} (j : Fin (n + 1)), IsClosedEmbedding (X.σ j))
  (hX : ∀ n : ℕ, HasHomotopyExtensionProperty (X := X _⦋n⦌)
    (SSet.degenerate (X ⋙ forget TopCat) n))

include hσ hX

/-- **The diagonal singular model.** Let `X` be a proper simplicial space: its levels are `T1`, its
degeneracies are closed embeddings, and in every degree the degenerate simplices have the homotopy
extension property. Then the map from the realization of the diagonal singular complex of `X` to
the thin realization `|X|` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_singularDiagonalToGeometricRealization :
    (singularDiagonalToGeometricRealization X).hom.IsWeakHomotopyEquivalence := by
  have h (n : ℕ) : T2Space ((X ⋙ TopCat.toSSet ⋙ SSet.toTop) _⦋n⦌) := SSet.t2Space_toTop _
  have hmap := geometricRealization.isWeakHomotopyEquivalence_map
    (X := X ⋙ TopCat.toSSet ⋙ SSet.toTop) (Y := X) (φ := Functor.whiskerLeft X sSetTopAdj.counit)
    (isClosedEmbedding_σ _) hσ
    (hasHomotopyExtensionProperty_degenerate_toTop (X ⋙ TopCat.toSSet)) hX
    fun n ↦ TopCat.isWeakHomotopyEquivalence_sSetTopAdj_counit_app (X _⦋n⦌)
  exact hmap.comp (TopCat.homeoOfIso
    (SSet.toTopDiagIso (X ⋙ TopCat.toSSet))).isWeakHomotopyEquivalence

/-- For a proper simplicial space `X`, the realization of the simplicial map from the diagonal
singular complex of `X` to the singular simplicial set of `|X|` is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_toTop_map_singularDiagonalToSing :
    (SSet.toTop.map (singularDiagonalToSing X)).hom.IsWeakHomotopyEquivalence := by
  refine (TopCat.isWeakHomotopyEquivalence_sSetTopAdj_counit_app
    X.geometricRealization).of_postcomp ?_
  rw [← TopCat.hom_comp, toTop_map_singularDiagonalToSing_comp_counit]
  exact isWeakHomotopyEquivalence_singularDiagonalToGeometricRealization X hσ hX

/-- For a proper simplicial space `X`, the realization of the simplicial map from the diagonal
singular complex of `X` to the singular simplicial set of `|X|` is a homotopy equivalence. -/
theorem exists_homotopyEquiv_toTop_map_singularDiagonalToSing :
    ∃ e : ContinuousMap.HomotopyEquiv |singularDiagonal.obj X|
        |TopCat.toSSet.obj X.geometricRealization|,
      e.toFun = (SSet.toTop.map (singularDiagonalToSing X)).hom :=
  have := SSet.cwType_toTop (singularDiagonal.obj X)
  have := SSet.cwType_toTop (TopCat.toSSet.obj X.geometricRealization)
  have h := isWeakHomotopyEquivalence_toTop_map_singularDiagonalToSing X hσ hX
  ⟨h.homotopyEquiv, h.homotopyEquiv_toFun⟩

end WeakEquivalence

section Zero

/-- The map from the singular simplicial set of the `0`-simplices of `X` to the diagonal singular
complex of `X` which sends `σ : Δⁿ → X _⦋0⦌` to the composite of `σ` with the iterated degeneracy
`X _⦋0⦌ → X _⦋n⦌`. -/
def singZeroToSingularDiagonal : TopCat.toSSet.obj (X _⦋0⦌) ⟶ singularDiagonal.obj X where
  app n := ↾fun σ ↦ (singularDiagonal.objEquiv X n).symm
    ((X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op).hom.comp (TopCat.toSSetObjEquiv _ n σ))
  naturality n m f := by
    ext σ
    refine (singularDiagonal.objEquiv X m).injective (ContinuousMap.ext fun w ↦ ?_)
    have h : X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op =
        X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ X.map f := by
      rw [← X.map_comp]
      exact congrArg (fun g ↦ X.map (Quiver.Hom.op g))
        (Subsingleton.elim _ (f.unop ≫ SimplexCategory.const n.unop ⦋0⦌ 0))
    simp [h, toSSetObjEquiv_map_apply]

@[simp]
theorem singularDiagonal.objEquiv_singZeroToSingularDiagonal_app (n : SimplexCategoryᵒᵖ)
    (σ : (TopCat.toSSet.obj (X _⦋0⦌)).obj n) (w : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    objEquiv X n ((singZeroToSingularDiagonal X).app n σ) w =
      X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (TopCat.toSSetObjEquiv _ n σ w) := by
  simp [singZeroToSingularDiagonal]

/-- On the `0`-simplices of `X`, the map from the diagonal singular complex of `X` to the singular
simplicial set of `|X|` is induced by the inclusion `X _⦋0⦌ ⟶ |X|`. -/
@[reassoc]
theorem singZeroToSingularDiagonal_comp_singularDiagonalToSing :
    singZeroToSingularDiagonal X ≫ singularDiagonalToSing X =
      TopCat.toSSet.map (geometricRealization.zeroToRealization X) := by
  ext ⟨n⟩ σ
  induction n using SimplexCategory.rec with | _ n => ?_
  refine (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).injective (ContinuousMap.ext fun w ↦ ?_)
  have h : SimplexCategory.toTop.{u}.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) (ULift.up w) = default :=
    Subsingleton.elim _ _
  rw [TypeCat.Fun.toFun_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
    toSSetObjEquiv_singularDiagonalToSing_app,
    singularDiagonal.objEquiv_singZeroToSingularDiagonal_app, TypeCat.Fun.toFun_apply,
    TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app, ContinuousMap.comp_apply]
  refine (geometricRealization.ι_map X (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) _ (ULift.up w)).trans ?_
  rw [h]
  exact (geometricRealization.zeroToRealization_apply X _).symm

end Zero

section Naturality

variable {X} {Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y)

/-- The map from the realization of the diagonal singular complex is natural in the simplicial
space. -/
@[reassoc]
theorem singularDiagonalToGeometricRealization_naturality :
    SSet.toTop.map (singularDiagonal.map φ) ≫ singularDiagonalToGeometricRealization Y =
      singularDiagonalToGeometricRealization X ≫ geometricRealization.map φ := by
  refine SSet.toTop_hom_ext fun n σ w ↦ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, SSet.toTop_map_toTopObjMk,
    singularDiagonalToGeometricRealization_toTopObjMk,
    singularDiagonalToGeometricRealization_toTopObjMk, singularDiagonal.objEquiv_map_app_apply]
  exact (geometricRealization.map_ι φ n _ _).symm

/-- The map from the diagonal singular complex to the singular simplicial set of the realization is
natural in the simplicial space. -/
@[reassoc]
theorem singularDiagonalToSing_naturality :
    singularDiagonal.map φ ≫ singularDiagonalToSing Y =
      singularDiagonalToSing X ≫ TopCat.toSSet.map (geometricRealization.map φ) :=
  (sSetTopAdj.homEquiv_naturality_left _ _).symm.trans
    ((congrArg _ (singularDiagonalToGeometricRealization_naturality φ)).trans
      (sSetTopAdj.homEquiv_naturality_right _ _))

end Naturality

section Augmentation

variable {X} {Z : TopCat.{u}} (ε : X ⟶ (Functor.const _).obj Z)

/-- The map from the diagonal singular complex of `X` to the singular simplicial set of `Z` induced
by an augmentation `ε : X ⟶ const Z`. It sends `σ : Δⁿ → X _⦋n⦌` to `ε ∘ σ`. -/
def singularDiagonalAugment : singularDiagonal.obj X ⟶ TopCat.toSSet.obj Z where
  app n := ↾fun σ ↦ (TopCat.toSSetObjEquiv Z n).symm
    ((ε.app n).hom.comp (singularDiagonal.objEquiv X n σ))
  naturality n m f := by
    ext σ
    refine (TopCat.toSSetObjEquiv Z m).injective (ContinuousMap.ext fun w ↦ ?_)
    simp [NatTrans.naturality_apply, toSSetObjEquiv_map_apply]

@[simp]
theorem toSSetObjEquiv_singularDiagonalAugment_app (n : SimplexCategoryᵒᵖ)
    (σ : (singularDiagonal.obj X).obj n) (w : StdSimplex ℝ (Fin (n.unop.len + 1))) :
    TopCat.toSSetObjEquiv _ n ((singularDiagonalAugment ε).app n σ) w =
      ε.app n (singularDiagonal.objEquiv X n σ w) := by
  simp [singularDiagonalAugment]

/-- The map of diagonal singular complexes induced by an augmentation factors through the singular
simplicial set of `|X|`. -/
@[reassoc]
theorem singularDiagonalToSing_comp_toSSet_map_augment :
    singularDiagonalToSing X ≫ TopCat.toSSet.map (geometricRealization.augment ε) =
      singularDiagonalAugment ε := by
  ext ⟨n⟩ σ
  induction n using SimplexCategory.rec with | _ n => ?_
  refine (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).injective (ContinuousMap.ext fun w ↦ ?_)
  exact (congrArg (geometricRealization.augment ε)
    (toSSetObjEquiv_singularDiagonalToSing_app X σ w)).trans
      (geometricRealization.augment_ι ε n _ _)

/-- The map `|singularDiagonal X| ⟶ |X|`, followed by the map induced by an augmentation
`ε : X ⟶ const Z`, is the realization of `singularDiagonalAugment ε` followed by the counit
`|Sing Z| ⟶ Z`. -/
@[reassoc]
theorem singularDiagonalToGeometricRealization_comp_augment :
    singularDiagonalToGeometricRealization X ≫ geometricRealization.augment ε =
      SSet.toTop.map (singularDiagonalAugment ε) ≫ sSetTopAdj.counit.app Z := by
  rw [← toTop_map_singularDiagonalToSing_comp_counit, ←
    singularDiagonalToSing_comp_toSSet_map_augment, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg _ (sSetTopAdj.counit.naturality (geometricRealization.augment ε)).symm

end Augmentation

end CategoryTheory.SimplicialObject
