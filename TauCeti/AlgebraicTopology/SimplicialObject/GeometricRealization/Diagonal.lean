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
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Counit
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.CWComplex
import TauCeti.AlgebraicTopology.SimplicialSet.Realization.Diagonal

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
simplicial space `p ↦ |Sing (X _⦋p⦌)|` is always proper, because its degenerate simplices are the
realization of a subcomplex.

## Main definitions and results

* `CategoryTheory.SimplicialObject.singularDiagonal`: the diagonal singular complex, as a functor.
* `CategoryTheory.SimplicialObject.singularDiagonalToSing`: the simplicial map `ε₀`, which is
  natural (`CategoryTheory.SimplicialObject.singularDiagonalToSing_naturality`), and
  `CategoryTheory.SimplicialObject.singularDiagonalRealization`, its adjoint.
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
@[expose]
def singularDiagonal : SimplicialObject TopCat.{u} ⥤ SSet.{u} :=
  (SimplicialObject.whiskering _ _).obj TopCat.toSSet ⋙ diag (Type u)

variable (X : SimplicialObject TopCat.{u})

/-- The levelwise counit `|Sing (X _⦋n⦌)| ⟶ X _⦋n⦌`. -/
private def levelCounit : (X ⋙ TopCat.toSSet) ⋙ SSet.toTop ⟶ X where
  app n := sSetTopAdj.counit.app (X.obj n)
  naturality _ _ f := sSetTopAdj.counit.naturality (X.map f)

/-- The map from the realization of the diagonal singular complex of `X` to the thin realization of
`X`. It sends the point with coordinates `w` of a singular simplex `σ : Δⁿ → X _⦋n⦌` to
`[σ w, w]`. -/
def singularDiagonalRealization : |singularDiagonal.obj X| ⟶ X.geometricRealization :=
  (SSet.toTopDiagIso (X ⋙ TopCat.toSSet)).hom ≫ geometricRealization.map (levelCounit X)

@[simp]
theorem singularDiagonalRealization_toTopObjMk {n : ℕ} (σ : (singularDiagonal.obj X) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    singularDiagonalRealization X (SSet.toTopObjMk σ w) =
      geometricRealization.ι X n (TopCat.toSSetObjEquiv (X _⦋n⦌) (op ⦋n⦌) σ w, ULift.up w) := by
  refine (congrArg (geometricRealization.map (levelCounit X))
    (SSet.toTopDiagIso_hom_toTopObjMk (X ⋙ TopCat.toSSet) σ w)).trans ?_
  refine (geometricRealization.map_ι (levelCounit X) n _ _).trans ?_
  exact congrArg (fun x ↦ geometricRealization.ι X n (x, ULift.up w))
    (TopCat.sSetTopAdj_counit_app_toTopObjMk (X _⦋n⦌) σ w)

/-- The map `singularDiagonal X ⟶ Sing |X|` which sends a singular simplex `σ : Δⁿ → X _⦋n⦌` to
`t ↦ [σ t, t]`. -/
def singularDiagonalToSing :
    singularDiagonal.obj X ⟶ TopCat.toSSet.obj X.geometricRealization :=
  sSetTopAdj.homEquiv _ _ (singularDiagonalRealization X)

@[simp]
theorem toSSetObjEquiv_singularDiagonalToSing_app {n : ℕ} (σ : (singularDiagonal.obj X) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((singularDiagonalToSing X).app (op ⦋n⦌) σ) w =
      geometricRealization.ι X n (TopCat.toSSetObjEquiv (X _⦋n⦌) (op ⦋n⦌) σ w, ULift.up w) :=
  (SSet.apply_toTopObjMk (singularDiagonalRealization X) σ w).symm.trans
    (singularDiagonalRealization_toTopObjMk X σ w)

/-- The realization of `singularDiagonalToSing X`, followed by the counit `|Sing |X|| ⟶ |X|`, is
`singularDiagonalRealization X`. -/
@[reassoc]
theorem toTop_map_singularDiagonalToSing_comp_counit :
    SSet.toTop.map (singularDiagonalToSing X) ≫ sSetTopAdj.counit.app X.geometricRealization =
      singularDiagonalRealization X :=
  (sSetTopAdj.homEquiv_counit ..).symm.trans (Equiv.symm_apply_apply _ _)

/-- In the levelwise realization of a bisimplicial set, the degenerate simplices of each degree are
the realization of a subcomplex, so they have the homotopy extension property. -/
private theorem hasHomotopyExtensionProperty_degenerate_toTop (B : SimplicialObject SSet.{u})
    (n : ℕ) : HasHomotopyExtensionProperty (X := (B ⋙ SSet.toTop) _⦋n⦌)
      (SSet.degenerate ((B ⋙ SSet.toTop) ⋙ forget TopCat) n) := by
  cases n with
  | zero =>
    rw [SSet.degenerate_zero]
    exact hasHomotopyExtensionProperty_empty
  | succ n =>
    let S : (B _⦋n + 1⦌).Subcomplex := ⨆ i : Fin (n + 1), SSet.Subcomplex.range (B.σ i)
    have h : SSet.degenerate ((B ⋙ SSet.toTop) ⋙ forget TopCat) (n + 1) =
        Set.range (SSet.toTop.map S.ι) := by
      rw [SSet.degenerate_eq_iUnion_range_σ]
      ext z
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨i, z, rfl⟩
        obtain ⟨m, x, w, rfl⟩ := SSet.exists_toTopObjMk z
        have hx : (B.σ i).app _ x ∈ S.obj (op ⦋m⦌) :=
          (le_iSup (fun i : Fin (n + 1) ↦ SSet.Subcomplex.range (B.σ i)) i) _ ⟨x, rfl⟩
        exact ⟨SSet.toTopObjMk (X := S) ⟨_, hx⟩ w, (SSet.toTop_map_toTopObjMk S.ι _ w).trans
          (SSet.toTop_map_toTopObjMk (B.σ i) x w).symm⟩
      · rintro ⟨z, rfl⟩
        obtain ⟨m, ⟨x, hx⟩, w, rfl⟩ := SSet.exists_toTopObjMk z
        obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.1 ((Subfunctor.iSup_obj _ _).subset hx)
        exact ⟨i, SSet.toTopObjMk y w, (SSet.toTop_map_toTopObjMk (B.σ i) y w).trans
          (SSet.toTop_map_toTopObjMk S.ι ⟨_, hx⟩ w).symm⟩
    rw [h]
    exact SSet.hasHomotopyExtensionProperty_range_toTop_map _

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
theorem isWeakHomotopyEquivalence_singularDiagonalRealization :
    (singularDiagonalRealization X).hom.IsWeakHomotopyEquivalence := by
  have h (n : ℕ) : T2Space (((X ⋙ TopCat.toSSet) ⋙ SSet.toTop) _⦋n⦌) := SSet.t2Space_toTop _
  have hmap := geometricRealization.isWeakHomotopyEquivalence_map (φ := levelCounit X)
    (isClosedEmbedding_σ _) hσ (hasHomotopyExtensionProperty_degenerate_toTop _) hX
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
  exact isWeakHomotopyEquivalence_singularDiagonalRealization X hσ hX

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

/-- The inclusion `X _⦋0⦌ ⟶ |X|` of the `0`-simplices. -/
def zeroToRealization : X _⦋0⦌ ⟶ X.geometricRealization :=
  TopCat.ofHom ((geometricRealization.ι X 0).comp
    ⟨fun x ↦ (x, default), continuous_id.prodMk continuous_const⟩)

@[simp]
theorem zeroToRealization_apply (x : X _⦋0⦌) :
    zeroToRealization X x = geometricRealization.ι X 0 (x, default) := (rfl)

/-- The map from the singular simplicial set of the `0`-simplices of `X` to the diagonal singular
complex of `X` which sends `σ : Δⁿ → X _⦋0⦌` to the composite of `σ` with the iterated degeneracy
`X _⦋0⦌ → X _⦋n⦌`. -/
def singZeroToSingularDiagonal : TopCat.toSSet.obj (X _⦋0⦌) ⟶ singularDiagonal.obj X where
  app n := (TopCat.toSSet.map (X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op)).app n
  naturality n m f := by
    have h : X.map (SimplexCategory.const m.unop ⦋0⦌ 0).op =
        X.map (SimplexCategory.const n.unop ⦋0⦌ 0).op ≫ X.map f := by
      rw [← X.map_comp]
      exact congrArg (fun g ↦ X.map (Quiver.Hom.op g))
        (Subsingleton.elim _ (f.unop ≫ SimplexCategory.const n.unop ⦋0⦌ 0))
    refine ((TopCat.toSSet.map _).naturality f).trans ?_
    rw [h, Functor.map_comp, NatTrans.comp_app, Category.assoc]
    rfl

@[simp]
theorem toSSetObjEquiv_singZeroToSingularDiagonal_app {n : ℕ}
    (σ : (TopCat.toSSet.obj (X _⦋0⦌)) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv (X _⦋n⦌) (op ⦋n⦌) ((singZeroToSingularDiagonal X).app (op ⦋n⦌) σ) w =
      X.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (TopCat.toSSetObjEquiv _ (op ⦋n⦌) σ w) := (rfl)

/-- On the `0`-simplices of `X`, the map from the diagonal singular complex of `X` to the singular
simplicial set of `|X|` is induced by the inclusion `X _⦋0⦌ ⟶ |X|`. -/
@[reassoc]
theorem singZeroToSingularDiagonal_comp_singularDiagonalToSing :
    singZeroToSingularDiagonal X ≫ singularDiagonalToSing X =
      TopCat.toSSet.map (zeroToRealization X) := by
  ext ⟨n⟩ σ
  induction n using SimplexCategory.rec with | _ n => ?_
  refine (TopCat.toSSetObjEquiv _ (op ⦋n⦌)).injective (ContinuousMap.ext fun w ↦ ?_)
  refine (toSSetObjEquiv_singularDiagonalToSing_app X _ w).trans ?_
  refine (geometricRealization.ι_map X (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)
    (TopCat.toSSetObjEquiv (X _⦋0⦌) (op ⦋n⦌) σ w) (ULift.up w)).trans ?_
  exact congrArg (fun t ↦ geometricRealization.ι X 0
    (TopCat.toSSetObjEquiv (X _⦋0⦌) (op ⦋n⦌) σ w, t)) (Subsingleton.elim _ _)

end Zero

section Naturality

variable {X} {Y : SimplicialObject TopCat.{u}} (φ : X ⟶ Y)

/-- The map from the realization of the diagonal singular complex is natural in the simplicial
space. -/
@[reassoc]
theorem singularDiagonalRealization_naturality :
    SSet.toTop.map (singularDiagonal.map φ) ≫ singularDiagonalRealization Y =
      singularDiagonalRealization X ≫ geometricRealization.map φ := by
  refine SSet.toTop_hom_ext fun n σ w ↦ ?_
  refine (congrArg (singularDiagonalRealization Y)
    (SSet.toTop_map_toTopObjMk (singularDiagonal.map φ) σ w)).trans ?_
  refine (singularDiagonalRealization_toTopObjMk Y _ w).trans ?_
  refine Eq.trans ?_ (congrArg (geometricRealization.map φ)
    (singularDiagonalRealization_toTopObjMk X σ w)).symm
  exact (geometricRealization.map_ι φ n _ _).symm

/-- The map from the diagonal singular complex to the singular simplicial set of the realization is
natural in the simplicial space. -/
@[reassoc]
theorem singularDiagonalToSing_naturality :
    singularDiagonal.map φ ≫ singularDiagonalToSing Y =
      singularDiagonalToSing X ≫ TopCat.toSSet.map (geometricRealization.map φ) :=
  (sSetTopAdj.homEquiv_naturality_left _ _).symm.trans
    ((congrArg _ (singularDiagonalRealization_naturality φ)).trans
      (sSetTopAdj.homEquiv_naturality_right _ _))

end Naturality

section Augmentation

variable {X} {Z : TopCat.{u}} (ε : X ⟶ (Functor.const _).obj Z)

/-- The map from the diagonal singular complex of `X` to the singular simplicial set of `Z` induced
by an augmentation `ε : X ⟶ const Z`. It sends `σ : Δⁿ → X _⦋n⦌` to `ε ∘ σ`. -/
def singularDiagonalAugment : singularDiagonal.obj X ⟶ TopCat.toSSet.obj Z where
  app n := (TopCat.toSSet.map (ε.app n)).app n
  naturality n m f := by
    have h : X.map f ≫ ε.app m = ε.app n := (ε.naturality f).trans (Category.comp_id _)
    have h' : (TopCat.toSSet.map (X.map f)).app n ≫ (TopCat.toSSet.map (ε.app m)).app n =
        (TopCat.toSSet.map (ε.app n)).app n := by
      rw [← h, Functor.map_comp, NatTrans.comp_app]
    refine (Category.assoc _ _ _).trans ((congrArg _
      ((TopCat.toSSet.map (ε.app m)).naturality f)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h')

@[simp]
theorem toSSetObjEquiv_singularDiagonalAugment_app {n : ℕ} (σ : (singularDiagonal.obj X) _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    TopCat.toSSetObjEquiv _ (op ⦋n⦌) ((singularDiagonalAugment ε).app (op ⦋n⦌) σ) w =
      ε.app (op ⦋n⦌) (TopCat.toSSetObjEquiv (X _⦋n⦌) (op ⦋n⦌) σ w) := (rfl)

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
theorem singularDiagonalRealization_comp_augment :
    singularDiagonalRealization X ≫ geometricRealization.augment ε =
      SSet.toTop.map (singularDiagonalAugment ε) ≫ sSetTopAdj.counit.app Z := by
  rw [← toTop_map_singularDiagonalToSing_comp_counit, ←
    singularDiagonalToSing_comp_toSSet_map_augment, Functor.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg _ (sSetTopAdj.counit.naturality (geometricRealization.augment ε)).symm

end Augmentation

end CategoryTheory.SimplicialObject
