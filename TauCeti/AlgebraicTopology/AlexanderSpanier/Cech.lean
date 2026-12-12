/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicTopology.AlexanderSpanier.Basic
public import TauCeti.Topology.Sheaves.Cech.Colimit
public import TauCeti.Topology.Sheaves.Cech.ConstantSection

/-!
# From Alexander–Spanier cohomology to Čech cohomology

Let `X` be a paracompact normal space, for instance a compact Hausdorff space, and `A` a module
over a ring `R`. This file constructs the comparison map

`H^n(X; A) ⟶ H^n_Č(X; A_X)`

from the Alexander–Spanier cohomology of `X` (`TauCeti.AlexanderSpanier.cohomology`) to the Čech
cohomology of the constant sheaf `A_X` (`TauCeti.Topology.cechCohomology`), the colimit over the
point-neighbourhood covers `W` of `X` of the cohomology of the Čech complexes `Č(W; A_X)`
(`TauCeti.AlexanderSpanier.cohomologyToCech`).

**Coordinates.** A point-neighbourhood cover `W` assigns to each point `x` an open neighbourhood
`W x`, so it is indexed by the points of `X`, and an ordered `(n + 1)`-tuple of its indices is an
`(n + 1)`-tuple of points. A function `φ` on `(n + 1)`-tuples of points, the raw form of an
Alexander–Spanier cochain, is therefore also a coordinate function of a Čech cochain of `A_X` for
`W`: its factor at a tuple `a` is the constant section `φ a` over `W (a 0) ∩ ⋯ ∩ W (a n)`
(`TauCeti.Topology.cechConstantCochain`). Both differentials are the alternating sum over the faces
of a tuple, so this assignment commutes with the differentials, and refining `W` inside each
member does not change the coordinates (`TauCeti.Topology.cechComplexMap_f_cechConstantCochain`).

**Locally zero functions die.** If `φ` vanishes on all tuples of points of a neighbourhood `N x`
of each point `x`, there is a point-neighbourhood cover `V` with `V x ⊆ W x` such that every tuple
of points whose members of `V` have a common point lies in a single `N z`. So the coordinate
cochain of `φ` on `V` vanishes
(`TauCeti.AlexanderSpanier.exists_cechConstantCochain_eq_zero_of_isLocallyZero`). This is the
shrinking argument for locally finite covers of a normal space
(`TauCeti.Topology.PointOpenCover.exists_refinement_mem_of_mem_of_mem`), applied to a locally
finite refinement of the cover by the interiors of the `N x`, which paracompactness provides.

**The map.** Let `φ` represent an Alexander–Spanier cocycle, so that its coboundary is locally
zero. On a suitable point-neighbourhood cover `W` the coordinate cochain of its coboundary vanishes,
so the coordinate cochain of `φ` is a Čech cocycle of `W`
(`TauCeti.AlexanderSpanier.exists_d_cechConstantCochain_eq_zero`). Its class in `H^n_Č(X; A_X)` does
not depend on `W`, since two covers have a common refinement inside each member, and it vanishes
when `φ` is the coboundary of a function up to a locally zero function, since the coordinate
cochain of a locally zero function dies on some cover. This defines the comparison map on
Alexander–Spanier cohomology, characterized by
`TauCeti.AlexanderSpanier.cohomologyToCech_homologyπ`: the class of `φ` goes to the Čech class of
the coordinate cochain of `φ` on any cover on which it is a cocycle.

In degree `0` the map is injective (`TauCeti.AlexanderSpanier.injective_cohomologyToCech_zero`): a
degree `0` class is a function on points, and if its coordinate cochain on some cover is a Čech
coboundary, hence zero, then so is its value at every point `x`, its coordinate over the nonempty
member `V x`.

Spanier proves that this map is an isomorphism on paracompact Hausdorff spaces, which is how the
compact-pair theorems proved for Alexander–Spanier cohomology, such as continuity and the cup-length
estimates, transfer to Čech cohomology. That comparison theorem is not proved here.

## Main definitions

* `TauCeti.AlexanderSpanier.cohomologyToCech A n`: the comparison map from the degree `n`
  Alexander–Spanier cohomology of `X` with coefficients in `A` to the degree `n` Čech cohomology of
  the constant sheaf `A_X`.

## Main results

* `TauCeti.AlexanderSpanier.exists_cechConstantCochain_eq_zero_of_isLocallyZero`: on a paracompact
  normal space, the coordinate cochain of a locally zero function vanishes on a point-neighbourhood
  cover inside any given one.
* `TauCeti.AlexanderSpanier.exists_d_cechConstantCochain_eq_zero`: the coordinate cochain of an
  Alexander–Spanier cocycle is a Čech cocycle on a point-neighbourhood cover inside any given one.
* `TauCeti.AlexanderSpanier.cohomologyToCech_homologyπ`: the comparison map sends the class of an
  Alexander–Spanier cocycle `φ` to the Čech class of its coordinate cochain on any
  point-neighbourhood cover on which that cochain is a cocycle.
* `TauCeti.AlexanderSpanier.injective_cohomologyToCech_zero`: the comparison map is injective in
  degree `0`.

## References

* E. H. Spanier, *Algebraic Topology*, McGraw–Hill, 1966, Chapter 6, Sections 6.4 and 6.8
  (Alexander–Spanier cochains as functions on tuples of points, and their comparison with Čech
  cochains of covers).
* G. E. Bredon, *Sheaf Theory*, second edition, Graduate Texts in Mathematics 170, Springer, 1997,
  Chapter III, Section 2 (Alexander–Spanier cohomology as the cohomology of the constant sheaf).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology
open TauCeti.CategoryTheory (cechComplexMap cechCohomologyι)
open TauCeti.Topology (PointOpenCover cechConstantCochain)

universe u

namespace TauCeti.AlexanderSpanier

variable {X : TopCat.{u}} {R : Type u} [Ring R] (A : ModuleCat.{u} R)

/-! ### Locally zero functions on point-neighbourhood covers -/

/-- **The coordinate cochain of a locally zero function dies on a smaller cover.** Let `X` be a
paracompact normal space and `φ` a locally zero function on `(n + 1)`-tuples of points of `X`.
Then inside every point-neighbourhood cover `U` there is a point-neighbourhood cover `V`,
`V x ⊆ U x`, on which the Čech cochain of the constant sheaf `A_X` with coordinates `φ` is zero. -/
theorem exists_cechConstantCochain_eq_zero_of_isLocallyZero [ParacompactSpace X] [NormalSpace X]
    {n : ℕ} {φ : (Fin (n + 1) → X) → A} (hφ : IsLocallyZero φ) (U : PointOpenCover X) :
    ∃ V : PointOpenCover X, (∀ x, V.opens x ≤ U.opens x) ∧
      cechConstantCochain V.opens A n φ = 0 := by
  -- `φ` vanishes on the tuples of points of a neighbourhood `N x` of each point `x`
  choose N hN hφN using isLocallyZero_iff.1 hφ
  -- shrink the interiors of the `N x` to a locally finite open cover `v`
  obtain ⟨v, hvo, hvX, hvf, hvN⟩ := precise_refinement (fun x ↦ interior (N x))
    (fun _ ↦ isOpen_interior)
    (Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hN x)⟩)
  -- a cover `V` inside `U` whose overlapping members have their points in a common `v (r z)`
  obtain ⟨V, r, hVU, hVV⟩ := PointOpenCover.exists_refinement_mem_of_mem_of_mem
    (fun x ↦ (⟨v x, hvo x⟩ : Opens X)) (.of_sets hvo hvX) hvf (N := fun x ↦ (U.opens x : Set X))
    fun x ↦ (U.opens x).isOpen.mem_nhds (U.mem_opens x)
  refine ⟨V, fun x ↦ (hVU x).2, (TauCeti.Topology.cechConstantCochain_eq_zero_iff _ _).2
    fun a ⟨y, hy⟩ ↦ hφN (r (a 0)) a fun j ↦ ?_⟩
  -- a common point `y` of the members `V (a j)` puts every `a j` into `v (r (a 0)) ⊆ N (r (a 0))`
  have hya (j : Fin (n + 1)) : y ∈ V.opens (a j) := leOfHom (Pi.π (fun j ↦ V.opens (a j)) j) hy
  exact interior_subset (hvN _ (hVV (a j) y (a 0) (hya j) (hya 0)))

/-- **Alexander–Spanier cocycles give Čech cocycles.** Let `X` be a paracompact normal space and
`φ` a function on `(n + 1)`-tuples of points of `X` whose Alexander–Spanier class is a cocycle.
Then inside every point-neighbourhood cover `U` there is a point-neighbourhood cover `V`,
`V x ⊆ U x`, on which the Čech cochain of the constant sheaf `A_X` with coordinates `φ` is a
cocycle. -/
theorem exists_d_cechConstantCochain_eq_zero [ParacompactSpace X] [NormalSpace X] {n : ℕ}
    {φ : (Fin (n + 1) → X) → A}
    (hφ : ((cochainComplex R X A).d n (n + 1)).hom (cochainClass R X A n φ) = 0)
    (U : PointOpenCover X) :
    ∃ V : PointOpenCover X, (∀ x, V.opens x ≤ U.opens x) ∧
      (((cechComplexFunctor V.opens).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d n
          (n + 1)).hom (cechConstantCochain V.opens A n φ) = 0 := by
  -- the coboundary of `φ` is locally zero, and both differentials are the alternating face sum
  have hδ := hφ
  rw [cochainComplex_d_cochainClass, cochainClass_eq_zero_iff] at hδ
  obtain ⟨V, hVU, hV⟩ := exists_cechConstantCochain_eq_zero_of_isLocallyZero A hδ U
  exact ⟨V, hVU, (TauCeti.Topology.cechComplexFunctor_obj_d_cechConstantCochain _ _ _).trans hV⟩

/-! ### Čech classes of coordinate cochains -/

/-- The functions on `(n + 1)`-tuples of points whose coordinate cochain on the point cover `W` is
a Čech cocycle of the constant sheaf. -/
private def cechCocycleFunctions (W : PointOpenCover X) (n : ℕ) :
    Submodule R ((Fin (n + 1) → X) → A) where
  carrier := {φ | (((cechComplexFunctor W.opens).obj
    ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d n
      (n + 1)).hom (cechConstantCochain W.opens A n φ) = 0}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq] at hφ hψ ⊢
    rw [map_add, map_add, hφ, hψ, add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, map_zero]
  smul_mem' r φ hφ := by
    rw [Set.mem_ofPred_eq] at hφ ⊢
    rw [map_smul, map_smul, hφ, smul_zero]

/-- Membership in `cechCocycleFunctions`, unfolded. -/
private lemma mem_cechCocycleFunctions_iff {W : PointOpenCover X} {n : ℕ}
    {φ : (Fin (n + 1) → X) → A} :
    φ ∈ cechCocycleFunctions A W n ↔ (((cechComplexFunctor W.opens).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d n
        (n + 1)).hom (cechConstantCochain W.opens A n φ) = 0 :=
  Iff.rfl

/-- The coordinate cochain of a function in `cechCocycleFunctions` is a Čech cocycle. -/
private lemma d_cechConstantCochain_of_mem {W : PointOpenCover X} {n : ℕ}
    (φ : cechCocycleFunctions A W n) :
    ((((cechComplexFunctor W.opens).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d n
        (n + 1)).hom ((cechConstantCochain W.opens A n ∘ₗ Submodule.subtype _) φ)) = 0 :=
  φ.property

/-- The class in the Čech cohomology of the point cover `W` of the coordinate cocycle of a
function. -/
private def coverClass (W : PointOpenCover X) (n : ℕ) :
    cechCocycleFunctions A W n →ₗ[R] ((cechComplexFunctor W.opens).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).homology n :=
  ((cechComplexFunctor W.opens).obj
    ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
      ).moduleCatHomologyClass (m := n + 1) (by simp)
        (cechConstantCochain W.opens A n ∘ₗ Submodule.subtype _) (d_cechConstantCochain_of_mem A)

/-- The class on the cover of a coordinate cocycle, as a class of the Čech complex. -/
private lemma coverClass_apply (W : PointOpenCover X) {n : ℕ} (φ : cechCocycleFunctions A W n) :
    coverClass A W n φ =
      ((cechComplexFunctor W.opens).obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
          ).moduleCatHomologyClass (m := n + 1) (by simp)
            (cechConstantCochain W.opens A n ∘ₗ Submodule.subtype _)
            (d_cechConstantCochain_of_mem A) φ :=
  (rfl)

/-- The class in the Čech cohomology of `X` of the coordinate cocycle of a function on the point
cover `W`. -/
private def cechClass (W : PointOpenCover X) (n : ℕ) :
    cechCocycleFunctions A W n →ₗ[R] (TauCeti.Topology.cechCohomology X (ModuleCat.{u} R) n).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj :=
  ((cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n W).app
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).hom ∘ₗ
    coverClass A W n

/-- The Čech class of a coordinate cocycle is the image of its class on the cover. -/
private lemma cechClass_apply (W : PointOpenCover X) {n : ℕ} (φ : cechCocycleFunctions A W n) :
    cechClass A W n φ =
      ((cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n W).app
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).hom
        (coverClass A W n φ) :=
  (rfl)

/-- The refinement of a point cover `W` by a point cover `V` with `V x ⊆ W x`, with the identity
as the map of indices. -/
private def refinementOfLE {V W : PointOpenCover X} (hVW : ∀ x, V.opens x ≤ W.opens x) :
    V.toFormalCoproduct ⟶ W.toFormalCoproduct :=
  ⟨id, fun x ↦ homOfLE (hVW x)⟩

/-- Passing to a point cover `V` with `V x ⊆ W x` does not change coordinate cochains. -/
private lemma cechComplexMap_refinementOfLE_cechConstantCochain {V W : PointOpenCover X}
    (hVW : ∀ x, V.opens x ≤ W.opens x) {n : ℕ} (φ : (Fin (n + 1) → X) → A) :
    ((cechComplexMap ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
        (refinementOfLE hVW)).f n).hom (cechConstantCochain W.opens A n φ) =
      cechConstantCochain V.opens A n φ :=
  TauCeti.Topology.cechComplexMap_f_cechConstantCochain _ _ _ φ

/-- A coordinate cocycle on `W` is a coordinate cocycle on every `V` with `V x ⊆ W x`. -/
private lemma cechCocycleFunctions_mono {V W : PointOpenCover X}
    (hVW : ∀ x, V.opens x ≤ W.opens x) (n : ℕ) :
    cechCocycleFunctions A W n ≤ cechCocycleFunctions A V n := fun φ hφ ↦ by
  rw [mem_cechCocycleFunctions_iff] at hφ ⊢
  rw [← cechComplexMap_refinementOfLE_cechConstantCochain A hVW,
    HomologicalComplex.Hom.comm_apply, hφ, map_zero]

/-- The refinement map from `W` to a point cover `V` with `V x ⊆ W x` carries the class of a
coordinate cocycle on `W` to its class on `V`. -/
private lemma homologyMap_coverClass {V W : PointOpenCover X} (hVW : ∀ x, V.opens x ≤ W.opens x)
    {n : ℕ} (φ : cechCocycleFunctions A W n) :
    HomologicalComplex.homologyMap
        (cechComplexMap ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
          (refinementOfLE hVW)) n (coverClass A W n φ) =
      coverClass A V n (Submodule.inclusion (cechCocycleFunctions_mono A hVW n) φ) :=
  HomologicalComplex.homologyMap_moduleCatHomologyClass _ _ (d_cechConstantCochain_of_mem A) _ _
    (d_cechConstantCochain_of_mem A) _
    (fun z ↦ cechComplexMap_refinementOfLE_cechConstantCochain A hVW z.val) φ

/-- The Čech class of a coordinate cocycle does not change on passing to a point cover `V` with
`V x ⊆ W x`. -/
private lemma cechClass_of_le {V W : PointOpenCover X} (hVW : ∀ x, V.opens x ≤ W.opens x) {n : ℕ}
    (φ : cechCocycleFunctions A W n) :
    cechClass A V n (Submodule.inclusion (cechCocycleFunctions_mono A hVW n) φ) =
      cechClass A W n φ := by
  -- the structure maps of the colimit are compatible with the refinement map
  have hι := TauCeti.CategoryTheory.homologyMap_cechComplexMap_comp_cechCohomologyι_app
    PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n ⟨refinementOfLE hVW⟩ (refinementOfLE hVW)
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
  exact (congrArg _ (homologyMap_coverClass A hVW φ)).symm.trans congr(($hι).hom _)

/-- Two point covers on which a function is a coordinate cocycle give it the same Čech class: both
agree with its class on the pointwise intersection of the covers. -/
private lemma cechClass_eq_cechClass {n : ℕ} {φ : (Fin (n + 1) → X) → A} {V W : PointOpenCover X}
    (hV : φ ∈ cechCocycleFunctions A V n) (hW : φ ∈ cechCocycleFunctions A W n) :
    cechClass A V n ⟨φ, hV⟩ = cechClass A W n ⟨φ, hW⟩ :=
  (cechClass_of_le A (V := V.inter W) (fun x ↦ (V.inter_opens W x).le.trans inf_le_left)
    ⟨φ, hV⟩).symm.trans
    (cechClass_of_le A (V := V.inter W) (fun x ↦ (V.inter_opens W x).le.trans inf_le_right)
      ⟨φ, hW⟩)

/-! ### The comparison map -/

/-- The functions on `(n + 1)`-tuples of points whose Alexander–Spanier class is a cocycle. -/
private def cocycleFunctions (n : ℕ) : Submodule R ((Fin (n + 1) → X) → A) where
  carrier := {φ | ((cochainComplex R X A).d n (n + 1)).hom (cochainClass R X A n φ) = 0}
  add_mem' {φ ψ} hφ hψ := by
    rw [Set.mem_ofPred_eq] at hφ hψ ⊢
    rw [map_add, map_add, hφ, hψ, add_zero]
  zero_mem' := by rw [Set.mem_ofPred_eq, map_zero, map_zero]
  smul_mem' r φ hφ := by
    rw [Set.mem_ofPred_eq] at hφ ⊢
    rw [map_smul, map_smul, hφ, smul_zero]

/-- The Alexander–Spanier class of a cocycle function is a cocycle. -/
private lemma d_cochainClass_of_mem {n : ℕ} (φ : cocycleFunctions A (X := X) n) :
    ((cochainComplex R X A).d n (n + 1)).hom ((cochainClass R X A n ∘ₗ Submodule.subtype _) φ) =
      0 :=
  φ.property

/-- The Alexander–Spanier cohomology class of a cocycle function. -/
private def cocycleClass (n : ℕ) : cocycleFunctions A (X := X) n →ₗ[R] cohomology R X A n :=
  (cochainComplex R X A).moduleCatHomologyClass (m := n + 1) (by simp)
    (cochainClass R X A n ∘ₗ Submodule.subtype _) (d_cochainClass_of_mem A)

/-- The Alexander–Spanier class of a cocycle function, as a class of the cochain complex. -/
private lemma cocycleClass_apply {n : ℕ} (φ : cocycleFunctions A (X := X) n) :
    cocycleClass A n φ =
      (cochainComplex R X A).moduleCatHomologyClass (m := n + 1) (by simp)
        (cochainClass R X A n ∘ₗ Submodule.subtype _) (d_cochainClass_of_mem A) φ :=
  (rfl)

/-- Every Alexander–Spanier cohomology class is the class of a cocycle function. -/
private lemma cocycleClass_surjective (n : ℕ) : Function.Surjective (cocycleClass A (X := X) n) :=
  HomologicalComplex.moduleCatHomologyClass_surjective _ _ _ _ fun x hx ↦ by
    obtain ⟨φ, rfl⟩ := cochainClass_surjective n x
    exact ⟨⟨φ, hx⟩, rfl⟩

variable [ParacompactSpace X] [NormalSpace X]

/-- A point cover on which a cocycle function is a coordinate cocycle. -/
private def cocycleCover {n : ℕ} (φ : cocycleFunctions A (X := X) n) : PointOpenCover X :=
  (exists_d_cechConstantCochain_eq_zero A φ.property default).choose

/-- A cocycle function is a coordinate cocycle on its cover `cocycleCover`. -/
private lemma mem_cechCocycleFunctions_cocycleCover {n : ℕ} (φ : cocycleFunctions A (X := X) n) :
    φ.val ∈ cechCocycleFunctions A (cocycleCover A φ) n :=
  (exists_d_cechConstantCochain_eq_zero A φ.property default).choose_spec.2

/-- The Čech class of a cocycle function, on the point cover `cocycleCover`. -/
private def toCechFun {n : ℕ} (φ : cocycleFunctions A (X := X) n) :
    (TauCeti.Topology.cechCohomology X (ModuleCat.{u} R) n).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj :=
  cechClass A (cocycleCover A φ) n ⟨φ, mem_cechCocycleFunctions_cocycleCover A φ⟩

/-- The Čech class of a cocycle function may be computed on any point cover on which it is a
coordinate cocycle. -/
private lemma toCechFun_eq {n : ℕ} (φ : cocycleFunctions A (X := X) n) {W : PointOpenCover X}
    (hW : φ.val ∈ cechCocycleFunctions A W n) : toCechFun A φ = cechClass A W n ⟨φ, hW⟩ :=
  cechClass_eq_cechClass A _ hW

/-- The Čech class of cocycle functions, as a linear map. -/
private def toCechAux (n : ℕ) : cocycleFunctions A (X := X) n →ₗ[R]
    (TauCeti.Topology.cechCohomology X (ModuleCat.{u} R) n).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj where
  toFun := toCechFun A
  map_add' φ ψ := by
    -- compute all three classes on the intersection of the covers of `φ` and `ψ`
    let W := (cocycleCover A φ).inter (cocycleCover A ψ)
    have hφ : φ.val ∈ cechCocycleFunctions A W n := cechCocycleFunctions_mono A
      (fun x ↦ (PointOpenCover.inter_opens _ _ x).le.trans inf_le_left) n
      (mem_cechCocycleFunctions_cocycleCover A φ)
    have hψ : ψ.val ∈ cechCocycleFunctions A W n := cechCocycleFunctions_mono A
      (fun x ↦ (PointOpenCover.inter_opens _ _ x).le.trans inf_le_right) n
      (mem_cechCocycleFunctions_cocycleCover A ψ)
    rw [toCechFun_eq A _ (add_mem hφ hψ), toCechFun_eq A _ hφ, toCechFun_eq A _ hψ, ← map_add]
    rfl
  map_smul' r φ := by
    have hφ := mem_cechCocycleFunctions_cocycleCover A φ
    rw [toCechFun_eq A _ (Submodule.smul_mem _ r hφ), toCechFun_eq A _ hφ, RingHom.id_apply,
      ← map_smul]
    rfl

/-- The Čech class of a cocycle function whose Alexander–Spanier class vanishes is zero: the
function is a coboundary up to a locally zero function, so on a smaller cover its coordinate
cocycle is a Čech coboundary. -/
private lemma ker_cocycleClass_le (n : ℕ) :
    LinearMap.ker (cocycleClass A (X := X) n) ≤ LinearMap.ker (toCechAux A n) := by
  intro φ hφ
  rw [LinearMap.mem_ker] at hφ ⊢
  rcases n with _ | k
  · -- in degree `0` no differential enters, so `φ` is locally zero
    rw [cocycleClass_apply, HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
      CochainComplex.prev_nat_zero] at hφ
    obtain ⟨y, hy⟩ := hφ
    have hφ0 : cochainClass R X A 0 φ.val = 0 := by
      rw [← Submodule.subtype_apply φ, ← LinearMap.comp_apply, ← hy,
        (cochainComplex R X A).shape 0 0 (by simp)]
      rfl
    obtain ⟨V, hV, hφV⟩ := exists_cechConstantCochain_eq_zero_of_isLocallyZero A
      (cochainClass_eq_zero_iff.1 hφ0) (cocycleCover A φ)
    have hφ' := cechCocycleFunctions_mono A hV 0 (mem_cechCocycleFunctions_cocycleCover A φ)
    rw [toCechAux, LinearMap.coe_mk, AddHom.coe_mk, toCechFun_eq A φ hφ', cechClass_apply,
      coverClass_apply,
      (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
        CochainComplex.prev_nat_zero _).2 ⟨0, ?_⟩]
    · exact map_zero _
    · rw [map_zero, LinearMap.comp_apply, Submodule.subtype_apply, hφV]
  · -- in degree `k + 1`, `φ` is the coboundary of some `ψ` up to a locally zero function
    rw [cocycleClass_apply, HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
      (CochainComplex.prev_nat_succ k)] at hφ
    obtain ⟨y, hy⟩ := hφ
    obtain ⟨ψ, rfl⟩ := cochainClass_surjective k y
    rw [cochainComplex_d_cochainClass, LinearMap.comp_apply, Submodule.subtype_apply,
      cochainClass_eq_cochainClass_iff] at hy
    obtain ⟨V, hV, hφV⟩ :=
      exists_cechConstantCochain_eq_zero_of_isLocallyZero A hy (cocycleCover A φ)
    have hφ' := cechCocycleFunctions_mono A hV (k + 1) (mem_cechCocycleFunctions_cocycleCover A φ)
    rw [toCechAux, LinearMap.coe_mk, AddHom.coe_mk, toCechFun_eq A φ hφ', cechClass_apply,
      coverClass_apply,
      (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
        (CochainComplex.prev_nat_succ k) _).2 ⟨cechConstantCochain V.opens A k ψ, ?_⟩]
    · exact map_zero _
    · rw [TauCeti.Topology.cechComplexFunctor_obj_d_cechConstantCochain, LinearMap.comp_apply,
        Submodule.subtype_apply, ← sub_eq_zero, ← map_sub, hφV]

/-- **The comparison map from Alexander–Spanier to Čech cohomology.** On a paracompact normal
space `X`, the map `H^n(X; A) ⟶ H^n_Č(X; A_X)` from the Alexander–Spanier cohomology with
coefficients in the module `A` to the Čech cohomology of the constant sheaf `A_X`. It sends the
class of a function `φ` on `(n + 1)`-tuples of points to the Čech class of the cochain with
coordinates `φ` on any point-neighbourhood cover on which this cochain is a cocycle
(`TauCeti.AlexanderSpanier.cohomologyToCech_homologyπ`). -/
def cohomologyToCech (n : ℕ) :
    cohomology R X A n ⟶ (TauCeti.Topology.cechCohomology X (ModuleCat.{u} R) n).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj :=
  ModuleCat.ofHom ((cocycleClass A n).liftOfSurjective (cocycleClass_surjective A n)
    ⟨toCechAux A n, ker_cocycleClass_le A n⟩)

/-- **The comparison map on classes.** Let `φ` be a function on `(n + 1)`-tuples of points of `X`
whose Alexander–Spanier class is a cocycle, and `W` a point-neighbourhood cover on which the
cochain of the constant sheaf with coordinates `φ` is a Čech cocycle; such covers exist inside
every point-neighbourhood cover (`TauCeti.AlexanderSpanier.exists_d_cechConstantCochain_eq_zero`).
The comparison map sends the class of `φ` to the class of this Čech cocycle. -/
theorem cohomologyToCech_homologyπ {n : ℕ} (φ : (Fin (n + 1) → X) → A)
    (hφ : ((cochainComplex R X A).d n (n + 1)).hom (cochainClass R X A n φ) = 0)
    (W : PointOpenCover X)
    (hW : (((cechComplexFunctor W.opens).obj
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).d n
        (n + 1)).hom (cechConstantCochain W.opens A n φ) = 0) :
    (cohomologyToCech A n).hom ((cochainComplex R X A).homologyπ n
        ((cochainComplex R X A).moduleCatCyclesMk (cochainClass R X A n φ) (n + 1) (by simp)
          hφ)) =
      ((cechCohomologyι PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) n W).app
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).hom
        (((cechComplexFunctor W.opens).obj
          ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).homologyπ n
          (((cechComplexFunctor W.opens).obj
            ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
              ).moduleCatCyclesMk (cechConstantCochain W.opens A n φ) (n + 1) (by simp) hW)) := by
  have h := (LinearMap.equivOfSurjective_apply (cocycleClass_surjective A n)
    (ker_cocycleClass_le A n) (m := ⟨φ, hφ⟩)).trans (toCechFun_eq A ⟨φ, hφ⟩ hW)
  rw [cocycleClass_apply, HomologicalComplex.moduleCatHomologyClass_apply, cechClass_apply,
    coverClass_apply, HomologicalComplex.moduleCatHomologyClass_apply] at h
  exact h

/-- **The comparison map is injective in degree `0`.** A degree `0` Alexander–Spanier class is the
class of a function `φ` on points. If its Čech class vanishes, then on some point-neighbourhood
cover `V` the cochain with coordinates `φ` is a coboundary, hence zero, since no differential
enters degree `0`. Its coordinate at a point `x` is the constant section `φ x` over the nonempty
member `V x`, so `φ` vanishes. -/
theorem injective_cohomologyToCech_zero :
    Function.Injective (cohomologyToCech A (X := X) 0).hom := by
  refine (injective_iff_map_eq_zero _).2 fun c hc ↦ ?_
  obtain ⟨φ, rfl⟩ := cocycleClass_surjective A 0 c
  have hW := mem_cechCocycleFunctions_cocycleCover A φ
  -- the class of `φ` on its cover vanishes in the colimit
  have h0 : cechClass A (cocycleCover A φ) 0 ⟨φ, hW⟩ = 0 :=
    (LinearMap.equivOfSurjective_apply (cocycleClass_surjective A 0)
      (ker_cocycleClass_le A 0) (m := φ)).symm.trans hc
  rw [cechClass_apply, TauCeti.CategoryTheory.cechCohomologyι_app] at h0
  -- hence on some finer cover `k`, and then on the cover `V = k ∩ cocycleCover A φ`
  obtain ⟨k, f, g, hk⟩ := Concrete.colimit_exists_of_rep_eq
    ((TauCeti.CategoryTheory.cechCohomologyDiagram (ModuleCat.{u} R)
      PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 0).flip.obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj)
    (i := cocycleCover A φ) (j := cocycleCover A φ)
    (coverClass A (cocycleCover A φ) 0 ⟨φ, hW⟩) 0 (h0.trans (map_zero _).symm)
  let V := k.inter (cocycleCover A φ)
  have hVW (x : X) : V.opens x ≤ (cocycleCover A φ).opens x :=
    (k.inter_opens _ x).le.trans inf_le_right
  have hV : coverClass A V 0 (Submodule.inclusion (cechCocycleFunctions_mono A hVW 0) ⟨φ, hW⟩) =
      0 := by
    have hk' := congrArg (((TauCeti.CategoryTheory.cechCohomologyDiagram (ModuleCat.{u} R)
      PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 0).flip.obj
        ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj).map
          (homOfLE (k.le_inter_left (cocycleCover A φ)))).hom hk
    rw [map_zero, map_zero] at hk'
    rw [← homologyMap_coverClass A hVW, ← TauCeti.CategoryTheory.cechCohomologyDiagram_flip_obj_map
      PointOpenCover.toFormalCoproduct (fun _ _ h ↦ h) 0
      ((constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj A).obj
      (f ≫ homOfLE (k.le_inter_left _)) (refinementOfLE hVW), Functor.map_comp]
    exact hk'
  -- in degree `0` a coboundary vanishes, so every coordinate `φ (fun _ ↦ x)` vanishes
  rw [coverClass_apply, HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _
    CochainComplex.prev_nat_zero] at hV
  obtain ⟨y, hy⟩ := hV
  rw [HomologicalComplex.shape _ 0 0 (by simp)] at hy
  have hφV : cechConstantCochain V.opens A 0 φ.val = 0 := hy.symm.trans (by simp)
  have hφ : φ = 0 := Subtype.ext <| funext fun a ↦
    (TauCeti.Topology.cechConstantCochain_eq_zero_iff _ _).1 hφV a
      ⟨a 0, (leOfHom (Pi.lift fun j ↦ homOfLE (le_of_eq (congrArg (fun i ↦ V.opens (a i))
        (Fin.ext (by have := j.isLt; omega)))) : V.opens (a 0) ⟶ ∏ᶜ fun j ↦ V.opens (a j)))
          (V.mem_opens (a 0))⟩
  rw [hφ, map_zero]

end TauCeti.AlexanderSpanier
