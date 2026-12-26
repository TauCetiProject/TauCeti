/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import TauCeti.AlgebraicTopology.CechNerve
public import TauCeti.AlgebraicTopology.CosimplicialObject.Homotopy
public import TauCeti.CategoryTheory.Limits.FormalCoproducts.Cech
public import TauCeti.CategoryTheory.Sites.IsSheafFor
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.CategoryTheory.Limits.Shapes.ConcreteCategory

/-!
# The augmented Čech complex of a presheaf

Let `C` be a category with finite products and a terminal object `T`, let `U : ι → C` be a family
of objects and let `P : Cᵒᵖ ⥤ A` be a presheaf with values in a preadditive category with
products. Mathlib's `CategoryTheory.cechComplexFunctor U` sends `P` to its Čech complex
`Č(U, P)`, whose degree `n` term is the product, over `a : Fin (n + 1) → ι`, of
`P(U (a 0) × ⋯ × U (a n))`. This file constructs the augmentation `P(T) ⟶ Č⁰(U, P)`, as a map of
cochain complexes from `P(T)` placed in degree `0`, and characterises when it is a
quasi-isomorphism, that is, when the augmented Čech complex
`0 ⟶ P(T) ⟶ Č⁰(U, P) ⟶ Č¹(U, P) ⟶ ⋯` is exact. The augmentation is Mathlib's
`AlgebraicTopology.AlternatingFaceMapComplex.ε` for the augmented Čech object
`FormalCoproduct.cech.augmentOfIsTerminal` evaluated at `P`, transported from `Aᵒᵖ` to `A`.

For an open cover `U` of a topological space `X` and a presheaf of abelian groups `F` on `X`, this
is Wedhorn's notion of an `F`-acyclic cover: the augmentation identifies `F(X)` with the degree `0`
cohomology of `Č(U, F)`, and `Č(U, F)` has no cohomology in positive degrees. A cover of an open
subset `W` fits this setting in the category `Over W`, which has finite products and the terminal
object `Over.mk (𝟙 W)` (`CategoryTheory.Over.mkIdTerminal`).

A morphism of families `U ⟶ V`, that is a morphism of formal coproducts, induces a map of Čech
complexes `Č(V, P) ⟶ Č(U, P)` compatible with the augmentations, and any two morphisms `U ⟶ V`
induce homotopic maps. For open covers this says that the map on Čech cohomology induced by a
refinement does not depend on the refinement map; in particular, acyclicity of a cover only depends
on the cover up to refinement in both directions, so that members contained in other members may
be added or removed.

## Main definitions

* `TauCeti.CategoryTheory.cechXIso`: the canonical product coordinates on each Čech term.

* `TauCeti.CategoryTheory.cechAugmentation U hT P`: the augmentation of the Čech complex of `P`
  for `U`; its degree `0` component restricts a section over `T` along each map to `T`
  (`TauCeti.CategoryTheory.cechAugmentation_f_zero_comp_π`).
* `TauCeti.CategoryTheory.cechComplexMap P φ`: the map of Čech complexes `Č(V, P) ⟶ Č(U, P)`
  induced by a morphism of families `φ : U ⟶ V`.
* `TauCeti.CategoryTheory.cechComplexHomologyMap A n φ`: the map on degree `n` Čech cohomology
  induced by a morphism of families, as a natural transformation of functors of the presheaf.

## Main results

* `TauCeti.CategoryTheory.quasiIsoAt_cechAugmentation_zero_iff`: the augmentation induces an
  isomorphism in degree `0` exactly when `P` satisfies the sheaf condition for the family of
  maps `U i ⟶ T`, in Mathlib's form for presheaves with values in `A`: every
  `P ⋙ coyoneda.obj E` is a sheaf for `Presieve.ofArrows U`.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff`: the augmentation is a
  quasi-isomorphism exactly when `P` satisfies that sheaf condition and the Čech complex is
  exact in every positive degree.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_of_hom`: if some `U i₀` receives a map from
  `T`, for instance if `U i₀ = T`, then the augmentation is a quasi-isomorphism. This comes from
  Mathlib's extra degeneracy `CategoryTheory.Limits.FormalCoproduct.extraDegeneracyCech` of the
  Čech object, which makes `ε` a homotopy equivalence
  (`SimplicialObject.Augmented.ExtraDegeneracy.homotopyEquiv`).
* `TauCeti.CategoryTheory.cechComplexMapHomotopy`: any two morphisms of families `U ⟶ V`
  induce homotopic maps of Čech complexes.
* `TauCeti.CategoryTheory.cechComplexMapHomotopy_hom_π`: this homotopy is the prism homotopy:
  its component `Čⁿ⁺¹(V, P) ⟶ Čⁿ(U, P)` is minus the alternating sum over `k` of the restrictions
  from the factors indexed by `(φ (a 0), …, φ (a k), ψ (a k), …, ψ (a n))`. It is natural in the
  presheaf (`TauCeti.CategoryTheory.cechComplexMapHomotopy_hom_naturality`) and compatible with
  further refinements of either family (`TauCeti.CategoryTheory.cechComplexMapHomotopy_precomp_hom`
  and `TauCeti.CategoryTheory.cechComplexMapHomotopy_postcomp_hom`).
* `TauCeti.CategoryTheory.cechComplexHomologyMap_eq`: hence any two morphisms of families induce
  the same map on Čech cohomology.
* `TauCeti.CategoryTheory.cechComplexHomotopyEquiv`: families with morphisms `U ⟶ V` and
  `V ⟶ U` have homotopy equivalent Čech complexes.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_congr`: for such families, the augmented Čech
  complex of `P` for `U` is exact if and only if the one for `V` is.
* `TauCeti.CategoryTheory.isIso_cechComplexMap`: a morphism of families that is the identity on
  indices induces an isomorphism of Čech complexes when `P` inverts the induced maps of products.
* `TauCeti.CategoryTheory.cechAugmentation_naturality`,
  `TauCeti.CategoryTheory.cechAugmentationNatTrans`: the augmentation is natural in `P`.
* `TauCeti.CategoryTheory.cechComplexMap_naturality`: the map induced by a morphism of families is
  natural in `P`.
  `TauCeti.CategoryTheory.cechComplexMap_f_cechComplexFunctor_map_f_apply` is the same statement
  on elements, in a concrete category.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_iff_of_iso`: acyclicity of a family is
  invariant under isomorphisms of presheaves.
* `TauCeti.CategoryTheory.quasiIso_cechAugmentation_of_retract`: acyclicity of a family passes to
  retracts of presheaves.
* `TauCeti.CategoryTheory.cechComplexFunctor_map_f`: a morphism of presheaves acts on the Čech
  complexes factorwise; in particular `CategoryTheory.cechComplexFunctor U` is additive.

## References

* [T. Wedhorn, *Adic Spaces*][wedhorn_adic] (arXiv:1910.05934v1), Appendix A: Definition A.1 and
  the acyclicity of a cover having `X` as a member, stated after Remark A.2.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics 52, Springer, 1977,
  Exercise III.4.4, for the independence of the map induced by a refinement from the refinement
  map.
* The Stacks Project, Cohomology of Sheaves, §20.15 (tag 09UY) for refinement maps, and the
  computation following equation (20.25.0.2) in §20.25 for the prism homotopy and its sign.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology Simplicial

universe w v v' u u'

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {A : Type u'} [Category.{v'} A]
  {ι : Type w} (U : ι → C) {T : C} (hT : IsTerminal T) (P : Cᵒᵖ ⥤ A)

variable [Preadditive A] [HasProducts.{w} A]

/-! ### Product coordinates

The Čech complex functor is a composite of several functors. Its native tuple objects and
explicit section products agree after unfolding, but their dependent indices block rewriting
across module boundaries. The canonical `cechXIso` and its component laws provide the common
product-coordinate API for differentials, presheaf maps and refinements. -/

/-- The degree `n` term of the Čech complex is, up to unfolding, the product of the values of `P`
on the `(n + 1)`-fold products of members. -/
def cechXIso (n : ℕ) :
    ((cechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j))) :=
  Iso.refl _

/-- Product-coordinate readings agree with the native Čech term projections. -/
@[reassoc]
lemma cechXIso_hom_π (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechXIso U P n).hom ≫ Pi.π _ a = (Pi.π _ a : ((cechComplexFunctor U).obj P).X n ⟶ _) :=
  Category.id_comp _

/-- In a concrete category whose forgetful functor preserves the products of the Čech complex, a
Čech cochain is determined by its product coordinates. -/
lemma cechComplexFunctor_obj_X_ext {FA : A → A → Type*} {CA : A → Type max w v'}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{max w v'} A FA] {n : ℕ}
    [PreservesLimit (Discrete.functor fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j))))
      (forget A)]
    {x y : ToType (((cechComplexFunctor U).obj P).X n)}
    (h : ∀ a : Fin (n + 1) → ι,
      Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a ((cechXIso U P n).hom x) =
        Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a
          ((cechXIso U P n).hom y)) :
    x = y :=
  (ConcreteCategory.bijective_of_isIso (cechXIso U P n).hom).1 <|
    (Concrete.productEquiv _).injective <| funext fun a ↦ by
      rw [Concrete.productEquiv_apply_apply, Concrete.productEquiv_apply_apply, h a]

/-! ### The Čech complex in degrees `0` and `1`

A `0`-cochain is determined by its restrictions `restrict` to the members `U i`. It is killed by
the differential exactly when these restrictions agree on pairwise products
(`comp_d_eq_zero_iff`). -/

private def cechδ (m : Fin 2) : ((cechComplexFunctor U).obj P).X 0 ⟶
    ((cechComplexFunctor U).obj P).X 1 :=
  ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P).δ m

private lemma cechComplexFunctor_obj_d_zero_one :
    ((cechComplexFunctor U).obj P).d 0 1 = cechδ U P 0 - cechδ U P 1 :=
  (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD _) 0).trans <| by
    simp [sub_eq_add_neg]
    -- `cechδ m` unfolds to the coface map `δ m`
    rfl

private lemma cechδ_comp_π (m : Fin 2) (k : Fin 2 → ι) :
    cechδ U P m ≫ (cechXIso U P 1).hom ≫ Pi.π _ k =
      (cechXIso U P 0).hom ≫ Pi.π _ (fun x ↦ k (m.succAbove x)) ≫
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op :=
  -- `cechXIso` is the identity, and `cechδ m` unfolds to a `Pi.lift`
  (_ ≫= Category.id_comp _).trans <| (Pi.lift_comp_π _ _).trans (Category.id_comp _).symm

private def restrict (a : Fin 1 → ι) :
    ((cechComplexFunctor U).obj P).X 0 ⟶ P.obj (op (U (a default))) :=
  (cechXIso U P 0).hom ≫ Pi.π _ a ≫ P.map (productUniqueIso (fun j : Fin 1 ↦ U (a j))).inv.op

private lemma restrict_eq_restrict_const (a : Fin 1 → ι) :
    restrict U P a = restrict U P (fun _ ↦ a default) :=
  eq_const_of_unique a ▸ rfl

@[reassoc]
private lemma cechXIso_zero_hom_comp_π (a : Fin 1 → ι) : (cechXIso U P 0).hom ≫ Pi.π _ a =
    restrict U P a ≫ P.map (productUniqueIso fun j ↦ U (a j)).hom.op :=
  -- Restriction composes the native product reading with the inverse singleton comparison.
  (P.mapIso (productUniqueIso (fun j : Fin 1 ↦ U (a j))).op).comp_inv_eq.1
    (Category.assoc _ _ _)

private lemma cechComplexFunctor_obj_X_zero_hom_ext {W : A}
    {y y' : W ⟶ ((cechComplexFunctor U).obj P).X 0}
    (h : ∀ i, y ≫ restrict U P (fun _ ↦ i) = y' ≫ restrict U P (fun _ ↦ i)) : y = y' :=
  (cancel_mono (cechXIso U P 0).hom).1 <| Pi.hom_ext _ _ fun a ↦ by
    grind [cechXIso_zero_hom_comp_π, restrict_eq_restrict_const]

private lemma comp_d_eq_zero_iff {W : A} (y : W ⟶ ((cechComplexFunctor U).obj P).X 0) :
    y ≫ ((cechComplexFunctor U).obj P).d 0 1 = 0 ↔ ∀ k : Fin 2 → ι,
      y ≫ restrict U P (fun _ ↦ k 1) ≫ P.map (Pi.π (fun j ↦ U (k j)) 1).op =
        y ≫ restrict U P (fun _ ↦ k 0) ≫ P.map (Pi.π (fun j ↦ U (k j)) 0).op := by
  have key (m : Fin 2) (k : Fin 2 → ι) : cechδ U P m ≫ (cechXIso U P 1).hom ≫ Pi.π _ k =
      restrict U P (fun _ ↦ k (m.succAbove default)) ≫
        P.map (Pi.π (fun j ↦ U (k j)) (m.succAbove default)).op := by
    rw [cechδ_comp_π, cechXIso_zero_hom_comp_π_assoc, ← P.map_comp, ← op_comp, productUniqueIso_hom,
      Pi.lift_comp_π, restrict_eq_restrict_const]
  rw [← cancel_mono (cechXIso U P 1).hom, zero_comp, Pi.hom_ext_iff]
  simp [cechComplexFunctor_obj_d_zero_one, key, sub_eq_zero, Fin.one_succAbove_zero]

private def lift₀ {W : A} (x : ∀ i, W ⟶ P.obj (op (U i))) :
    W ⟶ ((cechComplexFunctor U).obj P).X 0 :=
  (Pi.lift fun a ↦ x (a default) ≫
    P.map (productUniqueIso (fun j : Fin 1 ↦ U (a j))).hom.op) ≫ (cechXIso U P 0).inv

@[reassoc]
private lemma lift₀_comp_restrict {W : A} (x : ∀ i, W ⟶ P.obj (op (U i))) (a : Fin 1 → ι) :
    lift₀ U P x ≫ restrict U P a = x (a default) := by
  simp [restrict, lift₀, ← P.map_comp, ← op_comp]

/-! ### The augmented Čech object with values in `Aᵒᵖ`

Applying `P` to Mathlib's augmented Čech object `FormalCoproduct.cech.augmentOfIsTerminal`
gives an augmented simplicial object in `Aᵒᵖ`, whose alternating face map complex is, after
passing back to `A`, the Čech complex of `P`. Its augmentation `AlternatingFaceMapComplex.ε`,
passed back to `A` in the same way (`singleIso`), is the augmentation of the Čech complex. -/

private abbrev augmentedCech : SimplicialObject.Augmented Aᵒᵖ :=
  ((SimplicialObject.Augmented.whiskering _ _).obj ((FormalCoproduct.evalOp C A).obj P).rightOp).obj
    ((FormalCoproduct.mk _ U).cech.augmentOfIsTerminal (FormalCoproduct.isTerminalIncl _ hT))

/-- The Čech cosimplicial object of `P`, whose alternating coface map complex is the Čech complex
and whose opposite is the simplicial object `augmentedCech U hT P` augments. -/
private abbrev cechCosimplicial : CosimplicialObject A :=
  (FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P

/-! ### The differential -/

/-- The differential of the Čech complex is the alternating sum of the restrictions along the
coface maps: the factor of `((cechComplexFunctor U).obj P).d n (n + 1)` indexed by
`k : Fin (n + 2) → ι` is the alternating sum over `m` of the factor indexed by `k ∘ m.succAbove`,
restricted along the projection `U (k 0) × ⋯ × U (k (n + 1)) ⟶ ∏ⱼ U (k (m.succAbove j))`. -/
@[reassoc]
theorem cechComplexFunctor_obj_d_comp_π (n : ℕ) (k : Fin (n + 2) → ι) :
    ((cechComplexFunctor U).obj P).d n (n + 1) ≫ Pi.π _ k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • (Pi.π _ (k ∘ m.succAbove) ≫
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op) := by
  have h : ((cechComplexFunctor U).obj P).d n (n + 1) = AlternatingCofaceMapComplex.objD
      ((FormalCoproduct.cosimplicialObjectFunctor (FormalCoproduct.mk _ U).cech).obj P) n :=
    (CochainComplex.of_d _ (AlternatingCofaceMapComplex.objD _) n).trans rfl
  rw [h, AlternatingCofaceMapComplex.objD]
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun m _ ↦ ?_)
  -- the coface map `δ m` unfolds to a `Pi.lift`
  exact (Preadditive.zsmul_comp _ _ _).trans <| congrArg _ <| Pi.lift_comp_π _ _

/-! ### Maps of presheaves -/

/-- A morphism of presheaves `α : P ⟶ Q` acts on the Čech complexes factorwise: the factor of
`((cechComplexFunctor U).map α).f n` indexed by `a` is the component of `α` at
`U (a 0) × ⋯ × U (a n)`. -/
@[reassoc]
theorem cechComplexFunctor_map_f_π {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) (n : ℕ) (a : Fin (n + 1) → ι) :
    ((cechComplexFunctor U).map α).f n ≫ Pi.π _ a =
      Pi.π _ a ≫ α.app (op (∏ᶜ fun j ↦ U (a j))) :=
  Pi.map_π (fun _ ↦ α.app _) a

/-- The native Čech differential in product coordinates is the alternating face sum. -/
@[reassoc]
lemma cechComplexFunctor_obj_d_comp_cechXIso_hom_π (U : ι → C) (P : Cᵒᵖ ⥤ A) (n : ℕ)
    (k : Fin (n + 2) → ι) :
    ((cechComplexFunctor U).obj P).d n (n + 1) ≫ (cechXIso U P (n + 1)).hom ≫ Pi.π _ k =
      ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • ((cechXIso U P n).hom ≫ Pi.π _ (k ∘ m.succAbove) ≫
        P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U (k j)) (m.succAbove x)).op) :=
  -- `cechXIso` is the identity
  (_ ≫= Category.id_comp _).trans <| (cechComplexFunctor_obj_d_comp_π U P n k).trans <|
    Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Category.id_comp _).symm

/-- A presheaf morphism acts on the product coordinates by its component maps. -/
@[reassoc]
lemma cechComplexFunctor_map_f_comp_cechXIso_hom_π (V : ι → C) {P P' : Cᵒᵖ ⥤ A}
    (α : P ⟶ P') (n : ℕ) (a : Fin (n + 1) → ι) :
    ((cechComplexFunctor V).map α).f n ≫ (cechXIso V P' n).hom ≫ Pi.π _ a =
      (cechXIso V P n).hom ≫ Pi.π _ a ≫ α.app (op (∏ᶜ fun j ↦ V (a j))) :=
  -- `cechXIso` is the identity
  (_ ≫= Category.id_comp _).trans <|
    (cechComplexFunctor_map_f_π V P α n a).trans (Category.id_comp _).symm

section Elements

variable {FA : A → A → Type*} {CA : A → Type max w v'} [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)]
  [ConcreteCategory.{max w v'} A FA]

/-- The elementwise form of `cechComplexFunctor_map_f_comp_cechXIso_hom_π`. -/
@[simp]
lemma cechComplexFunctor_map_f_comp_cechXIso_hom_π_apply {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) (n : ℕ)
    (a : Fin (n + 1) → ι) (x : ToType (((cechComplexFunctor U).obj P).X n)) :
    Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        ((cechXIso U Q n).hom (((cechComplexFunctor U).map α).f n x)) =
      α.app _ (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        ((cechXIso U P n).hom x)) :=
  by simpa only [ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom (cechComplexFunctor_map_f_comp_cechXIso_hom_π U α n a) x

/-- A Čech cochain lifts along a morphism of presheaves if all its product coordinates lift, when
the forgetful functor preserves the products of the Čech complex. -/
lemma exists_cechComplexFunctor_map_f_eq {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) (n : ℕ)
    [PreservesLimit (Discrete.functor fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j))))
      (forget A)]
    [PreservesLimit (Discrete.functor fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (a j))))
      (forget A)]
    (y : ToType (((cechComplexFunctor U).obj Q).X n))
    (hy : ∀ a : Fin (n + 1) → ι, ∃ t : ToType (P.obj (op (∏ᶜ fun j ↦ U (a j)))),
      α.app _ t = Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        ((cechXIso U Q n).hom y)) :
    ∃ c : ToType (((cechComplexFunctor U).obj P).X n),
      ((cechComplexFunctor U).map α).f n c = y := by
  choose t ht using hy
  let z : ToType (∏ᶜ fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) :=
    (Concrete.productEquiv _).symm t
  refine ⟨(cechXIso U P n).inv z, cechComplexFunctor_obj_X_ext U Q fun a ↦ ?_⟩
  have hz : (cechXIso U P n).hom ((cechXIso U P n).inv z) = z := by
    rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id, ConcreteCategory.id_apply]
  rw [cechComplexFunctor_map_f_comp_cechXIso_hom_π_apply, hz]
  exact (congrArg _ (Concrete.productEquiv_symm_apply_π _ t a)).trans (ht a)

end Elements

/-- The degree `n` component of `(cechComplexFunctor U).map α` is the product of the components of
`α` at the products `U (a 0) × ⋯ × U (a n)`. -/
theorem cechComplexFunctor_map_f {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) (n : ℕ) :
    ((cechComplexFunctor U).map α).f n =
      Limits.Pi.map fun a : Fin (n + 1) → ι ↦ α.app (op (∏ᶜ fun j ↦ U (a j))) :=
  Pi.hom_ext _ _ fun a ↦ (cechComplexFunctor_map_f_π U P α n a).trans
    (Pi.map_π (fun a : Fin (n + 1) → ι ↦ α.app (op (∏ᶜ fun j ↦ U (a j)))) a).symm

/-- The Čech complex is additive in the presheaf, since a morphism of presheaves acts on it
factorwise. -/
instance : (cechComplexFunctor U : (Cᵒᵖ ⥤ A) ⥤ CochainComplex A ℕ).Additive where
  map_add {P Q α β} := by
    ext n : 1
    refine Pi.hom_ext _ _ fun a ↦ ?_
    exact (cechComplexFunctor_map_f_π U P (α + β) n a).trans <|
      (congrArg _ (NatTrans.app_add _ α β)).trans <| (Preadditive.comp_add _ _ _ _ _ _).trans <|
        (congrArg₂ (· + ·) (cechComplexFunctor_map_f_π U P α n a).symm
          (cechComplexFunctor_map_f_π U P β n a).symm).trans (Preadditive.add_comp _ _ _ _ _ _).symm

/-- An empty family has zero Čech complex, without requiring any value of the presheaf to
vanish. -/
lemma isZero_cechComplexFunctor_obj [IsEmpty ι] :
    IsZero ((cechComplexFunctor U).obj P) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  apply HomologicalComplex.hom_ext
  intro p
  exact Pi.hom_ext _ _ fun a ↦ isEmptyElim (a 0)

/-! ### Maps of families

A morphism `φ` from the family `U` to a family `V : κ → C`, as a morphism of formal coproducts,
consists of a map `φ.f : ι → κ` of indices and morphisms `φ.φ i : U i ⟶ V (φ.f i)`; for open covers
it is a refinement map. It induces a map of Čech complexes `Č(V, P) ⟶ Č(U, P)`
(`cechComplexMap`). Any two morphisms `U ⟶ V` induce homotopic maps (`cechComplexMapHomotopy`),
because they induce simplicially homotopic maps of Čech nerves
(`CategoryTheory.Arrow.mapCechNerveHomotopy`). -/

section Map

variable {U} {κ : Type w} {V : κ → C}

/-- The map of Čech complexes `Č(V, P) ⟶ Č(U, P)` induced by a morphism `φ` from the family `U`
to the family `V`. In degree `n` it sends the factor `P(V (b 0) × ⋯ × V (b n))` indexed by
`b = φ.f ∘ a` to the factor `P(U (a 0) × ⋯ × U (a n))` by restriction along the product of the
`φ.φ (a j)` (`cechComplexMap_f_π`). -/
noncomputable def cechComplexMap (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (cechComplexFunctor V).obj P ⟶ (cechComplexFunctor U).obj P :=
  (alternatingCofaceMapComplex A).map (Functor.whiskerRight
    (NatTrans.rightOp (FormalCoproduct.cechFunctor.map φ)) ((FormalCoproduct.evalOp C A).obj P))

/-- The factor of `(cechComplexMap P φ).f n` indexed by `a` is the factor of `Č(V, P)` indexed by
`φ.f ∘ a`, restricted along the product of the morphisms `φ.φ (a j)`. -/
theorem cechComplexMap_f_π (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (n : ℕ)
    (a : Fin (n + 1) → ι) :
    (cechComplexMap P φ).f n ≫ Pi.π _ a =
      Pi.π _ (φ.f ∘ a) ≫ P.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op :=
  Pi.lift_comp_π _ _

/-- `cechComplexMap_f_π` in the product coordinates `cechXIso`. -/
@[reassoc]
lemma cechComplexMap_f_comp_cechXIso_hom_π (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexMap P φ).f n ≫ (cechXIso U P n).hom ≫ Pi.π _ a =
      (cechXIso V P n).hom ≫ Pi.π _ (φ.f ∘ a) ≫ P.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op :=
  -- `cechXIso` is the identity
  (_ ≫= Category.id_comp _).trans <| (cechComplexMap_f_π P φ n a).trans (Category.id_comp _).symm

/-- The component `(cechComplexMap P φ).f n` is `P` applied to the map of `(n + 1)`-fold powers of
formal coproducts induced by `φ`. -/
private lemma cechComplexMap_f_eq (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (n : ℕ) :
    (cechComplexMap P φ).f n =
      ((FormalCoproduct.evalOp C A).obj P).map (FormalCoproduct.powerMap φ (Fin (n + 1))).op :=
  -- the component of `alternatingCofaceMapComplex.map` is the component of the whiskered natural
  -- transformation, whose component is `P` applied to the component `powerMap φ _` of
  -- `cechFunctor.map φ`; the `simps` lemmas for these do not match the Čech-complex typing
  rfl

/-- The identity morphism of a family induces the identity of its Čech complex. -/
@[simp]
theorem cechComplexMap_id : cechComplexMap P (𝟙 (FormalCoproduct.mk _ U)) = 𝟙 _ := by
  simp only [cechComplexMap, CategoryTheory.Functor.map_id, NatTrans.rightOp_id,
    Functor.whiskerRight_id']
  exact (alternatingCofaceMapComplex A).map_id _

/-- `cechComplexMap` is contravariantly functorial in the morphism of families. -/
@[simp]
theorem cechComplexMap_comp {ι' : Type w} {W : ι' → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ W) :
    cechComplexMap P (φ ≫ ψ) = cechComplexMap P ψ ≫ cechComplexMap P φ := by
  simp only [cechComplexMap, CategoryTheory.Functor.map_comp, NatTrans.rightOp_comp,
    Functor.whiskerRight_comp]
  exact (alternatingCofaceMapComplex A).map_comp _ _

/-- `cechComplexMap` is natural in the presheaf: for `α : P ⟶ Q`, applying `α` and then
restricting along a morphism of families is restricting and then applying `α`. -/
@[reassoc]
theorem cechComplexMap_naturality {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q)
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    (cechComplexFunctor V).map α ≫ cechComplexMap Q φ =
      cechComplexMap P φ ≫ (cechComplexFunctor U).map α := by
  -- both are induced by the same map of cosimplicial objects, by naturality of `α`
  refine ((alternatingCofaceMapComplex A).map_comp _ _).symm.trans <|
    (congrArg (alternatingCofaceMapComplex A).map ?_).trans
      ((alternatingCofaceMapComplex A).map_comp _ _)
  ext : 2
  exact (((FormalCoproduct.evalOp C A).map α).naturality _).symm

/-- `cechComplexMap_naturality` on elements, in a concrete category: refining a Čech cochain along
a morphism of families commutes with applying a morphism of presheaves `α`. -/
theorem cechComplexMap_f_cechComplexFunctor_map_f_apply {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA] {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q)
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (k : ℕ)
    (c : ToType (((cechComplexFunctor V).obj P).X k)) :
    (cechComplexMap Q φ).f k (((cechComplexFunctor V).map α).f k c) =
      ((cechComplexFunctor U).map α).f k ((cechComplexMap P φ).f k c) := by
  rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, cechComplexMap_naturality,
    HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

/-- A morphism of families which is the identity on indices, given by morphisms
`φ i : U i ⟶ W i`, induces an isomorphism of Čech complexes `Č(W, P) ⟶ Č(U, P)` as soon as `P`
turns each induced morphism `U (a 0) × ⋯ × U (a n) ⟶ W (a 0) × ⋯ × W (a n)` into an
isomorphism. -/
theorem isIso_cechComplexMap {W : ι → C} (φ : ∀ i, U i ⟶ W i)
    (h : ∀ (n : ℕ) (a : Fin (n + 1) → ι), IsIso (P.map (Limits.Pi.map fun j ↦ φ (a j)).op)) :
    IsIso (cechComplexMap P (⟨id, φ⟩ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ W)) := by
  have (n : ℕ) : IsIso ((cechComplexMap P
      (⟨id, φ⟩ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ W)).f n) := by
    have hπ (a : Fin (n + 1) → ι) : (cechComplexMap P
        (⟨id, φ⟩ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ W)).f n ≫ Pi.π _ a =
          Pi.π _ a ≫ P.map (Limits.Pi.map fun j ↦ φ (a j)).op :=
      cechComplexMap_f_π P _ n a
    -- in degree `n` the map is the product of the maps `P.map (Pi.map fun j ↦ φ (a j)).op`
    have e : (cechComplexMap P
        (⟨id, φ⟩ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ W)).f n =
          Limits.Pi.map (fun a : Fin (n + 1) → ι ↦ P.map (Limits.Pi.map fun j ↦ φ (a j)).op) :=
      Pi.hom_ext _ _ fun a ↦ (hπ a).trans
        (Pi.map_π (fun a : Fin (n + 1) → ι ↦ P.map (Limits.Pi.map fun j ↦ φ (a j)).op) a).symm
    have := h n
    rw [e]
    exact Pi.map_isIso _
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The morphism of arrows to the terminal object of `FormalCoproduct C` induced by a morphism of
formal coproducts. -/
private abbrev cechArrowHom {X Y : FormalCoproduct.{w} C} (φ : X ⟶ Y) :
    Arrow.mk ((FormalCoproduct.isTerminalIncl _ terminalIsTerminal).from X) ⟶
      Arrow.mk ((FormalCoproduct.isTerminalIncl _ terminalIsTerminal).from Y) :=
  Arrow.homMk' φ (𝟙 _)

/-- Under the identification of the Čech object of a formal coproduct with the Čech nerve of its
map to the terminal object, the map induced by `φ` is `Arrow.mapCechNerve`. -/
private lemma cechFunctor_map_eq {X Y : FormalCoproduct.{w} C} (φ : X ⟶ Y) :
    (FormalCoproduct.cechFunctor.map φ : X.cech ⟶ Y.cech) =
      (X.cechIsoCechNerve terminalIsTerminal).hom ≫ Arrow.mapCechNerve (cechArrowHom φ) ≫
        (Y.cechIsoCechNerve terminalIsTerminal).inv :=
  ((Iso.eq_comp_inv _).2 (FormalCoproduct.cechFunctor_map_comp_cechIsoCechNerve_hom _ φ)).trans
    (Category.assoc _ _ _)

/-- **Any two morphisms of families induce homotopic maps of Čech complexes.** For morphisms
`φ ψ` from the family `U` to the family `V`, for instance two refinement maps between open covers,
the maps `Č(V, P) ⟶ Č(U, P)` they induce are homotopic. -/
noncomputable def cechComplexMapHomotopy (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    Homotopy (cechComplexMap P φ) (cechComplexMap P ψ) :=
  -- the simplicial homotopy between the maps of Čech nerves, carried to the Čech objects and
  -- then to simplicial objects in `Aᵒᵖ` by `P`, is a simplicial homotopy between the opposites of
  -- the maps of Čech cosimplicial objects
  let a (χ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
      cechCosimplicial V P ⟶ cechCosimplicial U P :=
    Functor.whiskerRight (NatTrans.rightOp
      (((FormalCoproduct.mk _ U).cechIsoCechNerve terminalIsTerminal).hom ≫
        Arrow.mapCechNerve (cechArrowHom χ) ≫
          ((FormalCoproduct.mk _ V).cechIsoCechNerve terminalIsTerminal).inv))
      ((FormalCoproduct.evalOp C A).obj P)
  let H : SimplicialObject.Homotopy (NatTrans.op (a φ)) (NatTrans.op (a ψ)) :=
    (((Arrow.mapCechNerveHomotopy (cechArrowHom φ) (cechArrowHom ψ) rfl).postcomp
      ((FormalCoproduct.mk _ V).cechIsoCechNerve terminalIsTerminal).inv).precomp
        ((FormalCoproduct.mk _ U).cechIsoCechNerve terminalIsTerminal).hom).whiskerRight
          ((FormalCoproduct.evalOp C A).obj P).rightOp
  (Homotopy.ofEq (by rw [cechComplexMap, cechFunctor_map_eq]; rfl)).trans <|
    H.toCochainHomotopy.trans <| Homotopy.ofEq (by rw [cechComplexMap, cechFunctor_map_eq]; rfl)

/-! ### The prism homotopy

The component `Čⁿ⁺¹(V, P) ⟶ Čⁿ(U, P)` of `cechComplexMapHomotopy P φ ψ` is the alternating sum
over `k` of the restrictions from the factors indexed by the prism tuples
`(φ (a 0), …, φ (a k), ψ (a k), …, ψ (a n))`, with an overall minus sign
(`cechComplexMapHomotopy_hom_π`). As a homotopy from `cechComplexMap P φ` to
`cechComplexMap P ψ` in Mathlib's convention `f - g = d h + h d`, it says that the alternating sum
`h` of these restrictions, listing `φ` before `ψ`, satisfies `T_ψ - T_φ = δ h + h δ` for the maps
`T_φ` and `T_ψ` induced by the two refinement maps. The homotopy is natural in the presheaf
(`cechComplexMapHomotopy_hom_naturality`) and compatible with further refinements on both sides
(`cechComplexMapHomotopy_precomp_hom` and `cechComplexMapHomotopy_postcomp_hom`). -/

/-- The morphism of formal coproducts underlying the `k`-th component of the homotopy
`cechComplexMapHomotopy`: it sends a tuple `a` of indices of `U` to the tuple of indices of `V`
listing `φ` applied to `a 0, …, a k` and then `ψ` applied to `a k, …, a n`. -/
private def prismHom (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) {n : ℕ}
    (k : Fin (n + 1)) :
    (FormalCoproduct.mk _ U).power (Fin (n + 1)) ⟶ (FormalCoproduct.mk _ V).power (Fin (n + 2))
    where
  f a j := (if j ≤ k.castSucc then φ else ψ).f (a (k.predAbove j))
  φ a := Pi.lift fun j ↦
    Pi.π _ (k.predAbove j) ≫ (if j ≤ k.castSucc then φ else ψ).φ (a (k.predAbove j))

@[reassoc]
private lemma prismHom_powerπ (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) {n : ℕ}
    (k : Fin (n + 1)) (j : Fin (n + 2)) :
    prismHom φ ψ k ≫ (FormalCoproduct.mk _ V).powerπ j =
      (FormalCoproduct.mk _ U).powerπ (k.predAbove j) ≫ if j ≤ k.castSucc then φ else ψ := by
  refine FormalCoproduct.hom_ext rfl fun _ ↦ ?_
  simp only [prismHom, FormalCoproduct.powerπ, FormalCoproduct.category_comp_φ]
  exact (Pi.lift_comp_π _ _ =≫ _).trans (by simp)

private lemma powerMap_prismHom {ι' : Type w} {W : ι' → C}
    (χ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U)
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) {n : ℕ} (k : Fin (n + 1)) :
    FormalCoproduct.powerMap χ _ ≫ prismHom φ ψ k = prismHom (χ ≫ φ) (χ ≫ ψ) k := by
  refine ((FormalCoproduct.mk _ V).isLimitPowerFan _).hom_ext fun ⟨j⟩ ↦ ?_
  simp only [Fan.mk_π_app, Category.assoc, prismHom_powerπ, FormalCoproduct.powerMap_π_assoc]
  split_ifs <;> rfl

private lemma prismHom_powerMap {κ' : Type w} {V' : κ' → C}
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ω : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ V') {n : ℕ} (k : Fin (n + 1)) :
    prismHom φ ψ k ≫ FormalCoproduct.powerMap ω _ = prismHom (φ ≫ ω) (ψ ≫ ω) k := by
  refine ((FormalCoproduct.mk _ V').isLimitPowerFan _).hom_ext fun ⟨j⟩ ↦ ?_
  simp only [Fan.mk_π_app, Category.assoc, prismHom_powerπ]
  refine (_ ≫= FormalCoproduct.powerMap_π ω _ j).trans ?_
  rw [prismHom_powerπ_assoc]
  split_ifs <;> rfl

/-- The `k`-th component of the simplicial homotopy underlying `cechComplexMapHomotopy`, read on
Čech objects of formal coproducts, is `prismHom φ ψ k`. -/
private lemma cechIsoCechNerve_hom_h_inv (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    {n : ℕ} (k : Fin (n + 1)) :
    ((FormalCoproduct.mk _ U).cechIsoCechNerve terminalIsTerminal).hom.app (op ⦋n⦌) ≫
        (Arrow.mapCechNerveHomotopy (cechArrowHom φ) (cechArrowHom ψ) rfl).h k ≫
          ((FormalCoproduct.mk _ V).cechIsoCechNerve terminalIsTerminal).inv.app (op ⦋n + 1⦌) =
      prismHom φ ψ k := by
  refine ((FormalCoproduct.mk _ V).isLimitPowerFan _).hom_ext fun ⟨j⟩ ↦ ?_
  simp only [Fan.mk_π_app, Category.assoc, FormalCoproduct.cechIsoCechNerve_inv_app,
    prismHom_powerπ]
  -- the projections are compared through the wide pullback factors of the Čech nerve
  refine (_ ≫= _ ≫= FormalCoproduct.cechIsoCechNerveApp_inv_π _ _ _ j).trans ?_
  refine (_ ≫= Arrow.mapCechNerveHomotopy_h_π _ _ _ k j).trans ?_
  refine ((FormalCoproduct.cechIsoCechNerve_hom_app _ _ _ =≫ _).trans
    (FormalCoproduct.cechIsoCechNerveApp_hom_π_assoc _ _ _ _ _)).trans ?_
  split_ifs <;> rfl

/-- The restriction `Čⁿ⁺¹(V, P) ⟶ Čⁿ(U, P)` along `prismHom φ ψ k`, typed as a morphism between
the terms of the Čech complexes so that it composes with their maps. -/
private noncomputable def prismComponent (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    {n : ℕ} (k : Fin (n + 1)) :
    ((cechComplexFunctor V).obj P).X (n + 1) ⟶ ((cechComplexFunctor U).obj P).X n :=
  ((FormalCoproduct.evalOp C A).obj P).map (prismHom φ ψ k).op

/-- The component `Čⁿ⁺¹(V, P) ⟶ Čⁿ(U, P)` of `cechComplexMapHomotopy P φ ψ` is `P` applied to the
alternating sum of the morphisms `prismHom φ ψ k`, with an overall minus sign. -/
private lemma cechComplexMapHomotopy_hom_eq
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (n : ℕ) :
    (cechComplexMapHomotopy P φ ψ).hom (n + 1) n =
      -∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) • prismComponent P φ ψ k := by
  -- the homotopy is the chain homotopy of the simplicial homotopy, between two homotopies `0`
  -- and two isomorphisms whose components are identities
  have key : (cechComplexMapHomotopy P φ ψ).hom (n + 1) n =
      (SimplicialObject.Homotopy.ToChainHomotopy.hom
        ((((Arrow.mapCechNerveHomotopy (cechArrowHom φ) (cechArrowHom ψ) rfl).postcomp
          ((FormalCoproduct.mk _ V).cechIsoCechNerve terminalIsTerminal).inv).precomp
            ((FormalCoproduct.mk _ U).cechIsoCechNerve terminalIsTerminal).hom).whiskerRight
              ((FormalCoproduct.evalOp C A).obj P).rightOp) n (n + 1)).unop := by
    refine (Homotopy.trans_hom _ _ _ _).trans ?_
    refine (congrArg (· + _) (Homotopy.ofEq_hom _ _ _)).trans ?_
    refine (zero_add _).trans ?_
    refine (Homotopy.trans_hom _ _ _ _).trans ?_
    refine (congrArg (_ + ·) (Homotopy.ofEq_hom _ _ _)).trans ?_
    refine (add_zero _).trans ?_
    exact SimplicialObject.Homotopy.toCochainHomotopy_hom _ _ _
  rw [key, SimplicialObject.Homotopy.ToChainHomotopy.hom_eq]
  simp only [unop_neg, unop_sum, unop_zsmul]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ congrArg (_ • ·) ?_)
  dsimp only [SimplicialObject.Homotopy.whiskerRight, SimplicialObject.Homotopy.precomp,
    SimplicialObject.Homotopy.postcomp]
  rw [cechIsoCechNerve_hom_h_inv]
  simp only [prismComponent, Functor.rightOp_map, Quiver.Hom.unop_op]

/-- **The prism formula.** The factor indexed by `a : Fin (n + 1) → ι` of the component
`Čⁿ⁺¹(V, P) ⟶ Čⁿ(U, P)` of the homotopy `cechComplexMapHomotopy P φ ψ` is minus the alternating
sum over `k` of the factor of `Čⁿ⁺¹(V, P)` indexed by the prism tuple
`(φ.f (a 0), …, φ.f (a k), ψ.f (a k), …, ψ.f (a n))`, restricted along the morphism of products
given by `φ.φ` on its first `k + 1` factors and by `ψ.φ` on the others. -/
@[reassoc]
theorem cechComplexMapHomotopy_hom_π (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexMapHomotopy P φ ψ).hom (n + 1) n ≫ Pi.π _ a =
      -∑ k : Fin (n + 1), ((-1 : ℤ) ^ (k : ℕ)) •
        (Pi.π _ (fun j : Fin (n + 2) ↦ (if j ≤ k.castSucc then φ else ψ).f (a (k.predAbove j))) ≫
          P.map (Pi.lift fun j : Fin (n + 2) ↦ Pi.π (fun l ↦ U (a l)) (k.predAbove j) ≫
            (if j ≤ k.castSucc then φ else ψ).φ (a (k.predAbove j))).op) := by
  rw [cechComplexMapHomotopy_hom_eq]
  -- the product is indexed by `Fin (n + 1) → ι` only up to unfolding, which blocks rewriting
  -- with the preadditive lemmas, so they are applied by unification
  refine (Preadditive.neg_comp _ _).trans (congrArg Neg.neg ?_)
  refine (Preadditive.sum_comp _ _ _).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact (Preadditive.zsmul_comp _ _ _).trans (congrArg _ (Pi.lift_comp_π _ _))

/-- The homotopy `cechComplexMapHomotopy` is natural in the presheaf: its components commute with
the maps of Čech complexes induced by a morphism of presheaves `α : P ⟶ Q`. -/
@[reassoc]
theorem cechComplexMapHomotopy_hom_naturality {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q)
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (i j : ℕ) :
    ((cechComplexFunctor V).map α).f i ≫ (cechComplexMapHomotopy Q φ ψ).hom i j =
      (cechComplexMapHomotopy P φ ψ).hom i j ≫ ((cechComplexFunctor U).map α).f j := by
  obtain rfl | h := eq_or_ne i (j + 1)
  · simp only [cechComplexMapHomotopy_hom_eq, Preadditive.comp_neg, Preadditive.neg_comp,
      Preadditive.comp_sum, Preadditive.sum_comp, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦
      congrArg _ (((FormalCoproduct.evalOp C A).map α).naturality _).symm)
  · have hji : ¬ (ComplexShape.up ℕ).Rel j i := fun h' ↦ h h'.symm
    rw [(cechComplexMapHomotopy Q φ ψ).zero i j hji, (cechComplexMapHomotopy P φ ψ).zero i j hji,
      comp_zero, zero_comp]

/-- **Compatibility of the homotopy with a further refinement of the source.** For a morphism of
families `χ : W ⟶ U`, the homotopy between the maps induced by `χ ≫ φ` and `χ ≫ ψ` is the homotopy
between the maps induced by `φ` and `ψ`, followed by the map induced by `χ`. -/
@[simp]
theorem cechComplexMapHomotopy_precomp_hom {ι' : Type w} {W : ι' → C}
    (χ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U)
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) (i j : ℕ) :
    (cechComplexMapHomotopy P (χ ≫ φ) (χ ≫ ψ)).hom i j =
      (cechComplexMapHomotopy P φ ψ).hom i j ≫ (cechComplexMap P χ).f j := by
  obtain rfl | h := eq_or_ne i (j + 1)
  · simp only [cechComplexMapHomotopy_hom_eq, Preadditive.neg_comp, Preadditive.sum_comp,
      Preadditive.zsmul_comp]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_)
    rw [prismComponent, prismComponent, ← powerMap_prismHom, op_comp, Functor.map_comp]
    exact _ ≫= (cechComplexMap_f_eq P χ j).symm
  · have hji : ¬ (ComplexShape.up ℕ).Rel j i := fun h' ↦ h h'.symm
    rw [(cechComplexMapHomotopy P _ _).zero i j hji, (cechComplexMapHomotopy P φ ψ).zero i j hji,
      zero_comp]

/-- **Compatibility of the homotopy with a further refinement of the target.** For a morphism of
families `ω : V ⟶ V'`, the homotopy between the maps induced by `φ ≫ ω` and `ψ ≫ ω` is the map
induced by `ω` followed by the homotopy between the maps induced by `φ` and `ψ`. -/
@[simp]
theorem cechComplexMapHomotopy_postcomp_hom {κ' : Type w} {V' : κ' → C}
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ω : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ V') (i j : ℕ) :
    (cechComplexMapHomotopy P (φ ≫ ω) (ψ ≫ ω)).hom i j =
      (cechComplexMap P ω).f i ≫ (cechComplexMapHomotopy P φ ψ).hom i j := by
  obtain rfl | h := eq_or_ne i (j + 1)
  · simp only [cechComplexMapHomotopy_hom_eq, Preadditive.comp_neg, Preadditive.comp_sum,
      Preadditive.comp_zsmul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ congrArg _ ?_)
    rw [prismComponent, prismComponent, ← prismHom_powerMap, op_comp, Functor.map_comp]
    exact (cechComplexMap_f_eq P ω (j + 1)).symm =≫ _
  · have hji : ¬ (ComplexShape.up ℕ).Rel j i := fun h' ↦ h h'.symm
    rw [(cechComplexMapHomotopy P _ _).zero i j hji, (cechComplexMapHomotopy P φ ψ).zero i j hji,
      comp_zero]

section Homology

variable (A) [CategoryWithHomology A] (n : ℕ)

/-- The map on degree `n` Čech cohomology induced by a morphism of families `φ : U ⟶ V`, for open
covers a refinement map, as a natural transformation of functors of the presheaf: its component
at `P` is the map `Hⁿ(Č(V, P)) ⟶ Hⁿ(Č(U, P))` induced by `cechComplexMap P φ`. -/
def cechComplexHomologyMap (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechComplexFunctor V ⋙ HomologicalComplex.homologyFunctor A _ n ⟶
      cechComplexFunctor U ⋙ HomologicalComplex.homologyFunctor A _ n where
  app P := (HomologicalComplex.homologyFunctor A _ n).map (cechComplexMap P φ)
  naturality P _ α := by
    rw [Functor.comp_map, Functor.comp_map, ← Functor.map_comp, ← Functor.map_comp,
      cechComplexMap_naturality]

/-- The component of `cechComplexHomologyMap A n φ` at `P` is the map on homology induced by
`cechComplexMap P φ`. -/
@[simp]
theorem cechComplexHomologyMap_app (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (P : Cᵒᵖ ⥤ A) :
    (cechComplexHomologyMap A n φ).app P = HomologicalComplex.homologyMap (cechComplexMap P φ) n :=
  (rfl)

/-- **Any two morphisms of families induce the same map on Čech cohomology.** For open covers:
the map on Čech cohomology induced by a refinement does not depend on the refinement map. -/
theorem cechComplexHomologyMap_eq (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechComplexHomologyMap A n φ = cechComplexHomologyMap A n ψ := by
  ext P
  exact (cechComplexMapHomotopy P φ ψ).homologyMap_eq n

/-- The identity morphism of a family induces the identity on Čech cohomology. -/
@[simp]
theorem cechComplexHomologyMap_id :
    cechComplexHomologyMap A n (𝟙 (FormalCoproduct.mk _ U)) = 𝟙 _ := by
  ext P
  rw [cechComplexHomologyMap_app, cechComplexMap_id]
  exact HomologicalComplex.homologyMap_id _ n

/-- `cechComplexHomologyMap` is contravariantly functorial in the morphism of families. -/
@[simp]
theorem cechComplexHomologyMap_comp {ι' : Type w} {W : ι' → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ W) :
    cechComplexHomologyMap A n (φ ≫ ψ) =
      cechComplexHomologyMap A n ψ ≫ cechComplexHomologyMap A n φ := by
  ext P
  rw [cechComplexHomologyMap_app, cechComplexMap_comp]
  exact HomologicalComplex.homologyMap_comp _ _ n

end Homology

/-- **Families that map to each other have homotopy equivalent Čech complexes.** Given morphisms
of families `φ : U ⟶ V` and `ψ : V ⟶ U`, for instance two open covers each refining the other, the
induced maps `Č(V, P) ⟶ Č(U, P)` and `Č(U, P) ⟶ Č(V, P)` are mutually inverse homotopy
equivalences. -/
noncomputable def cechComplexHomotopyEquiv (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    HomotopyEquiv ((cechComplexFunctor V).obj P) ((cechComplexFunctor U).obj P) where
  hom := cechComplexMap P φ
  inv := cechComplexMap P ψ
  homotopyHomInvId := (Homotopy.ofEq (cechComplexMap_comp P ψ φ).symm).trans <|
    (cechComplexMapHomotopy P (ψ ≫ φ) (𝟙 _)).trans (Homotopy.ofEq (cechComplexMap_id P))
  homotopyInvHomId := (Homotopy.ofEq (cechComplexMap_comp P φ ψ).symm).trans <|
    (cechComplexMapHomotopy P (φ ≫ ψ) (𝟙 _)).trans (Homotopy.ofEq (cechComplexMap_id P))

/-- The forward map of `cechComplexHomotopyEquiv P φ ψ` is the map induced by `φ`. -/
@[simp]
theorem cechComplexHomotopyEquiv_hom (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    (cechComplexHomotopyEquiv P φ ψ).hom = cechComplexMap P φ := (rfl)

/-- The backward map of `cechComplexHomotopyEquiv P φ ψ` is the map induced by `ψ`. -/
@[simp]
theorem cechComplexHomotopyEquiv_inv (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    (cechComplexHomotopyEquiv P φ ψ).inv = cechComplexMap P ψ := (rfl)

end Map

variable [HasZeroObject A]

private def singleIso : (CochainComplex.single₀ A).obj (P.obj (op T)) ≅
    (((ChainComplex.single₀ Aᵒᵖ).obj (augmentedCech U hT P).right).unop : CochainComplex A ℕ) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun
      | 0 => HomologicalComplex.singleObjXSelf _ 0 _ ≪≫
          (((FormalCoproduct.evalOpCompInlIsoId C A).app P).app (op T)).symm ≪≫
            (HomologicalComplex.singleObjXSelf _ 0 _).unop
      | n + 1 => (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).iso
          (HomologicalComplex.isZero_single_obj_X _ _ _ _ (by simp)).unop)
    (fun _ _ _ ↦ by
      simp only [HomologicalComplex.single_obj_d, HomologicalComplex.unop_d, unop_zero, zero_comp]
      exact comp_zero)

/-- The augmentation of the Čech complex of `P` for the family `U`, as a map of cochain complexes
from `P(T)` placed in degree `0`. It is Mathlib's augmentation `AlternatingFaceMapComplex.ε` of the
augmented Čech object evaluated at `P`, passed from `Aᵒᵖ` back to `A`. Its degree `0` component
`P(T) ⟶ Č⁰(U, P)` restricts a section over `T` along the maps to `T`
(`cechAugmentation_f_zero_comp_π`). As for `CategoryTheory.InjectiveResolution.ι`, exactness of the
augmented Čech complex `0 ⟶ P(T) ⟶ Č⁰(U, P) ⟶ Č¹(U, P) ⟶ ⋯` is expressed as
`QuasiIso (cechAugmentation U hT P)`; `quasiIso_cechAugmentation_iff` unpacks it into the sheaf
condition for the family `U i ⟶ T` and exactness of the Čech complex in positive degrees. -/
def cechAugmentation : (CochainComplex.single₀ A).obj (P.obj (op T)) ⟶
    (cechComplexFunctor U).obj P :=
  (singleIso U hT P).hom ≫ (HomologicalComplex.unopFunctor _ _).map
    (AlternatingFaceMapComplex.ε.app (augmentedCech U hT P)).op ≫
      (alternatingCofaceMapComplexIsoUnop (cechCosimplicial U P)).inv

/-- The degree `0` component of the augmentation, followed by the projection of `Č⁰(U, P)` onto its
factor indexed by `a : Fin 1 → ι`, is `P` applied to the map from `∏ᶜ fun j ↦ U (a j)` to the
terminal object: the augmentation restricts a section over `T` to each member of the family, seen as
a one-fold product. -/
@[reassoc]
theorem cechAugmentation_f_zero_comp_π (a : Fin 1 → ι) : (cechAugmentation U hT P).f 0 ≫ Pi.π _ a =
    P.map (hT.from (∏ᶜ fun j ↦ U (a j))).op := by
  -- in degree `0`, `cechAugmentation` is `ε` between the identifications made by `singleIso` and
  -- `alternatingCofaceMapComplexIsoUnop`, and `ε` is `P` applied to the map to the terminal object
  have h : (cechAugmentation U hT P).f 0 = ((HomologicalComplex.singleObjXSelf _ 0 _).hom ≫
      (Pi.lift fun _ ↦ 𝟙 _) ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0
        (augmentedCech U hT P).right).hom.unop) ≫
      ((AlternatingFaceMapComplex.ε.app (augmentedCech U hT P)).f 0).unop ≫ 𝟙 _ := by
    rw [cechAugmentation, HomologicalComplex.comp_f]
    exact _ ≫= (HomologicalComplex.comp_f _ _ 0).trans
      (_ ≫= alternatingCofaceMapComplexIsoUnop_inv_f _ 0)
  -- the augmentation of `augmentedCech` is `evalOp P` applied to the map to `incl T`
  have hM : ((augmentedCech U hT P).hom.app (op ⦋0⦌)).unop = 𝟙 _ ≫
      ((FormalCoproduct.evalOp C A).obj P).map ((FormalCoproduct.isTerminalIncl _ hT).from _).op :=
    rfl
  rw [h]
  simp only [CochainComplex.single₀_obj_zero, Functor.rightOp_obj, FormalCoproduct.cech_obj,
    Functor.comp_obj, SimplicialObject.Augmented.point_obj, ChainComplex.single₀_obj_zero,
    SimplicialObject.Augmented.drop_obj, alternatingFaceMapComplex_obj_X,
    CochainComplex.single₀ObjXSelf, Iso.refl_hom, ChainComplex.single₀ObjXSelf, unop_id,
    Category.id_comp, AlternatingFaceMapComplex.ε_app_f_zero, Functor.id_obj, Category.comp_id]
  rw [hM]
  simp only [SimplicialObject.Augmented.drop_obj, FormalCoproduct.evalOp_obj_map,
    Quiver.Hom.unop_op]
  exact ((Category.comp_id _ =≫ _) =≫ _).trans <| ((_ ≫= Category.id_comp _) =≫ _).trans <|
    (Category.assoc _ _ _).trans <| (_ ≫= Pi.lift_comp_π _ _).trans <|
      (Pi.lift_comp_π_assoc _ _ _).trans <| (Category.id_comp _).trans <|
        P.congr_map (congrArg Quiver.Hom.op (hT.hom_ext _ _))

section Map

variable {U} {κ : Type w} {V : κ → C}

/-- The augmentations of the Čech complexes are compatible with the maps induced by morphisms of
families: restricting a section over `T` to the members of `V` and then to the members of `U`
restricts it to the members of `U`. -/
@[reassoc (attr := simp)]
theorem cechAugmentation_comp_cechComplexMap
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
    cechAugmentation V hT P ≫ cechComplexMap P φ = cechAugmentation U hT P := by
  refine HomologicalComplex.from_single_hom_ext (Pi.hom_ext _ _ fun (a : Fin 1 → ι) ↦ ?_)
  -- both sides restrict along a map to the terminal object `T`
  exact (Category.assoc _ _ _).trans <| (_ ≫= cechComplexMap_f_π P φ 0 a).trans <|
    (Category.assoc _ _ _).symm.trans <| (cechAugmentation_f_zero_comp_π V hT P _ =≫ _).trans <|
      (P.map_comp _ _).symm.trans <|
      (P.congr_map (congrArg Quiver.Hom.op (hT.hom_ext _ _))).trans
        (cechAugmentation_f_zero_comp_π U hT P a).symm

end Map

/-- The augmentation is natural in the presheaf: for `α : P ⟶ Q`, restricting a section of `P`
over `T` to the members of the family and then applying `α` is applying `α` over `T` and then
restricting. -/
@[reassoc]
theorem cechAugmentation_naturality {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) :
    cechAugmentation U hT P ≫ (cechComplexFunctor U).map α =
      (CochainComplex.single₀ A).map (α.app (op T)) ≫ cechAugmentation U hT Q := by
  refine HomologicalComplex.from_single_hom_ext (Pi.hom_ext _ _ fun (a : Fin 1 → ι) ↦ ?_)
  -- restrict to `a`, then use naturality of `α` along the map to `T`
  exact (Category.assoc _ _ _).trans <| (_ ≫= cechComplexFunctor_map_f_π U P α 0 a).trans <|
    (Category.assoc _ _ _).symm.trans <| (cechAugmentation_f_zero_comp_π U hT P a =≫ _).trans <|
      (α.naturality _).trans <|
      (_ ≫= cechAugmentation_f_zero_comp_π U hT Q a).symm.trans <| (Category.assoc _ _ _).symm.trans
        ((by simp : _ = ((CochainComplex.single₀ A).map (α.app (op T)) ≫
          cechAugmentation U hT Q).f 0) =≫ _)

/-- The augmentation `P(T) ⟶ Č(U, P)` of the Čech complex for `U`, as a natural transformation in
the presheaf `P` (`TauCeti.CategoryTheory.cechAugmentation_naturality`). -/
def cechAugmentationNatTrans :
    (evaluation Cᵒᵖ A).obj (op T) ⋙ CochainComplex.single₀ A ⟶ cechComplexFunctor (A := A) U where
  app Q := cechAugmentation U hT Q
  naturality _ _ α := (cechAugmentation_naturality U hT _ α).symm

/-- The component of `cechAugmentationNatTrans` at `Q` is the augmentation of the Čech complex
of `Q`. -/
@[simp]
theorem cechAugmentationNatTrans_app (Q : Cᵒᵖ ⥤ A) :
    (cechAugmentationNatTrans U hT).app Q = cechAugmentation U hT Q :=
  (rfl)

/-! ### The augmentation in degree `0`

The degree `0` component `cechAugmentation₀ : P(T) ⟶ Č⁰(U, P)` restricts along
the maps to `T`. Since any family of sections over the `U i` defines a `0`-cochain (`lift₀`),
which is killed by the Čech differential exactly when the family is compatible,
`comp_d_eq_zero_iff` identifies `cechAugmentation₀` as a kernel of the differential exactly when
`P` satisfies the sheaf condition for the family `U i ⟶ T`
(`isLimit_kernelFork_iff_isSheafFor`). -/

/-- The map from sections at the terminal object to degree-zero Čech cochains. -/
def cechAugmentation₀ : P.obj (op T) ⟶ ((cechComplexFunctor U).obj P).X 0 :=
  (HomologicalComplex.singleObjXSelf _ 0 _).inv ≫ (cechAugmentation U hT P).f 0

/-- The degree-zero Čech augmentation commutes with morphisms of presheaves. -/
@[reassoc]
theorem augmentation₀_naturality {Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) :
    cechAugmentation₀ U hT P ≫ ((cechComplexFunctor U).map α).f 0 =
      α.app (op T) ≫ cechAugmentation₀ U hT Q := by
  simpa [cechAugmentation₀] using
    congrArg (fun f ↦ f.f 0) (cechAugmentation_naturality U hT P α)

/-- Projecting the degree-zero augmentation to a Čech factor is restriction to that factor. -/
@[reassoc]
lemma cechAugmentation₀_comp_π (a : Fin 1 → ι) :
    cechAugmentation₀ U hT P ≫ Pi.π _ a =
      P.map (hT.from (∏ᶜ fun j ↦ U (a j))).op :=
  (Category.assoc _ _ _).trans <| (_ ≫= cechAugmentation_f_zero_comp_π U hT P a).trans
    (Category.id_comp _)

/-- In the product coordinates given by `cechXIso`, the degree-zero augmentation of a section is its
restriction to each Čech factor. -/
@[simp]
lemma cechAugmentation₀_comp_cechXIso_hom_π_apply {FA : A → A → Type*} {CA : A → Type*}
    [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory A FA] (a : Fin 1 → ι)
    (x : ToType (P.obj (op T))) :
    Pi.π (fun a : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        ((cechXIso U P 0).hom (cechAugmentation₀ U hT P x)) =
      P.map (hT.from (∏ᶜ fun j ↦ U (a j))).op x := by
  have h : cechAugmentation₀ U hT P ≫ (cechXIso U P 0).hom ≫
      Pi.π (fun a : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a =
        P.map (hT.from (∏ᶜ fun j ↦ U (a j))).op := by
    rw [cechXIso_hom_π]
    exact cechAugmentation₀_comp_π U hT P a
  simpa only [ConcreteCategory.comp_apply] using ConcreteCategory.congr_hom h x

@[reassoc]
private lemma cechAugmentation₀_comp_restrict (a : Fin 1 → ι) :
    cechAugmentation₀ U hT P ≫ restrict U P a = P.map (hT.from (U (a default))).op :=
  -- `singleObjXSelf _ 0 _` and `cechXIso` are identities
  (Category.assoc _ _ _).trans <| (Category.id_comp _).trans <| (_ ≫= Category.id_comp _).trans <|
    (Category.assoc _ _ _).symm.trans <| (cechAugmentation_f_zero_comp_π U hT P a =≫ _).trans <|
      (P.map_comp _ _).symm.trans <| P.congr_map (congrArg Quiver.Hom.op (hT.hom_ext _ _))

/-- A global section restricts to a degree-zero Čech cocycle. -/
lemma cechAugmentation₀_comp_d :
    cechAugmentation₀ U hT P ≫ ((cechComplexFunctor U).obj P).d 0 1 = 0 :=
  (Category.assoc _ _ _).trans <| (_ ≫= (cechAugmentation U hT P).comm 0 1).trans <| by
    simp only [HomologicalComplex.single_obj_d, zero_comp]
    exact comp_zero

private lemma comp_cechAugmentation₀_eq_iff {W : A} (t : W ⟶ P.obj (op T))
    (y : W ⟶ ((cechComplexFunctor U).obj P).X 0) : t ≫ cechAugmentation₀ U hT P = y ↔
      ∀ i, t ≫ P.map (hT.from (U i)).op = y ≫ restrict U P fun _ ↦ i :=
  ⟨fun h i ↦ by simp [← h, cechAugmentation₀_comp_restrict], fun h ↦
    cechComplexFunctor_obj_X_zero_hom_ext U P fun i ↦ by simp [cechAugmentation₀_comp_restrict, h]⟩

private lemma isLimit_kernelFork_iff_isSheafFor :
    Nonempty (IsLimit
      (KernelFork.ofι (cechAugmentation₀ U hT P) (cechAugmentation₀_comp_d U hT P))) ↔
      ∀ E : Aᵒᵖ, (Presieve.ofArrows U fun i ↦ hT.from (U i)).IsSheafFor (P ⋙ coyoneda.obj E) := by
  simp only [op_surjective.forall, Presieve.isSheafFor_arrows_iff,
    Presieve.Arrows.compatible_iff_of_isTerminal hT, Functor.comp_map, Functor.flip_obj_map,
    yoneda_map_app, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk]
  refine ⟨fun ⟨hl⟩ W x hx ↦ ?_, fun h ↦ ⟨Fork.IsLimit.ofExistsUnique fun s ↦ ?_⟩⟩
  · simpa [comp_cechAugmentation₀_eq_iff, lift₀_comp_restrict] using
      Fork.IsLimit.existsUnique hl (lift₀ U P x) <| by
        simpa [comp_d_eq_zero_iff, lift₀_comp_restrict_assoc] using hx
  · simpa [comp_cechAugmentation₀_eq_iff] using h s.pt (fun i ↦ s.ι ≫ restrict U P fun _ ↦ i) <| by
      simpa using (comp_d_eq_zero_iff U P _).1 (KernelFork.condition s)

variable [CategoryWithHomology A]

/-- The degree-zero augmentation computes cohomology exactly when it is a kernel. -/
lemma quasiIsoAt_cechAugmentation_zero_iff_isLimit :
    QuasiIsoAt (cechAugmentation U hT P) 0 ↔
      Nonempty (IsLimit
      (KernelFork.ofι (cechAugmentation₀ U hT P) (cechAugmentation₀_comp_d U hT P))) := by
  rw [CochainComplex.quasiIsoAt₀_iff]
  refine (ShortComplex.quasiIso_iff_isIso_liftCycles _ rfl rfl rfl).trans <|
    ((ShortComplex.cyclesIsKernel _).nonempty_isLimit_iff_isIso_lift
      (t := KernelFork.ofι _ _)).symm.trans ?_
  exact (IsLimit.equivIsoLimit (Fork.ext _ (Iso.hom_inv_id_assoc _ _))).nonempty_congr

/-- The augmentation identifies `P(T)` with the degree `0` cohomology of the Čech complex (that is,
`0 ⟶ P(T) ⟶ Č⁰(U, P) ⟶ Č¹(U, P)` is exact) if and only if `P` satisfies the sheaf condition for the
family of maps `U i ⟶ T`: for every `E`, the presheaf of types `P ⋙ coyoneda.obj E` is a sheaf for
`Presieve.ofArrows U`. The condition holds when `P` is a sheaf (`Presheaf.IsSheaf J P`) for a
topology `J` in which `Sieve.ofArrows U _` covers `T` (use `Presieve.isSheafFor_iff_generate`), and
`Presheaf.isLimit_iff_isSheafFor_presieve` expresses it as a limit condition. -/
@[stacks 03AN "The equivalence for a single covering, which is the content of the proof there."]
theorem quasiIsoAt_cechAugmentation_zero_iff : QuasiIsoAt (cechAugmentation U hT P) 0 ↔
    ∀ E : Aᵒᵖ, (Presieve.ofArrows U fun i ↦ hT.from (U i)).IsSheafFor (P ⋙ coyoneda.obj E) :=
  (quasiIsoAt_cechAugmentation_zero_iff_isLimit U hT P).trans
    (isLimit_kernelFork_iff_isSheafFor U hT P)

/-- If the augmentation of the Čech complex is a quasi-isomorphism in degree `0`, then its degree
`0` component is a monomorphism. -/
lemma mono_cechAugmentation₀_of_quasiIsoAt (h : QuasiIsoAt (cechAugmentation U hT P) 0) :
    Mono (cechAugmentation₀ U hT P) :=
  let ⟨L⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U hT P).1 h
  mono_of_isLimit_fork L

/-- If the augmentation of the Čech complex of a presheaf of abelian groups is a quasi-isomorphism
in degree `0`, then each Čech cocycle of degree `0` comes from a section over the terminal
object. -/
lemma exists_cechAugmentation₀_eq_of_d_eq_zero [HasProducts.{w} AddCommGrpCat.{w'}]
    (hT : IsTerminal T) (Q : Cᵒᵖ ⥤ AddCommGrpCat.{w'}) (h : QuasiIsoAt (cechAugmentation U hT Q) 0)
    (x : ((cechComplexFunctor U).obj Q).X 0) (hx : ((cechComplexFunctor U).obj Q).d 0 1 x = 0) :
    ∃ s : Q.obj (op T), cechAugmentation₀ U hT Q s = x := by
  obtain ⟨L⟩ := (quasiIsoAt_cechAugmentation_zero_iff_isLimit U hT Q).mp h
  let S := ShortComplex.mk _ _ (cechAugmentation₀_comp_d U hT Q)
  exact (ShortComplex.ab_exact_iff S).mp (S.exact_of_f_is_kernel L) x hx

/-- The augmentation is a quasi-isomorphism, that is, the augmented Čech complex
`0 ⟶ P(T) ⟶ Č⁰(U, P) ⟶ Č¹(U, P) ⟶ ⋯` is exact, if and only if `P` satisfies the sheaf condition
for the family of maps `U i ⟶ T` and the Čech complex is exact in every positive degree, that is,
the Čech cohomology of `P` for `U` vanishes in every positive degree. This unpacks acyclicity in the
sense of [Wedhorn, *Adic Spaces*][wedhorn_adic], Definition A.1, so that it can be proved or used
degree by degree; the degree `0` part alone is `quasiIsoAt_cechAugmentation_zero_iff`. -/
theorem quasiIso_cechAugmentation_iff : QuasiIso (cechAugmentation U hT P) ↔
    (∀ E : Aᵒᵖ, (Presieve.ofArrows U fun i ↦ hT.from (U i)).IsSheafFor (P ⋙ coyoneda.obj E)) ∧
      ∀ n, ((cechComplexFunctor U).obj P).ExactAt (n + 1) := by
  rw [quasiIso_iff, ← Nat.and_forall_add_one, quasiIsoAt_cechAugmentation_zero_iff]
  simp [quasiIsoAt_iff_exactAt, CochainComplex.exactAt_succ_single_obj]

/-- If some member `U i₀` of the family receives a map `f : T ⟶ U i₀` from the terminal object,
equivalently if `U i₀ ⟶ T` is a split epimorphism, then the augmentation of the Čech complex of
every presheaf `P` for `U` is a quasi-isomorphism: the augmented Čech complex
`0 ⟶ P(T) ⟶ Č⁰(U, P) ⟶ Č¹(U, P) ⟶ ⋯` is exact. For an open cover of `W`, viewed in `Over W`, such
a map exists exactly when `W` is itself a member of the cover. -/
@[stacks 0G6S "exactness of the extended Čech complex"]
theorem quasiIso_cechAugmentation_of_hom {i₀ : ι} (f : T ⟶ U i₀) :
    QuasiIso (cechAugmentation U hT P) := by
  -- `f` gives an extra degeneracy of the augmented Čech object, so that its augmentation `ε` is a
  -- homotopy equivalence
  have : QuasiIso (AlternatingFaceMapComplex.ε.app (augmentedCech U hT P)) :=
    (((FormalCoproduct.mk _ U).extraDegeneracyCech hT f).map
      ((FormalCoproduct.evalOp C A).obj P).rightOp).homotopyEquiv.quasiIso_hom
  have hε : QuasiIso ((HomologicalComplex.unopFunctor _ _).map
    (AlternatingFaceMapComplex.ε.app (augmentedCech U hT P)).op) := inferInstance
  -- the isomorphisms on either side are quasi-isomorphisms, as homotopy equivalences
  exact quasiIso_comp _ _ (hφ := (HomotopyEquiv.ofIso (singleIso U hT P)).quasiIso_hom)
    (hφ' := quasiIso_comp _ _ (hφ := hε)
      (hφ' := (HomotopyEquiv.ofIso
        (alternatingCofaceMapComplexIsoUnop (cechCosimplicial U P)).symm).quasiIso_hom))

section Map

variable {U} {κ : Type w} {V : κ → C}

/-- **Acyclicity of the Čech complex depends only on the family up to maps both ways.** If there
are morphisms of families `U ⟶ V` and `V ⟶ U`, for instance if `U` and `V` are open covers each
refining the other, then the augmented Čech complex of `P` for `U` is exact if and only if the one
for `V` is. -/
theorem quasiIso_cechAugmentation_congr (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (ψ : FormalCoproduct.mk _ V ⟶ FormalCoproduct.mk _ U) :
    QuasiIso (cechAugmentation U hT P) ↔ QuasiIso (cechAugmentation V hT P) := by
  have : QuasiIso (cechComplexMap P φ) := (cechComplexHomotopyEquiv P φ ψ).quasiIso_hom
  rw [← cechAugmentation_comp_cechComplexMap hT P φ]
  exact quasiIso_iff_comp_right _ _

end Map

/-- **Acyclicity of a family is invariant under isomorphisms of presheaves.** If `P ≅ Q`, then the
augmented Čech complex of `P` for `U` is exact if and only if the one for `Q` is. -/
theorem quasiIso_cechAugmentation_iff_of_iso {Q : Cᵒᵖ ⥤ A} (e : P ≅ Q) :
    QuasiIso (cechAugmentation U hT P) ↔ QuasiIso (cechAugmentation U hT Q) := by
  rw [← quasiIso_iff_comp_right _ ((cechComplexFunctor U).map e.hom), cechAugmentation_naturality]
  exact quasiIso_iff_comp_left _ _

/-- **Acyclicity passes to retracts of presheaves.** If `P` is a retract of `Q` and the augmented
Čech complex of `Q` for `U` is exact, then so is the one of `P`: by naturality, the augmentation of
`P` is a retract of the augmentation of `Q`. -/
theorem quasiIso_cechAugmentation_of_retract {Q : Cᵒᵖ ⥤ A} (h : Retract P Q)
    (hQ : QuasiIso (cechAugmentation U hT Q)) : QuasiIso (cechAugmentation U hT P) :=
  -- the augmentation is natural in the presheaf, so retracts of presheaves give retracts of arrows
  have : QuasiIso ((cechAugmentationNatTrans U hT).app Q) := by
    rwa [cechAugmentationNatTrans_app]
  quasiIso_of_retractArrow (NatTrans.retractArrowApp (cechAugmentationNatTrans U hT) h)

end TauCeti.CategoryTheory

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C]
  {A : Type u'} [Category.{v'} A] [Preadditive A] [HasProducts.{w} A]
  {ι : Type w} (P : Cᵒᵖ ⥤ A)

open TauCeti.CategoryTheory

/-- Transport of a family equality preserves the native tuple projection, including the
restriction along the equality of its product objects. -/
@[reassoc]
theorem cechComplexFunctor_eqToIso_hom_app_f_π (V W : ι → C) (q : V = W)
    (n : ℕ) (a : Fin (n + 1) → ι) :
    ((eqToIso (congrArg (fun V ↦ cechComplexFunctor (A := A) V) q)).hom.app P).f n ≫
        (cechXIso W P n).hom ≫ Pi.π _ a =
      (cechXIso V P n).hom ≫ Pi.π _ a ≫
        P.map (eqToHom (congrArg (fun V ↦ ∏ᶜ fun j ↦ V (a j)) q.symm)).op := by
  subst W
  simp

/-- Changing the family by equality preserves its augmentation from the supplied terminal
object; no choice of a different terminal object is involved. -/
@[reassoc]
theorem cechAugmentation_comp_cechComplexFunctor_eqToIso_hom_app [HasZeroObject A]
    (V W : ι → C) (q : V = W) {T : C} (hT : IsTerminal T) :
    cechAugmentation V hT P ≫
        (eqToIso (congrArg (cechComplexFunctor (A := A)) q)).hom.app P =
      cechAugmentation W hT P := by
  subst W
  exact Category.comp_id _

/-- A coefficient morphism followed by transport of the cover family has the corresponding
coefficient component and product-equality restriction on every native tuple. -/
@[reassoc]
theorem cechComplexFunctor_map_comp_eqToIso_hom_app_f_π {Q : Cᵒᵖ ⥤ A}
    (φ : P ⟶ Q) (V W : ι → C) (q : V = W) (n : ℕ) (a : Fin (n + 1) → ι) :
    (((cechComplexFunctor V).map φ ≫
        (eqToIso (congrArg (cechComplexFunctor (A := A)) q)).hom.app Q).f n) ≫
        (cechXIso W Q n).hom ≫ Pi.π _ a =
      (cechXIso V P n).hom ≫ Pi.π _ a ≫ φ.app (op (∏ᶜ fun j ↦ V (a j))) ≫
        Q.map (eqToHom (congrArg (fun V ↦ ∏ᶜ fun j ↦ V (a j)) q.symm)).op := by
  subst W
  simpa only [eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id,
    eqToHom_refl, op_id, Functor.map_id] using
    (cechComplexFunctor_map_f_comp_cechXIso_hom_π V φ n a)

end CategoryTheory.Functor
