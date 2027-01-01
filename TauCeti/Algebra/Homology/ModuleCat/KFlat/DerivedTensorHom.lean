/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.Algebra.Homology.DerivedCategory.DerivedHom
public import TauCeti.Algebra.Homology.LinearHomComplex.Curry
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.Resolution
public import TauCeti.Algebra.Homology.ModuleCat.KInjective
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic

/-!
# The derived tensor–Hom adjunction for modules

Let `A` be a commutative ring and `L` an object of the unbounded derived category `D(A)` of
`A`-modules. For every left derived bifunctor `T` of the totalized tensor product of complexes
(one exists by `TauCeti.hasLeftDerivedFunctor₂_tensor`), the functor `K ↦ T(K, L) = K ⊗^L_A L` is
left adjoint to the derived Hom functor `M ↦ RHom_A(L, M)` of `TauCeti.derivedHom`:

`Hom_{D(A)}(K ⊗^L_A L, M) ≃ Hom_{D(A)}(K, RHom_A(L, M))`

naturally in `K` and `M` (`TauCeti.derivedTensorHomAdj`), and also in `L`
(`TauCeti.derivedTensorHomAdj_homEquiv_naturality_one`). No boundedness or perfectness of `K`,
`L` or `M` is assumed.

The construction follows the Stacks Project. Represent `L` by a K-flat complex `P`. Currying is an
adjunction `- ⊗ P ⊣ Hom(P, -)` on the homotopy category of complexes
(`TauCeti.tensorRightLinearHomComplexHomotopyAdjunction`). Composing it with the adjunction
`DerivedCategory.Qh ⊣ TauCeti.kInjectiveReplacement` gives an adjunction between the homotopy
category and `D(A)`. Since `P` is K-flat, `- ⊗ P` computes `T(-, P)`
(`TauCeti.qhCompFlipObjIsoOfIsKFlat`), and since `Hom(P, I)` is
K-injective for K-injective `I`, the right adjoint takes values in the image of the fully faithful
functor `TauCeti.kInjectiveReplacement`. Restricting along that functor gives the model adjunction
`TauCeti.derivedTensorHomAdjOfIsKFlat`. Finally, when `P` maps quasi-isomorphically to the
K-injective replacement of `L`, precomposition identifies `Hom(P, I)` with `RHom_A(L, -)`
(`TauCeti.derivedHomObjIsoOfQuasiIso`).

## Main definitions

* `TauCeti.derivedTensorHomAdjOfIsKFlat`: for a K-flat complex `P`, the adjunction between
  `T(-, P)` and the Hom complex out of `P` into K-injective replacements.
* `TauCeti.derivedTensorHomAdjOfQuasiIso`: the derived tensor–Hom adjunction
  `T(-, L) ⊣ RHom_A(L, -)` built from a given K-flat complex with a quasi-isomorphism to the
  K-injective replacement of `L`.
* `TauCeti.derivedTensorHomAdj`: the derived tensor–Hom adjunction `T(-, L) ⊣ RHom_A(L, -)`, built
  from a chosen such model.

## Main results

* `TauCeti.nonempty_derivedTensorHomAdj`: the functor `T(-, L)` is left adjoint to
  `RHom_A(L, -)`.
* `TauCeti.exists_derivedTensorHomAdj_eq`: `TauCeti.derivedTensorHomAdj` is
  `TauCeti.derivedTensorHomAdjOfQuasiIso` for some K-flat model.
* `TauCeti.derivedTensorHomAdjOfIsKFlat_homEquiv` and
  `TauCeti.derivedTensorHomAdjOfQuasiIso_homEquiv`: the bijections of these adjunctions, in terms
  of currying on homotopy categories.
* `TauCeti.derivedTensorHomAdj_homEquiv_naturality_one`: the bijection is natural in `L`, for the
  action of `RHom_A` on its first variable. The same holds for the adjunctions built from any K-flat
  models (`TauCeti.derivedTensorHomAdjOfQuasiIso_homEquiv_naturality_one`), and for maps of K-flat
  complexes (`TauCeti.derivedTensorHomAdjOfIsKFlat_homEquiv_naturality_one`).

## References

* [Stacks Project, Lemma 15.73.1 (Tag 0A5Y)](https://stacks.math.columbia.edu/tag/0A5Y) and
  [Stacks Project, Lemma 15.75.1 (Tag 0A65)](https://stacks.math.columbia.edu/tag/0A65).
* N. Spaltenstein, *Resolutions of unbounded complexes*, Compositio Math. 65 (1988), 121–154.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory DerivedCategory Opposite

universe w u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)]

variable (T : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} A) ⥤
    DerivedCategory (ModuleCat.{u} A))
  (α : (((Functor.whiskeringLeft₂ _).obj DerivedCategory.Q).obj DerivedCategory.Q).obj T ⟶
    curriedTensor (CochainComplex (ModuleCat.{u} A) ℤ) ⋙
      (Functor.whiskeringRight _ _ _).obj (DerivedCategory.Q (C := ModuleCat.{u} A)))
  [T.IsLeftDerivedFunctor₂ α (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]

include α

/-- **Tensor–Hom adjunction on K-flat models.** For a K-flat complex `P`, the derived tensor
product `T(-, P)` is left adjoint to the functor sending `M` to the Hom complex out of `P` into
the K-injective replacement of `M`. -/
def derivedTensorHomAdjOfIsKFlat (P : CochainComplex (ModuleCat.{u} A) ℤ) [P.IsKFlat] :
    T.flip.obj (Q.obj P) ⊣ kInjectiveReplacement (ModuleCat.{u} A) ⋙
      (linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).obj
        (op ((HomotopyCategory.quotient _ _).obj P)) ⋙ Qh :=
  ((tensorRightLinearHomComplexHomotopyAdjunction P).comp
    (kInjectiveReplacementAdjunction _)).restrictFullyFaithful
    (fullyFaithfulKInjectiveReplacement _) (Functor.FullyFaithful.id _)
    (Functor.isoWhiskerLeft _ (qhCompFlipObjIsoOfIsKFlat T α P).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (asIso (kInjectiveReplacementAdjunction _).counit) _ ≪≫
      Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm)
    -- The Hom complex out of the K-flat `P` into a K-injective complex is K-injective, so the
    -- unit of `Qh ⊣ kInjectiveReplacement` is an isomorphism on it.
    (NatIso.ofComponents (fun M ↦ @asIso _ _ _ _ _
      ((kInjectiveReplacementAdjunction _).isIso_unit_app_iff_mem_essImage.2
        ((mem_essImage_kInjectiveReplacement_iff _).2
          (isKInjective_linearHomComplex (L := P) ((kInjectiveReplacement _).obj M).as))))
      (fun _ ↦ (kInjectiveReplacementAdjunction _).unit.naturality _))

/-- Under the fully faithful functor `kInjectiveReplacement`, the bijection of
`derivedTensorHomAdjOfIsKFlat` is currying on homotopy categories
(`tensorRightLinearHomComplexHomotopyAdjunction`) composed with the adjunction
`Qh ⊣ kInjectiveReplacement`, after identifying `T(X, P)` with the tensor product of the
K-injective replacement of `X` with `P` (`qhCompFlipObjIsoOfIsKFlat`). -/
lemma derivedTensorHomAdjOfIsKFlat_homEquiv (P : CochainComplex (ModuleCat.{u} A) ℤ) [P.IsKFlat]
    (X Y : DerivedCategory (ModuleCat.{u} A)) (f : (T.flip.obj (Q.obj P)).obj X ⟶ Y) :
    (kInjectiveReplacement _).map ((derivedTensorHomAdjOfIsKFlat T α P).homEquiv X Y f) =
      (tensorRightLinearHomComplexHomotopyAdjunction P).homEquiv _ _
          ((kInjectiveReplacementAdjunction _).homEquiv _ _
            ((qhCompFlipObjIsoOfIsKFlat T α P).inv.app ((kInjectiveReplacement _).obj X) ≫
              (T.map ((kInjectiveReplacementAdjunction _).counit.app X)).app (Q.obj P) ≫ f)) ≫
        (kInjectiveReplacementAdjunction _).unit.app
          (((linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).obj
            (op ((HomotopyCategory.quotient _ _).obj P))).obj
              ((kInjectiveReplacement _).obj Y)) := by
  rw [derivedTensorHomAdjOfIsKFlat, Adjunction.restrictFullyFaithful_homEquiv_apply,
    Functor.FullyFaithful.map_preimage]
  simp [Adjunction.homEquiv_unit]

/-- **The derived tensor–Hom adjunction on a K-flat model.** For every left derived bifunctor `T`
of the tensor product of complexes of `A`-modules, every `L` in `D(A)` and every K-flat complex
`P` with a quasi-isomorphism `p` to the K-injective replacement of `L`, the functor
`K ↦ T(K, L)` is left adjoint to the derived Hom functor `M ↦ RHom_A(L, M)`. It is
`derivedTensorHomAdjOfIsKFlat` transported along the identification of `Q.obj P` with `L` and
along `derivedHomObjIsoOfQuasiIso`. -/
def derivedTensorHomAdjOfQuasiIso (L : DerivedCategory (ModuleCat.{u} A))
    {P : CochainComplex (ModuleCat.{u} A) ℤ} [P.IsKFlat]
    (p : P ⟶ ((kInjectiveReplacement _).obj L).as) [QuasiIso p] :
    T.flip.obj L ⊣ (derivedHom A (ModuleCat.{u} A)).obj (op L) :=
  ((derivedTensorHomAdjOfIsKFlat T α P).ofNatIsoLeft
    (T.flip.mapIso (L.QObjKInjectiveReplacementIso.symm ≪≫
      (asIso (Q.map p)).symm)).symm).ofNatIsoRight
    (derivedHomObjIsoOfQuasiIso A L p).symm

/-- The bijection of `derivedTensorHomAdjOfQuasiIso` is that of `derivedTensorHomAdjOfIsKFlat`,
conjugated by the identification of `Q.obj P` with `L` and by `derivedHomObjIsoOfQuasiIso`. -/
lemma derivedTensorHomAdjOfQuasiIso_homEquiv (L : DerivedCategory (ModuleCat.{u} A))
    {P : CochainComplex (ModuleCat.{u} A) ℤ} [P.IsKFlat]
    (p : P ⟶ ((kInjectiveReplacement _).obj L).as) [QuasiIso p]
    (X Y : DerivedCategory (ModuleCat.{u} A)) (f : (T.flip.obj L).obj X ⟶ Y) :
    (derivedTensorHomAdjOfQuasiIso T α L p).homEquiv X Y f =
      (derivedTensorHomAdjOfIsKFlat T α P).homEquiv X Y
          ((T.flip.map (Q.map p ≫ (quotientCompQhIso _).inv.app _ ≫
            (kInjectiveReplacementAdjunction _).counit.app L)).app X ≫ f) ≫
        (derivedHomObjIsoOfQuasiIso A L p).inv.app Y := by
  simp [derivedTensorHomAdjOfQuasiIso, Adjunction.homEquiv_ofNatIsoLeft_apply,
    Adjunction.homEquiv_ofNatIsoRight_apply]

/-- **The derived tensor–Hom adjunction.** For every left derived bifunctor `T` of the tensor
product of complexes of `A`-modules and every `L` in `D(A)`, the functor `K ↦ T(K, L)` is left
adjoint to the derived Hom functor `M ↦ RHom_A(L, M)`. It is `derivedTensorHomAdjOfQuasiIso` for
a chosen K-flat complex with a quasi-isomorphism to the K-injective replacement of `L`. -/
def derivedTensorHomAdj (L : DerivedCategory (ModuleCat.{u} A)) :
    T.flip.obj L ⊣ (derivedHom A (ModuleCat.{u} A)).obj (op L) :=
  let h := CochainComplex.exists_quasiIso_isKFlat_moduleCat ((kInjectiveReplacement _).obj L).as
  have : h.choose.IsKFlat := h.choose_spec.choose_spec.2.1
  have : QuasiIso h.choose_spec.choose := h.choose_spec.choose_spec.1
  derivedTensorHomAdjOfQuasiIso T α L h.choose_spec.choose

/-- The adjunction `derivedTensorHomAdj` is `derivedTensorHomAdjOfQuasiIso` for some K-flat
complex `P` with a quasi-isomorphism `p` to the K-injective replacement of `L`, so its bijection
is described by `derivedTensorHomAdjOfQuasiIso_homEquiv`. -/
lemma exists_derivedTensorHomAdj_eq (L : DerivedCategory (ModuleCat.{u} A)) :
    ∃ (P : CochainComplex (ModuleCat.{u} A) ℤ) (_ : P.IsKFlat)
      (p : P ⟶ ((kInjectiveReplacement _).obj L).as) (_ : QuasiIso p),
      derivedTensorHomAdj T α L = derivedTensorHomAdjOfQuasiIso T α L p :=
  ⟨_, _, _, _, rfl⟩

/-- **The derived tensor–Hom adjunction.** For every left derived bifunctor `T` of the tensor
product of complexes of `A`-modules and every `L` in `D(A)`, the functor `K ↦ T(K, L)` is left
adjoint to `M ↦ RHom_A(L, M)`, so that `Hom(K ⊗^L L, M) ≃ Hom(K, RHom_A(L, M))` naturally in `K`
and `M`. No boundedness or perfectness of `L` is assumed. -/
theorem nonempty_derivedTensorHomAdj (L : DerivedCategory (ModuleCat.{u} A)) :
    Nonempty (T.flip.obj L ⊣ (derivedHom A (ModuleCat.{u} A)).obj (op L)) :=
  ⟨derivedTensorHomAdj T α L⟩

/-- The adjunctions `derivedTensorHomAdjOfIsKFlat` are natural in the K-flat complex. For a map
`q : P' ⟶ P` of K-flat complexes, the bijections take precomposition with `T(X, q)` to composition
with the map that precomposition with `q` induces on Hom complexes into the K-injective replacement
of `Y`. No quasi-isomorphism is assumed. -/
lemma derivedTensorHomAdjOfIsKFlat_homEquiv_naturality_one
    {P P' : CochainComplex (ModuleCat.{u} A) ℤ} [P.IsKFlat] [P'.IsKFlat] (q : P' ⟶ P)
    (X Y : DerivedCategory (ModuleCat.{u} A)) (f : (T.flip.obj (Q.obj P)).obj X ⟶ Y) :
    (derivedTensorHomAdjOfIsKFlat T α P').homEquiv X Y ((T.obj X).map (Q.map q) ≫ f) =
      (derivedTensorHomAdjOfIsKFlat T α P).homEquiv X Y f ≫
        Qh.map (((linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).map
          ((HomotopyCategory.quotient _ _).map q).op).app ((kInjectiveReplacement _).obj Y)) := by
  apply (kInjectiveReplacement (ModuleCat.{u} A)).map_injective
  -- The lemmas on `K ◁ q` are stated for classes of complexes, and they are applied below to the
  -- replacements `K` of `X` and `I` of `Y`. Three identifications are used, which hold by
  -- definition, but not syntactically:
  -- * `K` is `(quotient _ _).obj K.as`, and `I` is `(quotient _ _).obj I.as`;
  -- * the class of `K.as ⊗ P` is the value of the tensor bifunctor on homotopy categories at `K`
  --   and the class of `P` (`Functor.map₂HomotopyCategory_obj_obj`), and the same for `P'`;
  -- * the class of the Hom complex from `P` to `I.as` is the value of
  --   `linearHomComplexHomotopyFunctor` (`linearHomComplexHomotopyFunctor_obj_obj`), and the same
  --   for `P'`.
  let a := kInjectiveReplacementAdjunction (ModuleCat.{u} A)
  let K := (kInjectiveReplacement (ModuleCat.{u} A)).obj X
  let g := (qhCompFlipObjIsoOfIsKFlat T α P).inv.app K ≫ (T.map (a.counit.app X)).app (Q.obj P) ≫ f
  have hg : (qhCompFlipObjIsoOfIsKFlat T α P').inv.app K ≫
      (T.map (a.counit.app X)).app (Q.obj P') ≫ (T.obj X).map (Q.map q) ≫ f =
        Qh.map ((HomotopyCategory.quotient _ _).map (K.as ◁ q)) ≫ g :=
    calc
      _ = (qhCompFlipObjIsoOfIsKFlat T α P').inv.app K ≫ (T.obj _).map (Q.map q) ≫
          (T.map (a.counit.app X)).app (Q.obj P) ≫ f :=
        _ ≫= (NatTrans.naturality_assoc (T.map (a.counit.app X)) (Q.map q) f).symm
      _ = _ :=
        (Qh_map_whiskerLeft_comp_qhCompFlipObjIsoOfIsKFlat_inv_assoc T α q K.as _).symm
  let I := (kInjectiveReplacement (ModuleCat.{u} A)).obj Y
  let t' := (tensorRightLinearHomComplexHomotopyAdjunction P').homEquiv K I
  let t := (tensorRightLinearHomComplexHomotopyAdjunction P).homEquiv K I
    (a.homEquiv _ _ g)
  let q' := ((linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).map
    ((HomotopyCategory.quotient _ _).map q).op).app I
  let u := a.unit.app (((linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).obj
    (op ((HomotopyCategory.quotient _ _).obj P'))).obj I)
  calc
    _ = t' ((HomotopyCategory.quotient _ _).map (K.as ◁ q) ≫ a.homEquiv _ _ g) ≫ u :=
      (derivedTensorHomAdjOfIsKFlat_homEquiv T α P' X Y _).trans (congrArg (fun z ↦ t' z ≫ u)
        ((congrArg _ hg).trans (a.homEquiv_naturality_left _ g)))
    _ = (t ≫ q') ≫ u :=
      tensorRightLinearHomComplexHomotopyAdjunction_homEquiv_whiskerLeft q _ =≫ _
    _ = (t ≫ a.unit.app _) ≫ (kInjectiveReplacement _).map (Qh.map q') := by
      rw [Category.assoc]
      -- `(Qh ⋙ kInjectiveReplacement _).map q'` is the right side by `Functor.comp_map`.
      exact (t ≫= a.unit.naturality q').trans (Category.assoc _ _ _).symm
    _ = _ := ((Functor.map_comp _ _ _).trans
      (derivedTensorHomAdjOfIsKFlat_homEquiv T α P X Y f =≫ _)).symm

/-- The adjunctions `derivedTensorHomAdjOfQuasiIso` built from any K-flat models `p` of `L` and
`p'` of `L'` are natural in `L`. For `f : L' ⟶ L`, the bijections take precomposition with
`T(X, f)` to composition with `RHom_A(f, Y)`. -/
theorem derivedTensorHomAdjOfQuasiIso_homEquiv_naturality_one
    {L L' : DerivedCategory (ModuleCat.{u} A)} {P P' : CochainComplex (ModuleCat.{u} A) ℤ}
    [P.IsKFlat] [P'.IsKFlat] (p : P ⟶ ((kInjectiveReplacement _).obj L).as) [QuasiIso p]
    (p' : P' ⟶ ((kInjectiveReplacement _).obj L').as) [QuasiIso p'] (f : L' ⟶ L)
    (X Y : DerivedCategory (ModuleCat.{u} A)) (g : (T.flip.obj L).obj X ⟶ Y) :
    (derivedTensorHomAdjOfQuasiIso T α L' p').homEquiv X Y ((T.obj X).map f ≫ g) =
      (derivedTensorHomAdjOfQuasiIso T α L p).homEquiv X Y g ≫
        ((derivedHom A (ModuleCat.{u} A)).map f.op).app Y := by
  obtain ⟨W, r, s, hW, hr, key, hhom⟩ := exists_isKFlat_quasiIso_comp_eq f p p'
  let H {a b : HomotopyCategory (ModuleCat.{u} A) (.up ℤ)} (x : a ⟶ b) :=
    Qh.map (((linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).map x.op).app
      ((kInjectiveReplacement _).obj Y))
  have H_comp {a b d : HomotopyCategory (ModuleCat.{u} A) (.up ℤ)} (x : a ⟶ b) (y : b ⟶ d) :
      H (x ≫ y) = H y ≫ H x := by
    simp only [H, op_comp, Functor.map_comp, NatTrans.comp_app]
  -- In `H_map`, `hH` and `hi`, the replacement `I` of `Y` is identified with the class
  -- `(quotient _ _).obj I.as`, and the values of `linearHomComplexHomotopyFunctor` with the classes
  -- of the Hom complexes (`linearHomComplexHomotopyFunctor_obj_obj`). In `hsq`, the replacements of
  -- `L` and `L'` are identified with the classes of their underlying complexes. All of these are
  -- equal by definition, but not syntactically.
  have H_map {a b : CochainComplex (ModuleCat.{u} A) ℤ} (x : a ⟶ b) :
      H ((HomotopyCategory.quotient _ _).map x) = Qh.map ((HomotopyCategory.quotient _ _).map
        (linearHomComplexPrecomp A x ((kInjectiveReplacement _).obj Y).as)) :=
    congrArg (Qh.map ·) (linearHomComplexHomotopyFunctor_map_app A x _)
  have hH : IsIso (H ((HomotopyCategory.quotient _ _).map r)) := by
    rw [H_map]
    exact (isIso_Qh_map_quotient_map_iff_quasiIso _).2
      (quasiIso_linearHomComplexPrecomp A r ((kInjectiveReplacement _).obj Y).as)
  have hi {L : DerivedCategory (ModuleCat.{u} A)} {P : CochainComplex (ModuleCat.{u} A) ℤ}
      (p : P ⟶ ((kInjectiveReplacement _).obj L).as) [QuasiIso p] :
      (derivedHomObjIsoOfQuasiIso A L p).hom.app Y = H ((HomotopyCategory.quotient _ _).map p) :=
    (derivedHomObjIsoOfQuasiIso_hom_app ..).trans (H_map p).symm
  have hsq : ((derivedHom A (ModuleCat.{u} A)).map f.op).app Y ≫
      (derivedHomObjIsoOfQuasiIso A L' p').hom.app Y ≫
        H ((HomotopyCategory.quotient _ _).map r) =
      (derivedHomObjIsoOfQuasiIso A L p).hom.app Y ≫
        H ((HomotopyCategory.quotient _ _).map s) :=
    calc
      _ = H ((kInjectiveReplacement _).map f) ≫ H ((HomotopyCategory.quotient _ _).map p') ≫
          H ((HomotopyCategory.quotient _ _).map r) :=
        congrArg₂ (· ≫ ·) (derivedHom_map_app ..) (hi p' =≫ _)
      _ = H ((HomotopyCategory.quotient _ _).map p) ≫
          H ((HomotopyCategory.quotient _ _).map s) := by
        rw [← H_comp, ← H_comp, ← H_comp, ← Functor.map_comp, ← Functor.map_comp, hhom]
      _ = _ := (hi p).symm =≫ _
  have hLR : (T.obj X).map (Q.map r) ≫ (T.obj X).map (Q.map p' ≫
      (QObjKInjectiveReplacementIso L').hom) ≫ (T.obj X).map f ≫ g =
      (T.obj X).map (Q.map s) ≫ (T.obj X).map (Q.map p ≫
        (QObjKInjectiveReplacementIso L).hom) ≫ g := by
    simpa only [Functor.map_comp, Category.assoc] using (T.obj X).congr_map key =≫ g
  rw [derivedTensorHomAdjOfQuasiIso_homEquiv, derivedTensorHomAdjOfQuasiIso_homEquiv,
    ← cancel_mono ((derivedHomObjIsoOfQuasiIso A L' p').hom.app Y ≫
      H ((HomotopyCategory.quotient _ _).map r))]
  simp only [← QObjKInjectiveReplacementIso_hom, Functor.flip_map_app, Category.assoc, hsq,
    Iso.inv_hom_id_app_assoc]
  simp only [H, ← derivedTensorHomAdjOfIsKFlat_homEquiv_naturality_one, hLR]

/-- **The derived tensor–Hom adjunction is natural in `L`.** For `f : L' ⟶ L`, the bijection takes
precomposition with `T(X, f)` to composition with `RHom_A(f, Y)`. -/
theorem derivedTensorHomAdj_homEquiv_naturality_one {L L' : DerivedCategory (ModuleCat.{u} A)}
    (f : L' ⟶ L) (X Y : DerivedCategory (ModuleCat.{u} A)) (g : (T.flip.obj L).obj X ⟶ Y) :
    (derivedTensorHomAdj T α L').homEquiv X Y ((T.obj X).map f ≫ g) =
      (derivedTensorHomAdj T α L).homEquiv X Y g ≫
        ((derivedHom A (ModuleCat.{u} A)).map f.op).app Y := by
  obtain ⟨_, _, p, _, hp⟩ := exists_derivedTensorHomAdj_eq T α L
  obtain ⟨_, _, p', _, hp'⟩ := exists_derivedTensorHomAdj_eq T α L'
  rw [hp, hp', derivedTensorHomAdjOfQuasiIso_homEquiv_naturality_one T α p p']

end TauCeti
