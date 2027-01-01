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
import Mathlib.Algebra.Homology.DerivedCategory.Fractions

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
  models (`TauCeti.derivedTensorHomAdjOfQuasiIso_homEquiv_naturality_one`).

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

private lemma Qh_map_quotient_map_comp_counit (L : DerivedCategory (ModuleCat.{u} A))
    {P Z : CochainComplex (ModuleCat.{u} A) ℤ} (p : P ⟶ ((kInjectiveReplacement _).obj L).as)
    (x : Z ⟶ P) :
    Qh.map ((HomotopyCategory.quotient _ _).map (x ≫ p)) ≫
        (kInjectiveReplacementAdjunction _).counit.app L =
      (quotientCompQhIso _).hom.app Z ≫ Q.map x ≫ Q.map p ≫ (quotientCompQhIso _).inv.app _ ≫
        (kInjectiveReplacementAdjunction _).counit.app L := by
  have h := NatIso.naturality_2 (quotientCompQhIso _) (x ≫ p)
  rw [Q.map_comp, Category.assoc] at h
  exact (congrArg (· ≫ (kInjectiveReplacementAdjunction _).counit.app L) h.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))

/-- A morphism `f : L' ⟶ L` is represented by maps of complexes `r : W ⟶ P'` and `s : W ⟶ P` out of
a K-flat complex, also after composition into the K-injective replacements. -/
private lemma exists_isKFlat_quasiIso_comp_eq {L L' : DerivedCategory (ModuleCat.{u} A)}
    (f : L' ⟶ L) {P P' : CochainComplex (ModuleCat.{u} A) ℤ}
    (p : P ⟶ ((kInjectiveReplacement _).obj L).as) [QuasiIso p]
    (p' : P' ⟶ ((kInjectiveReplacement _).obj L').as) :
    ∃ (W : CochainComplex (ModuleCat.{u} A) ℤ) (r : W ⟶ P') (s : W ⟶ P),
      W.IsKFlat ∧ QuasiIso r ∧
      Q.map r ≫ (Q.map p' ≫ (quotientCompQhIso _).inv.app _ ≫
          (kInjectiveReplacementAdjunction _).counit.app L') ≫ f =
        Q.map s ≫ Q.map p ≫ (quotientCompQhIso _).inv.app _ ≫
          (kInjectiveReplacementAdjunction _).counit.app L ∧
      (HomotopyCategory.quotient _ _).map (r ≫ p') ≫ (kInjectiveReplacement _).map f =
        (HomotopyCategory.quotient _ _).map (s ≫ p) := by
  let c : Q.obj P ⟶ L := Q.map p ≫ (quotientCompQhIso _).inv.app _ ≫
    (kInjectiveReplacementAdjunction _).counit.app L
  let c' : Q.obj P' ⟶ L' := Q.map p' ≫ (quotientCompQhIso _).inv.app _ ≫
    (kInjectiveReplacementAdjunction _).counit.app L'
  have : IsIso c := by dsimp only [c]; infer_instance
  -- A K-flat complex `W` with maps to `P'` and `P` that represents `f`.
  obtain ⟨W₀, r₀, _, s₀, hrs⟩ := right_fac (c' ≫ f ≫ inv c)
  obtain ⟨W, t, ht, hW, -⟩ := CochainComplex.exists_quasiIso_isKFlat_moduleCat W₀
  have key : Q.map (t ≫ r₀) ≫ c' ≫ f = Q.map (t ≫ s₀) ≫ c := by
    have h : c' ≫ f = inv (Q.map r₀) ≫ Q.map s₀ ≫ c := by
      rw [← Category.assoc (inv _), ← hrs]; simp
    rw [h]; simp
  have : QuasiIso r₀ := (isIso_Q_map_iff_quasiIso _ r₀).1 inferInstance
  refine ⟨W, t ≫ r₀, t ≫ s₀, hW, inferInstance, key, ?_⟩
  apply ((kInjectiveReplacementAdjunction (ModuleCat.{u} A)).homEquiv _ _).symm.injective
  refine ((kInjectiveReplacementAdjunction _).homEquiv_counit _ _ _).trans
    (Eq.trans ?_ ((kInjectiveReplacementAdjunction _).homEquiv_counit _ _ _).symm)
  refine Eq.trans ?_ (Qh_map_quotient_map_comp_counit L p (t ≫ s₀)).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) key)
  refine (congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((kInjectiveReplacementAdjunction _).counit.naturality f)).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ f) (Qh_map_quotient_map_comp_counit L' p' (t ≫ r₀))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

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

private lemma Qh_map_whiskerLeft_comp_qhCompFlipObjIsoOfIsKFlat_inv
    {P P' : CochainComplex (ModuleCat.{u} A) ℤ} [P.IsKFlat] [P'.IsKFlat] (q : P' ⟶ P)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    Qh.map ((HomotopyCategory.quotient _ _).map (K ◁ q)) ≫
        (qhCompFlipObjIsoOfIsKFlat T α P).inv.app ((HomotopyCategory.quotient _ _).obj K) =
      (qhCompFlipObjIsoOfIsKFlat T α P').inv.app ((HomotopyCategory.quotient _ _).obj K) ≫
        (T.obj (Qh.obj ((HomotopyCategory.quotient _ _).obj K))).map (Q.map q) := by
  have h : (T.obj (Qh.obj ((HomotopyCategory.quotient _ _).obj K))).map (Q.map q) ≫
      (qhCompFlipObjIsoOfIsKFlat T α P).hom.app ((HomotopyCategory.quotient _ _).obj K) =
      (qhCompFlipObjIsoOfIsKFlat T α P').hom.app ((HomotopyCategory.quotient _ _).obj K) ≫
        Qh.map ((HomotopyCategory.quotient _ _).map (K ◁ q)) := by
    refine (congrArg (_ ≫ ·) (qhCompFlipObjIsoOfIsKFlat_hom_app T α P K)).trans ?_
    refine (NatTrans.naturality_assoc (T.map ((quotientCompQhIso _).hom.app K)) (Q.map q) _).trans
      ?_
    refine (congrArg (_ ≫ ·) ((NatTrans.naturality_assoc (α.app K) q _).trans
      (congrArg (_ ≫ ·) ((quotientCompQhIso _).inv.naturality (K ◁ q))))).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (qhCompFlipObjIsoOfIsKFlat_hom_app T α P' K)).symm
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm
  exact (Iso.comp_inv_eq ((qhCompFlipObjIsoOfIsKFlat T α P).app _)).2
    (((Iso.inv_comp_eq ((qhCompFlipObjIsoOfIsKFlat T α P').app _)).2 h).symm.trans
      (Category.assoc _ _ _).symm)

private lemma derivedTensorHomAdjOfIsKFlat_homEquiv_naturality_one
    {P P' : CochainComplex (ModuleCat.{u} A) ℤ} [P.IsKFlat] [P'.IsKFlat] (q : P' ⟶ P)
    (X Y : DerivedCategory (ModuleCat.{u} A)) (f : (T.flip.obj (Q.obj P)).obj X ⟶ Y) :
    (derivedTensorHomAdjOfIsKFlat T α P').homEquiv X Y ((T.obj X).map (Q.map q) ≫ f) =
      (derivedTensorHomAdjOfIsKFlat T α P).homEquiv X Y f ≫
        Qh.map (((linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).map
          ((HomotopyCategory.quotient _ _).map q).op).app ((kInjectiveReplacement _).obj Y)) := by
  apply (kInjectiveReplacement (ModuleCat.{u} A)).map_injective
  have h₁ : (qhCompFlipObjIsoOfIsKFlat T α P').inv.app ((kInjectiveReplacement _).obj X) ≫
      (T.map ((kInjectiveReplacementAdjunction _).counit.app X)).app (Q.obj P') ≫
        (T.obj X).map (Q.map q) ≫ f =
      Qh.map ((HomotopyCategory.quotient _ _).map (((kInjectiveReplacement _).obj X).as ◁ q)) ≫
        (qhCompFlipObjIsoOfIsKFlat T α P).inv.app ((kInjectiveReplacement _).obj X) ≫
          (T.map ((kInjectiveReplacementAdjunction _).counit.app X)).app (Q.obj P) ≫ f :=
    (congrArg (_ ≫ ·) (NatTrans.naturality_assoc
      (T.map ((kInjectiveReplacementAdjunction _).counit.app X)) (Q.map q) f).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
        (Qh_map_whiskerLeft_comp_qhCompFlipObjIsoOfIsKFlat_inv T α q
          ((kInjectiveReplacement _).obj X).as).symm).trans (Category.assoc _ _ _)))
  refine (derivedTensorHomAdjOfIsKFlat_homEquiv T α P' X Y _).trans ?_
  refine (congrArg (· ≫ _) ((congrArg _ ((congrArg _ h₁).trans
    ((kInjectiveReplacementAdjunction _).homEquiv_naturality_left _ _))).trans
      (tensorRightLinearHomComplexHomotopyAdjunction_homEquiv_whiskerLeft q _))).trans ?_
  rw [(kInjectiveReplacement (ModuleCat.{u} A)).map_comp]
  refine Eq.trans ?_ (congrArg (· ≫ _) (derivedTensorHomAdjOfIsKFlat_homEquiv T α P X Y f)).symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    ((kInjectiveReplacementAdjunction _).unit.naturality _)).trans (Category.assoc _ _ _).symm)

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
  rw [derivedTensorHomAdjOfQuasiIso_homEquiv, derivedTensorHomAdjOfQuasiIso_homEquiv]
  let c : Q.obj P ⟶ L := Q.map p ≫ (quotientCompQhIso _).inv.app _ ≫
    (kInjectiveReplacementAdjunction _).counit.app L
  let c' : Q.obj P' ⟶ L' := Q.map p' ≫ (quotientCompQhIso _).inv.app _ ≫
    (kInjectiveReplacementAdjunction _).counit.app L'
  -- A K-flat complex `W` with maps to `P'` and `P` that represents `f`.
  obtain ⟨W, r, s, hW, hr, key, hhom⟩ := exists_isKFlat_quasiIso_comp_eq f p p'
  have key : Q.map r ≫ c' ≫ f = Q.map s ≫ c := key
  let H {a b : HomotopyCategory (ModuleCat.{u} A) (.up ℤ)} (x : a ⟶ b) :=
    Qh.map (((linearHomComplexHomotopyFunctor A (ModuleCat.{u} A)).map x.op).app
      ((kInjectiveReplacement _).obj Y))
  have H_comp {a b d : HomotopyCategory (ModuleCat.{u} A) (.up ℤ)} (x : a ⟶ b) (y : b ⟶ d) :
      H (x ≫ y) = H y ≫ H x := by
    simp only [H, op_comp, Functor.map_comp, NatTrans.comp_app]
  have hH : IsIso (H ((HomotopyCategory.quotient _ _).map r)) :=
    (isIso_Qh_map_quotient_map_iff_quasiIso _).2
      (quasiIso_linearHomComplexPrecomp A r ((kInjectiveReplacement _).obj Y).as)
  have hi : (derivedHomObjIsoOfQuasiIso A L p).hom.app Y =
      H ((HomotopyCategory.quotient _ _).map p) := derivedHomObjIsoOfQuasiIso_hom_app ..
  have hi' : (derivedHomObjIsoOfQuasiIso A L' p').hom.app Y =
      H ((HomotopyCategory.quotient _ _).map p') := derivedHomObjIsoOfQuasiIso_hom_app ..
  have hmap : ((derivedHom A (ModuleCat.{u} A)).map f.op).app Y =
      H ((kInjectiveReplacement _).map f) := derivedHom_map_app ..
  have hL := derivedTensorHomAdjOfIsKFlat_homEquiv_naturality_one T α r X Y
    ((T.obj X).map c' ≫ (T.obj X).map f ≫ g)
  have hR := derivedTensorHomAdjOfIsKFlat_homEquiv_naturality_one T α s X Y
    ((T.obj X).map c ≫ g)
  have hLR : (T.obj X).map (Q.map r) ≫ (T.obj X).map c' ≫ (T.obj X).map f ≫ g =
      (T.obj X).map (Q.map s) ≫ (T.obj X).map c ≫ g := by
    simpa only [Functor.map_comp, Category.assoc] using
      congrArg (fun z ↦ (T.obj X).map z ≫ g) key
  have hsq : ((derivedHom A (ModuleCat.{u} A)).map f.op).app Y ≫
      (derivedHomObjIsoOfQuasiIso A L' p').hom.app Y ≫
        H ((HomotopyCategory.quotient _ _).map r) =
      (derivedHomObjIsoOfQuasiIso A L p).hom.app Y ≫
        H ((HomotopyCategory.quotient _ _).map s) := by
    rw [hmap, hi, hi']
    refine (congrArg (_ ≫ ·) (H_comp _ _).symm).trans ((H_comp _ _).symm.trans ?_)
    refine Eq.trans ?_ (H_comp _ _)
    refine congrArg H ?_
    refine (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm).trans ?_
    exact hhom.trans (Functor.map_comp _ _ _)
  apply (cancel_mono ((derivedHomObjIsoOfQuasiIso A L' p').hom.app Y ≫
    H ((HomotopyCategory.quotient _ _).map r))).1
  refine Eq.trans ?_ ((hL.symm.trans ((congrArg _ hLR).trans hR)).trans ?_)
  -- `rfl` unfolds `(T.flip.map _).app X` to `(T.obj X).map _`, and `c`, `c'`, `H`.
  · rw [Category.assoc, Iso.inv_hom_id_app_assoc]; rfl
  · rw [Category.assoc, Category.assoc, hsq, Iso.inv_hom_id_app_assoc]; rfl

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
