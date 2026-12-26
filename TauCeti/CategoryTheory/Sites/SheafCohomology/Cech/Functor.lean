/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Čech complexes along a functor preserving products

Let `G : C ⥤ D` be a functor between categories with finite products. For a family
`U : ι → C` and a presheaf `Q : Dᵒᵖ ⥤ A`, the Čech complex of `G.op ⋙ Q` for `U` has terms
`Q(G(U (a 0) × ⋯ × U (a n)))`, whereas the Čech complex of `Q` for `G ∘ U` has terms
`Q(G (U (a 0)) × ⋯ × G (U (a n)))`. If the canonical product comparison maps are invertible,
these complexes are isomorphic (`cechComplexCompIso`). This applies to limit-preserving functors,
such as `coyoneda.obj (op W)`, and compares Čech complexes of representables with those of sets.
If `G` also sends a terminal object to a terminal object, the isomorphism commutes with the
augmentations.

The construction uses Mathlib's `Limits.piComparison` and its product projection identities.

For open covers this compares the restriction of a cover to an open with a cover in a smaller
poset: for an open `Y ⊆ W`, the presheaf `F(Y ∩ -)` on the opens contained in `W` is pulled back
from the opens contained in `Y` along `V ↦ Y ∩ V`, which preserves intersections.

## Main definitions

* `CategoryTheory.Functor.cechComplexCompIso`: the isomorphism between the Čech complex of `Q` for
  `G ∘ U` and the Čech complex of `G.op ⋙ Q` for `U`.
* `CategoryTheory.Functor.cechComplexPullbackAlong`: the Čech map induced by `P ⟶ G.op ⋙ Q`.

## Main results

* `CategoryTheory.Functor.cechComplexFunctor_map_comp_cechComplexCompIso_hom`: this isomorphism is
  natural in the presheaf.
* `CategoryTheory.Functor.cechComplexMap_comp_cechComplexCompIso_hom`: this isomorphism commutes
  with refinement maps, retaining their actual index functions.
* `CategoryTheory.Functor.cechComplexMapHomotopy_hom_comp_cechComplexCompIso_hom`: this isomorphism
  carries the homotopy between two refinement maps to the corresponding homotopy.
* `CategoryTheory.Functor.cechAugmentation_comp_cechComplexCompIso_hom`: this isomorphism is
  compatible with the augmentations.
* `CategoryTheory.Functor.exactAt_cechComplexFunctor_obj_comp_iff`: the unaugmented complexes
  are exact in the same degrees.
* `CategoryTheory.Functor.quasiIso_cechAugmentation_op_comp_iff`: the augmented Čech complex of
  `G.op ⋙ Q` for `U` is exact if and only if the one of `Q` for `G ∘ U` is.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicTopology

universe w v v' v'' u u' u''

namespace CategoryTheory.Functor

open TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {A : Type u'} [Category.{v'} A]
  [Preadditive A] [HasProducts.{w} A] {ι : Type w}

/-! ### The two Čech complexes are isomorphic

The degree `n` term of a Čech complex is, up to unfolding, a product indexed by
`a : Fin (n + 1) → ι` (`cechXIso`); the differential is the alternating sum of the restrictions
along the coface maps (`cechComplexFunctor_obj_d_comp_π`). The isomorphism of Čech complexes
acts on the factor indexed by `a` through `Q` applied to the comparison isomorphism
`G(U (a 0) × ⋯ × U (a n)) ≅ G (U (a 0)) × ⋯ × G (U (a n))` (`prodIso`); it commutes with the
differentials by the naturality of the product comparison maps. -/

variable {D : Type u''} [Category.{v''} D] [HasFiniteProducts D]
  (G : C ⥤ D) (U : ι → C) (Q : Dᵒᵖ ⥤ A)
  (hG : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
    IsIso (piComparison G fun j ↦ U (a j)))

/-- The comparison isomorphism from the image of a product to the product of the images. -/
private def prodIso (n : ℕ) (a : Fin (n + 1) → ι) :
    G.obj (∏ᶜ fun j ↦ U (a j)) ≅ ∏ᶜ fun j ↦ G.obj (U (a j)) :=
  letI := hG n a
  asIso (piComparison G fun j ↦ U (a j))

/-- The degree `n` component of the isomorphism of Čech complexes. -/
private def compXIso (n : ℕ) :
    ((cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q).X n ≅
      ((cechComplexFunctor U).obj (G.op ⋙ Q)).X n :=
  cechXIso _ Q n ≪≫ (Pi.mapIso fun a : Fin (n + 1) → ι ↦ Q.mapIso (prodIso G U hG n a).op) ≪≫
    (cechXIso U (G.op ⋙ Q) n).symm

/-- The factors of `compXIso` are given by `prodIso`. -/
private lemma compXIso_hom_π (n : ℕ) (a : Fin (n + 1) → ι) :
    (compXIso G U Q hG n).hom ≫ (cechXIso U (G.op ⋙ Q) n).hom ≫ Pi.π _ a =
      (cechXIso _ Q n).hom ≫ Pi.π _ a ≫ Q.map (prodIso G U hG n a).hom.op := by
  simp [compXIso]

/-- The components `compXIso` commute with the differentials. -/
private lemma compXIso_hom_comp_d (n : ℕ) :
    (compXIso G U Q hG n).hom ≫ ((cechComplexFunctor U).obj (G.op ⋙ Q)).d n (n + 1) =
      ((cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q).d n (n + 1) ≫
        (compXIso G U Q hG (n + 1)).hom := by
  rw [← cancel_mono (cechXIso U (G.op ⋙ Q) (n + 1)).hom]
  refine Pi.hom_ext _ _ fun k ↦ ?_
  simp only [Category.assoc]
  rw [cechComplexFunctor_obj_d_comp_cechXIso_hom_π, compXIso_hom_π,
    cechComplexFunctor_obj_d_comp_cechXIso_hom_π_assoc,
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    ← Category.assoc (cechXIso U (G.op ⋙ Q) n).hom, ← Category.assoc (compXIso G U Q hG n).hom,
    compXIso_hom_π]
  simp only [Category.assoc, Functor.comp_map, Functor.op_map, ← Functor.map_comp, ← op_comp]
  congr 2
  apply congrArg (_ ≫ ·)
  apply congrArg Q.map
  apply congrArg Quiver.Hom.op
  refine Pi.hom_ext _ _ fun x ↦ ?_
  simp only [prodIso, asIso_hom, Quiver.Hom.unop_op, Function.comp_def, Category.assoc,
    Pi.lift_comp_π, piComparison_comp_π, ← G.map_comp]

/-- The Čech complex of `Q` for the family `G ∘ U` is isomorphic to the Čech complex of `G.op ⋙ Q`
for `U`, provided the canonical product comparison maps are isomorphisms.
In degree `n` it acts on the factor indexed by `a` through `Q` applied to the canonical map
`G(U (a 0) × ⋯ × U (a n)) ⟶ G (U (a 0)) × ⋯ × G (U (a n))` (`cechComplexCompIso_hom_f_π`). -/
def cechComplexCompIso :
    (cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q ≅ (cechComplexFunctor U).obj (G.op ⋙ Q) :=
  HomologicalComplex.Hom.isoOfComponents (compXIso G U Q hG) fun n _ h ↦ by
    obtain rfl : n + 1 = _ := h
    exact compXIso_hom_comp_d G U Q hG n

/-- The factor of `(cechComplexCompIso G U Q hG).hom.f n` indexed by `a` is `Q` applied to the
canonical map `G(U (a 0) × ⋯ × U (a n)) ⟶ G (U (a 0)) × ⋯ × G (U (a n))`. -/
@[reassoc]
theorem cechComplexCompIso_hom_f_π (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexCompIso G U Q hG).hom.f n ≫ Pi.π _ a =
      Pi.π _ a ≫ Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ U (a j)) j)).op :=
  (_ ≫= (cechXIso_hom_π U (G.op ⋙ Q) n a).symm).trans <|
    (compXIso_hom_π G U Q hG n a).trans (cechXIso_hom_π_assoc _ Q n a _)

/-- The inverse comparison acts on the factors by the inverses of the product comparison maps. -/
@[reassoc]
theorem cechComplexCompIso_inv_f_π (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexCompIso G U Q hG).inv.f n ≫ Pi.π _ a =
      Pi.π _ a ≫ Q.map (CategoryTheory.inv (haveI := hG n a; piComparison G fun j ↦ U (a j))).op
        := by
  exact (CommSq.horiz_inv
    (f := HomologicalComplex.Hom.isoApp (cechComplexCompIso G U Q hG) n)
    (i := Q.mapIso (prodIso G U hG n a).op)
    ⟨cechComplexCompIso_hom_f_π G U Q hG n a⟩).w

/-- The isomorphism of Čech complexes `cechComplexCompIso` is natural in the presheaf `Q`. -/
@[reassoc]
theorem cechComplexFunctor_map_comp_cechComplexCompIso_hom {Q' : Dᵒᵖ ⥤ A} (β : Q ⟶ Q') :
    (cechComplexFunctor (fun i ↦ G.obj (U i))).map β ≫ (cechComplexCompIso G U Q' hG).hom =
      (cechComplexCompIso G U Q hG).hom ≫
        (cechComplexFunctor U).map (Functor.whiskerLeft G.op β) := by
  ext n : 1
  rw [← cancel_mono (cechXIso U (G.op ⋙ Q') n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, cechComplexCompIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, Category.assoc]
  rw [compXIso_hom_π, cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc,
    cechComplexFunctor_map_f_comp_cechXIso_hom_π]
  conv_rhs =>
    rw [← Category.assoc (cechXIso U (G.op ⋙ Q) n).hom, ← Category.assoc, compXIso_hom_π]
  simp

section Pullback

variable {P : Cᵒᵖ ⥤ A}

/-- A map `P ⟶ G.op ⋙ Q` induces a Čech cochain map from the family `U` to the family `G.obj ∘ U`
by applying the coefficient map and then the inverse of the product comparison. -/
def cechComplexPullbackAlong (α : P ⟶ G.op ⋙ Q) :
    (cechComplexFunctor U).obj P ⟶ (cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q :=
  (cechComplexFunctor U).map α ≫ (cechComplexCompIso G U Q hG).inv

/-- The defining factorization of the Čech pullback along `G`. -/
theorem cechComplexPullbackAlong_def (α : P ⟶ G.op ⋙ Q) :
    cechComplexPullbackAlong G U Q hG α =
      (cechComplexFunctor U).map α ≫ (cechComplexCompIso G U Q hG).inv := by
  unfold cechComplexPullbackAlong
  rfl

/-- Pullback is an isomorphism when the coefficient map induces an isomorphism on the Čech
complex of `U`. -/
instance isIso_cechComplexPullbackAlong (α : P ⟶ G.op ⋙ Q)
    [IsIso ((cechComplexFunctor U).map α)] :
    IsIso (cechComplexPullbackAlong G U Q hG α) := by
  rw [cechComplexPullbackAlong_def]
  infer_instance

/-- Composing the pullback with the product comparison recovers the coefficient map. -/
@[reassoc (attr := simp)]
theorem cechComplexPullbackAlong_comp_cechComplexCompIso_hom (α : P ⟶ G.op ⋙ Q) :
    cechComplexPullbackAlong G U Q hG α ≫ (cechComplexCompIso G U Q hG).hom =
      (cechComplexFunctor U).map α := by
  simp [cechComplexPullbackAlong_def]

/-- On a tuple, pullback applies the coefficient map and then the inverse product comparison. -/
@[simp, reassoc]
theorem cechComplexPullbackAlong_f_π (α : P ⟶ G.op ⋙ Q) (n : ℕ) (a : Fin (n + 1) → ι) :
    (cechComplexPullbackAlong G U Q hG α).f n ≫ Pi.π (fun b : Fin (n + 1) → ι ↦
      Q.obj (op (∏ᶜ fun j ↦ G.obj (U (b j))))) a =
      Pi.π _ a ≫ α.app (op (∏ᶜ fun j ↦ U (a j))) ≫
        Q.map (CategoryTheory.inv (haveI := hG n a; piComparison G fun j ↦ U (a j))).op := by
  rw [cechComplexPullbackAlong_def, HomologicalComplex.comp_f]
  let r := Q.map (CategoryTheory.inv (haveI := hG n a; piComparison G fun j ↦ U (a j))).op
  exact (Category.assoc _ _ _).trans <|
    (_ ≫= cechComplexCompIso_inv_f_π G U Q hG n a).trans <|
      (Category.assoc _ _ r).symm.trans <|
        ((cechComplexFunctor_map_f_π U P α n a) =≫ r).trans (Category.assoc _ _ r)

/-- A commuting square of coefficient morphisms induces a commuting square of Čech pullbacks. -/
@[reassoc]
theorem cechComplexPullbackAlong_naturality {P' : Cᵒᵖ ⥤ A} {Q' : Dᵒᵖ ⥤ A}
    (α : P ⟶ G.op ⋙ Q) (α' : P' ⟶ G.op ⋙ Q') (β : P ⟶ P') (γ : Q ⟶ Q')
    (h : β ≫ α' = α ≫ Functor.whiskerLeft G.op γ) :
    (cechComplexFunctor U).map β ≫ cechComplexPullbackAlong G U Q' hG α' =
      cechComplexPullbackAlong G U Q hG α ≫ (cechComplexFunctor (fun i ↦ G.obj (U i))).map γ := by
  rw [← cancel_mono (cechComplexCompIso G U Q' hG).hom]
  simp only [Category.assoc, cechComplexPullbackAlong_comp_cechComplexCompIso_hom,
    cechComplexFunctor_map_comp_cechComplexCompIso_hom,
    cechComplexPullbackAlong_comp_cechComplexCompIso_hom_assoc]
  exact ((cechComplexFunctor U).map_comp β α').symm.trans
    ((congrArg (cechComplexFunctor U).map h).trans ((cechComplexFunctor U).map_comp _ _))

end Pullback

/-- Pullback of Čech complexes along the identity functor is the coefficient map. -/
@[simp]
theorem cechComplexPullbackAlong_id {P Q : Cᵒᵖ ⥤ A} (α : P ⟶ Q) :
    cechComplexPullbackAlong (𝟭 C) U Q (fun _ _ ↦ inferInstance) α =
      (cechComplexFunctor U).map α := by
  ext n : 1
  refine Pi.hom_ext (f := fun a : Fin (n + 1) → ι ↦
    Q.obj (op (∏ᶜ fun j ↦ U (a j)))) _ _ fun a ↦ ?_
  refine (cechComplexPullbackAlong_f_π (𝟭 C) U Q (fun _ _ ↦ inferInstance) α n a).trans ?_
  have hinv : CategoryTheory.inv (piComparison (𝟭 C) (fun j ↦ U (a j))) = 𝟙 _ :=
    IsIso.inv_eq_of_hom_inv_id ((Category.comp_id _).trans (piComparison_id _))
  have hmap := (congrArg (fun g ↦ Q.map (Quiver.Hom.op g)) hinv).trans
    ((congrArg Q.map op_id).trans (Q.map_id _))
  exact (_ ≫= ((α.app _ ≫= hmap).trans (Category.comp_id _))).trans
    (cechComplexFunctor_map_f_π U P α n a).symm

section Composition

variable {E : Type*} [Category* E] [HasFiniteProducts E] (H : D ⥤ E)
  (hH : ∀ (n : ℕ) (a : Fin (n + 1) → ι), IsIso (piComparison H fun j ↦ G.obj (U (a j))))

/-- Two successive Čech pullbacks equal pullback along the composite functor, with the
composite coefficient map. Only the tuple products used by the cover need to be preserved. -/
theorem cechComplexPullbackAlong_comp {P : Cᵒᵖ ⥤ A} {R : Eᵒᵖ ⥤ A}
    (α : P ⟶ G.op ⋙ Q) (β : Q ⟶ H.op ⋙ R) :
    cechComplexPullbackAlong (G ⋙ H) U R (fun n a ↦ by
      let := hG n a
      let := hH n a
      exact isIso_piComparison_comp G H (fun j ↦ U (a j)))
      (α ≫ Functor.whiskerLeft G.op β) =
      cechComplexPullbackAlong G U Q hG α ≫
        cechComplexPullbackAlong H (G.obj ∘ U) R hH β := by
  ext n : 1
  refine Pi.hom_ext (f := fun a : Fin (n + 1) → ι ↦
    R.obj (op (∏ᶜ fun j ↦ H.obj (G.obj (U (a j)))))) _ _ fun a ↦ ?_
  let := hG n a
  let := hH n a
  let := isIso_piComparison_comp G H (fun j ↦ U (a j))
  let g := piComparison G (fun j ↦ U (a j))
  let h := piComparison H (fun j ↦ G.obj (U (a j)))
  have hinv : CategoryTheory.inv (piComparison (G ⋙ H) (fun j ↦ U (a j))) =
      CategoryTheory.inv h ≫ H.map (CategoryTheory.inv g) := by
    rw [H.map_inv, ← IsIso.inv_comp, IsIso.inv_eq_inv]
    exact piComparison_comp G H (fun j ↦ U (a j))
  refine (cechComplexPullbackAlong_f_π (G ⋙ H) U R _ _ n a).trans ?_
  have hh := cechComplexPullbackAlong_f_π H (G.obj ∘ U) R hH β n a
  have hg := cechComplexPullbackAlong_f_π_assoc G U Q hG α n a
    (β.app (op (∏ᶜ fun j ↦ G.obj (U (a j)))) ≫ R.map (CategoryTheory.inv h).op)
  -- The native Čech terms are products after unfolding; compose their projection laws as terms.
  refine Eq.trans ?_ ((HomologicalComplex.comp_f _ _ n =≫ _).trans
    ((Category.assoc _ _ _).trans (_ ≫= hh))).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans hg).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Pi.π _ a ≫= ?_
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, hinv, op_comp, R.map_comp]
  have hn := β.naturality_assoc (CategoryTheory.inv g).op (R.map (CategoryTheory.inv h).op)
  exact (Category.assoc _ _ _).trans
    ((_ ≫= hn.symm).trans (Category.assoc _ _ _).symm)

end Composition

/-- The comparison along `G` commutes with actual refinement functions, including ones that
repeat or identify indices. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexCompIso_hom {κ : Type w} {V : κ → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (hV : ∀ (n : ℕ) (a : Fin (n + 1) → κ),
      IsIso (piComparison G fun j ↦ V (a j))) :
    cechComplexMap Q (⟨φ.f, fun i ↦ G.map (φ.φ i)⟩ :
      FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
        FormalCoproduct.mk _ (fun i ↦ G.obj (V i))) ≫
        (cechComplexCompIso G U Q hG).hom =
      (cechComplexCompIso G V Q hV).hom ≫ cechComplexMap (G.op ⋙ Q) φ := by
  ext n : 1
  -- Give the product explicitly: the native Čech term is this product only after unfolding.
  refine Pi.hom_ext (f := fun a : Fin (n + 1) → ι ↦
    Q.obj (op (G.obj (∏ᶜ fun j ↦ U (a j))))) _ _ fun a ↦ ?_
  let ψ : FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
      FormalCoproduct.mk _ (fun i ↦ G.obj (V i)) := ⟨φ.f, fun i ↦ G.map (φ.φ i)⟩
  have hleft := (Category.assoc _ _ _).trans
    (((cechComplexMap Q ψ).f n) ≫= cechComplexCompIso_hom_f_π G U Q hG n a)
  have hright := (Category.assoc _ _ _).trans
    (((cechComplexCompIso G V Q hV).hom.f n) ≫= cechComplexMap_f_π (G.op ⋙ Q) φ n a)
  refine hleft.trans (Eq.trans ?_ hright.symm)
  -- Compose the projection formulas as terms: their native Čech product wrappers prevent
  -- rewriting associativity at the intermediate objects.
  refine ((Category.assoc _ _ _).symm.trans
    (cechComplexMap_f_π Q ψ n a =≫ _)).trans ?_
  refine Eq.trans ?_ (((Category.assoc _ _ _).symm.trans
    (cechComplexCompIso_hom_f_π G V Q hV n (φ.f ∘ a) =≫ _))).symm
  have hm :
      Q.map (Limits.Pi.map (fun j ↦ G.map (φ.φ (a j)))).op ≫
          Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ U (a j)) j)).op =
        Q.map (Pi.lift fun j ↦ G.map (Pi.π (fun j ↦ V (φ.f (a j))) j)).op ≫
          Q.map (G.map (Limits.Pi.map fun j ↦ φ.φ (a j))).op := by
    rw [← Q.map_comp, ← Q.map_comp]
    apply congrArg Q.map
    apply congrArg Quiver.Hom.op
    refine Pi.hom_ext _ _ fun x ↦ ?_
    simp only [Quiver.Hom.unop_op, Category.assoc, Pi.map_π, Pi.lift_comp_π, Pi.lift_comp_π_assoc,
      ← G.map_comp]
  exact (Category.assoc _ _ _).trans ((_ ≫= hm).trans (Category.assoc _ _ _).symm)

/-- Pullback commutes with refinement by the same index function and the image morphisms. -/
@[reassoc]
theorem cechComplexMap_comp_cechComplexPullbackAlong {κ : Type w} {V : κ → C}
    (φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (hV : ∀ (n : ℕ) (a : Fin (n + 1) → κ), IsIso (piComparison G fun j ↦ V (a j)))
    {P : Cᵒᵖ ⥤ A} (α : P ⟶ G.op ⋙ Q) :
    cechComplexMap P φ ≫ cechComplexPullbackAlong G U Q hG α =
      cechComplexPullbackAlong G V Q hV α ≫ cechComplexMap Q
        (⟨φ.f, fun i ↦ G.map (φ.φ i)⟩ : FormalCoproduct.mk _ (G.obj ∘ U) ⟶
          FormalCoproduct.mk _ (G.obj ∘ V)) := by
  rw [← cancel_mono (cechComplexCompIso G U Q hG).hom]
  simp only [Category.assoc, cechComplexPullbackAlong_comp_cechComplexCompIso_hom]
  rw [cechComplexMap_comp_cechComplexCompIso_hom G U Q hG φ hV, ← Category.assoc,
    cechComplexPullbackAlong_comp_cechComplexCompIso_hom]
  exact (cechComplexMap_naturality P α φ).symm

omit [Preadditive A] in
/-- Equal tuples and equal product projections give equal Čech components. -/
private lemma π_comp_map_eq_of_eq {κ : Type w} {W : κ → D} {m : ℕ} {b b' : Fin (m + 1) → κ}
    (h : b = b') {X : D} (f : X ⟶ ∏ᶜ fun j ↦ W (b j)) (f' : X ⟶ ∏ᶜ fun j ↦ W (b' j))
    (hf : ∀ l, f ≫ Pi.π (fun j ↦ W (b j)) l ≍ f' ≫ Pi.π (fun j ↦ W (b' j)) l) :
    Pi.π (fun c : Fin (m + 1) → κ ↦ Q.obj (op (∏ᶜ fun j ↦ W (c j)))) b ≫ Q.map f.op =
      Pi.π (fun c : Fin (m + 1) → κ ↦ Q.obj (op (∏ᶜ fun j ↦ W (c j)))) b' ≫ Q.map f'.op := by
  subst h
  rw [Pi.hom_ext f f' fun l ↦ eq_of_heq (hf l)]

omit [HasProducts A] in
/-- Identities between each summand give an identity between negated alternating sums. -/
private lemma neg_sum_zsmul_comp_eq_comp_neg_sum_zsmul {X Y Y' Z : A} {m : ℕ}
    {f : Fin m → (X ⟶ Y)} {g : Y ⟶ Z} {f' : X ⟶ Y'} {g' : Fin m → (Y' ⟶ Z)}
    (h : ∀ k, f k ≫ g = f' ≫ g' k) :
    (-∑ k : Fin m, ((-1 : ℤ) ^ (k : ℕ)) • f k) ≫ g =
      f' ≫ (-∑ k : Fin m, ((-1 : ℤ) ^ (k : ℕ)) • g' k) := by
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, Preadditive.sum_comp,
    Preadditive.comp_sum, Preadditive.zsmul_comp, Preadditive.comp_zsmul, h]

/-- The comparison along `G` carries the homotopy between the maps induced by
two refinement maps `φ` and `ψ` (`cechComplexMapHomotopy`) for `Q` and the family `G ∘ U` to the
corresponding homotopy for `G.op ⋙ Q` and the family `U`. -/
@[reassoc]
theorem cechComplexMapHomotopy_hom_comp_cechComplexCompIso_hom {κ : Type w} {V : κ → C}
    (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (hV : ∀ (n : ℕ) (a : Fin (n + 1) → κ),
      IsIso (piComparison G fun j ↦ V (a j))) (i j : ℕ) :
    (cechComplexMapHomotopy Q
      (⟨φ.f, fun i ↦ G.map (φ.φ i)⟩ : FormalCoproduct.mk _ (fun i ↦ G.obj (U i)) ⟶
        FormalCoproduct.mk _ (fun i ↦ G.obj (V i)))
      ⟨ψ.f, fun i ↦ G.map (ψ.φ i)⟩).hom i j ≫ (cechComplexCompIso G U Q hG).hom.f j =
      (cechComplexCompIso G V Q hV).hom.f i ≫
        (cechComplexMapHomotopy (G.op ⋙ Q) φ ψ).hom i j := by
  obtain rfl | h := eq_or_ne i (j + 1)
  swap
  · have hji : ¬ (ComplexShape.up ℕ).Rel j i := fun h' ↦ h h'.symm
    rw [Homotopy.zero _ i j hji, Homotopy.zero _ i j hji, zero_comp, comp_zero]
  -- Give the product explicitly: the native Čech term is this product only after unfolding.
  refine Pi.hom_ext (f := fun a : Fin (j + 1) → ι ↦
    Q.obj (op (G.obj (∏ᶜ fun l ↦ U (a l))))) _ _ fun a ↦ ?_
  refine ((Category.assoc _ _ _).trans (_ ≫= cechComplexCompIso_hom_f_π G U Q hG j a)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans
    (cechComplexMapHomotopy_hom_π_assoc Q _ _ j a _)).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (_ ≫= cechComplexMapHomotopy_hom_π (G.op ⋙ Q) φ ψ j a)).symm
  refine neg_sum_zsmul_comp_eq_comp_neg_sum_zsmul fun k ↦ ?_
  refine ((Category.assoc _ _ _).trans (_ ≫= (Q.map_comp _ _).symm)).trans ?_
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans
    (cechComplexCompIso_hom_f_π G V Q hV (j + 1) _ =≫ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (_ ≫= (Q.map_comp _ _))
  refine π_comp_map_eq_of_eq Q (funext fun l ↦ by split_ifs <;> rfl) _ _ fun l ↦ ?_
  let mapRef (ρ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V) :
      FormalCoproduct.mk _ (G.obj ∘ U) ⟶ FormalCoproduct.mk _ (G.obj ∘ V) :=
    ⟨ρ.f, fun i ↦ G.map (ρ.φ i)⟩
  let b := fun t : Fin (j + 2) ↦ (if t ≤ k.castSucc then φ else ψ).f (a (k.predAbove t))
  let b' := fun t : Fin (j + 2) ↦
    (if t ≤ k.castSucc then mapRef φ else mapRef ψ).f (a (k.predAbove t))
  let r := fun t : Fin (j + 2) ↦ Pi.π (fun i ↦ U (a i)) (k.predAbove t) ≫
    (if t ≤ k.castSucc then φ else ψ).φ (a (k.predAbove t))
  let r' := fun t : Fin (j + 2) ↦ Pi.π (fun i ↦ G.obj (U (a i))) (k.predAbove t) ≫
    (if t ≤ k.castSucc then mapRef φ else mapRef ψ).φ (a (k.predAbove t))
  simp only [Functor.op_map, Quiver.Hom.unop_op]
  -- Compute the product projections separately, before comparing their dependent codomains.
  have hleft : (Pi.lift (fun i ↦ G.map (Pi.π (fun t ↦ U (a t)) i)) ≫ Pi.lift r') ≫
      Pi.π (fun t ↦ G.obj (V (b' t))) l = G.map (Pi.π (fun t ↦ U (a t)) (k.predAbove l)) ≫
      (if l ≤ k.castSucc then mapRef φ else mapRef ψ).φ (a (k.predAbove l)) := by
    exact (Category.assoc _ _ _).trans ((_ ≫= Pi.lift_comp_π _ _).trans
      ((Category.assoc _ _ _).symm.trans (Pi.lift_comp_π _ _ =≫ _)))
  have hright : (G.map (Pi.lift r) ≫ Pi.lift (fun t ↦ G.map (Pi.π (fun i ↦ V (b i)) t))) ≫
      Pi.π (fun t ↦ G.obj (V (b t))) l = G.map (r l) := by
    simp only [Category.assoc, Pi.lift_comp_π, ← G.map_comp]
    exact G.congr_map (Pi.lift_comp_π _ _)
  refine (heq_of_eq hleft).trans (HEq.trans ?_ (heq_of_eq hright).symm)
  -- Mapping a refinement commutes with choosing its branch at this prism coordinate.
  have h : (if l ≤ k.castSucc then mapRef φ else mapRef ψ) =
      mapRef (if l ≤ k.castSucc then φ else ψ) := by
    split_ifs <;> rfl
  change G.map _ ≫ (if l ≤ k.castSucc then mapRef φ else mapRef ψ).φ _ ≍ G.map (r l)
  rw [h]
  exact heq_of_eq (G.map_comp _ _).symm

/-- Pullback carries the prism homotopy between two refinements to the prism homotopy between
their images under `G`. -/
@[reassoc]
theorem cechComplexPullbackAlong_f_comp_cechComplexMapHomotopy_hom
    {κ : Type w} {V : κ → C} (φ ψ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ V)
    (hV : ∀ (n : ℕ) (a : Fin (n + 1) → κ), IsIso (piComparison G fun j ↦ V (a j)))
    {P : Cᵒᵖ ⥤ A} (α : P ⟶ G.op ⋙ Q) (i j : ℕ) :
    (cechComplexPullbackAlong G V Q hV α).f i ≫ (cechComplexMapHomotopy Q
      (⟨φ.f, fun i ↦ G.map (φ.φ i)⟩ : FormalCoproduct.mk _ (G.obj ∘ U) ⟶
        FormalCoproduct.mk _ (G.obj ∘ V)) ⟨ψ.f, fun i ↦ G.map (ψ.φ i)⟩).hom i j =
      (cechComplexMapHomotopy P φ ψ).hom i j ≫ (cechComplexPullbackAlong G U Q hG α).f j := by
  rw [← cancel_mono ((cechComplexCompIso G U Q hG).hom.f j),
    Category.assoc, Category.assoc, cechComplexMapHomotopy_hom_comp_cechComplexCompIso_hom G U Q
      hG φ ψ hV,
    ← Category.assoc, ← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f,
    cechComplexPullbackAlong_comp_cechComplexCompIso_hom,
    cechComplexPullbackAlong_comp_cechComplexCompIso_hom]
  exact cechComplexMapHomotopy_hom_naturality P α φ ψ i j

variable [HasZeroObject A] {T : C} (hT : IsTerminal T) (hGT : IsTerminal (G.obj T))

/-- If `G` sends the terminal object `T` of `C` to a terminal object, the isomorphism of Čech
complexes `cechComplexCompIso` is compatible with the augmentations. -/
@[reassoc]
theorem cechAugmentation_comp_cechComplexCompIso_hom :
    cechAugmentation (fun i ↦ G.obj (U i)) hGT Q ≫ (cechComplexCompIso G U Q hG).hom =
      cechAugmentation U hT (G.op ⋙ Q) := by
  refine HomologicalComplex.from_single_hom_ext ?_
  rw [← cancel_mono (cechXIso U (G.op ⋙ Q) 0).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, cechComplexCompIso,
    HomologicalComplex.Hom.isoOfComponents_hom_f, Category.assoc, compXIso_hom_π]
  rw [← Category.assoc (cechXIso _ Q 0).hom, cechXIso_hom_π, cechXIso_hom_π]
  -- The restrictions have the same composite to the terminal object.
  exact (Category.assoc _ _ _).symm.trans <|
    (cechAugmentation_f_zero_comp_π _ hGT Q a =≫ _).trans <| (Q.map_comp _ _).symm.trans <|
      (congrArg (fun g ↦ Q.map (Quiver.Hom.op g)) (hGT.hom_ext _ _)).trans
        (cechAugmentation_f_zero_comp_π U hT (G.op ⋙ Q) a).symm

/-- The Čech pullback commutes with augmentation by sections over a terminal object
whose image is terminal. -/
@[reassoc]
theorem cechAugmentation_comp_cechComplexPullbackAlong {P : Cᵒᵖ ⥤ A}
    (α : P ⟶ G.op ⋙ Q) :
    cechAugmentation U hT P ≫ cechComplexPullbackAlong G U Q hG α =
      (CochainComplex.single₀ A).map (α.app (op T)) ≫
        cechAugmentation (G.obj ∘ U) hGT Q := by
  rw [← cancel_mono (cechComplexCompIso G U Q hG).hom]
  simp only [Category.assoc, cechComplexPullbackAlong_comp_cechComplexCompIso_hom]
  exact (cechAugmentation_naturality U hT P α).trans
    (_ ≫= (cechAugmentation_comp_cechComplexCompIso_hom G U Q hG hT hGT).symm)

variable [CategoryWithHomology A]

omit [HasZeroObject A] in
include hG in
/-- If `G` preserves the products of members of `U`, exactness of the Čech complex of
`G.op ⋙ Q` for `U` is equivalent to exactness of the Čech complex of `Q` for `G ∘ U`. -/
theorem exactAt_cechComplexFunctor_obj_comp_iff (n : ℕ) :
    ((cechComplexFunctor U).obj (G.op ⋙ Q)).ExactAt n ↔
      ((cechComplexFunctor (fun i ↦ G.obj (U i))).obj Q).ExactAt n :=
  (exactAt_iff_of_quasiIsoAt (cechComplexCompIso G U Q hG).hom n).symm

include hG in
/-- **Čech complexes along a functor preserving products.** Let `G : C ⥤ D` be a functor between
categories with finite products, let `U` be a family in `C` and let `Q` be a
presheaf on `D` with values in an abelian category. Suppose that `G` sends the terminal object `T`
of `C` to a terminal object, and that the canonical product comparison maps are invertible.
Then the augmented Čech complex of `G.op ⋙ Q` for `U` is exact if and
only if the augmented Čech complex of `Q` for the family `G ∘ U` is. -/
theorem quasiIso_cechAugmentation_op_comp_iff :
    QuasiIso (cechAugmentation U hT (G.op ⋙ Q)) ↔
      QuasiIso (cechAugmentation (fun i ↦ G.obj (U i)) hGT Q) := by
  rw [← cechAugmentation_comp_cechComplexCompIso_hom G U Q hG hT hGT]
  exact quasiIso_iff_comp_right _ _

end CategoryTheory.Functor
