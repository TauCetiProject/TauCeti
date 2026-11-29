/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Preadditive.LiftToFinset
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# Tensoring with projective modules over preadditive categories

The coend tensor product with a projective module preserves monomorphisms in the other
variable. Tensoring with a representable computes evaluation. This extends to coproducts of
representables by exactness of coproducts of abelian groups, and then to their retracts.
A projective module over a small category is a retract of a coproduct of copies of the
Yoneda separator. For an essentially small category, restriction to a small model preserves
the coend tensor and lets the argument apply in the full module-value universe.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), 1–161,
  Proposition 10.1 and Corollary 10.2.
-/

public section

open CategoryTheory Limits Opposite
open CategoryTheory.Limits.CoproductsFromFiniteFiltered

universe w v u

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

section Coproduct

variable {ι : Type w}

section

variable [EssentiallySmall.{w} C]

private theorem epi_sigmaComparison_tensor_obj (G : ModCat.{w} Cᵒᵖ)
    (F : ι → ModCat.{w} C) : Epi (sigmaComparison (tensor.obj G) F) := by
  constructor
  intro A p q hpq
  apply tensorObj_hom_ext
  intro X x y
  let E := (additiveFunctor _ _).ι ⋙ (evaluation Cᵒᵖ AddCommGrpCat.{w}).obj (op X)
  let b := AddCommGrpCat.ofHom (tmulLinear (G := G) (F := ∐ F) X x).toAddMonoidHom
  have h : b ≫ p = b ≫ q := by
    apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit E F)
    intro i
    have hi := Sigma.ι (fun i ↦ tensorObj G (F i)) i ≫= hpq
    simp only [ι_comp_sigmaComparison_assoc] at hi
    ext t
    -- The cofan leg evaluates the coproduct injection at `X`.
    change p (tmul X x ((Sigma.ι F i).hom.app (op X) t)) =
      q (tmul X x ((Sigma.ι F i).hom.app (op X) t))
    simpa only [AddCommGrpCat.comp_apply, tensor_obj_map_tmul] using
      ConcreteCategory.congr_hom hi (tmul X x t)
  exact ConcreteCategory.congr_hom h y

private theorem epi_sigmaComparison_tensor_flip_obj (F : ModCat.{w} C)
    (G : ι → ModCat.{w} Cᵒᵖ) : Epi (sigmaComparison (tensor.flip.obj F) G) := by
  constructor
  intro A p q hpq
  apply tensorObj_hom_ext
  intro X x y
  let E := (additiveFunctor _ _).ι ⋙ (evaluation Cᵒᵖᵒᵖ AddCommGrpCat.{w}).obj (op (op X))
  let b := AddCommGrpCat.ofHom ((tmulLinear (G := ∐ G) (F := F) X).flip y).toAddMonoidHom
  have h : b ≫ p = b ≫ q := by
    apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit E G)
    intro i
    have hi := Sigma.ι (fun i ↦ (tensor.flip.obj F).obj (G i)) i ≫= hpq
    simp only [ι_comp_sigmaComparison_assoc] at hi
    ext t
    -- The cofan leg evaluates the coproduct injection at `op X`.
    change p (tmul X ((Sigma.ι G i).hom.app (op (op X)) t) y) =
      q (tmul X ((Sigma.ι G i).hom.app (op (op X)) t) y)
    have hi' : (tensor.map (Sigma.ι G i)).app F ≫ p =
        (tensor.map (Sigma.ι G i)).app F ≫ q := hi
    simpa only [AddCommGrpCat.comp_apply, tensor_map_app_tmul] using
      ConcreteCategory.congr_hom hi' (tmul X t y)
  exact ConcreteCategory.congr_hom h x

end

private theorem isIso_sigmaComparison_of_epi
    (T : ModCat.{w} C ⥤ AddCommGrpCat.{w}) [T.PreservesZeroMorphisms] (M : ι → ModCat.{w} C)
    [Epi (sigmaComparison T M)] : IsIso (sigmaComparison T M) := by
  classical
  let A := fun i ↦ T.obj (M i)
  have hπ (i : ι) : sigmaComparison T M ≫ T.map (Sigma.π M i) = Sigma.π A i := by
    apply Sigma.hom_ext
    intro j
    rw [ι_comp_sigmaComparison_assoc, ← T.map_comp, Sigma.ι_π, Sigma.ι_π]
    split
    · subst j
      simp
    · simp
  have : Mono (sigmaComparison T M) := by
    rw [AddCommGrpCat.mono_iff_injective, injective_iff_map_eq_zero]
    intro z hz
    have hzero (i : ι) : (Sigma.π A i) z = 0 := by
      rw [← hπ, AddCommGrpCat.comp_apply]
      exact (congrArg (T.map (Sigma.π M i)) hz).trans (map_zero _)
    -- Each element of the coproduct has a representative in a finite subsum.
    have hc := isColimitOfPreserves (forget AddCommGrpCat)
      (isColimitFiniteSubproductsCocone A)
    obtain ⟨s, t, ht⟩ := Types.jointly_surjective_of_isColimit hc z
    let B := ∐ fun a : s ↦ A a.val.as
    let y : B := t
    let leg : B ⟶ ∐ A := (finiteSubcoproductsCocone A).ι.app s
    have hy : leg y = z := ht
    have hleg : leg = ∑ a ∈ s.attach, Sigma.π _ a ≫ Sigma.ι A a.val.as :=
      finiteSubcoproductsCocone_ι_app_eq_sum A s
    have hcoord (a : s) : (Sigma.π (fun b : s ↦ A b.val.as) a) y = 0 := by
      have h : leg ≫ Sigma.π A a.val.as = Sigma.π (fun b : s ↦ A b.val.as) a := by
        rw [hleg, Preadditive.sum_comp]
        simp only [Category.assoc]
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          rw [Sigma.ι_π_of_ne _ (fun he ↦ hba (Subtype.ext (Discrete.ext he))), comp_zero]
        · simp
      rw [← h, AddCommGrpCat.comp_apply, hy]
      exact hzero a.val.as
    rw [← hy, hleg]
    let eval : (B ⟶ ∐ A) →+ (∐ A : AddCommGrpCat.{w}) :=
      (AddMonoidHom.eval y).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
    exact (map_sum eval _ _).trans (Finset.sum_eq_zero fun a _ ↦ by
      -- The homomorphism `eval` is evaluation at `y` on the underlying groups.
      change (Sigma.π (fun b : s ↦ A b.val.as) a ≫ Sigma.ι A a.val.as) y = 0
      rw [AddCommGrpCat.comp_apply, hcoord, map_zero])
  exact isIso_of_mono_of_epi _

private theorem preservesMonomorphisms_obj_coproduct {D : Type*} [Category* D]
    (T : ModCat.{w} C ⥤ D ⥤ AddCommGrpCat.{w}) (M : ι → ModCat.{w} C)
    [∀ X : D, (T.flip.obj X).PreservesZeroMorphisms]
    [∀ i, (T.obj (M i)).PreservesMonomorphisms]
    (hEpi : ∀ X : D, Epi (sigmaComparison (T.flip.obj X) M)) :
    (T.obj (∐ M)).PreservesMonomorphisms where
  preserves {X Y} f _ := by
    have := hEpi X
    have := hEpi Y
    have hX := isIso_sigmaComparison_of_epi (T.flip.obj X) M
    have hY := isIso_sigmaComparison_of_epi (T.flip.obj Y) M
    have h : sigmaComparison (T.flip.obj X) M ≫ (T.obj (∐ M)).map f =
        Limits.Sigma.map (fun i ↦ (T.obj (M i)).map f) ≫
          sigmaComparison (T.flip.obj Y) M := by
      apply Sigma.hom_ext
      intro i
      simp only [ι_comp_sigmaComparison_assoc, Limits.Sigma.ι_map_assoc, Functor.flip_obj_map]
      exact ((T.map (Sigma.ι M i)).naturality f).symm.trans
        (congrArg ((T.obj (M i)).map f ≫ ·) (ι_comp_sigmaComparison (T.flip.obj Y) M i).symm)
    have : Mono (sigmaComparison (T.flip.obj X) M ≫ (T.obj (∐ M)).map f) := by
      rw [h]
      infer_instance
    simpa using mono_comp (asIso (sigmaComparison (T.flip.obj X) M)).inv
      (sigmaComparison (T.flip.obj X) M ≫ (T.obj (∐ M)).map f)

end Coproduct

section Small

variable {S : Type v} [SmallCategory S] [Preadditive S]

private theorem preservesMonomorphisms_obj_of_projective_small {D : Type*} [Category* D]
    (T : ModCat.{v} S ⥤ D ⥤ AddCommGrpCat.{v})
    [∀ X : D, (T.flip.obj X).PreservesZeroMorphisms]
    [∀ s : S, (T.obj ((yoneda S).obj s)).PreservesMonomorphisms]
    (hEpi : ∀ {ι : Type v} (M : ι → ModCat.{v} S) (X : D),
      Epi (sigmaComparison (T.flip.obj X) M))
    (P : ModCat.{v} S) [Projective P] : (T.obj P).PreservesMonomorphisms := by
  let A := ∐ (yoneda S).obj
  have hA : IsSeparator A := isSeparating_yoneda.isSeparator_coproduct
  have : (T.obj A).PreservesMonomorphisms := preservesMonomorphisms_obj_coproduct T _ (hEpi _)
  let M : (A ⟶ P) → ModCat.{v} S := fun _ ↦ A
  have : (T.obj (∐ M)).PreservesMonomorphisms := preservesMonomorphisms_obj_coproduct T M (hEpi M)
  let p : ∐ M ⟶ P := Sigma.desc fun f ↦ f
  have : Epi p := (isSeparator_iff_epi A).1 hA P
  let r : Retract P (∐ M) := ⟨Projective.factorThru (𝟙 P) p, p, Projective.factorThru_comp _ _⟩
  exact Functor.PreservesMonomorphisms.ofRetract (r.map T)

/-- Tensoring with a projective right module over a small preadditive category preserves
monomorphisms of left modules. -/
private theorem preservesMonomorphisms_tensor_obj_of_projective_small (G : ModCat.{v} Sᵒᵖ)
    [Projective G] :
    (tensor.obj G).PreservesMonomorphisms := by
  have (X : Sᵒᵖ) : (tensor.obj ((yoneda Sᵒᵖ).obj X)).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (yonedaTensorIso X.unop).symm
  exact preservesMonomorphisms_obj_of_projective_small tensor
    (fun M X ↦ epi_sigmaComparison_tensor_flip_obj X M) G

/-- Tensoring with a projective left module over a small preadditive category preserves
monomorphisms of right modules. -/
private theorem preservesMonomorphisms_tensor_flip_obj_of_projective_small (F : ModCat.{v} S)
    [Projective F] :
    (tensor.flip.obj F).PreservesMonomorphisms := by
  have (X : S) : (tensor.flip.obj ((yoneda S).obj X)).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso (tensorYonedaIso X).symm
  exact preservesMonomorphisms_obj_of_projective_small tensor.flip
    (fun M X ↦ epi_sigmaComparison_tensor_obj X M) F

end Small

section Equivalence

variable {S : Type*} [Category* S] [Preadditive S]
  [EssentiallySmall.{w} S] [EssentiallySmall.{w} C]
  (e : S ≌ C) [e.functor.Additive] [e.inverse.Additive]

private abbrev restrictLeft : ModCat.{w} C ≌ ModCat.{w} S := by
  have : e.op.functor.Additive := Functor.op_additive e.functor
  have : e.op.inverse.Additive := Functor.op_additive e.inverse
  exact e.op.additiveCongrLeft.symm

private abbrev restrictRight : ModCat.{w} Cᵒᵖ ≌ ModCat.{w} Sᵒᵖ := by
  have : e.op.op.functor.Additive := Functor.op_additive e.functor.op
  have : e.op.op.inverse.Additive := Functor.op_additive e.inverse.op
  exact e.op.op.additiveCongrLeft.symm

private noncomputable def tensorRestrictHom (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    tensorObj ((restrictRight e).functor.obj G) ((restrictLeft e).functor.obj F) ⟶ tensorObj G F :=
  tensorDesc (fun X ↦ tmulLinear (e.functor.obj X))
    (fun _ _ f x y ↦ tmul_balance (e.functor.map f) x y)

private theorem tensorRestrictHom_tmul (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (X : S)
    (x : ((restrictRight e).functor.obj G).obj.obj (op (op X)))
    (y : ((restrictLeft e).functor.obj F).obj.obj (op X)) :
    tensorRestrictHom e G F (tmul X x y) = tmul (e.functor.obj X) x y :=
  tensorDesc_tmul (G := (restrictRight e).functor.obj G) (F := (restrictLeft e).functor.obj F)
    (fun Y ↦ tmulLinear (e.functor.obj Y)) _ X x y

private theorem isIso_tensorRestrictHom (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    IsIso (tensorRestrictHom e G F) := by
  let J := tensorDiagram G F
  let K := tensorDiagram ((restrictRight e).functor.obj G) ((restrictLeft e).functor.obj F)
  let H := e.op.functor
  let L := (((Functor.whiskeringLeft₂ _).obj H.op).obj H).obj J
  let T := ((objectwiseTensor (AddCommGrpCat.{w} × AddCommGrpCat.{w})).obj
    (CategoryTheory.Prod.fst _ _)).obj (CategoryTheory.Prod.snd _ _)
  -- Currying this pointwise tensor commutes with restriction in the two diagram variables.
  let i : K ≅ L := Functor.curryObjProdComp H.op H ((G.obj.prod F.obj) ⋙ T)
  let c : Cowedge L := colimit.cocone (multispanIndexCoend L).multispan
  let hc : IsColimit c := colimit.isColimit (multispanIndexCoend L).multispan
  let hc' := c.isColimitOfWhiskerEquivalence (e := e.op) hc
  let j : coend K ≅ coend L := (coendFunctor _ _).mapIso i
  let k : coend L ≅ coend J :=
    hc'.coconePointUniqueUpToIso (colimit.isColimit (multispanIndexCoend J).multispan)
  let iso : tensorObj ((restrictRight e).functor.obj G) ((restrictLeft e).functor.obj F) ≅
      tensorObj G F := j ≪≫ k
  have he (X : S) :
      coend.ι K (op X) ≫ iso.hom = coend.ι J (op (e.functor.obj X)) := by
    have hj : coend.ι K (op X) ≫ j.hom = coend.ι L (op X) := by
      -- The coend functor maps a diagram isomorphism to the map induced by its hom.
      change coend.ι K (op X) ≫ coend.map i.hom = coend.ι L (op X)
      rw [coend.ι_map]
      have hi : (i.hom.app (op (op X))).app (op X) = 𝟙 _ := rfl
      rw [hi]
      exact Category.id_comp (coend.ι L (op X))
    have hk := hc'.comp_coconePointUniqueUpToIso_hom
      (colimit.isColimit (multispanIndexCoend J).multispan) (.right (op (e.functor.obj X)))
    have hπ : (c.ofWhiskerEquivalence (e := e.op)).π (op (e.functor.obj X)) =
        coend.ι L (op X) := Cowedge.ofWhiskerEquivalence_π_obj (e := e.op) c (op X)
    let postcompose (m : (K.obj (op (op X))).obj (op X) ⟶ coend L) := m ≫ k.hom
    exact (Category.assoc (coend.ι K (op X)) j.hom k.hom).symm.trans
      ((congrArg postcompose hj).trans ((congrArg postcompose hπ).symm.trans hk))
  have h : tensorRestrictHom e G F = iso.hom := by
    apply tensorObj_hom_ext
    intro X x y
    rw [tensorRestrictHom_tmul e G F, tmul_eq_coend_ι]
    exact (tmul_eq_coend_ι (G := G) (F := F) (e.functor.obj X) x y).trans
      (ConcreteCategory.congr_hom (he X) (TensorProduct.tmul ℤ x y)).symm
  rw [h]
  infer_instance

private theorem tensorRestrictHom_naturality_left (G : ModCat.{w} Cᵒᵖ)
    {F F' : ModCat.{w} C} (f : F ⟶ F') :
    (tensor.obj ((restrictRight e).functor.obj G)).map ((restrictLeft e).functor.map f) ≫
        tensorRestrictHom e G F' = tensorRestrictHom e G F ≫ (tensor.obj G).map f := by
  apply tensorObj_hom_ext
  intro X x y
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, tensor_obj_map_tmul,
    tensorRestrictHom_tmul e G F', tensorRestrictHom_tmul e G F]
  exact (tensor_obj_map_tmul G f (e.functor.obj X) x y).symm

private theorem tensorRestrictHom_naturality_right {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G')
    (F : ModCat.{w} C) :
    (tensor.map ((restrictRight e).functor.map g)).app ((restrictLeft e).functor.obj F) ≫
        tensorRestrictHom e G' F = tensorRestrictHom e G F ≫ (tensor.map g).app F := by
  apply tensorObj_hom_ext
  intro X x y
  rw [AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply, tensor_map_app_tmul,
    tensorRestrictHom_tmul e G' F, tensorRestrictHom_tmul e G F]
  exact (tensor_map_app_tmul g F (e.functor.obj X) x y).symm

end Equivalence

section EssentiallySmall

variable [EssentiallySmall.{w} C]

/-- Tensoring with a projective right module preserves monomorphisms of left modules. -/
instance preservesMonomorphisms_tensor_obj_of_projective (G : ModCat.{w} Cᵒᵖ) [Projective G] :
    (tensor.obj G).PreservesMonomorphisms where
  preserves {F F'} f _ := by
    let e := (equivSmallModel.{w} C).symm
    let : Preadditive (SmallModel.{w} C) := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
    have : e.functor.Additive := e.fullyFaithfulFunctor.additive_ofFullyFaithful
    have : e.inverse.Additive := e.additive_inverse_of_FullyFaithful
    let G' := (restrictRight e).functor.obj G
    have : Projective G' := ((restrictRight e).map_projective_iff G).2 inferInstance
    have := preservesMonomorphisms_tensor_obj_of_projective_small G'
    have := isIso_tensorRestrictHom e G F
    have := isIso_tensorRestrictHom e G F'
    have hm : Mono (tensorRestrictHom e G F ≫ (tensor.obj G).map f) := by
      rw [← tensorRestrictHom_naturality_left]
      infer_instance
    simpa using mono_comp (asIso (tensorRestrictHom e G F)).inv
      (tensorRestrictHom e G F ≫ (tensor.obj G).map f)

/-- Tensoring with a projective left module preserves monomorphisms of right modules. -/
instance preservesMonomorphisms_tensor_flip_obj_of_projective (F : ModCat.{w} C) [Projective F] :
    (tensor.flip.obj F).PreservesMonomorphisms where
  preserves {G G'} g _ := by
    let e := (equivSmallModel.{w} C).symm
    let : Preadditive (SmallModel.{w} C) := Preadditive.ofFullyFaithful e.fullyFaithfulFunctor
    have : e.functor.Additive := e.fullyFaithfulFunctor.additive_ofFullyFaithful
    have : e.inverse.Additive := e.additive_inverse_of_FullyFaithful
    let F' := (restrictLeft e).functor.obj F
    have : Projective F' := ((restrictLeft e).map_projective_iff F).2 inferInstance
    have := preservesMonomorphisms_tensor_flip_obj_of_projective_small F'
    have := isIso_tensorRestrictHom e G F
    have := isIso_tensorRestrictHom e G' F
    have hm : Mono (tensorRestrictHom e G F ≫ (tensor.map g).app F) := by
      rw [← tensorRestrictHom_naturality_right]
      have : Mono ((tensor.map ((restrictRight e).functor.map g)).app F') := by
        simpa only [Functor.flip_obj_map] using
          (tensor.flip.obj F').map_mono ((restrictRight e).functor.map g)
      exact mono_comp _ _
    simpa using mono_comp (asIso (tensorRestrictHom e G F)).inv
      (tensorRestrictHom e G F ≫ (tensor.map g).app F)

end EssentiallySmall

end TauCeti.ModCat
