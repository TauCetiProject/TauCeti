/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.DerivedTensor
public import TauCeti.Algebra.Homology.Monoidal.Braiding
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic

/-!
# Bilateral quasi-isomorphism invariance of K-flat tensor products

In an abelian braided monoidal preadditive category `C` satisfying the graded-tensor hypotheses of
`HomologicalComplex.monoidalCategory`, the Koszul braiding exchanges the two factors of the
totalized tensor product on `CochainComplex C ℤ`, so tensoring on the right with a K-flat complex
also preserves quasi-isomorphisms (`CochainComplex.quasiIso_tensorHom_id`,
`CochainComplex.quasiIso_whiskerRight`). Hence the tensor product of two quasi-isomorphisms
`f : K₁ ⟶ L₁` and `g : K₂ ⟶ L₂` is a quasi-isomorphism whenever `L₁` and `K₂` are K-flat
(`CochainComplex.quasiIso_tensorHom_of_isKFlat_right_left`) or `K₁` and `L₂` are K-flat
(`CochainComplex.quasiIso_tensorHom_of_isKFlat_left_right`). In particular the quasi-isomorphisms
between K-flat complexes form a monoidal class of morphisms
(`CochainComplex.KFlat.isMonoidal_quasiIso`).

When in addition `(CochainComplex.KFlat.localizerMorphism C).HasLeftResolutions` holds, every
arbitrary cochain complex admits a left resolution by a K-flat complex, so any quasi-isomorphism
between K-flat complexes remains a quasi-isomorphism after tensoring on either side with any
complex (`CochainComplex.quasiIso_tensorHom_id_of_isKFlat`,
`CochainComplex.quasiIso_id_tensorHom_of_isKFlat`), after tensoring with another quasi-isomorphism
(`CochainComplex.quasiIso_tensorHom_of_isKFlat_left`,
`CochainComplex.quasiIso_tensorHom_of_isKFlat_right`), and under termwise left or right tensoring
by any object of `C` (`CochainComplex.quasiIso_mapHomologicalComplex_tensorLeft_of_isKFlat`,
`CochainComplex.quasiIso_mapHomologicalComplex_tensorRight_of_isKFlat`). Under the
same hypothesis, the tensor product of an acyclic K-flat complex with any complex, on either side,
is acyclic (`CochainComplex.acyclic_tensorObj_of_isKFlat_left`,
`CochainComplex.acyclic_tensorObj_of_isKFlat_right`), and so are its termwise tensor products with
any object of `C` (`CochainComplex.acyclic_mapHomologicalComplex_tensorLeft_of_isKFlat`,
`CochainComplex.acyclic_mapHomologicalComplex_tensorRight_of_isKFlat`). Consequently, when
`HasDerivedCategory C` also holds, any quasi-isomorphism between K-flat complexes induces a natural
isomorphism of derived tensor endofunctors `CochainComplex.kFlatTensor`
(`CochainComplex.isIso_kFlatTensorMap`).

No boundedness or termwise flatness is required of either input. Complexes of modules over a
commutative ring and complexes of sheaves of modules over a sheaf of commutative rings satisfy
these hypotheses.

## References

* The Stacks Project, More on Algebra, Section 15.60, Tags 064L and 064M.
* J. Lipman, *Notes on derived functors and Grothendieck duality*, in *Foundations of Grothendieck
  duality for diagrams of schemes*, Lecture Notes in Math. 1960, Springer (2009), (2.5.7), for
  tensor products with acyclic K-flat complexes.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory

namespace CochainComplex

section Monoidal

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), GradedObject.HasTensor X₁ X₂]
  [∀ X₂, PreservesColimit (Functor.empty.{0} C) ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- Tensoring a quasi-isomorphism on the left with a K-flat complex via `◁` is a
quasi-isomorphism. -/
instance quasiIso_whiskerLeft (P : CochainComplex C ℤ) [P.IsKFlat]
    {A B : CochainComplex C ℤ} (f : A ⟶ B) [QuasiIso f] :
    QuasiIso (P ◁ f) := by
  rw [whiskerLeft_eq_mapBifunctorMap]
  exact inferInstanceAs (QuasiIso (tensorHom (𝟙 P) f))

section Braided

variable [BraidedCategory C]

/-- Tensoring on the right with a K-flat complex preserves quasi-isomorphisms. -/
instance quasiIso_tensorHom_id (A : CochainComplex C ℤ) [A.IsKFlat]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (tensorHom f (𝟙 A)) := by
  rw [HomologicalComplex.tensorHom, ← whiskerRight_eq_mapBifunctorMap]
  exact quasiIso_of_arrow_mk_iso (A ◁ f) (f ▷ A)
    (Arrow.isoMk (HomologicalComplex.tensorBraiding A K) (HomologicalComplex.tensorBraiding A L)
      (HomologicalComplex.tensorBraiding_hom_naturality (𝟙 A) f).symm)

/-- Tensoring a quasi-isomorphism on the right with a K-flat complex via `▷` is a
quasi-isomorphism. -/
instance quasiIso_whiskerRight (Q : CochainComplex C ℤ) [Q.IsKFlat]
    {K L : CochainComplex C ℤ} (f : K ⟶ L) [QuasiIso f] :
    QuasiIso (f ▷ Q) := by
  rw [whiskerRight_eq_mapBifunctorMap]
  exact inferInstanceAs (QuasiIso (tensorHom f (𝟙 Q)))

/-- The tensor product of two quasi-isomorphisms `f : K₁ ⟶ L₁` and `g : K₂ ⟶ L₂` is a
quasi-isomorphism whenever `L₁` and `K₂` are K-flat. -/
lemma quasiIso_tensorHom_of_isKFlat_right_left
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} [L₁.IsKFlat] [K₂.IsKFlat]
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) [QuasiIso f] [QuasiIso g] :
    QuasiIso (tensorHom f g) := by
  have h : tensorHom f g = tensorHom f (𝟙 K₂) ≫ tensorHom (𝟙 L₁) g := by
    simp [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp]
  rw [h]
  infer_instance

/-- The tensor product of two quasi-isomorphisms `f : K₁ ⟶ L₁` and `g : K₂ ⟶ L₂` is a
quasi-isomorphism whenever `K₁` and `L₂` are K-flat. -/
lemma quasiIso_tensorHom_of_isKFlat_left_right
    {K₁ L₁ K₂ L₂ : CochainComplex C ℤ} [K₁.IsKFlat] [L₂.IsKFlat]
    (f : K₁ ⟶ L₁) (g : K₂ ⟶ L₂) [QuasiIso f] [QuasiIso g] :
    QuasiIso (tensorHom f g) := by
  have h : tensorHom f g = tensorHom (𝟙 K₁) g ≫ tensorHom f (𝟙 L₂) := by
    simp [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp]
  rw [h]
  infer_instance

section HasLeftResolutions

variable [(KFlat.localizerMorphism C).HasLeftResolutions]

/-- A quasi-isomorphism between K-flat complexes stays a quasi-isomorphism after tensoring on the
right with an arbitrary, possibly unbounded, complex. -/
instance quasiIso_tensorHom_id_of_isKFlat
    {K L : CochainComplex C ℤ} [K.IsKFlat] [L.IsKFlat]
    (f : K ⟶ L) [QuasiIso f] (A : CochainComplex C ℤ) :
    QuasiIso (tensorHom f (𝟙 A)) := by
  let res : (KFlat.localizerMorphism C).LeftResolution A := Nonempty.some inferInstance
  let p := res.w
  have : IsKFlat ((KFlat.localizerMorphism C).functor.obj res.X₁) := by
    rw [KFlat.localizerMorphism_functor]; exact (kFlat_iff _).1 res.X₁.property
  have : QuasiIso p := (mem_quasiIso_iff _).1 res.hw
  have h : tensorHom (𝟙 K) p ≫ tensorHom f (𝟙 A) =
      tensorHom f (𝟙 _) ≫ tensorHom (𝟙 L) p := by
    simp [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp]
  apply (quasiIso_iff_comp_left (tensorHom (𝟙 K) p) _).1
  rw [h]
  infer_instance

/-- A quasi-isomorphism between K-flat complexes remains a quasi-isomorphism after tensoring on the
left with any, possibly unbounded, complex `A`. -/
instance quasiIso_id_tensorHom_of_isKFlat (A : CochainComplex C ℤ)
    {P Q : CochainComplex C ℤ} [P.IsKFlat] [Q.IsKFlat]
    (f : P ⟶ Q) [QuasiIso f] :
    QuasiIso (tensorHom (𝟙 A) f) := by
  rw [HomologicalComplex.tensorHom, ← whiskerLeft_eq_mapBifunctorMap]
  have : QuasiIso (f ▷ A) := by
    rw [whiskerRight_eq_mapBifunctorMap]
    exact inferInstanceAs (QuasiIso (tensorHom f (𝟙 A)))
  exact quasiIso_of_arrow_mk_iso (f ▷ A) (A ◁ f)
    (Arrow.isoMk (HomologicalComplex.tensorBraiding P A) (HomologicalComplex.tensorBraiding Q A)
      (HomologicalComplex.tensorBraiding_hom_naturality f (𝟙 A)).symm)

/-- Whiskering a quasi-isomorphism between K-flat complexes on the right by an arbitrary complex
gives a quasi-isomorphism. -/
instance quasiIso_whiskerRight_of_isKFlat
    {P Q : CochainComplex C ℤ} [P.IsKFlat] [Q.IsKFlat]
    (f : P ⟶ Q) [QuasiIso f] (A : CochainComplex C ℤ) :
    QuasiIso (f ▷ A) := by
  rw [whiskerRight_eq_mapBifunctorMap]
  exact inferInstanceAs (QuasiIso (tensorHom f (𝟙 A)))

/-- Whiskering a quasi-isomorphism between K-flat complexes on the left by an arbitrary complex
gives a quasi-isomorphism. -/
instance quasiIso_whiskerLeft_of_isKFlat (A : CochainComplex C ℤ)
    {P Q : CochainComplex C ℤ} [P.IsKFlat] [Q.IsKFlat]
    (f : P ⟶ Q) [QuasiIso f] :
    QuasiIso (A ◁ f) := by
  rw [whiskerLeft_eq_mapBifunctorMap]
  exact inferInstanceAs (QuasiIso (tensorHom (𝟙 A) f))

/-- Tensoring two quasi-isomorphisms of cochain complexes produces a quasi-isomorphism whenever the
left factors are K-flat. -/
lemma quasiIso_tensorHom_of_isKFlat_left
    {P₁ P₂ L₁ L₂ : CochainComplex C ℤ} [P₁.IsKFlat] [P₂.IsKFlat]
    (f₁ : P₁ ⟶ P₂) (f₂ : L₁ ⟶ L₂) [QuasiIso f₁] [QuasiIso f₂] :
    QuasiIso (tensorHom f₁ f₂) := by
  have h : tensorHom f₁ f₂ = tensorHom f₁ (𝟙 L₁) ≫ tensorHom (𝟙 P₂) f₂ := by
    simp [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp]
  rw [h]
  infer_instance

/-- Tensoring two quasi-isomorphisms of cochain complexes produces a quasi-isomorphism whenever the
right factors are K-flat. -/
lemma quasiIso_tensorHom_of_isKFlat_right
    {K₁ K₂ Q₁ Q₂ : CochainComplex C ℤ} [Q₁.IsKFlat] [Q₂.IsKFlat]
    (f₁ : K₁ ⟶ K₂) (f₂ : Q₁ ⟶ Q₂) [QuasiIso f₁] [QuasiIso f₂] :
    QuasiIso (tensorHom f₁ f₂) := by
  have h : tensorHom f₁ f₂ = tensorHom f₁ (𝟙 Q₁) ≫ tensorHom (𝟙 K₂) f₂ := by
    simp [HomologicalComplex.tensorHom, ← mapBifunctorMap_comp]
  rw [h]
  infer_instance

/-- Termwise left tensoring by an arbitrary object of `C` preserves quasi-isomorphisms between
K-flat complexes. -/
instance quasiIso_mapHomologicalComplex_tensorLeft_of_isKFlat (M : C)
    {P Q : CochainComplex C ℤ} [P.IsKFlat] [Q.IsKFlat]
    (g : P ⟶ Q) [QuasiIso g] :
    QuasiIso (((MonoidalCategory.tensorLeft M).mapHomologicalComplex (.up ℤ)).map g) := by
  let e := (MonoidalCategory.curriedTensor C).mapBifunctorSingleRowZeroNatIso M
  exact quasiIso_of_arrow_mk_iso
    (tensorHom (𝟙 ((single C (.up ℤ) 0).obj M)) g)
    (((MonoidalCategory.tensorLeft M).mapHomologicalComplex (.up ℤ)).map g)
    (Arrow.isoMk (e.app P) (e.app Q) (e.hom.naturality g).symm)

/-- Termwise right tensoring by an arbitrary object of `C` preserves quasi-isomorphisms between
K-flat complexes. -/
instance quasiIso_mapHomologicalComplex_tensorRight_of_isKFlat (M : C)
    {P Q : CochainComplex C ℤ} [P.IsKFlat] [Q.IsKFlat]
    (g : P ⟶ Q) [QuasiIso g] :
    QuasiIso (((MonoidalCategory.tensorRight M).mapHomologicalComplex (.up ℤ)).map g) := by
  let e := NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M) (.up ℤ)
  exact quasiIso_of_arrow_mk_iso
    (((MonoidalCategory.tensorLeft M).mapHomologicalComplex (.up ℤ)).map g)
    (((MonoidalCategory.tensorRight M).mapHomologicalComplex (.up ℤ)).map g)
    (Arrow.isoMk (e.app P) (e.app Q) (e.hom.naturality g).symm)

section Acyclic

omit [∀ X₂, PreservesColimit (Functor.empty.{0} C)
    ((MonoidalCategory.curriedTensor C).flip.obj X₂)]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

/-- The tensor product of an acyclic K-flat complex with an arbitrary, possibly unbounded, complex
on the right is acyclic. -/
theorem acyclic_tensorObj_of_isKFlat_left {P : CochainComplex C ℤ} [P.IsKFlat] (hP : P.Acyclic)
    (A : CochainComplex C ℤ) : (tensorObj P A).Acyclic := by
  -- For a K-flat resolution `Q` of `A`, there is a quasi-isomorphism `Q ⊗ P ≅ P ⊗ Q ⟶ P ⊗ A`,
  -- and `Q ⊗ P` is acyclic.
  obtain ⟨Q, π, _, _⟩ := exists_quasiIso_isKFlat_of_hasLeftResolutions A
  exact fun n ↦ (exactAt_iff_of_quasiIsoAt (tensorHom (𝟙 P) π) n).1
    ((IsKFlat.acyclic_tensor P hP n).of_iso (HomologicalComplex.tensorBraiding Q P))

/-- The tensor product of an acyclic K-flat complex with an arbitrary, possibly unbounded, complex
on the left is acyclic. -/
theorem acyclic_tensorObj_of_isKFlat_right (A : CochainComplex C ℤ) {P : CochainComplex C ℤ}
    [P.IsKFlat] (hP : P.Acyclic) : (tensorObj A P).Acyclic := fun n ↦
  (acyclic_tensorObj_of_isKFlat_left hP A n).of_iso (HomologicalComplex.tensorBraiding P A)

/-- Termwise left tensoring by an arbitrary object of `C` sends acyclic K-flat complexes to acyclic
complexes. -/
theorem acyclic_mapHomologicalComplex_tensorLeft_of_isKFlat (M : C)
    {P : CochainComplex C ℤ} [P.IsKFlat] (hP : P.Acyclic) :
    (((MonoidalCategory.tensorLeft M).mapHomologicalComplex (.up ℤ)).obj P).Acyclic := fun n ↦
  (acyclic_tensorObj_of_isKFlat_right ((single C (.up ℤ) 0).obj M) hP n).of_iso
    (((MonoidalCategory.curriedTensor C).mapBifunctorSingleRowZeroNatIso M).app P)

/-- Termwise right tensoring by an arbitrary object of `C` sends acyclic K-flat complexes to acyclic
complexes. -/
theorem acyclic_mapHomologicalComplex_tensorRight_of_isKFlat (M : C)
    {P : CochainComplex C ℤ} [P.IsKFlat] (hP : P.Acyclic) :
    (((MonoidalCategory.tensorRight M).mapHomologicalComplex (.up ℤ)).obj P).Acyclic := fun n ↦
  (acyclic_mapHomologicalComplex_tensorLeft_of_isKFlat M hP n).of_iso
    ((NatIso.mapHomologicalComplex (BraidedCategory.tensorLeftIsoTensorRight M) (.up ℤ)).app P)

end Acyclic

/-- A quasi-isomorphism between K-flat complexes induces an invertible natural transformation of
their derived tensor endofunctors on the unbounded derived category. -/
instance isIso_kFlatTensorMap [HasDerivedCategory C]
    {K L : CochainComplex C ℤ} [K.IsKFlat] [L.IsKFlat]
    (f : K ⟶ L) [QuasiIso f] : IsIso (kFlatTensorMap f) := by
  have : IsIso (Functor.whiskerRight
      ((CategoryTheory.MonoidalCategory.curriedTensor C).map₂CochainComplex.map f)
      DerivedCategory.Q) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro A
    simp only [whiskerRight_app, Functor.map₂HomologicalComplex_map_app,
      Functor.comp_obj, Functor.map₂HomologicalComplex_obj_obj]
    infer_instance
  rw [kFlatTensorMap_eq_liftNatTrans]
  exact (Localization.liftNatIso DerivedCategory.Q (quasiIso C (.up ℤ))
    _ _ K.kFlatTensor L.kFlatTensor (asIso (Functor.whiskerRight
      ((CategoryTheory.MonoidalCategory.curriedTensor C).map₂CochainComplex.map f)
      DerivedCategory.Q))).isIso_hom

end HasLeftResolutions

end Braided

end Monoidal

attribute [local instance] GradedObject.hasTensor₄ObjExt_of_hasGoodTensorTensor₂₃ in
/-- Quasi-isomorphisms between K-flat complexes are stable under tensoring with a K-flat complex on
either side. -/
instance KFlat.isMonoidal_quasiIso {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [BraidedCategory C]
    [∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y]
    [∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z] :
    (KFlat.quasiIso C).IsMonoidal where
  whiskerLeft K _ _ f hf := by
    have := (KFlat.quasiIso_iff f).1 hf
    exact (KFlat.quasiIso_iff _).2 (quasiIso_whiskerLeft K.obj f.hom)
  whiskerRight f hf K := by
    have := (KFlat.quasiIso_iff f).1 hf
    exact (KFlat.quasiIso_iff _).2 (quasiIso_whiskerRight K.obj f.hom)

end CochainComplex
