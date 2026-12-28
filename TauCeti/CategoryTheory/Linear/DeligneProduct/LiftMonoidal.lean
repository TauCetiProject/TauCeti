/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.DeligneProduct.Monoidal
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Functoriality
public import TauCeti.CategoryTheory.Linear.DeligneProduct.Restriction
public import TauCeti.CategoryTheory.Monoidal.Envelope.Mat.Lift
public import TauCeti.CategoryTheory.Monoidal.Functor.Restriction
public import TauCeti.CategoryTheory.Monoidal.Whiskering

/-!
# Monoidal extensions from the Deligne tensor product

An additive bilinear functor whose uncurrying is strong monoidal extends first to the linear
tensor product and then to the finite Deligne product as a strong monoidal functor. The second
extension reuses the existing monoidal lift to the matrix category.

## Main declarations

* `TauCeti.LinearTensor.instMonoidalLift` extends the monoidal structure to the linear tensor
  product.
* `TauCeti.LinearTensor.isMonoidal_ext_hom` and
  `TauCeti.LinearTensor.isMonoidal_liftUnique_hom` give monoidal uniqueness from a monoidal
  restriction comparison.
* `TauCeti.DeligneProduct.instMonoidalLift` extends it to the finite Deligne product.
* `TauCeti.DeligneProduct.isMonoidal_ext_hom` and
  `TauCeti.DeligneProduct.isMonoidal_liftUnique_hom` give finite-family monoidal uniqueness.
* `TauCeti.DeligneProduct.lift_ε_comp_π` and `TauCeti.DeligneProduct.lift_μ_comp_π` compute the
  finite-family comparisons entrywise.
* `TauCeti.LinearTensor.instMonoidalMap` is the factorwise strong monoidal functor induced by two
  linear strong monoidal functors.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§1.11 and 4.6.
  EGNO works with locally finite abelian categories and right-exact bilinear functors. The
  construction here has the more elementary split-additive scope: finite formal biproducts over
  linear categories. Thus EGNO motivates the universal and monoidal pattern, while the present
  results do not assert its abelian or right-exact hypotheses and conclusions.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory Preadditive

universe w v₁ v₂ v₃ u₁ u₂ u₃

private theorem isMonoidal_comp_explicit {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] {F G H : A ⥤ B}
    [F.LaxMonoidal] [G.LaxMonoidal] [H.LaxMonoidal] (α : F ⟶ G) (β : G ⟶ H)
    (hα : NatTrans.IsMonoidal α) (hβ : NatTrans.IsMonoidal β) :
    NatTrans.IsMonoidal (α ≫ β) := by
  let _ : NatTrans.IsMonoidal α := hα
  let _ : NatTrans.IsMonoidal β := hβ
  infer_instance

namespace TauCeti.LinearTensor

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear k E]
  (F : C ⥤ D ⥤ E) [F.Additive] [F.Linear k] [∀ X, (F.obj X).Additive]
  [∀ X, (F.obj X).Linear k]

section LaxMonoidal

variable [(Functor.uncurry.obj F).LaxMonoidal]

/-- The unit comparison of the ordinary-product functor, typed for its linear-tensor extension.
This named, exposed wrapper supplies the expected endpoint types to the structure literal below;
its body is the comparison itself, so the public computation theorem reduces directly. -/
@[expose] def liftε : 𝟙_ E ⟶ (lift k F).obj (𝟙_ (LinearTensor k C D)) :=
  Functor.LaxMonoidal.ε (Functor.uncurry.obj F)

/-- The tensor comparison of the ordinary-product functor, typed for its linear-tensor extension.
As for `liftε`, this exposed wrapper only resolves endpoint types for the structure literal. -/
@[expose] def liftμ (P Q : LinearTensor k C D) :
    (lift k F).obj P ⊗ (lift k F).obj Q ⟶ (lift k F).obj (P ⊗ Q) :=
  Functor.LaxMonoidal.μ (Functor.uncurry.obj F) (P.fst, P.snd) (Q.fst, Q.snd)

omit [MonoidalLinear k E] in
/-- Naturality of the lifted tensor comparison in its left argument. -/
theorem liftμ_natural_left {P Q : LinearTensor k C D} (t : P ⟶ Q)
    (R : LinearTensor k C D) :
    (lift k F).map t ▷ (lift k F).obj R ≫ liftμ F Q R =
      liftμ F P R ≫ (lift k F).map (t ▷ R) := by
  obtain ⟨X, Y⟩ := P
  obtain ⟨X', Y'⟩ := Q
  obtain ⟨Z, W⟩ := R
  induction t using hom_induction_on with
  | add _ _ h₁ h₂ =>
      simp only [Functor.map_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp,
        Preadditive.comp_add, h₁, h₂]
  | tmul f g =>
      rw [tmul_whiskerRight, lift_map_tmul, lift_map_tmul]
      exact Functor.LaxMonoidal.μ_natural_left (Functor.uncurry.obj F)
        ((f, g) : (X, Y) ⟶ (X', Y')) (Z, W)

omit [MonoidalLinear k E] in
/-- Naturality of the lifted tensor comparison in its right argument. -/
theorem liftμ_natural_right (P : LinearTensor k C D)
    {Q R : LinearTensor k C D} (t : Q ⟶ R) :
    (lift k F).obj P ◁ (lift k F).map t ≫ liftμ F P R =
      liftμ F P Q ≫ (lift k F).map (P ◁ t) := by
  obtain ⟨X, Y⟩ := P
  obtain ⟨Z, W⟩ := Q
  obtain ⟨Z', W'⟩ := R
  induction t using hom_induction_on with
  | add _ _ h₁ h₂ =>
      simp only [Functor.map_add, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
        Preadditive.comp_add, h₁, h₂]
  | tmul f g =>
      rw [whiskerLeft_tmul, lift_map_tmul, lift_map_tmul]
      exact Functor.LaxMonoidal.μ_natural_right (Functor.uncurry.obj F) (X, Y)
        ((f, g) : (Z, W) ⟶ (Z', W'))

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- Associativity of the lifted tensor comparison. -/
theorem liftμ_associativity (P Q R : LinearTensor k C D) :
    liftμ F P Q ▷ (lift k F).obj R ≫ liftμ F (P ⊗ Q) R ≫
        (lift k F).map (α_ P Q R).hom =
      (α_ ((lift k F).obj P) ((lift k F).obj Q) ((lift k F).obj R)).hom ≫
        (lift k F).obj P ◁ liftμ F Q R ≫ liftμ F P (Q ⊗ R) := by
  rw [associator_def, isoMk_hom, lift_map_tmul]
  exact Functor.LaxMonoidal.associativity (Functor.uncurry.obj F)
    (P.fst, P.snd) (Q.fst, Q.snd) (R.fst, R.snd)

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- Left unitality of the lifted tensor comparison. -/
theorem liftμ_left_unitality (P : LinearTensor k C D) :
    (λ_ ((lift k F).obj P)).hom =
      liftε F ▷ (lift k F).obj P ≫ liftμ F (𝟙_ (LinearTensor k C D)) P ≫
        (lift k F).map (λ_ P).hom := by
  rw [leftUnitor_def, isoMk_hom, lift_map_tmul]
  exact Functor.LaxMonoidal.left_unitality (Functor.uncurry.obj F) (P.fst, P.snd)

omit [MonoidalPreadditive E] [MonoidalLinear k E] in
/-- Right unitality of the lifted tensor comparison. -/
theorem liftμ_right_unitality (P : LinearTensor k C D) :
    (ρ_ ((lift k F).obj P)).hom =
      (lift k F).obj P ◁ liftε F ≫ liftμ F P (𝟙_ (LinearTensor k C D)) ≫
        (lift k F).map (ρ_ P).hom := by
  rw [rightUnitor_def, isoMk_hom, lift_map_tmul]
  exact Functor.LaxMonoidal.right_unitality (Functor.uncurry.obj F) (P.fst, P.snd)

end LaxMonoidal

/-- The linear-tensor extension of a lax monoidal bilinear functor is lax monoidal. -/
instance instLaxMonoidalLift [(Functor.uncurry.obj F).LaxMonoidal] : (lift k F).LaxMonoidal where
  ε := liftε F
  μ := liftμ F
  μ_natural_left := fun t R ↦ liftμ_natural_left F t R
  μ_natural_right := fun P t ↦ liftμ_natural_right F P t
  associativity := liftμ_associativity F
  left_unitality := liftμ_left_unitality F
  right_unitality := liftμ_right_unitality F

omit [MonoidalLinear k E] in
/-- The unit comparison of the linear-tensor extension is the supplied unit comparison. -/
@[simp]
theorem lift_ε [(Functor.uncurry.obj F).LaxMonoidal] :
    Functor.LaxMonoidal.ε (lift k F) = Functor.LaxMonoidal.ε (Functor.uncurry.obj F) :=
  rfl

omit [MonoidalLinear k E] in
/-- The tensor comparisons of the linear-tensor extension are the supplied comparisons. -/
@[simp]
theorem lift_μ [(Functor.uncurry.obj F).LaxMonoidal] (P Q : LinearTensor k C D) :
    Functor.LaxMonoidal.μ (lift k F) P Q =
      Functor.LaxMonoidal.μ (Functor.uncurry.obj F) (P.fst, P.snd) (Q.fst, Q.snd) :=
  rfl

/-- The linear-tensor extension of a strong monoidal bilinear functor is strong monoidal. -/
instance instMonoidalLift [(Functor.uncurry.obj F).Monoidal] : (lift k F).Monoidal :=
  have : IsIso (Functor.LaxMonoidal.ε (lift k F)) :=
    inferInstanceAs (IsIso (Functor.LaxMonoidal.ε (Functor.uncurry.obj F)))
  have (P Q : LinearTensor k C D) : IsIso (Functor.LaxMonoidal.μ (lift k F) P Q) :=
    inferInstanceAs (IsIso (Functor.LaxMonoidal.μ (Functor.uncurry.obj F)
      (P.fst, P.snd) (Q.fst, Q.snd)))
  { Functor.Monoidal.ofLaxMonoidal (lift k F) with toLaxMonoidal := inferInstance }

omit [MonoidalLinear k E] in
/-- The inverse unit comparison of the linear-tensor extension is the supplied inverse. -/
@[simp]
theorem lift_η [(Functor.uncurry.obj F).Monoidal] :
    Functor.OplaxMonoidal.η (lift k F) = Functor.OplaxMonoidal.η (Functor.uncurry.obj F) :=
  (Functor.Monoidal.inv_ε (lift k F)).symm.trans
    (Functor.Monoidal.inv_ε (Functor.uncurry.obj F))

omit [MonoidalLinear k E] in
/-- The inverse tensor comparisons of the linear-tensor extension are the supplied inverses. -/
@[simp]
theorem lift_δ [(Functor.uncurry.obj F).Monoidal] (P Q : LinearTensor k C D) :
    Functor.OplaxMonoidal.δ (lift k F) P Q =
      Functor.OplaxMonoidal.δ (Functor.uncurry.obj F) (P.fst, P.snd) (Q.fst, Q.snd) :=
  (Functor.Monoidal.inv_μ (lift k F) P Q).symm.trans
    (Functor.Monoidal.inv_μ (Functor.uncurry.obj F) (P.fst, P.snd) (Q.fst, Q.snd))

/-- The existing restriction isomorphism for the linear-tensor extension is monoidal after
uncurrying. -/
instance isMonoidal_uncurryBifunctorCompLiftIso_hom
    [(Functor.uncurry.obj F).LaxMonoidal] :
    NatTrans.IsMonoidal (uncurryBifunctorCompLiftIso (k := k) F).hom where
  unit := by
    simp [uncurryBifunctorCompLiftIso, Functor.LaxMonoidal.comp_ε]
  tensor P Q := by
    simp [uncurryBifunctorCompLiftIso, Functor.LaxMonoidal.comp_μ]

/-- The existing extension of an isomorphism between restrictions is monoidal when the
uncurried restriction isomorphism is monoidal. -/
instance isMonoidal_ext_hom {G H : LinearTensor k C D ⥤ E} [G.Additive] [H.Additive]
    [G.LaxMonoidal] [H.LaxMonoidal]
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj G ≅
      bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj H)
    [hα : NatTrans.IsMonoidal (uncurryRestrictionIso α).hom] :
    NatTrans.IsMonoidal (ext α).hom := by
  let P := Functor.uncurry.obj (bifunctor k C D)
  have hP : P.essImage.retractClosure = ⊤ := by
    apply le_antisymm le_top
    intro X _
    apply ObjectProperty.le_retractClosure
    exact ⟨(X.fst, X.snd), ⟨Iso.refl X⟩⟩
  apply (NatTrans.isMonoidal_whiskerLeft_iff_of_retractClosure_eq_top
    hP (ext α).hom).1
  rw [show Functor.whiskerLeft P (ext α).hom = (uncurryRestrictionIso α).hom by
    ext X
    exact (ext_hom_app α (⟨X.fst, X.snd⟩ : LinearTensor k C D)).trans
      (uncurryRestrictionIso_hom_app α (X.fst, X.snd)).symm]
  exact hα

/-- The existing uniqueness comparison is monoidal when its supplied restriction comparison is
monoidal on the ordinary product. -/
instance isMonoidal_liftUnique_hom [(Functor.uncurry.obj F).LaxMonoidal]
    (L : LinearTensor k C D ⥤ E) [L.Additive] [L.LaxMonoidal]
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj L ≅ F)
    [NatTrans.IsMonoidal (liftUniqueRestrictionIso F L α).hom] :
    NatTrans.IsMonoidal (liftUnique F L α).hom := by
  exact isMonoidal_ext_hom
    (hα := inferInstanceAs
      (NatTrans.IsMonoidal (liftUniqueRestrictionIso F L α).hom))
    (α ≪≫ (bifunctorCompLiftIso k F).symm)

end TauCeti.LinearTensor

namespace TauCeti.DeligneProduct

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {E : Type (max u₁ u₂)} [Category.{max v₁ v₂} E] [Preadditive E] [Linear k E]
  [HasFiniteBiproducts E] [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]
  (F : C ⥤ D ⥤ E) [F.Additive] [F.Linear k] [∀ X, (F.obj X).Additive]
  [∀ X, (F.obj X).Linear k]

/-- The finite Deligne extension transports the existing strong monoidal matrix extension across
the canonical comparison, rather than duplicating the matrix construction. -/
instance instMonoidalLift [(Functor.uncurry.obj F).Monoidal] : (lift k F).Monoidal :=
  inferInstanceAs ((Mat_.lift (LinearTensor.lift k F)).Monoidal)

/-- The inverse of the comparison with the biproduct lift is monoidal by construction of the
transported structure on the existing Deligne lift. -/
instance isMonoidal_liftComparison_inv [(Functor.uncurry.obj F).Monoidal] :
    NatTrans.IsMonoidal (liftComparison (k := k) F).symm.hom :=
  Mat_.isMonoidal_liftComparison_inv (LinearTensor.lift k F)

/-- The comparison with the biproduct lift is a monoidal natural isomorphism. -/
instance isMonoidal_liftComparison_hom [(Functor.uncurry.obj F).Monoidal] :
    NatTrans.IsMonoidal (liftComparison (k := k) F).hom :=
  Mat_.isMonoidal_liftComparison_hom (LinearTensor.lift k F)

omit [MonoidalLinear k E] in
/-- The unit comparison of the finite Deligne extension, on its unique family entry. -/
@[reassoc]
theorem lift_ε_comp_π [(Functor.uncurry.obj F).Monoidal] :
    Functor.LaxMonoidal.ε (lift k F) ≫ liftπ F (𝟙_ (DeligneProduct k C D)) PUnit.unit =
      Functor.LaxMonoidal.ε (LinearTensor.lift k F) :=
  Mat_.lift_ε_comp_π (LinearTensor.lift k F)

omit [MonoidalLinear k E] in
/-- The inverse unit comparison of the finite Deligne extension, on its unique family entry. -/
theorem lift_η_eq_π_comp [(Functor.uncurry.obj F).Monoidal] :
    Functor.OplaxMonoidal.η (lift k F) =
      liftπ F (𝟙_ (DeligneProduct k C D)) PUnit.unit ≫
        Functor.OplaxMonoidal.η (LinearTensor.lift k F) :=
  Mat_.lift_η_eq_π_comp (LinearTensor.lift k F)

omit [MonoidalLinear k E] in
/-- Every finite-family entry of the tensor comparison is the supplied pair tensorator. -/
@[reassoc]
theorem lift_μ_comp_π [(Functor.uncurry.obj F).Monoidal]
    (M N : DeligneProduct k C D) (p : M.ι × N.ι) :
    Functor.LaxMonoidal.μ (lift k F) M N ≫
        liftπ F (M ⊗ N) p =
      (liftπ F M p.1 ⊗ₘ liftπ F N p.2) ≫
        Functor.LaxMonoidal.μ (LinearTensor.lift k F) (M.X p.1) (N.X p.2) :=
  Mat_.lift_μ_comp_π (LinearTensor.lift k F) M N p

omit [MonoidalLinear k E] in
/-- Every finite-family projection of the inverse tensor comparison is the supplied inverse
pair tensorator. -/
@[reassoc]
theorem lift_δ_comp_tensor_π [(Functor.uncurry.obj F).Monoidal]
    (M N : DeligneProduct k C D) (p : M.ι × N.ι) :
    Functor.OplaxMonoidal.δ (lift k F) M N ≫
        (liftπ F M p.1 ⊗ₘ liftπ F N p.2) =
      liftπ F (M ⊗ N) p ≫
        Functor.OplaxMonoidal.δ (LinearTensor.lift k F) (M.X p.1) (N.X p.2) :=
  Mat_.lift_δ_comp_tensor_π (LinearTensor.lift k F) M N p

/-- The existing restriction isomorphism for the finite Deligne extension is monoidal after
uncurrying. -/
instance isMonoidal_uncurryBifunctorCompLiftIso_hom
    [(Functor.uncurry.obj F).Monoidal] :
    NatTrans.IsMonoidal (uncurryBifunctorCompLiftIso (k := k) F).hom := by
  -- The exposed composite is typed through the definitional identification of
  -- `Functor.uncurry.obj (bifunctor k C D)` with
  -- `Functor.uncurry.obj (LinearTensor.bifunctor k C D) ⋙ Mat_.embedding _`, so it is not
  -- type-correct at reducible transparency and `Iso.trans_hom` cannot split it by rewriting.
  -- `change` displays the four factors; each is monoidal by an existing instance.
  change NatTrans.IsMonoidal
    ((Functor.isoWhiskerLeft (Functor.uncurry.obj (bifunctor k C D))
        (liftComparison F)).hom ≫
      (Functor.associator (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
        (Mat_.embedding (LinearTensor k C D))
        (LinearTensor.lift k F).liftToBiproducts).hom ≫
      (Functor.isoWhiskerLeft (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
        (Functor.embeddingLiftToBiproductsIso (LinearTensor.lift k F))).hom ≫
      (LinearTensor.uncurryBifunctorCompLiftIso F).hom)
  have h : NatTrans.IsMonoidal
      ((Functor.associator (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
          (Mat_.embedding (LinearTensor k C D))
          (LinearTensor.lift k F).liftToBiproducts).hom ≫
        (Functor.isoWhiskerLeft (Functor.uncurry.obj (LinearTensor.bifunctor k C D))
          (Functor.embeddingLiftToBiproductsIso (LinearTensor.lift k F))).hom ≫
        (LinearTensor.uncurryBifunctorCompLiftIso F).hom) := by infer_instance
  exact isMonoidal_comp_explicit _ _
    (NatTrans.IsMonoidal.whiskerLeft (liftComparison F).hom) h

/-- The original finite Deligne restriction isomorphism is monoidal after uncurrying. -/
instance isMonoidal_originalBifunctorCompLiftIso_hom
    [(Functor.uncurry.obj F).Monoidal] :
    NatTrans.IsMonoidal
      ((Functor.uncurryObjCompIso (bifunctor k C D) (lift k F)).symm ≪≫
        Functor.uncurry.mapIso (bifunctorCompLiftIso k F)).hom := by
  rw [← uncurryBifunctorCompLiftIso_eq]
  infer_instance

/-- The existing finite-family extension of a restriction isomorphism is monoidal when the
uncurried restriction isomorphism is monoidal. -/
instance isMonoidal_ext_hom {G H : DeligneProduct k C D ⥤ E} [G.Additive] [H.Additive]
    [G.LaxMonoidal] [H.LaxMonoidal]
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj G ≅
      bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj H)
    [hα : NatTrans.IsMonoidal (uncurryRestrictionIso α).hom] :
    NatTrans.IsMonoidal (ext α).hom := by
  -- `α` is typed with the Deligne pair functor, which is the linear-tensor pair functor followed by
  -- `Mat_.embedding`; naming the restricted functors once lets `α` be read as a linear-tensor
  -- restriction comparison, after which `ext α` is `Mat_.ext (LinearTensor.ext α)`.
  have := LinearTensor.isMonoidal_ext_hom (k := k)
    (G := Mat_.embedding (LinearTensor k C D) ⋙ G)
    (H := Mat_.embedding (LinearTensor k C D) ⋙ H) α
  exact Mat_.isMonoidal_ext_hom _

/-- The existing finite Deligne uniqueness comparison is monoidal when its prescribed
restriction comparison is monoidal on the ordinary product. -/
instance isMonoidal_liftUnique_hom [(Functor.uncurry.obj F).Monoidal]
    (L : DeligneProduct k C D ⥤ E) [L.Additive] [L.LaxMonoidal]
    (α : bifunctor k C D ⋙ (Functor.whiskeringRight D _ E).obj L ≅ F)
    [hα : NatTrans.IsMonoidal
      (uncurryRestrictionIso (α ≪≫ (bifunctorCompLiftIso k F).symm)).hom] :
    NatTrans.IsMonoidal (TauCeti.DeligneProduct.liftUnique F L α).hom := by
  exact isMonoidal_ext_hom (hα := hα)
    (α ≪≫ (bifunctorCompLiftIso k F).symm)

end TauCeti.DeligneProduct

namespace TauCeti.LinearTensor

section FactorwiseMap

variable {k : Type w} [CommSemiring k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D]
  {C' : Type u₃} [Category.{v₃} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [MonoidalPreadditive C'] [MonoidalLinear k C']
  {D' : Type*} [Category D'] [Preadditive D'] [Linear k D'] [MonoidalCategory D']
  [MonoidalPreadditive D'] [MonoidalLinear k D']
  (F : C ⥤ C') [F.Additive] [F.Linear k] [F.Monoidal]
  (G : D ⥤ D') [G.Additive] [G.Linear k] [G.Monoidal]

/-- The ordinary-product functor underlying the factorwise bifunctor is strong monoidal. -/
instance instMonoidalUncurryMapBifunctor :
    (Functor.uncurry.obj (mapBifunctor k F G)).Monoidal :=
  inferInstanceAs ((F.prod G) ⋙ Functor.uncurry.obj (bifunctor k C' D')).Monoidal

/-- Two linear strong monoidal functors induce the expected factorwise strong monoidal functor on
linear tensor products. -/
instance instMonoidalMap : (map k F G).Monoidal :=
  inferInstanceAs ((lift k (mapBifunctor k F G)).Monoidal)

/-! `map k F G` is `lift k (mapBifunctor k F G)`, and the strong monoidal structures on it and on
the uncurried `mapBifunctor k F G` are both installed by `inferInstanceAs` from the composite
`F.prod G ⋙ Functor.uncurry.obj (bifunctor k C' D')`. The four private bridges below record these
definitional identifications once, via the linear-tensor formulas `lift_ε`, `lift_μ`, `lift_η` and
`lift_δ`, so that the characteristic formulas after them are plain rewrites. -/

private theorem map_ε_eq_comp : Functor.LaxMonoidal.ε (map k F G) =
    Functor.LaxMonoidal.ε ((F.prod G) ⋙ Functor.uncurry.obj (bifunctor k C' D')) :=
  lift_ε (mapBifunctor k F G)

private theorem map_μ_eq_comp (P Q : LinearTensor k C D) :
    Functor.LaxMonoidal.μ (map k F G) P Q =
      Functor.LaxMonoidal.μ ((F.prod G) ⋙ Functor.uncurry.obj (bifunctor k C' D'))
        (P.fst, P.snd) (Q.fst, Q.snd) :=
  lift_μ (mapBifunctor k F G) P Q

private theorem map_η_eq_comp : Functor.OplaxMonoidal.η (map k F G) =
    Functor.OplaxMonoidal.η ((F.prod G) ⋙ Functor.uncurry.obj (bifunctor k C' D')) :=
  lift_η (mapBifunctor k F G)

private theorem map_δ_eq_comp (P Q : LinearTensor k C D) :
    Functor.OplaxMonoidal.δ (map k F G) P Q =
      Functor.OplaxMonoidal.δ ((F.prod G) ⋙ Functor.uncurry.obj (bifunctor k C' D'))
        (P.fst, P.snd) (Q.fst, Q.snd) :=
  lift_δ (mapBifunctor k F G) P Q

/-- The factorwise functor's unit comparison is the pure tensor of the two unit comparisons. -/
@[simp]
theorem map_ε : Functor.LaxMonoidal.ε (map k F G) =
    tmul (Functor.LaxMonoidal.ε F) (Functor.LaxMonoidal.ε G) := by
  simp [map_ε_eq_comp, Functor.LaxMonoidal.comp_ε]

/-- The factorwise functor's tensorator is the pure tensor of the two tensorators. -/
@[simp]
theorem map_μ (P Q : LinearTensor k C D) :
    Functor.LaxMonoidal.μ (map k F G) P Q =
      tmul (Functor.LaxMonoidal.μ F P.fst Q.fst)
        (Functor.LaxMonoidal.μ G P.snd Q.snd) := by
  simp [map_μ_eq_comp, Functor.LaxMonoidal.comp_μ]

/-- The factorwise functor's inverse unit comparison is the pure tensor of the two inverse unit
comparisons. -/
@[simp]
theorem map_η : Functor.OplaxMonoidal.η (map k F G) =
    tmul (Functor.OplaxMonoidal.η F) (Functor.OplaxMonoidal.η G) := by
  simp [map_η_eq_comp, Functor.OplaxMonoidal.comp_η]

/-- The factorwise functor's inverse tensorator is the pure tensor of the two inverse
tensorators. -/
@[simp]
theorem map_δ (P Q : LinearTensor k C D) :
    Functor.OplaxMonoidal.δ (map k F G) P Q =
      tmul (Functor.OplaxMonoidal.δ F P.fst Q.fst)
        (Functor.OplaxMonoidal.δ G P.snd Q.snd) := by
  simp [map_δ_eq_comp, Functor.OplaxMonoidal.comp_δ]

end FactorwiseMap

end TauCeti.LinearTensor
