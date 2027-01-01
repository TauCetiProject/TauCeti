/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.Evaluation
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Germ
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Stalk

/-!
# Sections and stalks are monoidal functors

Let `R` be a sheaf of commutative rings on a topological space `X`. For an open `U`, the sections
over `U` form a lax braided functor from sheaves of `R`-modules to `R(U)`-modules: sections `m` of
`M` and `n` of `N` over `U` have a tensor product, a section of `M ⊗ N` over `U`. For a point `x`,
the stalk functor is a braided monoidal functor from sheaves of `R`-modules to `R_x`-modules. The
isomorphism `M_x ⊗ N_x ≅ (M ⊗ N)_x` sends the tensor product of the germs of two sections to the
germ of their tensor product.

## Main declarations

* `SheafOfModules.openSectionsFunctorLaxBraided`: sections over `U` are a lax braided functor,
  computed by `SheafOfModules.openSectionsFunctor_ε_apply` and
  `SheafOfModules.openSectionsFunctor_μ_tmul`.
* `SheafOfModules.stalkFunctorMonoidal`, `SheafOfModules.stalkFunctorBraided`: stalks at `x` are a
  braided monoidal functor.
* `SheafOfModules.stalkFunctor_ε_germ`, `SheafOfModules.stalkFunctor_μ_germ`: its structure
  morphisms on germs.
* `SheafOfModules.stalkFunctor_ε`, `SheafOfModules.stalkFunctor_η`,
  `SheafOfModules.stalkFunctor_μ`, `SheafOfModules.stalkFunctor_δ`: they are the linear
  equivalences `PresheafOfModules.unitStalkLinearEquivCommRing` and
  `TauCeti.SheafOfModules.tensorStalkEquivMonoidal`.
* `SheafOfModules.stalkFunctor_tensor_hom_ext`: morphisms out of `M_x ⊗ N_x` are determined by their
  values on the tensor products of two germs.
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory TopologicalSpace Opposite Functor.LaxMonoidal
  Functor.OplaxMonoidal
open scoped TensorProduct

namespace SheafOfModules

open TauCeti.SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})

/-- Taking sections over an open is lax braided. -/
instance openSectionsFunctorLaxBraided (U : Opens X) : (openSectionsFunctor R U).LaxBraided :=
  letI F : SheafOfModules.{u} (ringCatSheaf R) ⥤ PresheafOfModulesOfCommRing.{u} R.obj :=
    forget (ringCatSheaf R)
  letI : F.LaxBraided := forgetLaxBraided R
  -- `openSectionsFunctor R U` is Mathlib's `SheafOfModules.evaluation`, defined as `forget`
  -- followed by the evaluation of presheaves of modules. The presheaf of rings of `ringCatSheaf R`
  -- is by definition `R.obj ⋙ forget₂ _ _`, so these are presheaves of modules over the presheaf
  -- `R.obj` of commutative rings, whose evaluation is braided.
  inferInstanceAs (F ⋙ TauCeti.PresheafOfModulesOfCommRing.evaluation (op U)).LaxBraided

variable {R} {x : X} {U : Opens X} {M N : SheafOfModules.{u} (ringCatSheaf R)}

/-- The unit morphism of the sections functor is the identity of `R(U)`. -/
theorem openSectionsFunctor_ε_apply (r : R.obj.obj (op U)) : ε (openSectionsFunctor R U) r = r := by
  let F : SheafOfModules.{u} (ringCatSheaf R) ⥤ PresheafOfModulesOfCommRing.{u} R.obj :=
    forget (ringCatSheaf R)
  let _ : F.LaxBraided := forgetLaxBraided R
  let E := TauCeti.PresheafOfModulesOfCommRing.evaluation (R := R.obj) (op U)
  -- `openSectionsFunctor R U` is by definition, as a lax monoidal functor, `forget` followed by `E`
  have h : ε (openSectionsFunctor R U) = ε E ≫ E.map (ε F) := Functor.LaxMonoidal.comp_ε F E
  have hE : ε E ≫ E.map (𝟙 _) = 𝟙 _ := by
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact TauCeti.PresheafOfModulesOfCommRing.evaluation_ε (R := R.obj) (op U)
  -- the underlying presheaf of modules of the unit sheaf of modules is by definition the unit
  have hF : ε E ≫ E.map (ε F) = ε E ≫ E.map (𝟙 _) := congr(ε E ≫ E.map $(forget_ε R))
  exact congr($(h.trans (hF.trans hE)) r)

/-- The tensor product of two sections over `U` is given by the comparison between the tensor
products of sheaves and of presheaves of modules. -/
theorem openSectionsFunctor_μ_tmul (m : (openSectionsFunctor R U).obj M)
    (n : (openSectionsFunctor R U).obj N) :
    μ (openSectionsFunctor R U) M N (m ⊗ₜ n) =
      (μ (forget (ringCatSheaf R)) M N).app (op U) (m ⊗ₜ[R.obj.obj (op U)] n) :=
  -- `openSectionsFunctor R U` is by definition `forget` followed by the evaluation of presheaves of
  -- modules, whose tensor comparison is the identity
  rfl

/-- Two morphisms out of `M_x ⊗ N_x` are equal if they agree on the tensor products of the germs of
two sections over the same open. -/
theorem stalkFunctor_tensor_hom_ext
    {T : ModuleCat.{u} (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)}
    {f g : (stalkFunctor R x).obj M ⊗ (stalkFunctor R x).obj N ⟶ T}
    (h : ∀ (U : Opens X) (hx : x ∈ U) (m : (openSectionsFunctor R U).obj M)
      (n : (openSectionsFunctor R U).obj N),
        f (M.germ hx m ⊗ₜ N.germ hx n) = g (M.germ hx m ⊗ₜ N.germ hx n)) : f = g :=
  ModuleCat.MonoidalCategory.tensor_ext fun m n ↦ by
    obtain ⟨U, hx, m, n, rfl, rfl⟩ := exists_germ_eq_and_germ_eq m n
    exact h U hx m n

variable (R x M N) in
/-- The isomorphism `M_x ⊗ N_x ≅ (M ⊗ N)_x`. -/
private def stalkFunctorμIso :
    (stalkFunctor R x).obj M ⊗ (stalkFunctor R x).obj N ≅ (stalkFunctor R x).obj (M ⊗ N) :=
  (tensorStalkEquivMonoidal R M N x).symm.toModuleIso

variable (R x) in
/-- The isomorphism of `R_x` with the stalk at `x` of the unit sheaf of modules. -/
private def stalkFunctorεIso :
    𝟙_ (ModuleCat (TopCat.Presheaf.stalk (C := CommRingCat.{u}) R.obj x)) ≅
      (stalkFunctor R x).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) :=
  (PresheafOfModules.unitStalkLinearEquivCommRing x R.obj).toModuleIso

private theorem stalkFunctorμIso_hom_germ (hx : x ∈ U) (m : (openSectionsFunctor R U).obj M)
    (n : (openSectionsFunctor R U).obj N) :
    (stalkFunctorμIso R x M N).hom (M.germ hx m ⊗ₜ N.germ hx n) =
      (M ⊗ N).germ hx (μ (openSectionsFunctor R U) M N (m ⊗ₜ n)) := by
  rw [germ_apply, germ_apply, germ_apply]
  exact tensorStalkEquivMonoidal_symm_tmul_germ R M N x U hx m n

private theorem stalkFunctorεIso_hom_germ (hx : x ∈ U) (r : R.obj.obj (op U)) :
    (stalkFunctorεIso R x).hom (TopCat.Presheaf.germ (C := CommRingCat.{u}) R.obj U x hx r) =
      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))).germ hx (ε (openSectionsFunctor R U) r) := by
  rw [germ_apply, openSectionsFunctor_ε_apply]
  exact PresheafOfModules.unitStalkLinearEquivCommRing_germ x R.obj U hx r

private theorem stalkFunctorμIso_hom_associativity (M N P : SheafOfModules.{u} (ringCatSheaf R)) :
    (stalkFunctorμIso R x M N).hom ▷ (stalkFunctor R x).obj P ≫
        (stalkFunctorμIso R x (M ⊗ N) P).hom ≫ (stalkFunctor R x).map (α_ M N P).hom =
      (α_ _ _ _).hom ≫ (stalkFunctor R x).obj M ◁ (stalkFunctorμIso R x N P).hom ≫
        (stalkFunctorμIso R x M (N ⊗ P)).hom :=
  ModuleCat.MonoidalCategory.tensor_ext₃' fun m n p ↦ by
    obtain ⟨V, hV, m, n, rfl, rfl⟩ := exists_germ_eq_and_germ_eq m n
    obtain ⟨U, hUV, hx, p, rfl⟩ := SheafOfModules.exists_le_germ_eq p hV
    rw [← M.germ_res hUV hx, ← N.germ_res hUV hx]
    have h := congr($(associativity (openSectionsFunctor R U) M N P)
      ((M.res hUV m ⊗ₜ N.res hUV n) ⊗ₜ p))
    -- `whiskerLeft_apply` for an element `n ⊗ₜ p`, whose type `simp` does not see as `N ⊗ P`
    have wl {A : Type u} [CommRing A] {M N P Q : ModuleCat.{u} A} (f : tensorObj N P ⟶ Q) (m : M)
        (n : N) (p : P) : (M ◁ f).hom (m ⊗ₜ[A] (n ⊗ₜ[A] p)) = m ⊗ₜ[A] f (n ⊗ₜ[A] p) :=
      ModuleCat.MonoidalCategory.whiskerLeft_apply M f m (n ⊗ₜ[A] p)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, wl,
      ModuleCat.MonoidalCategory.whiskerRight_apply,
      ModuleCat.MonoidalCategory.associator_hom_apply,
      stalkFunctor_map_germ, stalkFunctorμIso_hom_germ] at h ⊢
    rw [h]

variable (R x) in
/-- **Taking stalks at a point is monoidal**: `M_x ⊗ N_x ≅ (M ⊗ N)_x`. -/
@[no_expose] instance stalkFunctorMonoidal : (stalkFunctor R x).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
  { εIso := stalkFunctorεIso R x
    μIso := stalkFunctorμIso R x
    μIso_hom_natural_left := fun f N ↦ stalkFunctor_tensor_hom_ext fun U hx m n ↦ by
      have h := congr($(μ_natural_left (openSectionsFunctor R U) f N) (m ⊗ₜ n))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply,
        stalkFunctor_map_germ, stalkFunctorμIso_hom_germ] at h ⊢
      rw [h]
    μIso_hom_natural_right := fun M f ↦ stalkFunctor_tensor_hom_ext fun U hx m n ↦ by
      have h := congr($(μ_natural_right (openSectionsFunctor R U) M f) (m ⊗ₜ n))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply,
        stalkFunctor_map_germ, stalkFunctorμIso_hom_germ] at h ⊢
      rw [h]
    associativity := stalkFunctorμIso_hom_associativity
    left_unitality := fun M ↦ ModuleCat.MonoidalCategory.tensor_ext fun r m ↦ by
      obtain ⟨U, hx, r, m, rfl, rfl⟩ := exists_ring_germ_eq_and_germ_eq r m
      have h := congr($(left_unitality (openSectionsFunctor R U) M) (r ⊗ₜ m))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.whiskerRight_apply,
        ModuleCat.MonoidalCategory.leftUnitor_hom_apply,
        stalkFunctor_map_germ, stalkFunctorμIso_hom_germ, stalkFunctorεIso_hom_germ] at h ⊢
      rw [← h, LinearMap.map_smulₛₗ]
    right_unitality := fun M ↦ ModuleCat.MonoidalCategory.tensor_ext fun m r ↦ by
      obtain ⟨U, hx, r, m, rfl, rfl⟩ := exists_ring_germ_eq_and_germ_eq r m
      have h := congr($(right_unitality (openSectionsFunctor R U) M) (m ⊗ₜ r))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.MonoidalCategory.whiskerLeft_apply,
        ModuleCat.MonoidalCategory.rightUnitor_hom_apply,
        stalkFunctor_map_germ, stalkFunctorμIso_hom_germ, stalkFunctorεIso_hom_germ] at h ⊢
      rw [← h, LinearMap.map_smulₛₗ] }

/-- The tensor comparison `M_x ⊗ N_x ⟶ (M ⊗ N)_x` of the stalk functor is the inverse of
`TauCeti.SheafOfModules.tensorStalkEquivMonoidal`. -/
theorem stalkFunctor_μ :
    μ (stalkFunctor R x) M N = (tensorStalkEquivMonoidal R M N x).symm.toModuleIso.hom :=
  Functor.CoreMonoidal.toLaxMonoidal_μ _ M N

/-- The inverse tensor comparison `(M ⊗ N)_x ⟶ M_x ⊗ N_x` of the stalk functor is
`TauCeti.SheafOfModules.tensorStalkEquivMonoidal`. -/
theorem stalkFunctor_δ :
    δ (stalkFunctor R x) M N = (tensorStalkEquivMonoidal R M N x).toModuleIso.hom :=
  Functor.CoreMonoidal.toOplaxMonoidal_δ _ M N

/-- The unit comparison of the stalk functor is the isomorphism of `R_x` with the stalk of the unit
sheaf of modules, `PresheafOfModules.unitStalkLinearEquivCommRing`. -/
theorem stalkFunctor_ε :
    ε (stalkFunctor R x) =
      (PresheafOfModules.unitStalkLinearEquivCommRing x R.obj).toModuleIso.hom :=
  Functor.CoreMonoidal.toLaxMonoidal_ε _

/-- The inverse unit comparison of the stalk functor is the isomorphism of the stalk of the unit
sheaf of modules with `R_x`, the inverse of `PresheafOfModules.unitStalkLinearEquivCommRing`. -/
theorem stalkFunctor_η :
    η (stalkFunctor R x) =
      (PresheafOfModules.unitStalkLinearEquivCommRing x R.obj).toModuleIso.inv :=
  Functor.CoreMonoidal.toOplaxMonoidal_η _

/-- The unit isomorphism of the stalk functor sends the germ of a section `r` of `R` to the germ of
`r`, as a section of the unit sheaf of modules. -/
theorem stalkFunctor_ε_germ (hx : x ∈ U) (r : R.obj.obj (op U)) :
    ε (stalkFunctor R x) (TopCat.Presheaf.germ (C := CommRingCat.{u}) R.obj U x hx r) =
      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))).germ hx (ε (openSectionsFunctor R U) r) := by
  rw [stalkFunctor_ε]
  exact stalkFunctorεIso_hom_germ hx r

/-- The isomorphism `M_x ⊗ N_x ≅ (M ⊗ N)_x` sends the tensor product of the germs of two sections
to the germ of their tensor product. -/
@[simp]
theorem stalkFunctor_μ_germ (hx : x ∈ U) (m : (openSectionsFunctor R U).obj M)
    (n : (openSectionsFunctor R U).obj N) :
    μ (stalkFunctor R x) M N (M.germ hx m ⊗ₜ N.germ hx n) =
      (M ⊗ N).germ hx (μ (openSectionsFunctor R U) M N (m ⊗ₜ n)) := by
  rw [stalkFunctor_μ]
  exact stalkFunctorμIso_hom_germ hx m n

variable (R x) in
/-- Taking stalks at a point is compatible with the symmetry of the tensor product. -/
instance stalkFunctorBraided : (stalkFunctor R x).Braided where
  braided M N := stalkFunctor_tensor_hom_ext fun U hx m n ↦ by
    have h := congr($(Functor.LaxBraided.braided (F := openSectionsFunctor R U) M N) (m ⊗ₜ n))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.MonoidalCategory.braiding_hom_apply,
      stalkFunctor_map_germ, stalkFunctor_μ_germ] at h ⊢
    rw [h]

end SheafOfModules
