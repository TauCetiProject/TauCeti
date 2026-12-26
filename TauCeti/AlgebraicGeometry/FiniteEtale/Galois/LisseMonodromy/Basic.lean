/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Galois.FiniteLocallyConstantSheaf
public import TauCeti.AlgebraicGeometry.Sites.Etale.PreservesSheafification
public import TauCeti.AlgebraicGeometry.Sites.Etale.ModuleSheaf
import TauCeti.AlgebraicGeometry.Sites.Etale.GermExt
public import TauCeti.CategoryTheory.Sites.LocallyConstant.SheafCompose
public import TauCeti.RepresentationTheory.Smooth.Category

/-!
# Monodromy of locally constant sheaves of finite modules

Let `Λ` be a ring, `S` a scheme and `x` a geometric point of `S`. This file studies the étale
sheaves of `Λ`-modules on `S` which are locally constant with finite values
(`TauCeti.FiniteEtaleScheme.FiniteLocallyConstantModuleSheaf`). For a finite ring `Λ` these are the
finite lisse sheaves (`CategoryTheory.Sheaf.isLocallyConstantIn_finite_iff_isFiniteLisse`).

An étale path from `x` to `y` identifies the stalks at `x` and `y` of such a sheaf, `Λ`-linearly:
it does so for the underlying sheaf of sets, and moves germs of sections over finite étale
`S`-schemes, so it respects the module structure. Loops at `x` give the monodromy representation of
the étale fundamental group on the stalk at `x`, which is continuous, that is smooth. Over a
connected scheme the resulting functor to finite continuous representations is fully faithful.
Essential surjectivity is proved in
`TauCeti.AlgebraicGeometry.FiniteEtale.Galois.LisseMonodromy.Equivalence`.

## Main definitions

* `TauCeti.FiniteEtaleScheme.stalkPathLinearEquiv`: transport of stalks along an étale path.
* `TauCeti.FiniteEtaleScheme.monodromyRepresentation`: the action of the étale fundamental group on
  the stalk.
* `TauCeti.FiniteEtaleScheme.finiteLocallyConstantMonodromy`: the functor sending a sheaf to
  its monodromy representation.

## Main results

* `TauCeti.FiniteEtaleScheme.monodromyRepresentation_germ`: `σ` sends the germ at `p` of a section
  over a finite étale scheme to its germ at `σ • p`.
* `TauCeti.FiniteEtaleScheme.isSmooth_monodromyRepresentation`: the monodromy representation is
  continuous.
* `TauCeti.FiniteEtaleScheme.stalkPathLinearEquiv_monodromyRepresentation`: transport along a path
  `γ` intertwines the monodromy representations at its ends, along conjugation by `γ`.
* `TauCeti.FiniteEtaleScheme.faithful_finiteLocallyConstantMonodromy`,
  `TauCeti.FiniteEtaleScheme.full_finiteLocallyConstantMonodromy`: over a connected scheme the
  monodromy functor is fully faithful.

## References

* A. Grothendieck, *SGA 1*, Exposé V, §§4–7.
* The Stacks Project, Section 58.6 (tag 0BND), *Fundamental groups of schemes*.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry PreGaloisCategory
  TauCeti.AlgebraicGeometry.Scheme

universe u

namespace TauCeti.FiniteEtaleScheme

variable (S : Scheme.{u}) (Λ : Type u) [Ring Λ]

/-- The category of étale sheaves of `Λ`-modules on `S` which are locally constant with finite
values: étale locally they are constant sheaves on modules with finitely many elements. When `Λ`
is finite these are the finite lisse sheaves
(`CategoryTheory.Sheaf.isLocallyConstantIn_finite_iff_isFiniteLisse`). -/
abbrev FiniteLocallyConstantModuleSheaf : Type (u + 1) :=
  ObjectProperty.FullSubcategory (Sheaf.IsLocallyConstantIn (Scheme.smallEtaleTopology S)
    (fun M : ModuleCat.{u} Λ ↦ Finite M))

/-- The sheaf of sets underlying a sheaf of modules locally constant with finite values. -/
noncomputable abbrev forgetModule :
    FiniteLocallyConstantModuleSheaf S Λ ⥤ FiniteLocallyConstantSheaf S :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ sheafCompose (Scheme.smallEtaleTopology S)
      (CategoryTheory.forget (ModuleCat.{u} Λ)))
    fun F ↦ F.property.sheafCompose _ fun _ hM ↦ hM

instance faithful_forgetModule : (forgetModule S Λ).Faithful :=
  inferInstanceAs (ObjectProperty.lift _ _ _).Faithful

variable {S Λ} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {x : Spec (.of Ω) ⟶ S}

/-- The stalk of the sheaf of sets underlying a sheaf of modules is the set underlying its stalk. -/
noncomputable def forgetModuleStalkEquiv (x : Spec (.of Ω) ⟶ S)
    (F : FiniteLocallyConstantModuleSheaf S Λ) :
    (etaleStalk Λ x).obj F.obj ≃ (finiteLocallyConstantStalk x).obj ((forgetModule S Λ).obj F) :=
  ((etaleStalkCompForgetIso Λ x).app F.obj).toEquiv

/-- `forgetModuleStalkEquiv` sends the germ of a section over any étale `S`-scheme to the germ of
the same section of the underlying sheaf of sets. -/
theorem forgetModuleStalkEquiv_toPresheafFiber (F : FiniteLocallyConstantModuleSheaf S Λ)
    (U : S.Etale) (u : (Scheme.pointSmallEtale x).fiber.obj U) (s : F.obj.obj.obj (op U)) :
    forgetModuleStalkEquiv x F ((Scheme.pointSmallEtale x).toPresheafFiber U u F.obj.obj s) =
      (Scheme.pointSmallEtale x).toPresheafFiber U u ((forgetModule S Λ).obj F).obj.obj s :=
  ConcreteCategory.congr_hom (toPresheafFiber_etaleStalkCompForgetIso_hom_app x F.obj U u) s

/-- `forgetModuleStalkEquiv` sends the germ of a section to the germ of the same section of the
underlying sheaf of sets. -/
theorem forgetModuleStalkEquiv_germ (F : FiniteLocallyConstantModuleSheaf S Λ)
    {X : FiniteEtaleScheme S} (p : (fiber x).obj X) (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    forgetModuleStalkEquiv x F (germ x p F.obj s) =
      germ x p ((forgetModule S Λ).obj F).obj s := by
  rw [germ_def, germ_def]
  exact forgetModuleStalkEquiv_toPresheafFiber F _ _ s

/-- `forgetModuleStalkEquiv` is natural. -/
theorem forgetModuleStalkEquiv_naturality {F G : FiniteLocallyConstantModuleSheaf S Λ} (φ : F ⟶ G)
    (a : (etaleStalk Λ x).obj F.obj) :
    forgetModuleStalkEquiv x G ((etaleStalk Λ x).map φ.hom a) =
      (finiteLocallyConstantStalk x).map ((forgetModule S Λ).map φ)
        (forgetModuleStalkEquiv x F a) :=
  ConcreteCategory.congr_hom ((etaleStalkCompForgetIso Λ x).hom.naturality φ.hom) a

/-- Every element of a stalk of a locally constant sheaf of finite modules is the germ of a section
over a finite étale `S`-scheme. -/
theorem exists_module_germ_eq (F : FiniteLocallyConstantModuleSheaf S Λ)
    (a : (etaleStalk Λ x).obj F.obj) :
    ∃ (X : FiniteEtaleScheme S) (p : (fiber x).obj X)
      (s : F.obj.obj.obj (op ((toEtale S).obj X))), germ x p F.obj s = a := by
  obtain ⟨X, p, s, h⟩ := exists_germ_eq x ((forgetModule S Λ).obj F) (forgetModuleStalkEquiv x F a)
  exact ⟨X, p, s, (forgetModuleStalkEquiv x F).injective
    ((forgetModuleStalkEquiv_germ F p s).trans h)⟩

/-- Two elements of a stalk of a locally constant sheaf of finite modules are germs, at the same
point, of sections over the same finite étale `S`-scheme. -/
theorem exists_module_germ_eq₂ (F : FiniteLocallyConstantModuleSheaf S Λ)
    (a b : (etaleStalk Λ x).obj F.obj) :
    ∃ (X : FiniteEtaleScheme S) (p : (fiber x).obj X)
      (s t : F.obj.obj.obj (op ((toEtale S).obj X))),
      germ x p F.obj s = a ∧ germ x p F.obj t = b := by
  obtain ⟨X, p, s, t, hs, ht⟩ := exists_germ_eq₂ x ((forgetModule S Λ).obj F)
    (forgetModuleStalkEquiv x F a) (forgetModuleStalkEquiv x F b)
  exact ⟨X, p, s, t,
    (forgetModuleStalkEquiv x F).injective ((forgetModuleStalkEquiv_germ F p s).trans hs),
    (forgetModuleStalkEquiv x F).injective ((forgetModuleStalkEquiv_germ F p t).trans ht)⟩

section Path

variable {Ω' : Type u} [Field Ω'] [IsSepClosed Ω'] {y : Spec (.of Ω') ⟶ S}

private noncomputable def pathEquiv (γ : EtalePath x y) (F : FiniteLocallyConstantModuleSheaf S Λ) :
    (etaleStalk Λ x).obj F.obj ≃ (etaleStalk Λ y).obj F.obj :=
  (forgetModuleStalkEquiv x F).trans
    (((stalkPathIso γ).app ((forgetModule S Λ).obj F)).toEquiv.trans
      (forgetModuleStalkEquiv y F).symm)

private theorem pathEquiv_germ (γ : EtalePath x y) (F : FiniteLocallyConstantModuleSheaf S Λ)
    {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    pathEquiv γ F (germ x p F.obj s) = germ y (γ.hom.app X p) F.obj s := by
  refine (forgetModuleStalkEquiv y F).injective ?_
  rw [forgetModuleStalkEquiv_germ]
  refine ((forgetModuleStalkEquiv y F).apply_symm_apply _).trans ?_
  refine (congrArg ((stalkPathIso γ).hom.app _) (forgetModuleStalkEquiv_germ F p s)).trans ?_
  exact stalkPathIso_hom_app_germ γ ((forgetModule S Λ).obj F) p s

/-- **Transport of stalks of modules along an étale path.** An étale path `γ` from `x` to `y`
identifies the stalks at `x` and `y` of a locally constant sheaf of finite `Λ`-modules,
`Λ`-linearly. -/
noncomputable def stalkPathLinearEquiv (γ : EtalePath x y)
    (F : FiniteLocallyConstantModuleSheaf S Λ) :
    (etaleStalk Λ x).obj F.obj ≃ₗ[Λ] (etaleStalk Λ y).obj F.obj where
  __ := pathEquiv γ F
  map_add' a b := by
    obtain ⟨X, p, s, t, rfl, rfl⟩ := exists_module_germ_eq₂ F a b
    -- The underlying function is `pathEquiv γ F`.
    change pathEquiv γ F _ = pathEquiv γ F _ + pathEquiv γ F _
    simp only [← map_add, pathEquiv_germ]
  map_smul' r a := by
    obtain ⟨X, p, s, rfl⟩ := exists_module_germ_eq F a
    -- The underlying function is `pathEquiv γ F`.
    change pathEquiv γ F _ = r • pathEquiv γ F _
    simp only [← map_smul, pathEquiv_germ]

/-- **Transport along a path moves germs.** The transport along `γ` of the germ at `p` of a section
over a finite étale `S`-scheme `X` is its germ at the image of `p` under `γ`. -/
@[simp]
theorem stalkPathLinearEquiv_germ (γ : EtalePath x y) (F : FiniteLocallyConstantModuleSheaf S Λ)
    {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    stalkPathLinearEquiv γ F (germ x p F.obj s) = germ y (γ.hom.app X p) F.obj s :=
  pathEquiv_germ γ F p s

/-- **Inverse transport along a path moves germs back.** The inverse of the transport along `γ`
sends the germ at `p` of a section over a finite étale `S`-scheme `X` to its germ at the image of
`p` under the inverse of `γ`. -/
@[simp]
theorem stalkPathLinearEquiv_symm_germ (γ : EtalePath x y)
    (F : FiniteLocallyConstantModuleSheaf S Λ) {X : FiniteEtaleScheme S} (p : (fiber y).obj X)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    (stalkPathLinearEquiv γ F).symm (germ y p F.obj s) = germ x (γ.inv.app X p) F.obj s := by
  have h : γ.hom.app X (γ.inv.app X p) = p := ConcreteCategory.congr_hom (γ.inv_hom_id_app X) p
  rw [LinearEquiv.symm_apply_eq, stalkPathLinearEquiv_germ, h]

/-- On underlying sets, transport of stalks of modules is transport of stalks of the underlying
sheaves of sets. -/
theorem forgetModuleStalkEquiv_stalkPathLinearEquiv (γ : EtalePath x y)
    (F : FiniteLocallyConstantModuleSheaf S Λ) (a : (etaleStalk Λ x).obj F.obj) :
    forgetModuleStalkEquiv y F (stalkPathLinearEquiv γ F a) =
      (stalkPathIso γ).hom.app ((forgetModule S Λ).obj F) (forgetModuleStalkEquiv x F a) :=
  (forgetModuleStalkEquiv y F).apply_symm_apply _

/-- Transport along a path is natural in the sheaf. -/
theorem stalkPathLinearEquiv_naturality (γ : EtalePath x y)
    {F G : FiniteLocallyConstantModuleSheaf S Λ} (φ : F ⟶ G) (a : (etaleStalk Λ x).obj F.obj) :
    stalkPathLinearEquiv γ G ((etaleStalk Λ x).map φ.hom a) =
      (etaleStalk Λ y).map φ.hom (stalkPathLinearEquiv γ F a) := by
  obtain ⟨X, p, s, rfl⟩ := exists_module_germ_eq F a
  refine (congrArg _ (germ_naturality_apply x p φ.hom s)).trans ?_
  rw [stalkPathLinearEquiv_germ, stalkPathLinearEquiv_germ]
  exact (germ_naturality_apply y _ φ.hom s).symm

/-- Transport along the constant path is the identity. -/
@[simp]
theorem stalkPathLinearEquiv_refl (F : FiniteLocallyConstantModuleSheaf S Λ) :
    stalkPathLinearEquiv (Iso.refl (fiber x)) F = LinearEquiv.refl _ _ := by
  ext a
  obtain ⟨X, p, s, rfl⟩ := exists_module_germ_eq F a
  exact stalkPathLinearEquiv_germ _ F p s

/-- Transport along a composite path is the composite of the transports. -/
@[simp]
theorem stalkPathLinearEquiv_trans {Ω'' : Type u} [Field Ω''] [IsSepClosed Ω'']
    {z : Spec (.of Ω'') ⟶ S} (γ : EtalePath x y) (δ : EtalePath y z)
    (F : FiniteLocallyConstantModuleSheaf S Λ) :
    stalkPathLinearEquiv (γ ≪≫ δ) F =
      (stalkPathLinearEquiv γ F).trans (stalkPathLinearEquiv δ F) := by
  ext a
  obtain ⟨X, p, s, rfl⟩ := exists_module_germ_eq F a
  simp

end Path

section Representation

variable (x) in
/-- **The monodromy representation.** The étale fundamental group at `x` acts linearly on the stalk
at `x` of a locally constant sheaf of finite `Λ`-modules, by transport along loops. -/
noncomputable def monodromyRepresentation (F : FiniteLocallyConstantModuleSheaf S Λ) :
    Representation Λ (EtaleFundamentalGroup x) ((etaleStalk Λ x).obj F.obj) where
  toFun σ := (stalkPathLinearEquiv σ.asIso F).toLinearMap
  map_one' := LinearMap.ext fun a ↦ by simp [Aut.one_asIso]
  map_mul' σ τ := LinearMap.ext fun a ↦ by
    simp [Aut.mul_asIso]

/-- The monodromy representation is transport of stalks along loops. -/
theorem monodromyRepresentation_apply (F : FiniteLocallyConstantModuleSheaf S Λ)
    (σ : EtaleFundamentalGroup x) (a : (etaleStalk Λ x).obj F.obj) :
    monodromyRepresentation x F σ a = stalkPathLinearEquiv σ.asIso F a :=
  (rfl)

/-- **Monodromy moves germs.** An element `σ` of the étale fundamental group sends the germ at `p`
of a section over a finite étale `S`-scheme `X` to its germ at `σ • p`. -/
@[simp]
theorem monodromyRepresentation_germ (F : FiniteLocallyConstantModuleSheaf S Λ)
    (σ : EtaleFundamentalGroup x) {X : FiniteEtaleScheme S} (p : (fiber x).obj X)
    (s : F.obj.obj.obj (op ((toEtale S).obj X))) :
    monodromyRepresentation x F σ (germ x p F.obj s) = germ x (σ • p) F.obj s :=
  stalkPathLinearEquiv_germ σ.asIso F p s

/-- On underlying sets, the monodromy representation is the monodromy action on the stalk of the
underlying sheaf of sets. -/
theorem forgetModuleStalkEquiv_monodromyRepresentation (F : FiniteLocallyConstantModuleSheaf S Λ)
    (σ : EtaleFundamentalGroup x) (a : (etaleStalk Λ x).obj F.obj) :
    forgetModuleStalkEquiv x F (monodromyRepresentation x F σ a) =
      σ • forgetModuleStalkEquiv x F a :=
  forgetModuleStalkEquiv_stalkPathLinearEquiv σ.asIso F a

/-- Morphisms of locally constant sheaves of finite modules induce equivariant maps of stalks. -/
theorem etaleStalk_map_monodromyRepresentation {F G : FiniteLocallyConstantModuleSheaf S Λ}
    (φ : F ⟶ G) (σ : EtaleFundamentalGroup x) (a : (etaleStalk Λ x).obj F.obj) :
    (etaleStalk Λ x).map φ.hom (monodromyRepresentation x F σ a) =
      monodromyRepresentation x G σ ((etaleStalk Λ x).map φ.hom a) :=
  (stalkPathLinearEquiv_naturality σ.asIso φ a).symm

/-- The monodromy representation is continuous: the stabilizers of its vectors are open. -/
instance isSmooth_monodromyRepresentation (F : FiniteLocallyConstantModuleSheaf S Λ) :
    (monodromyRepresentation x F).IsSmooth where
  isOpen_stabilizer a := by
    refine Subgroup.isOpen_mono (fun σ hσ ↦ ?_)
      (isOpen_stabilizer_finiteLocallyConstantStalk _ (forgetModuleStalkEquiv x F a))
    exact (forgetModuleStalkEquiv x F).injective
      ((forgetModuleStalkEquiv_monodromyRepresentation F σ a).trans hσ)

/-- The stalks of a locally constant sheaf of finite modules are finite. -/
instance finite_etaleStalk (F : FiniteLocallyConstantModuleSheaf S Λ) :
    Finite ((etaleStalk Λ x).obj F.obj) :=
  .of_equiv _ (forgetModuleStalkEquiv x F).symm

/-- **Change of base point.** Transport along a path `γ` from `x` to `y` intertwines the monodromy
representation at `x` with the monodromy representation at `y`, restricted along conjugation by
`γ`. -/
theorem stalkPathLinearEquiv_monodromyRepresentation {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    {y : Spec (.of Ω') ⟶ S} (γ : EtalePath x y) (F : FiniteLocallyConstantModuleSheaf S Λ)
    (σ : EtaleFundamentalGroup x) (a : (etaleStalk Λ x).obj F.obj) :
    stalkPathLinearEquiv γ F (monodromyRepresentation x F σ a) =
      monodromyRepresentation y F (γ.continuousConjAut σ) (stalkPathLinearEquiv γ F a) := by
  obtain ⟨X, p, s, rfl⟩ := exists_module_germ_eq F a
  simp only [monodromyRepresentation_germ, stalkPathLinearEquiv_germ]
  -- Both germs are at the point `γ (σ • p)` of the fibre of `X` at `y`.
  congr 3
  rw [mulAction_def, mulAction_def]
  have h : σ.asIso.hom.app X ≫ γ.hom.app X =
      γ.hom.app X ≫ (γ.continuousConjAut σ).asIso.hom.app X := by simp [Iso.conjAut_apply]
  exact ConcreteCategory.congr_hom h p

end Representation

section Functor

variable (Λ x) in
/-- **The monodromy functor.** A locally constant sheaf of finite `Λ`-modules goes to its stalk at
`x` with the action of the étale fundamental group. -/
@[expose] noncomputable def finiteLocallyConstantMonodromy :
    FiniteLocallyConstantModuleSheaf S Λ ⥤ FiniteSmoothRep.{u} Λ (EtaleFundamentalGroup x) where
  obj F := ⟨SmoothRep.of (monodromyRepresentation x F), finite_etaleStalk F⟩
  map φ := ObjectProperty.homMk <| ObjectProperty.homMk <| Rep.ofHom
    ⟨((etaleStalk Λ x).map φ.hom).hom, fun σ ↦ LinearMap.ext fun a ↦
      etaleStalk_map_monodromyRepresentation φ σ a⟩
  map_id F := by
    ext a
    exact ConcreteCategory.congr_hom ((etaleStalk Λ x).map_id F.obj) a
  map_comp φ ψ := by
    ext a
    exact ConcreteCategory.congr_hom ((etaleStalk Λ x).map_comp φ.hom ψ.hom) a

/-- The underlying representation of `finiteLocallyConstantMonodromy Λ x` is the monodromy
representation. -/
@[simp]
theorem finiteLocallyConstantMonodromy_obj_obj_obj (F : FiniteLocallyConstantModuleSheaf S Λ) :
    ((finiteLocallyConstantMonodromy Λ x).obj F).obj.obj = Rep.of (monodromyRepresentation x F) :=
  (rfl)

/-- On morphisms, `finiteLocallyConstantMonodromy Λ x` is the map of stalks at `x`. -/
@[simp]
theorem finiteLocallyConstantMonodromy_map_hom_hom_hom_apply
    {F G : FiniteLocallyConstantModuleSheaf S Λ}
    (φ : F ⟶ G) (a : (etaleStalk Λ x).obj F.obj) :
    ((finiteLocallyConstantMonodromy Λ x).map φ).hom.hom.hom a = (etaleStalk Λ x).map φ.hom a :=
  (rfl)

variable [ConnectedSpace S]

/-- Over a connected scheme, a morphism of locally constant sheaves of finite modules is determined
by its map of stalks at `x`. -/
instance faithful_finiteLocallyConstantMonodromy :
    (finiteLocallyConstantMonodromy (S := S) Λ x).Faithful where
  map_injective {F G φ ψ} h := by
    refine (forgetModule S Λ).map_injective ((finiteLocallyConstantStalk x).map_injective ?_)
    ext a
    obtain ⟨a, rfl⟩ := (forgetModuleStalkEquiv x F).surjective a
    refine (forgetModuleStalkEquiv_naturality φ a).symm.trans
      (Eq.trans ?_ (forgetModuleStalkEquiv_naturality ψ a))
    exact congrArg _ (congr(($h).hom.hom.hom a))

/-- A morphism of the underlying sheaves of sets, on sections. -/
private noncomputable def sectionMap {F G : FiniteLocallyConstantModuleSheaf S Λ}
    (ψ : (forgetModule S Λ).obj F ⟶ (forgetModule S Λ).obj G) (U : S.Etale) :
    F.obj.obj.obj (op U) → G.obj.obj.obj (op U) :=
  fun s ↦ ψ.hom.hom.app (op U) s

/-- Over a connected scheme, a morphism of the underlying sheaves of sets of locally constant
sheaves of finite modules is linear on sections if its map of stalks at one point is linear:
transport along paths shows that it is linear on all stalks. -/
private theorem isLinearMap_app_of_isLinearMap_stalk {F G : FiniteLocallyConstantModuleSheaf S Λ}
    (ψ : (forgetModule S Λ).obj F ⟶ (forgetModule S Λ).obj G)
    (f : (etaleStalk Λ x).obj F.obj →ₗ[Λ] (etaleStalk Λ x).obj G.obj)
    (hf : ∀ a, (finiteLocallyConstantStalk x).map ψ (forgetModuleStalkEquiv x F a) =
      forgetModuleStalkEquiv x G (f a)) (U : S.Etale) :
    IsLinearMap Λ (sectionMap ψ U) := by
  -- At every geometric point `y`, the map `ψ` induces a linear map of stalks: `f`, transported
  -- along a path from `x` to `y`.
  have key (Ω' : Type u) [Field Ω'] [IsSepClosed Ω'] (y : Spec (.of Ω') ⟶ S) :
      ∃ g : (etaleStalk Λ y).obj F.obj →ₗ[Λ] (etaleStalk Λ y).obj G.obj,
        ∀ (u : (Scheme.pointSmallEtale y).fiber.obj U) (s : F.obj.obj.obj (op U)),
          (Scheme.pointSmallEtale y).toPresheafFiber U u G.obj.obj (sectionMap ψ U s) =
            g ((Scheme.pointSmallEtale y).toPresheafFiber U u F.obj.obj s) := by
    obtain ⟨γ⟩ := nonempty_fiber_iso x y
    refine ⟨(stalkPathLinearEquiv γ G).toLinearMap ∘ₗ f ∘ₗ
      (stalkPathLinearEquiv γ F).symm.toLinearMap, fun u s ↦ ?_⟩
    generalize hb : (Scheme.pointSmallEtale y).toPresheafFiber U u F.obj.obj s = b
    obtain ⟨a, rfl⟩ := (stalkPathLinearEquiv γ F).surjective b
    refine (forgetModuleStalkEquiv y G).injective ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    rw [forgetModuleStalkEquiv_stalkPathLinearEquiv, ← hf]
    -- Pass to the underlying sheaves of sets, where `ψ` commutes with germs and with transport.
    have hs : (Scheme.pointSmallEtale y).toPresheafFiber U u ((forgetModule S Λ).obj F).obj.obj s =
        (stalkPathIso γ).hom.app _ (forgetModuleStalkEquiv x F a) := by
      rw [← forgetModuleStalkEquiv_toPresheafFiber, hb, forgetModuleStalkEquiv_stalkPathLinearEquiv]
    rw [forgetModuleStalkEquiv_toPresheafFiber]
    -- `ψ` commutes with germs at `u`, ...
    refine ((Scheme.pointSmallEtale y).toPresheafFiber_naturality_apply ψ.hom.hom U u s).symm.trans
      ((congrArg ((finiteLocallyConstantStalk y).map ψ) hs).trans ?_)
    -- ... and with transport along `γ`.
    exact (ConcreteCategory.congr_hom ((stalkPathIso γ).hom.naturality ψ) _).symm
  constructor
  · intro s t
    refine Scheme.eq_of_forall_toPresheafFiber_eq G.obj fun Ω' _ _ y u ↦ ?_
    obtain ⟨g, hg⟩ := key Ω' y
    rw [hg, map_add, map_add, hg, hg]
    exact map_add g _ _
  · intro r s
    refine Scheme.eq_of_forall_toPresheafFiber_eq G.obj fun Ω' _ _ y u ↦ ?_
    obtain ⟨g, hg⟩ := key Ω' y
    rw [hg, map_smul, map_smul, hg]
    exact map_smul g _ _

/-- Over a connected scheme, every map of stalks at `x` of locally constant sheaves of finite
modules which is linear and commutes with the monodromy representations comes from a morphism of
sheaves. -/
instance full_finiteLocallyConstantMonodromy :
    (finiteLocallyConstantMonodromy (S := S) Λ x).Full where
  map_surjective {F G} f := by
    let f₀ : (etaleStalk Λ x).obj F.obj →ₗ[Λ] (etaleStalk Λ x).obj G.obj :=
      f.hom.hom.hom.toLinearMap
    have hf₀ (σ : EtaleFundamentalGroup x) (a : (etaleStalk Λ x).obj F.obj) :
        f₀ (monodromyRepresentation x F σ a) = monodromyRepresentation x G σ (f₀ a) :=
      LinearMap.congr_fun (f.hom.hom.hom.isIntertwining' σ) a
    -- The map of underlying sheaves of sets.
    obtain ⟨ψ, hψ⟩ := exists_finiteLocallyConstantStalk_map_eq (x := x)
      (F := (forgetModule S Λ).obj F) (G := (forgetModule S Λ).obj G)
      (fun a ↦ forgetModuleStalkEquiv x G (f₀ ((forgetModuleStalkEquiv x F).symm a)))
      fun σ a ↦ by
        obtain ⟨a, rfl⟩ := (forgetModuleStalkEquiv x F).surjective a
        rw [← forgetModuleStalkEquiv_monodromyRepresentation, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply, hf₀, forgetModuleStalkEquiv_monodromyRepresentation]
    have hψ' (a : (etaleStalk Λ x).obj F.obj) :
        (finiteLocallyConstantStalk x).map ψ (forgetModuleStalkEquiv x F a) =
          forgetModuleStalkEquiv x G (f₀ a) := by rw [hψ, Equiv.symm_apply_apply]
    let φ : F ⟶ G := ObjectProperty.homMk ⟨
      { app U := ModuleCat.ofHom (isLinearMap_app_of_isLinearMap_stalk ψ f₀ hψ' U.unop).mk'
        naturality U V g := by
          ext s
          exact ConcreteCategory.congr_hom (ψ.hom.hom.naturality g) s }⟩
    have hφ : (forgetModule S Λ).map φ = ψ := by
      ext : 4
      -- Each component of `φ` is the component `ψ.hom.hom.app` of `ψ`, repackaged as a linear map
      -- by `IsLinearMap.mk'` and `ModuleCat.ofHom`, which the forgetful functor strips off again.
      rfl
    refine ⟨φ, ?_⟩
    ext a
    refine (forgetModuleStalkEquiv x G).injective ?_
    refine (forgetModuleStalkEquiv_naturality φ a).trans ?_
    rw [hφ]
    exact hψ' a

end Functor

end TauCeti.FiniteEtaleScheme
