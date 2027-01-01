/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import TauCeti.Algebra.Category.ModuleCat.ForgetCorepresentable
public import TauCeti.CategoryTheory.Galois.ModuleSheaf.Basic
public import TauCeti.RepresentationTheory.Smooth.Category

/-!
# Sheaves of modules on finite continuous `G`-sets are smooth representations

Let `G` be a topological group and `Λ` a commutative ring. The stalk at `ContAction.point G` of a
presheaf of `Λ`-modules on the finite continuous `G`-sets is a `Λ`-module, and `G` acts on it
linearly by translating the point (`ContAction.stalkRepresentation`). The stabilizers of this action
are open. For compact `G`, for instance a profinite Galois group, taking stalks is an equivalence
from sheaves of `Λ`-modules for the jointly surjective topology to smooth representations of `G`
over `Λ` (`ContAction.moduleSheafEquiv`), with inverse the sheaf `ContAction.moduleSheaf ρ` of
`G`-maps into a representation `ρ`. This is the linear form of `ContAction.sheafEquiv`, and is
deduced from it: the set underlying the stalk of a sheaf of modules is the stalk of the underlying
sheaf of sets, compatibly with the actions (`ContAction.forgetStalkEquiv_stalkRepresentation`).

## Main definitions

* `ContAction.moduleStalk P`: the stalk of a presheaf of modules.
* `ContAction.stalkRepresentation P`: the stalk of a presheaf of modules, as a representation.
* `ContAction.moduleSheafObjEquivInvariants`: the global sections of a sheaf of modules are the
  invariants of its stalk.
* `ContAction.fromModuleSheaf Λ G`: the functor sending a sheaf of modules to its stalk.
* `ContAction.toModuleSheaf Λ G`: the functor sending a smooth representation to the sheaf of
  `G`-maps into it.
* `ContAction.moduleSheafEquiv Λ G`: for compact `G`, sheaves of `Λ`-modules are equivalent to
  smooth representations.

## Main results

* `ContAction.stalkRepresentation_germ`: `G` acts on germs by translating the point.
* `ContAction.isSmooth_stalkRepresentation`: the stalk is a smooth representation.
* `ContAction.moduleGermHom_bijective`: the sections of a sheaf of modules are the `G`-maps into
  its stalk.
* `ContAction.evalModuleStalk_bijective`: for compact `G`, the stalk of the sheaf of `G`-maps into
  a smooth representation is that representation.

## References

* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé VIII, §2.
-/

public section

open CategoryTheory Opposite FintypeCatDiscrete TauCeti

universe u

namespace ContAction

variable {Λ : Type u} [CommRing Λ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

section Stalk

variable (P : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} Λ)

/-- The stalk of a presheaf of `Λ`-modules at `point G`. -/
noncomputable abbrev moduleStalk : ModuleCat.{u} Λ :=
  (point G).presheafFiber.obj P

/-- The stalk of a presheaf of `Λ`-modules at `point G`, with `G` acting linearly by translating the
point. -/
noncomputable def stalkRepresentation :
    Representation Λ G (moduleStalk P) where
  toFun g := ((pointSMul G g).presheafFiber.app P).hom
  map_one' := by
    rw [pointSMul_one, GrothendieckTopology.Point.Hom.presheafFiber_id, NatTrans.id_app,
      ModuleCat.hom_id, Module.End.one_eq_id]
  map_mul' g h := by
    rw [pointSMul_mul, GrothendieckTopology.Point.Hom.presheafFiber_comp, NatTrans.comp_app,
      ModuleCat.hom_comp, Module.End.mul_eq_comp]

/-- `g` acts on the stalk by the map induced by the translation `pointSMul G g` of the point. -/
theorem stalkRepresentation_apply (g : G) :
    stalkRepresentation P g = ((pointSMul G g).presheafFiber.app P).hom :=
  (rfl)

/-- `G` acts on germs by translating the point. -/
@[simp]
theorem stalkRepresentation_germ (g : G) (S : ContAction FintypeCat.{u} G)
    (s : (fiberFunctor G).obj S) (z : P.obj (op S)) :
    stalkRepresentation P g ((point G).toPresheafFiber S s P z) =
      (point G).toPresheafFiber S (g • s) P z :=
  ConcreteCategory.congr_hom ((point G).toPresheafFiber_presheafFiberDesc (P := P) _ _ S s) z

/-- **The stalk of a presheaf of modules is a smooth representation.** -/
instance isSmooth_stalkRepresentation : (stalkRepresentation P).IsSmooth where
  isOpen_stabilizer p := by
    obtain ⟨S, s, z, rfl⟩ := (point G).toPresheafFiber_jointly_surjective (P := P) p
    refine Subgroup.isOpen_mono (fun g hg ↦ Representation.mem_stabilizer.2 ?_)
      (isOpen_stabilizer S s)
    rw [stalkRepresentation_germ, MulAction.mem_stabilizer_iff.1 hg]

/-- The set underlying the stalk of a presheaf of modules is the stalk of the underlying presheaf of
sets. -/
noncomputable def forgetStalkEquiv :
    moduleStalk P ≃ ((stalk G).obj (P ⋙ forget (ModuleCat.{u} Λ))).V :=
  (((point G).presheafFiberCompIso (forget (ModuleCat.{u} Λ))).app P).symm.toEquiv

/-- `forgetStalkEquiv` sends the germ of a section to the germ of the same section of the underlying
presheaf of sets. -/
@[simp]
theorem forgetStalkEquiv_germ (S : ContAction FintypeCat.{u} G) (s : (fiberFunctor G).obj S)
    (z : P.obj (op S)) :
    forgetStalkEquiv P ((point G).toPresheafFiber S s P z) =
      germ (P ⋙ forget (ModuleCat.{u} Λ)) S s z := by
  refine ((forgetStalkEquiv P).symm_apply_eq.1 ?_).symm
  exact ConcreteCategory.congr_hom
    ((point G).toPresheafFiber_presheafFiberCompIso_hom_app (forget (ModuleCat.{u} Λ)) S s P) z

/-- `forgetStalkEquiv` is `G`-equivariant. -/
theorem forgetStalkEquiv_stalkRepresentation (g : G) (p : moduleStalk P) :
    forgetStalkEquiv P (stalkRepresentation P g p) = g • forgetStalkEquiv P p := by
  obtain ⟨S, s, z, rfl⟩ := (point G).toPresheafFiber_jointly_surjective (P := P) p
  rw [stalkRepresentation_germ, forgetStalkEquiv_germ, forgetStalkEquiv_germ, smul_germ]

/-- The germs of a section of a presheaf of modules, as a `G`-map into the stalk, linearly in the
section. -/
noncomputable def moduleGermHom (S : ContAction FintypeCat.{u} G) :
    P.obj (op S) →ₗ[Λ] ((stalkRepresentation P).funLeft S.obj.V).invariants where
  toFun z := ⟨fun s ↦ (point G).toPresheafFiber S s P z,
    (Representation.mem_invariants_funLeft_iff (stalkRepresentation P)).2 fun g s ↦
      (stalkRepresentation_germ P g S s z).symm⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ map_smul _ _ _)

/-- `moduleGermHom P S z` sends a point to the germ of `z` there. -/
theorem moduleGermHom_apply_coe (S : ContAction FintypeCat.{u} G) (z : P.obj (op S))
    (s : (fiberFunctor G).obj S) :
    (moduleGermHom P S z).val s = (point G).toPresheafFiber S s P z :=
  (rfl)

/-- A presheaf of modules maps to the presheaf of `G`-maps into its stalk, by taking germs. -/
noncomputable def moduleGermNatTrans :
    P ⟶ Functor.modulePresheaf (toAction G) (stalkRepresentation P) where
  app S := ModuleCat.ofHom
    ((modulePresheafObjEquiv (stalkRepresentation P) S.unop).symm.toLinearMap ∘ₗ
      moduleGermHom P S.unop)
  naturality S T f := by
    ext z
    refine modulePresheafObj_ext _ fun s ↦ ?_
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    rw [← Quiver.Hom.op_unop f, modulePresheafObjEquiv_map_apply, LinearEquiv.apply_symm_apply,
      moduleGermHom_apply_coe, moduleGermHom_apply_coe]
    exact (point G).toPresheafFiber_w_apply f.unop s P z

/-- `moduleGermNatTrans P` sends a section to the `G`-map of its germs. -/
theorem modulePresheafObjEquiv_moduleGermNatTrans_app (S : ContAction FintypeCat.{u} G)
    (z : P.obj (op S)) :
    modulePresheafObjEquiv (stalkRepresentation P) S ((moduleGermNatTrans P).app (op S) z) =
      moduleGermHom P S z :=
  LinearEquiv.apply_symm_apply _ _

end Stalk

/-- **The sections of a sheaf of modules over `S` are the `G`-maps from `S` into its stalk.** -/
theorem moduleGermHom_bijective (F : Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ))
    (S : ContAction FintypeCat.{u} G) : Function.Bijective (moduleGermHom F.obj S) := by
  let F' := (sheafCompose (jointlySurjectiveTopology G) (forget (ModuleCat.{u} Λ))).obj F
  refine ⟨fun z₁ z₂ h ↦ germ_ext F' fun s ↦ ?_, fun φ ↦ ?_⟩
  · have := congr(forgetStalkEquiv F.obj (($h).val s))
    rwa [moduleGermHom_apply_coe, moduleGermHom_apply_coe, forgetStalkEquiv_germ,
      forgetStalkEquiv_germ] at this
  · obtain ⟨z, hz⟩ := germHom_surjective F' S
      { toFun s := forgetStalkEquiv F.obj (φ.val s)
        map_smul' g s := by
          rw [(Representation.mem_invariants_funLeft_iff (stalkRepresentation F.obj)).1
            φ.property,
            forgetStalkEquiv_stalkRepresentation,
            id_eq] }
    refine ⟨z, Subtype.ext (funext fun s ↦ (forgetStalkEquiv F.obj).injective ?_)⟩
    rw [moduleGermHom_apply_coe, forgetStalkEquiv_germ]
    exact (germHom_apply _ S z s).symm.trans congr($hz s)

/-- **Global sections are the invariants of the stalk.** Over a terminal finite continuous `G`-set,
whose underlying set is a point, taking germs at that point identifies the sections of a sheaf of
modules with the invariants of its stalk. -/
noncomputable def moduleSheafObjEquivInvariants
    (F : Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ)) {S : ContAction FintypeCat.{u} G}
    (hS : Limits.IsTerminal S) :
    F.obj.obj (op S) ≃ₗ[Λ] Representation.invariants (stalkRepresentation F.obj) :=
  (LinearEquiv.ofBijective _ (moduleGermHom_bijective F S)).trans <|
    (modulePresheafObjEquiv _ S).symm.trans (modulePresheafObjEquivInvariants _ hS)

/-- `moduleSheafObjEquivInvariants` sends a section to its germ at any point. -/
theorem coe_moduleSheafObjEquivInvariants_apply
    (F : Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ)) {S : ContAction FintypeCat.{u} G}
    (hS : Limits.IsTerminal S) (z : F.obj.obj (op S)) (s : (fiberFunctor G).obj S) :
    (moduleSheafObjEquivInvariants F hS z : moduleStalk F.obj) =
      (point G).toPresheafFiber S s F.obj z :=
  (coe_modulePresheafObjEquivInvariants_apply _ hS _ s).trans <|
    congrArg (fun φ ↦ φ.val s)
      ((modulePresheafObjEquiv _ S).apply_symm_apply (moduleGermHom F.obj S z))

section Eval

variable {M : Type u} [AddCommGroup M] [Module Λ M] (ρ : Representation Λ G M)

/-- Evaluation of germs of `G`-maps into a representation at the point. -/
noncomputable def evalModuleStalk :
    moduleStalk (Functor.modulePresheaf (toAction G) ρ) →ₗ[Λ] M :=
  ((point G).presheafFiberDesc (T := ModuleCat.of Λ M)
    (fun S s ↦ ModuleCat.ofHom (moduleSectionEval ρ (S := S) s))
    fun S T f s ↦ ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
      (moduleSectionEval_apply ρ (S := S) s _).trans <|
        (modulePresheafObjEquiv_map_apply ρ f φ s).trans
          (moduleSectionEval_apply ρ (S := T) _ φ).symm).hom

/-- Evaluating the germ at `s` of a `G`-map `φ` gives `φ s`. -/
@[simp]
theorem evalModuleStalk_germ (S : ContAction FintypeCat.{u} G) (s : (fiberFunctor G).obj S)
    (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) :
    evalModuleStalk ρ ((point G).toPresheafFiber S s (Functor.modulePresheaf (toAction G) ρ) φ) =
      (modulePresheafObjEquiv ρ S φ).val s :=
  (ConcreteCategory.congr_hom ((point G).toPresheafFiber_presheafFiberDesc
    (P := Functor.modulePresheaf (toAction G) ρ) _ _ S s) φ).trans
      (moduleSectionEval_apply ρ (S := S) s φ)

/-- Evaluation of germs is `G`-equivariant. -/
theorem evalModuleStalk_stalkRepresentation (g : G)
    (p : moduleStalk (Functor.modulePresheaf (toAction G) ρ)) :
    evalModuleStalk ρ (stalkRepresentation _ g p) = ρ g (evalModuleStalk ρ p) := by
  obtain ⟨S, s, φ, rfl⟩ :=
    (point G).toPresheafFiber_jointly_surjective (P := Functor.modulePresheaf (toAction G) ρ) p
  rw [stalkRepresentation_germ, evalModuleStalk_germ, evalModuleStalk_germ,
    (Representation.mem_invariants_funLeft_iff ρ).1 (Subtype.property _)]

/-- **The stalk of the sheaf of `G`-maps into a smooth representation is that representation**, for
compact `G`. -/
theorem evalModuleStalk_bijective [CompactSpace G] [ρ.IsSmooth] :
    Function.Bijective (evalModuleStalk ρ) := by
  -- Compare with `evalStalk` for the `G`-set underlying `ρ`.
  let e : moduleStalk (Functor.modulePresheaf (toAction G) ρ) ≃
      ((stalk G).obj ((homPresheaf G).obj ρ.toAction)).V :=
    (forgetStalkEquiv _).trans
      ((point G).presheafFiber.mapIso (Functor.modulePresheafCompForgetIso (toAction G) ρ)).toEquiv
  have he (p) : evalStalk ρ.toAction (e p) = evalModuleStalk ρ p := by
    obtain ⟨S, s, φ, rfl⟩ :=
      (point G).toPresheafFiber_jointly_surjective (P := Functor.modulePresheaf (toAction G) ρ) p
    have h : e ((point G).toPresheafFiber S s (Functor.modulePresheaf (toAction G) ρ) φ) =
        germ ((homPresheaf G).obj ρ.toAction) S s
          ((Functor.modulePresheafCompForgetIso (toAction G) ρ).hom.app (op S) φ) :=
      (congrArg _ (forgetStalkEquiv_germ _ S s φ)).trans
        ((point G).toPresheafFiber_naturality_apply
          (Functor.modulePresheafCompForgetIso (toAction G) ρ).hom S s φ)
    refine (congrArg (evalStalk ρ.toAction) h).trans ?_
    refine (evalStalk_germ ρ.toAction S s
      ((Functor.modulePresheafCompForgetIso (toAction G) ρ).hom.app (op S) φ)).trans ?_
    exact (homPresheafObjEquiv_modulePresheafCompForgetIso ρ S φ s).trans
      (evalModuleStalk_germ ρ S s φ).symm
  have hρ : Action.isSmooth G ρ.toAction := (Action.isSmooth_iff _).2 fun m ↦ by
    -- `g` acts on `ρ.toAction` by `ρ g`, so the two stabilizers agree.
    convert Representation.IsSmooth.isOpen_stabilizer (ρ := ρ) m using 2
    ext g
    exact Iff.rfl
  exact (funext he : evalStalk ρ.toAction ∘ e = evalModuleStalk ρ) ▸
    (evalStalk_bijective hρ).comp e.bijective

end Eval

variable (Λ G)

/-- **From sheaves of modules to representations**: a sheaf of `Λ`-modules on finite continuous
`G`-sets gives the smooth representation of `G` on its stalk. -/
@[expose]
noncomputable def fromModuleSheaf :
    Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ) ⥤ SmoothRep.{u} Λ G where
  obj F := SmoothRep.of (stalkRepresentation F.obj)
  map {F F'} f := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := ((point G).presheafFiber.map f.hom).hom
      isIntertwining' g := by
        rw [stalkRepresentation_apply, stalkRepresentation_apply, ← ModuleCat.hom_comp,
          ← ModuleCat.hom_comp, (pointSMul G g).presheafFiber.naturality] }
  map_id F := by
    ext p
    exact ConcreteCategory.congr_hom ((point G).presheafFiber.map_id F.obj) p
  map_comp f f' := by
    ext p
    exact ConcreteCategory.congr_hom ((point G).presheafFiber.map_comp f.hom f'.hom) p

/-- **From representations to sheaves of modules**: a smooth representation of `G` gives the sheaf
of `G`-maps into it. -/
-- The unit and counit below use the underlying presheaf in their types.
@[expose]
noncomputable def toModuleSheaf :
    SmoothRep.{u} Λ G ⥤ Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ) :=
  (SmoothRep.isSmoothProperty Λ G).ι ⋙
    Functor.moduleSheafFunctor (toAction G) Λ (fun V ↦ isSheaf_homPresheaf V.ρ.toAction)

variable {Λ G}

/-- The representation underlying `(fromModuleSheaf Λ G).obj F` is the stalk of `F`. -/
theorem fromModuleSheaf_obj (F : Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ)) :
    (fromModuleSheaf Λ G).obj F = SmoothRep.of (stalkRepresentation F.obj) :=
  (rfl)

/-- A morphism of sheaves acts on germs through its action on sections. -/
@[simp]
theorem fromModuleSheaf_map_germ {F F' : Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ)}
    (f : F ⟶ F') (S : ContAction FintypeCat.{u} G) (s : (fiberFunctor G).obj S)
    (z : F.obj.obj (op S)) :
    ((fromModuleSheaf Λ G).map f).hom.hom ((point G).toPresheafFiber S s F.obj z) =
      (point G).toPresheafFiber S s F'.obj (f.hom.app (op S) z) :=
  (point G).toPresheafFiber_naturality_apply f.hom S s z

/-- The sheaf `(toModuleSheaf Λ G).obj V` is the sheaf of `G`-maps into `V`. -/
@[simp]
theorem toModuleSheaf_obj (V : SmoothRep.{u} Λ G) :
    (toModuleSheaf Λ G).obj V = moduleSheaf V.obj.ρ :=
  (rfl)

/-- A morphism of smooth representations acts on the sheaves of `G`-maps by composition. -/
@[simp]
theorem toModuleSheaf_map_hom {V W : SmoothRep.{u} Λ G} (f : V ⟶ W) :
    ((toModuleSheaf Λ G).map f).hom = Functor.modulePresheafMap (toAction G) f.hom.hom :=
  Functor.moduleSheafFunctor_map_hom (toAction G) (Λ := Λ)
    (fun V ↦ isSheaf_homPresheaf V.ρ.toAction) f.hom

variable (Λ G)

/-- The unit of `moduleSheafEquiv`: a sheaf of modules maps to `G`-maps into its stalk, by taking
germs. -/
noncomputable def moduleSheafEquivUnit :
    𝟭 (Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ)) ⟶
      fromModuleSheaf Λ G ⋙ toModuleSheaf Λ G where
  app F := ObjectProperty.homMk (moduleGermNatTrans F.obj)
  naturality F F' f := by
    -- Taking germs commutes with `f`, as a square of maps of presheaves.
    have h : f.hom ≫ moduleGermNatTrans F'.obj =
        moduleGermNatTrans F.obj ≫
          Functor.modulePresheafMap (toAction G) ((fromModuleSheaf Λ G).map f).hom.hom := by
      ext ⟨S⟩ z
      refine modulePresheafObj_ext _ fun s ↦ ?_
      rw [NatTrans.comp_app, ModuleCat.comp_apply, modulePresheafObjEquiv_moduleGermNatTrans_app,
        moduleGermHom_apply_coe, ← fromModuleSheaf_map_germ, ← moduleGermHom_apply_coe,
        ← modulePresheafObjEquiv_moduleGermNatTrans_app]
      -- The right side is `modulePresheafMap` applied to the germs of `z`.
      exact (modulePresheafObjEquiv_modulePresheafMap_app
        ((fromModuleSheaf Λ G).map f).hom.hom S ((moduleGermNatTrans F.obj).app (op S) z) s).symm
    exact ObjectProperty.hom_ext _ (h.trans (congrArg (fun m ↦ moduleGermNatTrans F.obj ≫ m)
      (toModuleSheaf_map_hom ((fromModuleSheaf Λ G).map f)).symm))

/-- The counit of `moduleSheafEquiv`: evaluation of germs of `G`-maps into a smooth
representation. -/
noncomputable def moduleSheafEquivCounit :
    toModuleSheaf Λ G ⋙ fromModuleSheaf Λ G ⟶ 𝟭 (SmoothRep.{u} Λ G) where
  app V := ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap := evalModuleStalk V.obj.ρ
      isIntertwining' g := LinearMap.ext (evalModuleStalk_stalkRepresentation V.obj.ρ g) }
  naturality V W f := by
    ext p
    obtain ⟨S, s, φ, rfl⟩ :=
      (point G).toPresheafFiber_jointly_surjective
        (P := Functor.modulePresheaf (toAction G) V.obj.ρ) p
    refine (congrArg (evalModuleStalk W.obj.ρ)
      (fromModuleSheaf_map_germ ((toModuleSheaf Λ G).map f) S s φ)).trans ?_
    refine (evalModuleStalk_germ W.obj.ρ S s _).trans ?_
    rw [toModuleSheaf_map_hom]
    exact (modulePresheafObjEquiv_modulePresheafMap_app f.hom.hom S φ s).trans
      (congrArg f.hom.hom (evalModuleStalk_germ V.obj.ρ S s φ).symm)

variable {Λ G}

/-- The unit of `moduleSheafEquiv` at a sheaf `F` takes germs of sections of `F`. -/
@[simp]
theorem moduleSheafEquivUnit_app_hom
    (F : Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ)) :
    ((moduleSheafEquivUnit Λ G).app F).hom = moduleGermNatTrans F.obj :=
  (rfl)

/-- The counit of `moduleSheafEquiv` evaluates germs. -/
theorem moduleSheafEquivCounit_app_apply (V : SmoothRep.{u} Λ G)
    (p : moduleStalk (Functor.modulePresheaf (toAction G) V.obj.ρ)) :
    ((moduleSheafEquivCounit Λ G).app V).hom.hom p = evalModuleStalk V.obj.ρ p :=
  (rfl)

variable (Λ G)

instance instIsIsoModuleSheafEquivUnit : IsIso (moduleSheafEquivUnit Λ G) := by
  have (F : Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ)) :
      IsIso ((moduleSheafEquivUnit Λ G).app F) := by
    have (S : (ContAction FintypeCat.{u} G)ᵒᵖ) : IsIso ((moduleGermNatTrans F.obj).app S) :=
      (ConcreteCategory.isIso_iff_bijective _).2
        ((modulePresheafObjEquiv _ S.unop).symm.bijective.comp (moduleGermHom_bijective F S.unop))
    have : IsIso (moduleGermNatTrans F.obj) := NatIso.isIso_of_isIso_app _
    have : IsIso ((ObjectProperty.ι _).map ((moduleSheafEquivUnit Λ G).app F)) := by
      rw [ObjectProperty.ι_map, moduleSheafEquivUnit_app_hom]
      exact this
    exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map ((moduleSheafEquivUnit Λ G).app F)
  exact NatIso.isIso_of_isIso_app _

variable [CompactSpace G]

instance instIsIsoModuleSheafEquivCounit : IsIso (moduleSheafEquivCounit Λ G) := by
  have (V : SmoothRep.{u} Λ G) : IsIso ((moduleSheafEquivCounit Λ G).app V) := by
    let e := LinearEquiv.ofBijective (evalModuleStalk V.obj.ρ)
      (evalModuleStalk_bijective V.obj.ρ)
    have h : (moduleSheafEquivCounit Λ G).app V =
        (SmoothRep.mkIso (V := (fromModuleSheaf Λ G).obj ((toModuleSheaf Λ G).obj V)) e
          fun g ↦ LinearMap.ext (evalModuleStalk_stalkRepresentation V.obj.ρ g)).hom := by
      ext p
      refine (moduleSheafEquivCounit_app_apply V p).trans ?_
      exact (LinearEquiv.ofBijective_apply _ p).symm.trans
        (SmoothRep.mkIso_hom_hom_hom_apply _ _ p).symm
    rw [h]
    infer_instance
  exact NatIso.isIso_of_isIso_app _

/-- **Sheaves of modules on finite continuous `G`-sets are smooth representations.** For a compact
group `G`, sheaves of `Λ`-modules on the site of finite continuous `G`-sets with the jointly
surjective topology are equivalent to representations of `G` over `Λ` with open stabilizers. -/
@[expose]
noncomputable def moduleSheafEquiv :
    Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ) ≌ SmoothRep.{u} Λ G :=
  .mk (fromModuleSheaf Λ G) (toModuleSheaf Λ G) (asIso (moduleSheafEquivUnit Λ G))
    (asIso (moduleSheafEquivCounit Λ G))

/-- The functor of `moduleSheafEquiv` takes stalks. -/
@[simp]
theorem moduleSheafEquiv_functor : (moduleSheafEquiv Λ G).functor = fromModuleSheaf Λ G :=
  (rfl)

/-- The inverse of `moduleSheafEquiv` takes `G`-maps into a smooth representation. -/
@[simp]
theorem moduleSheafEquiv_inverse : (moduleSheafEquiv Λ G).inverse = toModuleSheaf Λ G :=
  (rfl)

/-- The counit of `moduleSheafEquiv` is `moduleSheafEquivCounit`. -/
@[simp]
theorem moduleSheafEquiv_counit : (moduleSheafEquiv Λ G).counit = moduleSheafEquivCounit Λ G :=
  (rfl)

end ContAction
