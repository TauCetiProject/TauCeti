/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RepresentationTheory.Invariants
public import TauCeti.CategoryTheory.Galois.Sheaf
public import TauCeti.RepresentationTheory.ToAction

/-!
# Sheaves of modules on finite continuous `G`-sets from representations

Let `G` be a topological group and `ρ` a representation of `G` on a `Λ`-module `M`. On a finite
continuous `G`-set `S`, the `G`-equivariant maps from `S` to `M` form a `Λ`-module
(`ContAction.equivariantMaps ρ S`), and restriction along `G`-maps makes them a presheaf of
`Λ`-modules (`ContAction.modulePresheaf ρ`). Its underlying presheaf of sets is the presheaf of
`G`-maps into the underlying `G`-set `Representation.toAction ρ` of `ρ`
(`ContAction.modulePresheafCompForgetIso`), so it is a sheaf for the jointly surjective topology
(`ContAction.isSheaf_modulePresheaf`), bundled as `ContAction.moduleSheaf ρ`. When `Λ` is
Noetherian and `M` is finitely generated, its values are finitely generated. Its sections over a
point are the invariants of `ρ` (`ContAction.modulePresheafObjEquivInvariants`), its sections over a
`G`-torsor are `M` (`ContAction.modulePresheafObjEquivOfBijective`), and for `G` finite
discrete and `M ≠ 0` it has a nonzero section over the left regular `G`-set
(`ContAction.nontrivial_modulePresheaf_obj_leftRegular`).

## Main definitions

* `ContAction.equivariantMaps ρ S`: the `Λ`-module of `G`-maps from `S` to `M`.
* `ContAction.modulePresheaf ρ`: the presheaf of these modules on finite continuous `G`-sets, with
  sections `ContAction.modulePresheafObjEquiv`, determined by their values
  (`ContAction.modulePresheafObj_ext`).
* `ContAction.moduleSheaf ρ`: the same presheaf, as a sheaf for the jointly surjective topology.
* `ContAction.modulePresheafObjEquivOfBijective`: over a finite `G`-set on which `G` acts simply
  transitively, evaluation at a point identifies `G`-maps into `ρ` with `M`.
* `ContAction.modulePresheafObjEquivInvariants`: sections over a terminal `G`-set are invariants.
* `ContAction.modulePresheafMap f`: the map of presheaves given by composing `G`-maps with an
  intertwining map `f`.

## Main results

* `ContAction.isSheaf_modulePresheaf`: `G`-maps into a representation form a sheaf of
  `Λ`-modules for the jointly surjective topology.
* `ContAction.nontrivial_modulePresheaf_obj_leftRegular`: a nonzero section over the left regular
  `G`-set.
-/

public section

open CategoryTheory Limits Opposite FintypeCatDiscrete

universe u

namespace ContAction

variable {G : Type u} [Group G] [TopologicalSpace G]
  {Λ : Type u} [CommRing Λ] {M : Type u} [AddCommGroup M] [Module Λ M]
  (ρ : Representation Λ G M)

/-- The `Λ`-module of `G`-equivariant maps from the underlying set of a finite continuous `G`-set
`S` to a representation `ρ` of `G` on `M`. -/
def equivariantMaps (S : ContAction FintypeCat.{u} G) :
    Submodule Λ ((fiberFunctor G).obj S → M) where
  carrier := {φ | ∀ (g : G) s, φ (g • s) = ρ g (φ s)}
  add_mem' {φ ψ} hφ hψ g s := by simp [hφ g s, hψ g s]
  zero_mem' g s := by simp
  smul_mem' c φ hφ g s := by simp [hφ g s]

@[simp]
theorem mem_equivariantMaps {S : ContAction FintypeCat.{u} G}
    (φ : (fiberFunctor G).obj S → M) :
    φ ∈ equivariantMaps ρ S ↔ ∀ (g : G) s, φ (g • s) = ρ g (φ s) :=
  Iff.rfl

/-- The presheaf of `Λ`-modules of `G`-equivariant maps into a representation `ρ` of `G`, on
finite continuous `G`-sets; restriction is precomposition. -/
def modulePresheaf : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} Λ where
  obj S := ModuleCat.of Λ (equivariantMaps ρ S.unop)
  map f := ModuleCat.ofHom
    { toFun φ := ⟨φ.val ∘ (fiberFunctor G).map f.unop, (mem_equivariantMaps ρ _).2 fun g s ↦ by
        simp only [Function.comp_apply, fiberFunctor_map_smul,
          (mem_equivariantMaps ρ _).1 φ.property]⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

/-- The sections of `modulePresheaf ρ` over `S` are the `G`-maps from `S` into `ρ`. -/
noncomputable def modulePresheafObjEquiv (S : ContAction FintypeCat.{u} G) :
    (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] equivariantMaps ρ S :=
  LinearEquiv.refl _ _

/-- Restriction of `G`-equivariant maps is precomposition. -/
theorem modulePresheafObjEquiv_map_apply {S T : ContAction FintypeCat.{u} G} (f : T ⟶ S)
    (φ : (modulePresheaf ρ).obj (op S)) (t : (fiberFunctor G).obj T) :
    (modulePresheafObjEquiv ρ T ((modulePresheaf ρ).map f.op φ)).val t =
      (modulePresheafObjEquiv ρ S φ).val ((fiberFunctor G).map f t) :=
  (rfl)

/-- Sections of `modulePresheaf ρ` are determined by their values. -/
theorem modulePresheafObj_ext {S : ContAction FintypeCat.{u} G}
    {φ ψ : (modulePresheaf ρ).obj (op S)}
    (h : ∀ s, (modulePresheafObjEquiv ρ S φ).val s = (modulePresheafObjEquiv ρ S ψ).val s) :
    φ = ψ :=
  (modulePresheafObjEquiv ρ S).injective (Subtype.ext (funext h))

/-- **`G`-maps from a `G`-torsor.** On a finite continuous `G`-set on which `G` acts simply
transitively, so that `g ↦ g • s₀` is a bijection, evaluation at `s₀` identifies the `G`-maps into
`ρ` with `M`; the inverse sends `m` to the map `g • s₀ ↦ ρ g m`. -/
noncomputable def modulePresheafObjEquivOfBijective {S : ContAction FintypeCat.{u} G}
    (s₀ : (fiberFunctor G).obj S) (h : Function.Bijective fun g : G ↦ g • s₀) :
    (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] M :=
  let e := Equiv.ofBijective _ h
  have he₀ (g : G) : e g = g • s₀ := rfl
  have he (g : G) (s) : e.symm (g • s) = g * e.symm s :=
    e.symm_apply_eq.mpr (by rw [he₀, mul_smul, ← he₀, e.apply_symm_apply])
  { toFun φ := φ.val s₀
    invFun m := ⟨fun s ↦ ρ (e.symm s) m, (mem_equivariantMaps ρ _).2 fun g s ↦ by
      rw [he, map_mul, mul_apply_eq_comp]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv φ := Subtype.ext (funext fun s ↦ by
      dsimp only
      rw [← (mem_equivariantMaps ρ _).1 φ.property, ← he₀, e.apply_symm_apply])
    right_inv m := by
      dsimp only
      rw [show e.symm s₀ = 1 from e.symm_apply_eq.mpr (one_smul G s₀).symm, map_one]
      rfl }

/-- `modulePresheafObjEquivOfBijective` evaluates a `G`-map at the base point. -/
@[simp]
theorem modulePresheafObjEquivOfBijective_apply {S : ContAction FintypeCat.{u} G}
    (s₀ : (fiberFunctor G).obj S) (h : Function.Bijective fun g : G ↦ g • s₀)
    (φ : (modulePresheaf ρ).obj (op S)) :
    modulePresheafObjEquivOfBijective ρ s₀ h φ = (modulePresheafObjEquiv ρ S φ).val s₀ :=
  (rfl)

/-- The inverse of `modulePresheafObjEquivOfBijective` sends `m` to the `G`-map
`g • s₀ ↦ ρ g m`. -/
theorem modulePresheafObjEquivOfBijective_symm_apply_smul {S : ContAction FintypeCat.{u} G}
    (s₀ : (fiberFunctor G).obj S) (h : Function.Bijective fun g : G ↦ g • s₀) (m : M) (g : G) :
    (modulePresheafObjEquiv ρ S ((modulePresheafObjEquivOfBijective ρ s₀ h).symm m)).val
        (g • s₀) =
      ρ g m := by
  rw [(mem_equivariantMaps ρ _).1 (Subtype.property _),
    ← modulePresheafObjEquivOfBijective_apply ρ s₀ h,
    LinearEquiv.apply_symm_apply]

/-- The underlying presheaf of sets of `modulePresheaf ρ` is the presheaf of `G`-maps into the
underlying `G`-set of `ρ`. -/
noncomputable def modulePresheafCompForgetIso :
    modulePresheaf ρ ⋙ forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u} ⋙ forget AddCommGrpCat.{u} ≅
      (homPresheaf G).obj ρ.toAction :=
  -- `ρ.toAction` is `Action.ofMulAction` for `MulAction.compHom M ρ`, so its underlying type is
  -- `M` and `g` acts on it by `ρ g`, definitionally (`Representation.toAction_V`,
  -- `Representation.toAction_ρ_apply`). Hence the defining condition of `equivariantMaps ρ` and
  -- `MulActionHom.map_smul'` for `G`-maps into `ρ.toAction.V` agree, and both directions keep the
  -- underlying function, so naturality (precomposition on both sides) is `rfl`. The `let` only
  -- states the type `→[G] ρ.toAction.V` through the `ToType` wrapper of the presheaf's values.
  NatIso.ofComponents (fun S ↦ Equiv.toIso
    { toFun φ := (⟨φ.val, φ.property⟩ : (fiberFunctor G).obj S.unop →[G] ρ.toAction.V)
      invFun φ :=
        let ψ : (fiberFunctor G).obj S.unop →[G] ρ.toAction.V := φ
        ⟨ψ, ψ.map_smul'⟩
      left_inv _ := rfl
      right_inv _ := rfl }) fun _ ↦ rfl

/-- Under `modulePresheafCompForgetIso`, a section keeps its values. -/
theorem homPresheafObjEquiv_modulePresheafCompForgetIso (S : ContAction FintypeCat.{u} G)
    (φ : (modulePresheaf ρ).obj (op S)) (s : (fiberFunctor G).obj S) :
    homPresheafObjEquiv ρ.toAction S ((modulePresheafCompForgetIso ρ).hom.app (op S) φ) s =
      (modulePresheafObjEquiv ρ S φ).val s :=
  (rfl)

section Map

variable {ρ} {M' M'' : Type u} [AddCommGroup M'] [Module Λ M'] [AddCommGroup M''] [Module Λ M'']
  {ρ' : Representation Λ G M'} {ρ'' : Representation Λ G M''}

/-- An intertwining map of representations acts on `G`-maps into them by composition. -/
def modulePresheafMap (f : ρ.IntertwiningMap ρ') : modulePresheaf ρ ⟶ modulePresheaf ρ' where
  app S := ModuleCat.ofHom <|
    ((f.toLinearMap.compLeft _).comp (equivariantMaps ρ S.unop).subtype).codRestrict
      (equivariantMaps ρ' S.unop) fun φ ↦ (mem_equivariantMaps ρ' _).2 fun g s ↦ by
        simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.compLeft_apply,
          Function.comp_apply, (mem_equivariantMaps ρ _).1 φ.property]
        exact f.isIntertwining _ _ g (φ.val s)
  naturality _ _ _ := rfl

/-- `modulePresheafMap f` composes `G`-maps with `f`. -/
theorem modulePresheafObjEquiv_modulePresheafMap_app (f : ρ.IntertwiningMap ρ')
    (S : ContAction FintypeCat.{u} G) (φ : (modulePresheaf ρ).obj (op S))
    (s : (fiberFunctor G).obj S) :
    (modulePresheafObjEquiv ρ' S ((modulePresheafMap f).app (op S) φ)).val s =
      f ((modulePresheafObjEquiv ρ S φ).val s) :=
  (rfl)

variable (ρ) in
/-- The identity intertwining map induces the identity. -/
@[simp]
theorem modulePresheafMap_id :
    modulePresheafMap (Representation.IntertwiningMap.id ρ) = 𝟙 (modulePresheaf ρ) :=
  (rfl)

/-- `modulePresheafMap` is compatible with composition. -/
theorem modulePresheafMap_comp (f : ρ.IntertwiningMap ρ') (f' : ρ'.IntertwiningMap ρ'') :
    modulePresheafMap (f'.comp f) = modulePresheafMap f ≫ modulePresheafMap f' :=
  (rfl)

end Map

/-- **`G`-maps into a representation form a sheaf of modules.** For a representation `ρ` of `G`
on a `Λ`-module, the `G`-equivariant maps into it form a sheaf of `Λ`-modules on finite
continuous `G`-sets for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf [IsTopologicalGroup G] :
    Presheaf.IsSheaf (jointlySurjectiveTopology G) (modulePresheaf ρ) :=
  Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ (ModuleCat.{u} Λ) AddCommGrpCat.{u})
    (Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
      ((Presheaf.isSheaf_of_iso_iff (modulePresheafCompForgetIso ρ)).2
        (isSheaf_homPresheaf ρ.toAction)))

/-- The `G`-equivariant maps into a representation `ρ`, as a sheaf of `Λ`-modules on finite
continuous `G`-sets for the jointly surjective topology. -/
@[expose]
noncomputable def moduleSheaf [IsTopologicalGroup G] :
    Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ) :=
  ⟨modulePresheaf ρ, isSheaf_modulePresheaf ρ⟩

/-- The underlying presheaf of `moduleSheaf ρ` is `modulePresheaf ρ`. -/
@[simp]
theorem moduleSheaf_obj [IsTopologicalGroup G] : (moduleSheaf ρ).obj = modulePresheaf ρ :=
  (rfl)

/-- The `G`-equivariant maps from a finite `G`-set to a finitely generated module over a
Noetherian ring form a finitely generated module. -/
instance instModuleFiniteModulePresheafObj [IsNoetherianRing Λ] [Module.Finite Λ M]
    (S : (ContAction FintypeCat.{u} G)ᵒᵖ) : Module.Finite Λ ((modulePresheaf ρ).obj S) :=
  have : Finite ((fiberFunctor G).obj S.unop) := inferInstanceAs (Finite S.unop.obj.V)
  Module.Finite.of_injective (equivariantMaps ρ S.unop).subtype Subtype.val_injective

variable [IsTopologicalGroup G]

/-- **`G`-maps from a point are the invariants.** Over a terminal finite continuous `G`-set `S`,
whose underlying set is a point, evaluation at that point identifies the `G`-maps from `S` into
`ρ` with the invariants of `ρ`. -/
noncomputable def modulePresheafObjEquivInvariants {S : ContAction FintypeCat.{u} G}
    (hS : IsTerminal S) : (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] Representation.invariants ρ :=
  letI : Unique ((fiberFunctor G).obj S) :=
    Types.isTerminalEquivUnique _ (hS.isTerminalObj (fiberFunctor G))
  { toFun φ := ⟨φ.val default, fun g ↦ by
      rw [← (mem_equivariantMaps ρ _).1 φ.property, Subsingleton.elim (g • default) default]⟩
    invFun v := ⟨fun _ ↦ v, (mem_equivariantMaps ρ _).2 fun g _ ↦ (v.property g).symm⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    left_inv φ := Subtype.ext (funext fun s ↦ by rw [Subsingleton.elim s default])
    right_inv _ := rfl }

/-- Under `modulePresheafObjEquivInvariants`, a `G`-map from a point is sent to its value. -/
theorem coe_modulePresheafObjEquivInvariants_apply {S : ContAction FintypeCat.{u} G}
    (hS : IsTerminal S) (φ : (modulePresheaf ρ).obj (op S)) (s : (fiberFunctor G).obj S) :
    (modulePresheafObjEquivInvariants ρ hS φ : M) = (modulePresheafObjEquiv ρ S φ).val s := by
  let : Unique ((fiberFunctor G).obj S) :=
    Types.isTerminalEquivUnique _ (hS.isTerminalObj (fiberFunctor G))
  rw [Subsingleton.elim s default]
  rfl

/-- **`G`-maps from the left regular `G`-set.** For a finite discrete group `G` and `M ≠ 0`, there
is a nonzero `G`-map from the left regular `G`-set into `ρ`: the orbit map `g ↦ ρ g m` of a
nonzero `m`. -/
theorem nontrivial_modulePresheaf_obj_leftRegular [Finite G] [DiscreteTopology G] [Nontrivial M] :
    Nontrivial ((modulePresheaf ρ).obj (op (leftRegular G))) := by
  -- The left regular `G`-set is a `G`-torsor: `g ↦ g • 1` is the identification with `G`.
  have h : Function.Bijective fun g : G ↦ g • (leftRegularFiberEquiv G).symm 1 := by
    convert (leftRegularFiberEquiv G).symm.bijective using 1
    funext g
    rw [Equiv.eq_symm_apply, leftRegularFiberEquiv_smul, Equiv.apply_symm_apply, mul_one]
  exact (modulePresheafObjEquivOfBijective ρ _ h).nontrivial_congr.2 ‹_›

end ContAction
