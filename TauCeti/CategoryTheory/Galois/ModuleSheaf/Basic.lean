/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Action.ModuleSheaf
public import TauCeti.CategoryTheory.Galois.Sheaf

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
* `ContAction.modulePresheafMap_eq`: comparison with the shared map for `toAction G`.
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
noncomputable def equivariantMaps (S : ContAction FintypeCat.{u} G) :
    Submodule Λ (S.obj.V → M) :=
  (ρ.funLeft S.obj.V).invariants

@[simp]
theorem mem_equivariantMaps {S : ContAction FintypeCat.{u} G}
    (φ : S.obj.V → M) :
    φ ∈ equivariantMaps ρ S ↔ ∀ (g : G) s, φ (g • s) = ρ g (φ s) :=
  Representation.mem_invariants_funLeft_iff ρ

/-- The presheaf of `Λ`-modules of `G`-equivariant maps into a representation `ρ` of `G`, on
finite continuous `G`-sets; restriction is precomposition. -/
-- The unit of the finite-site equivalence has this presheaf as its target.
@[expose]
noncomputable def modulePresheaf : (ContAction FintypeCat.{u} G)ᵒᵖ ⥤ ModuleCat.{u} Λ :=
  Functor.modulePresheaf (toAction G) ρ

/-- The sections of `modulePresheaf ρ` over `S` are the `G`-maps from `S` into `ρ`. -/
noncomputable def modulePresheafObjEquiv (S : ContAction FintypeCat.{u} G) :
    (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] equivariantMaps ρ S :=
  -- The carrier of toAction is the fiber functor's set with its original action.
  Functor.modulePresheafObjEquiv (toAction G) ρ S

/-- Restriction of `G`-equivariant maps is precomposition. -/
@[simp]
theorem modulePresheafObjEquiv_map_apply {S T : ContAction FintypeCat.{u} G} (f : T ⟶ S)
    (φ : (modulePresheaf ρ).obj (op S)) (t : T.obj.V) :
    (modulePresheafObjEquiv ρ T ((modulePresheaf ρ).map f.op φ)).val t =
      (modulePresheafObjEquiv ρ S φ).val ((fiberFunctor G).map f t) :=
  (Functor.modulePresheafObjEquiv_map_apply (toAction G) ρ f φ t).trans
    (congrArg (modulePresheafObjEquiv ρ S φ).val (toAction_map_hom_apply f t))

/-- Sections of `modulePresheaf ρ` are determined by their values. -/
theorem modulePresheafObj_ext {S : ContAction FintypeCat.{u} G}
    {φ ψ : (modulePresheaf ρ).obj (op S)}
    (h : ∀ s, (modulePresheafObjEquiv ρ S φ).val s = (modulePresheafObjEquiv ρ S ψ).val s) :
    φ = ψ :=
  Functor.modulePresheafObj_ext (toAction G) ρ h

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
  { toLinearMap := ((LinearMap.proj s₀).domRestrict (equivariantMaps ρ S)).comp
      (modulePresheafObjEquiv ρ S).toLinearMap
    invFun m := (modulePresheafObjEquiv ρ S).symm ⟨fun s ↦ ρ (e.symm s) m,
      (mem_equivariantMaps ρ _).2 fun g s ↦ by rw [he, map_mul, mul_apply_eq_comp]⟩
    left_inv φ := modulePresheafObj_ext ρ fun s ↦ by
      rw [LinearEquiv.apply_symm_apply]
      let ψ := modulePresheafObjEquiv ρ S φ
      calc
        ρ (e.symm s) (ψ.val s₀) = ψ.val (e (e.symm s)) :=
          ((mem_equivariantMaps ρ _).1 ψ.property (e.symm s) s₀).symm
        _ = ψ.val s := congrArg ψ.val (e.apply_symm_apply s)
    right_inv m := by
      -- The record field is LinearMap.toFun, which hides the composition from rw.
      change (((LinearMap.proj s₀).domRestrict (equivariantMaps ρ S)).comp
        (modulePresheafObjEquiv ρ S).toLinearMap) _ = m
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
        LinearMap.domRestrict_apply, LinearMap.proj_apply]
      have h₁ : e.symm s₀ = 1 := e.symm_apply_eq.mpr (one_smul G s₀).symm
      exact (congrArg (fun g ↦ ρ g m) h₁).trans (DFunLike.congr_fun (map_one ρ) m) }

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
  Functor.modulePresheafCompForgetIso (toAction G) ρ

/-- Under `modulePresheafCompForgetIso`, a section keeps its values. -/
theorem homPresheafObjEquiv_modulePresheafCompForgetIso (S : ContAction FintypeCat.{u} G)
    (φ : (modulePresheaf ρ).obj (op S)) (s : (fiberFunctor G).obj S) :
    homPresheafObjEquiv ρ.toAction S ((modulePresheafCompForgetIso ρ).hom.app (op S) φ) s =
      (modulePresheafObjEquiv ρ S φ).val s := by
  rw [homPresheafObjEquiv_toAction]
  exact Functor.homPresheafObjEquiv_modulePresheafCompForgetIso (toAction G) ρ S φ s

section Map

variable {ρ} {M' M'' : Type u} [AddCommGroup M'] [Module Λ M'] [AddCommGroup M''] [Module Λ M'']
  {ρ' : Representation Λ G M'} {ρ'' : Representation Λ G M''}

/-- An intertwining map of representations acts on `G`-maps into them by composition. -/
noncomputable def modulePresheafMap (f : ρ.IntertwiningMap ρ') :
    modulePresheaf ρ ⟶ modulePresheaf ρ' :=
  Functor.modulePresheafMap (toAction G) f

/-- On finite continuous sets the map of presheaves is the shared map for `toAction G`. -/
-- Keep the finite map head for the simp lemmas on evaluation and identity.
theorem modulePresheafMap_eq (f : ρ.IntertwiningMap ρ') :
    modulePresheafMap f = Functor.modulePresheafMap (toAction G) f :=
  (rfl)

/-- `modulePresheafMap f` composes `G`-maps with `f`. -/
@[simp]
theorem modulePresheafObjEquiv_modulePresheafMap_app (f : ρ.IntertwiningMap ρ')
    (S : ContAction FintypeCat.{u} G) (φ : (modulePresheaf ρ).obj (op S))
    (s : S.obj.V) :
    (modulePresheafObjEquiv ρ' S ((modulePresheafMap f).app (op S) φ)).val s =
      f ((modulePresheafObjEquiv ρ S φ).val s) :=
  Functor.modulePresheafObjEquiv_modulePresheafMap_app (toAction G) f S φ s

variable (ρ) in
/-- The identity intertwining map induces the identity. -/
@[simp]
theorem modulePresheafMap_id :
    modulePresheafMap (Representation.IntertwiningMap.id ρ) = 𝟙 (modulePresheaf ρ) :=
  Functor.modulePresheafMap_id (toAction G) ρ

/-- `modulePresheafMap` is compatible with composition. -/
@[simp]
theorem modulePresheafMap_comp (f : ρ.IntertwiningMap ρ') (f' : ρ'.IntertwiningMap ρ'') :
    modulePresheafMap (f'.comp f) = modulePresheafMap f ≫ modulePresheafMap f' :=
  Functor.modulePresheafMap_comp (toAction G) f f'

end Map

/-- **`G`-maps into a representation form a sheaf of modules.** For a representation `ρ` of `G`
on a `Λ`-module, the `G`-equivariant maps into it form a sheaf of `Λ`-modules on finite
continuous `G`-sets for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf [IsTopologicalGroup G] :
    Presheaf.IsSheaf (jointlySurjectiveTopology G) (modulePresheaf ρ) :=
  Functor.isSheaf_modulePresheaf (toAction G) ρ (isSheaf_homPresheaf ρ.toAction)

/-- The `G`-equivariant maps into a representation `ρ`, as a sheaf of `Λ`-modules on finite
continuous `G`-sets for the jointly surjective topology. -/
@[expose]
noncomputable def moduleSheaf [IsTopologicalGroup G] :
    Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ) :=
  Functor.moduleSheaf (toAction G) ρ (isSheaf_homPresheaf ρ.toAction)

/-- The underlying presheaf of `moduleSheaf ρ` is `modulePresheaf ρ`. -/
@[simp]
theorem moduleSheaf_obj [IsTopologicalGroup G] : (moduleSheaf ρ).obj = modulePresheaf ρ :=
  Functor.moduleSheaf_obj (toAction G) ρ (isSheaf_homPresheaf ρ.toAction)

/-- The `G`-equivariant maps from a finite `G`-set to a finitely generated module over a
Noetherian ring form a finitely generated module. -/
instance instModuleFiniteModulePresheafObj [IsNoetherianRing Λ] [Module.Finite Λ M]
    (S : (ContAction FintypeCat.{u} G)ᵒᵖ) : Module.Finite Λ ((modulePresheaf ρ).obj S) :=
  have : Finite ((fiberFunctor G).obj S.unop) := inferInstanceAs (Finite S.unop.obj.V)
  letI : Module.Finite Λ (equivariantMaps ρ S.unop) :=
    Module.Finite.of_injective (equivariantMaps ρ S.unop).subtype Subtype.val_injective
  Module.Finite.equiv (modulePresheafObjEquiv ρ S.unop).symm

variable [IsTopologicalGroup G]

/-- **`G`-maps from a point are the invariants.** Over a terminal finite continuous `G`-set `S`,
whose underlying set is a point, evaluation at that point identifies the `G`-maps from `S` into
`ρ` with the invariants of `ρ`. -/
noncomputable def modulePresheafObjEquivInvariants {S : ContAction FintypeCat.{u} G}
    (hS : IsTerminal S) : (modulePresheaf ρ).obj (op S) ≃ₗ[Λ] Representation.invariants ρ :=
  let point := Types.isTerminalEquivUnique _ (hS.isTerminalObj (fiberFunctor G))
  let p : S.obj.V := point.default
  have unique : ∀ x y : S.obj.V, x = y := fun x y ↦
    (point.uniq x).trans (point.uniq y).symm
  let ev : (modulePresheaf ρ).obj (op S) →ₗ[Λ] Representation.invariants ρ :=
    LinearMap.codRestrict (Representation.invariants ρ)
      (((LinearMap.proj p).domRestrict (equivariantMaps ρ S)).comp
        (modulePresheafObjEquiv ρ S).toLinearMap) fun φ g ↦ by
          rw [LinearMap.comp_apply, LinearMap.domRestrict_apply, LinearMap.proj_apply,
            LinearEquiv.coe_toLinearMap]
          rw [← (mem_equivariantMaps ρ _).1 (modulePresheafObjEquiv ρ S φ).property,
            unique (g • p) p]
  have hev (φ : (modulePresheaf ρ).obj (op S)) :
      (ev φ : M) = (modulePresheafObjEquiv ρ S φ).val p := by
    -- The subtype coercion hides the composite map from rewriting.
    change (((LinearMap.proj p).domRestrict (equivariantMaps ρ S)).comp
      (modulePresheafObjEquiv ρ S).toLinearMap) φ = _
    rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.domRestrict_apply,
      LinearMap.proj_apply]
  { toLinearMap := ev
    invFun v := (modulePresheafObjEquiv ρ S).symm ⟨fun _ ↦ v,
      (mem_equivariantMaps ρ _).2 fun g _ ↦ (v.property g).symm⟩
    left_inv φ := modulePresheafObj_ext ρ fun s ↦ by
      rw [LinearEquiv.apply_symm_apply]
      exact congrArg (modulePresheafObjEquiv ρ S φ).val (unique p s)
    right_inv v := by
      let c : equivariantMaps ρ S := ⟨fun _ ↦ v,
        (mem_equivariantMaps ρ _).2 fun g _ ↦ (v.property g).symm⟩
      apply Subtype.ext
      exact (hev ((modulePresheafObjEquiv ρ S).symm c)).trans
        (congrArg (fun ψ : equivariantMaps ρ S ↦ ψ.val p)
          ((modulePresheafObjEquiv ρ S).apply_symm_apply c)) }

/-- Under `modulePresheafObjEquivInvariants`, a `G`-map from a point is sent to its value. -/
theorem coe_modulePresheafObjEquivInvariants_apply {S : ContAction FintypeCat.{u} G}
    (hS : IsTerminal S) (φ : (modulePresheaf ρ).obj (op S)) (s : (fiberFunctor G).obj S) :
    (modulePresheafObjEquivInvariants ρ hS φ : M) = (modulePresheafObjEquiv ρ S φ).val s := by
  let point := Types.isTerminalEquivUnique _ (hS.isTerminalObj (fiberFunctor G))
  let p : S.obj.V := point.default
  have hp : p = s := (point.uniq s).symm
  -- The point is inside the equivalence definition, so rewriting cannot reach it.
  change (modulePresheafObjEquiv ρ S φ).val p = _
  exact congrArg (modulePresheafObjEquiv ρ S φ).val hp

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
