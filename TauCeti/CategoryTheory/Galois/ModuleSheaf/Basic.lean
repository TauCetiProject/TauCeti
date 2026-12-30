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
(`(ρ.funLeft S.obj.V).invariants`), and restriction along `G`-maps makes them a presheaf of
`Λ`-modules (`Functor.modulePresheaf (toAction G) ρ`). Its underlying presheaf consists of
`G`-maps into the underlying `G`-set `Representation.toAction ρ` of `ρ`
(`Functor.modulePresheafCompForgetIso`), so it is a sheaf for the jointly surjective topology
(`ContAction.isSheaf_modulePresheaf`), bundled as `ContAction.moduleSheaf ρ`. When `Λ` is
Noetherian and `M` is finitely generated, its values are finitely generated. Its sections over a
point are the invariants of `ρ` (`ContAction.modulePresheafObjEquivInvariants`), its sections over a
`G`-torsor are `M` (`ContAction.modulePresheafObjEquivOfBijective`), and for `G` finite
discrete and `M ≠ 0` it has a nonzero section over the left regular `G`-set
(`ContAction.nontrivial_modulePresheaf_obj_leftRegular`).

## Main definitions

* `ContAction.modulePresheafObjEquiv`: sections are equivariant maps.
* `ContAction.moduleSectionEval`: evaluation of a section at a point.
* `ContAction.moduleSheaf ρ`: the same presheaf, as a sheaf for the jointly surjective topology.
* `ContAction.modulePresheafObjEquivOfBijective`: over a finite `G`-set on which `G` acts simply
  transitively, evaluation at a point identifies `G`-maps into `ρ` with `M`.
* `ContAction.modulePresheafObjEquivInvariants`: sections over a terminal `G`-set are invariants.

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

/-- The sections over `S` are the `G`-maps from `S` into `ρ`. -/
noncomputable def modulePresheafObjEquiv (S : ContAction FintypeCat.{u} G) :
    (Functor.modulePresheaf (toAction G) ρ).obj (op S) ≃ₗ[Λ] (ρ.funLeft S.obj.V).invariants :=
  -- The carrier of toAction is the fiber functor's set with its original action.
  Functor.modulePresheafObjEquiv (toAction G) ρ S

/-- Restriction of `G`-equivariant maps is precomposition. -/
@[simp]
theorem modulePresheafObjEquiv_map_apply {S T : ContAction FintypeCat.{u} G} (f : T ⟶ S)
    (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) (t : T.obj.V) :
    (modulePresheafObjEquiv ρ T ((Functor.modulePresheaf (toAction G) ρ).map f.op φ)).val t =
      (modulePresheafObjEquiv ρ S φ).val ((fiberFunctor G).map f t) :=
  (Functor.modulePresheafObjEquiv_map_apply (toAction G) ρ f φ t).trans
    (congrArg (modulePresheafObjEquiv ρ S φ).val (toAction_map_hom_apply f t))

/-- An intertwining map acts on finite-site sections by postcomposition. -/
@[simp]
theorem modulePresheafObjEquiv_modulePresheafMap_app {ρ : Representation Λ G M}
    {N : Type u} [AddCommGroup N] [Module Λ N] {ρ' : Representation Λ G N}
    (f : ρ.IntertwiningMap ρ') (S : ContAction FintypeCat.{u} G)
    (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) (s : S.obj.V) :
    (modulePresheafObjEquiv ρ' S ((Functor.modulePresheafMap (toAction G) f).app (op S) φ)).val s =
      f ((modulePresheafObjEquiv ρ S φ).val s) :=
  Functor.modulePresheafObjEquiv_modulePresheafMap_app (toAction G) f S φ s

/-- Sections of `Functor.modulePresheaf (toAction G) ρ` are determined by their values. -/
theorem modulePresheafObj_ext {S : ContAction FintypeCat.{u} G}
    {φ ψ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)}
    (h : ∀ s, (modulePresheafObjEquiv ρ S φ).val s = (modulePresheafObjEquiv ρ S ψ).val s) :
    φ = ψ :=
  Functor.modulePresheafObj_ext (toAction G) ρ h

/-- Evaluate a section of the module presheaf at a point of the finite set. -/
noncomputable def moduleSectionEval {S : ContAction FintypeCat.{u} G} (p : S.obj.V) :
    (Functor.modulePresheaf (toAction G) ρ).obj (op S) →ₗ[Λ] M :=
  ((LinearMap.proj p).domRestrict ((ρ.funLeft S.obj.V).invariants)).comp
    (modulePresheafObjEquiv ρ S).toLinearMap

/-- Evaluation at a point reads the value of the corresponding equivariant map. -/
@[simp]
theorem moduleSectionEval_apply {S : ContAction FintypeCat.{u} G}
    (p : S.obj.V) (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) :
    moduleSectionEval ρ p φ = (modulePresheafObjEquiv ρ S φ).val p :=
  (rfl)

/-- **`G`-maps from a `G`-torsor.** On a finite continuous `G`-set on which `G` acts simply
transitively, so that `g ↦ g • s₀` is a bijection, evaluation at `s₀` identifies the `G`-maps into
`ρ` with `M`; the inverse sends `m` to the map `g • s₀ ↦ ρ g m`. -/
noncomputable def modulePresheafObjEquivOfBijective {S : ContAction FintypeCat.{u} G}
    (s₀ : (fiberFunctor G).obj S) (h : Function.Bijective fun g : G ↦ g • s₀) :
    (Functor.modulePresheaf (toAction G) ρ).obj (op S) ≃ₗ[Λ] M :=
  let e := Equiv.ofBijective _ h
  have he₀ (g : G) : e g = g • s₀ := rfl
  have he (g : G) (s) : e.symm (g • s) = g * e.symm s :=
    e.symm_apply_eq.mpr (by rw [he₀, mul_smul, ← he₀, e.apply_symm_apply])
  { toLinearMap := moduleSectionEval ρ s₀
    invFun m := (modulePresheafObjEquiv ρ S).symm ⟨fun s ↦ ρ (e.symm s) m,
      (Representation.mem_invariants_funLeft_iff ρ).2 fun g s ↦ by
        rw [he, map_mul, mul_apply_eq_comp]⟩
    left_inv φ := modulePresheafObj_ext ρ fun s ↦ by
      rw [LinearEquiv.apply_symm_apply]
      let ψ := modulePresheafObjEquiv ρ S φ
      calc
        ρ (e.symm s) (ψ.val s₀) = ψ.val (e (e.symm s)) :=
          ((Representation.mem_invariants_funLeft_iff ρ).1 ψ.property (e.symm s) s₀).symm
        _ = ψ.val s := congrArg ψ.val (e.apply_symm_apply s)
    right_inv m := by
      refine (moduleSectionEval_apply ρ s₀ _).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      have h₁ : e.symm s₀ = 1 := e.symm_apply_eq.mpr (one_smul G s₀).symm
      exact (congrArg (fun g ↦ ρ g m) h₁).trans (DFunLike.congr_fun (map_one ρ) m) }

/-- `modulePresheafObjEquivOfBijective` evaluates a `G`-map at the base point. -/
@[simp]
theorem modulePresheafObjEquivOfBijective_apply {S : ContAction FintypeCat.{u} G}
    (s₀ : (fiberFunctor G).obj S) (h : Function.Bijective fun g : G ↦ g • s₀)
    (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) :
    modulePresheafObjEquivOfBijective ρ s₀ h φ = (modulePresheafObjEquiv ρ S φ).val s₀ :=
  (rfl)

/-- The inverse of `modulePresheafObjEquivOfBijective` sends `m` to the `G`-map
`g • s₀ ↦ ρ g m`. -/
theorem modulePresheafObjEquivOfBijective_symm_apply_smul {S : ContAction FintypeCat.{u} G}
    (s₀ : (fiberFunctor G).obj S) (h : Function.Bijective fun g : G ↦ g • s₀) (m : M) (g : G) :
    (modulePresheafObjEquiv ρ S ((modulePresheafObjEquivOfBijective ρ s₀ h).symm m)).val
        (g • s₀) =
      ρ g m := by
  rw [(Representation.mem_invariants_funLeft_iff ρ).1 (Subtype.property _),
    ← modulePresheafObjEquivOfBijective_apply ρ s₀ h,
    LinearEquiv.apply_symm_apply]

/-- Under `Functor.modulePresheafCompForgetIso`, a section keeps its values. -/
theorem homPresheafObjEquiv_modulePresheafCompForgetIso (S : ContAction FintypeCat.{u} G)
    (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) (s : (fiberFunctor G).obj S) :
    homPresheafObjEquiv ρ.toAction S
      ((Functor.modulePresheafCompForgetIso (toAction G) ρ).hom.app (op S) φ) s =
      (modulePresheafObjEquiv ρ S φ).val s := by
  rw [homPresheafObjEquiv_def]
  exact Functor.homEquivMulActionHom_modulePresheafCompForgetIso (toAction G) ρ S φ s

/-- **`G`-maps into a representation form a sheaf of modules.** For a representation `ρ` of `G`
on a `Λ`-module, the `G`-equivariant maps into it form a sheaf of `Λ`-modules on finite
continuous `G`-sets for the jointly surjective topology. -/
theorem isSheaf_modulePresheaf [IsTopologicalGroup G] :
    Presheaf.IsSheaf (jointlySurjectiveTopology G) (Functor.modulePresheaf (toAction G) ρ) :=
  Functor.isSheaf_modulePresheaf (toAction G) ρ (isSheaf_homPresheaf ρ.toAction)

/-- The `G`-equivariant maps into a representation `ρ`, as a sheaf of `Λ`-modules on finite
continuous `G`-sets for the jointly surjective topology. -/
@[expose]
noncomputable def moduleSheaf [IsTopologicalGroup G] :
    Sheaf (jointlySurjectiveTopology G) (ModuleCat.{u} Λ) :=
  Functor.moduleSheaf (toAction G) ρ (isSheaf_homPresheaf ρ.toAction)

/-- The underlying presheaf of `moduleSheaf ρ` is `Functor.modulePresheaf (toAction G) ρ`. -/
@[simp]
theorem moduleSheaf_obj [IsTopologicalGroup G] :
    (moduleSheaf ρ).obj = Functor.modulePresheaf (toAction G) ρ :=
  Functor.moduleSheaf_obj (toAction G) ρ (isSheaf_homPresheaf ρ.toAction)

/-- The `G`-equivariant maps from a finite `G`-set to a finitely generated module over a
Noetherian ring form a finitely generated module. -/
instance instModuleFiniteModulePresheafObj [IsNoetherianRing Λ] [Module.Finite Λ M]
    (S : (ContAction FintypeCat.{u} G)ᵒᵖ) :
    Module.Finite Λ ((Functor.modulePresheaf (toAction G) ρ).obj S) :=
  have : Finite ((fiberFunctor G).obj S.unop) := inferInstanceAs (Finite S.unop.obj.V)
  letI : Module.Finite Λ ((ρ.funLeft S.unop.obj.V).invariants) :=
    Module.Finite.of_injective ((ρ.funLeft S.unop.obj.V).invariants).subtype Subtype.val_injective
  Module.Finite.equiv (modulePresheafObjEquiv ρ S.unop).symm

variable [IsTopologicalGroup G]

private noncomputable def invariantsEval {S : ContAction FintypeCat.{u} G}
    (hS : IsTerminal S) :
    (Functor.modulePresheaf (toAction G) ρ).obj (op S) →ₗ[Λ] Representation.invariants ρ :=
  let point := Types.isTerminalEquivUnique _ (hS.isTerminalObj (fiberFunctor G))
  let p : S.obj.V := point.default
  LinearMap.codRestrict (Representation.invariants ρ) (moduleSectionEval ρ p) fun φ g ↦ by
    rw [moduleSectionEval_apply, ← (Representation.mem_invariants_funLeft_iff ρ).1
      (modulePresheafObjEquiv ρ S φ).property, point.uniq (g • p)]

/-- Evaluation at the unique point agrees with evaluation at any supplied point. -/
private theorem invariantsEval_apply {S : ContAction FintypeCat.{u} G} (hS : IsTerminal S)
    (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) (s : (fiberFunctor G).obj S) :
    (invariantsEval ρ hS φ : M) = (modulePresheafObjEquiv ρ S φ).val s := by
  let point := Types.isTerminalEquivUnique _ (hS.isTerminalObj (fiberFunctor G))
  let p : S.obj.V := point.default
  -- The restricted map evaluates at point.default. Uniqueness then identifies it with s.
  refine (LinearMap.codRestrict_apply _ _ φ).trans ?_
  refine (moduleSectionEval_apply ρ p φ).trans ?_
  exact congrArg (modulePresheafObjEquiv ρ S φ).val (point.uniq s).symm

/-- **`G`-maps from a point are the invariants.** Over a terminal finite continuous `G`-set `S`,
whose underlying set is a point, evaluation at that point identifies the `G`-maps from `S` into
`ρ` with the invariants of `ρ`. -/
noncomputable def modulePresheafObjEquivInvariants {S : ContAction FintypeCat.{u} G}
    (hS : IsTerminal S) :
    (Functor.modulePresheaf (toAction G) ρ).obj (op S) ≃ₗ[Λ] Representation.invariants ρ :=
  let c (v : Representation.invariants ρ) : (ρ.funLeft S.obj.V).invariants :=
    ⟨fun _ ↦ v, (Representation.mem_invariants_funLeft_iff ρ).2 fun g _ ↦ (v.property g).symm⟩
  { toLinearMap := invariantsEval ρ hS
    invFun v := (modulePresheafObjEquiv ρ S).symm (c v)
    left_inv φ := modulePresheafObj_ext ρ fun s ↦ by
      rw [LinearEquiv.apply_symm_apply]
      exact invariantsEval_apply ρ hS φ s
    right_inv v := by
      let p := (Types.isTerminalEquivUnique _ (hS.isTerminalObj (fiberFunctor G))).default
      apply Subtype.ext
      exact (invariantsEval_apply ρ hS ((modulePresheafObjEquiv ρ S).symm (c v)) p).trans
        (congrArg (fun ψ : (ρ.funLeft S.obj.V).invariants ↦ ψ.val p)
          ((modulePresheafObjEquiv ρ S).apply_symm_apply (c v))) }

/-- Under `modulePresheafObjEquivInvariants`, a `G`-map from a point is sent to its value. -/
theorem coe_modulePresheafObjEquivInvariants_apply {S : ContAction FintypeCat.{u} G}
    (hS : IsTerminal S)
    (φ : (Functor.modulePresheaf (toAction G) ρ).obj (op S)) (s : (fiberFunctor G).obj S) :
    (modulePresheafObjEquivInvariants ρ hS φ : M) = (modulePresheafObjEquiv ρ S φ).val s :=
  invariantsEval_apply ρ hS φ s

/-- **`G`-maps from the left regular `G`-set.** For a finite discrete group `G` and `M ≠ 0`, there
is a nonzero `G`-map from the left regular `G`-set into `ρ`: the orbit map `g ↦ ρ g m` of a
nonzero `m`. -/
theorem nontrivial_modulePresheaf_obj_leftRegular [Finite G] [DiscreteTopology G] [Nontrivial M] :
    Nontrivial ((Functor.modulePresheaf (toAction G) ρ).obj (op (leftRegular G))) := by
  -- The left regular `G`-set is a `G`-torsor: `g ↦ g • 1` is the identification with `G`.
  have h : Function.Bijective fun g : G ↦ g • (leftRegularFiberEquiv G).symm 1 := by
    convert (leftRegularFiberEquiv G).symm.bijective using 1
    funext g
    rw [Equiv.eq_symm_apply, leftRegularFiberEquiv_smul, Equiv.apply_symm_apply, mul_one]
  exact (modulePresheafObjEquivOfBijective ρ _ h).nontrivial_congr.2 ‹_›

end ContAction
