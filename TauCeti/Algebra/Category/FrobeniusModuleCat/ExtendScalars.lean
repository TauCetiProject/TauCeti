/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Comp
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Extension of scalars of linearized Frobenius modules

Let `f : S →+* S'` be a morphism of commutative rings intertwining Frobenius endomorphisms
`σ` of `S` and `σ'` of `S'`, that is `f ∘ σ = σ' ∘ f`. A linearized Frobenius module `M` over
`(S, σ)` then extends to a linearized Frobenius module over `(S', σ')` with underlying module
`S' ⊗_{S,f} M` and Frobenius `s ⊗ m ↦ σ' s ⊗ F m`. Its linearization is

`S' ⊗_{S',σ'} (S' ⊗_{S,f} M) ≅ S' ⊗_{S,σ' ∘ f} M = S' ⊗_{S,f ∘ σ} M ≅ S' ⊗_{S,f} (S ⊗_{S,σ} M)
  ≅ S' ⊗_{S,f} M`,

the last isomorphism being the extension of scalars of the linearization of `M`. So base change
needs no inverse of `σ` or `σ'`, and no hypothesis on `f`. The usual case is a morphism of
`𝔽_p`-algebras with their `p`-power Frobenii, such as a cover `R → R'` along which a Frobenius
module is trivialized or descended, or the map of truncated Witt vectors induced by such a
morphism of perfect rings.

Base change is a functor lifting extension of scalars `ModuleCat.extendScalars f` along the
forgetful functors. It is pseudofunctorial in `f`, through the identity and composition
isomorphisms of extension of scalars, and strong monoidal with the comparison isomorphisms of
extension of scalars: the Frobenius of a tensor product and of the unit are again `F ⊗ F` and
`σ'`. Being strong monoidal, it carries the dual of a finite projective linearized Frobenius
module, with its evaluation, to the dual of the base change.

## Main definitions

* `TauCeti.FrobeniusModuleCat.extendScalars f h`: base change along `f` with `h : f ∘ σ = σ' ∘ f`,
  a functor `FrobeniusModuleCat σ ⥤ FrobeniusModuleCat σ'`, with a `Functor.Monoidal` instance.
* `TauCeti.FrobeniusModuleCat.extendScalarsCompForgetIso`: base change lifts extension of scalars.
* `TauCeti.FrobeniusModuleCat.extendScalarsId` and `TauCeti.FrobeniusModuleCat.extendScalarsComp`:
  base change along the identity and along a composite.
* `TauCeti.FrobeniusModuleCat.extendScalarsεIso` and `TauCeti.FrobeniusModuleCat.extendScalarsμIso`:
  the unit and tensor comparisons of base change.
* `TauCeti.FrobeniusModuleCat.extendScalarsDualIso`: the base change of the dual of a finite
  projective module is the dual of its base change.

## Main results

* `TauCeti.FrobeniusModuleCat.extendScalars_frobenius_tmul`: the Frobenius of the base change sends
  `s ⊗ m` to `σ' s ⊗ F m`. In particular `1 ⊗ m` is fixed when `m` is.
* `TauCeti.FrobeniusModuleCat.map_extendScalars_frobenius`: a module map out of a base change
  commutes with the Frobenii as soon as it does on the elements `1 ⊗ m`.
* `TauCeti.FrobeniusModuleCat.extendScalars_μ_hom_f` and
  `TauCeti.FrobeniusModuleCat.extendScalars_ε_hom_f`: the monoidal comparisons of base change are
  those of extension of scalars.
* `TauCeti.FrobeniusModuleCat.extendScalarsDualIso_hom_whiskerRight_evaluation`: through the
  comparison of duals, the evaluation of the base change is the base change of the evaluation;
  `TauCeti.FrobeniusModuleCat.coevaluation_whiskerLeft_extendScalarsDualIso_inv` is the same for
  the coevaluation.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

public section

open CategoryTheory MonoidalCategory TensorProduct ChangeOfRings

universe u

namespace TauCeti.FrobeniusModuleCat

variable {S S' : Type u} [CommRing S] [CommRing S'] {σ : S →+* S} {σ' : S' →+* S'}
  (f : S →+* S') (h : f.comp σ = σ'.comp f)

/-- For a module map `e` and semilinear endomorphisms `F` and `G`, the locus where
`e ∘ F = G ∘ e` is closed under addition. -/
private theorem map_comp_semilinear_add {A B : ModuleCat.{u} S'} (e : A ⟶ B) (F : A →ₛₗ[σ'] A)
    (G : B →ₛₗ[σ'] B) {x y : A} (hx : e (F x) = G (e x)) (hy : e (F y) = G (e y)) :
    e (F (x + y)) = G (e (x + y)) := by
  rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The base change of a linearized Frobenius module along `f` with `f ∘ σ = σ' ∘ f`: the module
`S' ⊗_{S,f} M`, with linearization
`S' ⊗_{S',σ'} (S' ⊗_{S,f} M) ≅ S' ⊗_{S,f ∘ σ} M ≅ S' ⊗_{S,f} (S ⊗_{S,σ} M) ≅ S' ⊗_{S,f} M`.
Its Frobenius is `s ⊗ m ↦ σ' s ⊗ F m`
(`TauCeti.FrobeniusModuleCat.extendScalars_frobenius_tmul`). -/
@[expose] noncomputable def extendScalarsObj (M : FrobeniusModuleCat σ) :
    FrobeniusModuleCat σ' where
  carrier := (ModuleCat.extendScalars f).obj M.carrier
  linearization :=
    ((ModuleCat.extendScalarsComp' f σ' (f.comp σ) h).app M.carrier).symm ≪≫
      (ModuleCat.extendScalarsComp σ f).app M.carrier ≪≫
        (ModuleCat.extendScalars f).mapIso M.linearization

/-- The Frobenius of the base change sends `1 ⊗ m` to `1 ⊗ F m`. -/
private theorem extendScalarsObj_frobenius_one_tmul (M : FrobeniusModuleCat σ) (m : M.carrier) :
    (extendScalarsObj f h M).frobenius ((1 : S') ⊗ₜ[S,f] m) = (1 : S') ⊗ₜ[S,f] M.frobenius m := by
  -- The linearization sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ m`, to `1 ⊗ (1 ⊗ m)` and finally to `1 ⊗ F m`.
  -- These pure tensors use the module `S'` over itself rather than its restriction of scalars, so
  -- `rw` with the elementwise lemmas fails on a goal that is not type-correct at reducible
  -- transparency; the steps are chained with `Eq.trans`.
  have h1 := ModuleCat.extendScalarsComp'_inv_app_one_tmul f σ' (f.comp σ) h M.carrier m
  have h2 := ModuleCat.extendScalarsComp_hom_app_one_tmul σ f M.carrier m
  refine (frobenius_apply (extendScalarsObj f h M) _).trans ?_
  refine Eq.trans (congrArg ((ModuleCat.extendScalars f).map M.linearization.hom)
    ((congrArg ((ModuleCat.extendScalarsComp σ f).hom.app M.carrier) h1).trans h2)) ?_
  exact (ModuleCat.ExtendScalars.map_tmul f M.linearization.hom 1 _).trans
    (congrArg _ (frobenius_apply M m).symm)

/-- The Frobenius of the base change sends `s ⊗ m` to `σ' s ⊗ F m`. -/
private theorem extendScalarsObj_frobenius_tmul (M : FrobeniusModuleCat σ) (s : S')
    (m : M.carrier) :
    (extendScalarsObj f h M).frobenius (s ⊗ₜ[S,f] m) = σ' s ⊗ₜ[S,f] M.frobenius m := by
  -- `s ⊗ m = s • (1 ⊗ m)`, and the Frobenius is `σ'`-semilinear. The pure tensors here use the
  -- module `S'` over itself rather than its restriction of scalars along `f`, so the goal is not
  -- type-correct at reducible transparency and the steps are chained with `Eq.trans`, not `rw`.
  refine (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul f s m).symm).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  refine (congrArg _ (extendScalarsObj_frobenius_one_tmul f h M m)).trans ?_
  exact ModuleCat.ExtendScalars.smul_one_tmul f _ _

/-- Base change of a morphism of linearized Frobenius modules intertwines the linearizations. -/
theorem extendScalarsObj_map_comp_linearization_hom {M N : FrobeniusModuleCat σ}
    (φ : M ⟶ N) :
    (ModuleCat.extendScalars σ').map ((ModuleCat.extendScalars f).map φ.hom.f) ≫
        (extendScalarsObj f h N).linearization.hom =
      (extendScalarsObj f h M).linearization.hom ≫ (ModuleCat.extendScalars f).map φ.hom.f := by
  have n₁ := (ModuleCat.extendScalarsComp' f σ' (f.comp σ) h).inv.naturality φ.hom.f
  have n₂ := (ModuleCat.extendScalarsComp σ f).hom.naturality φ.hom.f
  simp only [Functor.comp_map] at n₁ n₂
  simp only [extendScalarsObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
    Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, map_hom_f_comp_linearization_hom,
    Functor.map_comp]

/-- **Base change of linearized Frobenius modules** along a ring morphism `f : S →+* S'` with
`f ∘ σ = σ' ∘ f`: the extension of scalars `S' ⊗_{S,f} M`, with Frobenius `s ⊗ m ↦ σ' s ⊗ F m`. -/
@[expose] noncomputable def extendScalars : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat σ' where
  obj := extendScalarsObj f h
  map φ := homMk ((ModuleCat.extendScalars f).map φ.hom.f)
    (extendScalarsObj_map_comp_linearization_hom f h φ)
  -- The module maps of `homMk` are typed by `extendScalarsObj`, whose carrier is only
  -- definitionally `(ModuleCat.extendScalars f).obj _`, so `simp`/`rw` cannot unfold `homMk_hom_f`
  -- here and the functor laws are chained with `Eq.trans`.
  map_id M := hom_ext <| (homMk_hom_f _ _).trans ((ModuleCat.extendScalars f).map_id M.carrier)
  map_comp φ ψ := hom_ext <| ((homMk_hom_f _ _).trans
    ((ModuleCat.extendScalars f).map_comp φ.hom.f ψ.hom.f)).trans
      ((congrArg₂ (· ≫ ·) (homMk_hom_f _ _).symm (homMk_hom_f _ _).symm).trans
        (comp_hom_f _ _).symm)

/-- The underlying module of the base change is the extension of scalars `S' ⊗_{S,f} M`. -/
@[simp]
theorem extendScalars_obj_carrier (M : FrobeniusModuleCat σ) :
    ((extendScalars f h).obj M).carrier = (ModuleCat.extendScalars f).obj M.carrier := (rfl)

/-- The base change of a morphism is the extension of scalars of its underlying module map. -/
@[simp]
theorem extendScalars_map_hom_f {M N : FrobeniusModuleCat σ} (φ : M ⟶ N) :
    ((extendScalars f h).map φ).hom.f = (ModuleCat.extendScalars f).map φ.hom.f :=
  homMk_hom_f _ _

/-- The Frobenius of the base change sends `s ⊗ m` to `σ' s ⊗ F m`. -/
@[simp]
theorem extendScalars_frobenius_tmul (M : FrobeniusModuleCat σ) (s : S') (m : M.carrier) :
    ((extendScalars f h).obj M).frobenius (s ⊗ₜ[S,f] m) = σ' s ⊗ₜ[S,f] M.frobenius m :=
  extendScalarsObj_frobenius_tmul f h M s m

/-- A module map out of a base change commutes with the Frobenii as soon as it does on the
elements `1 ⊗ m`, which span the base change. -/
theorem map_extendScalars_frobenius {M : FrobeniusModuleCat σ} {N : FrobeniusModuleCat σ'}
    (e : ((extendScalars f h).obj M).carrier ⟶ N.carrier)
    (he : ∀ m : M.carrier,
      e ((1 : S') ⊗ₜ[S,f] M.frobenius m) = N.frobenius (e ((1 : S') ⊗ₜ[S,f] m)))
    (x : ((extendScalars f h).obj M).carrier) :
    e (((extendScalars f h).obj M).frobenius x) = N.frobenius (e x) := by
  -- `s ⊗ m = s • (1 ⊗ m)`, and both sides are `σ'`-semilinear. As in
  -- `extendScalarsObj_frobenius_tmul`, the goal is not type-correct at reducible transparency, so
  -- the steps are chained with `Eq.trans` rather than `rw`.
  have key (s : S') (m : M.carrier) :
      e (((extendScalars f h).obj M).frobenius (s ⊗ₜ[S,f] m)) =
        N.frobenius (e (s ⊗ₜ[S,f] m)) := by
    refine (congrArg e ((extendScalars_frobenius_tmul f h M s m).trans
      (ModuleCat.ExtendScalars.smul_one_tmul f (σ' s) _).symm)).trans ?_
    refine ((map_smul _ _ _).trans (congrArg _ (he m))).trans ?_
    refine Eq.trans ?_ (congrArg (N.frobenius ∘ e) (ModuleCat.ExtendScalars.smul_one_tmul f s m))
    exact (map_smulₛₗ _ _ _).symm.trans (congrArg N.frobenius (map_smul _ _ _).symm)
  induction x using TensorProduct.inductionOn with
  | tmul s m => exact key s m
  | add x y hx hy =>
    exact map_comp_semilinear_add e _ _ hx hy

/-- Base change lifts extension of scalars along the forgetful functors. -/
noncomputable def extendScalarsCompForgetIso :
    extendScalars f h ⋙ forget σ' ≅ forget σ ⋙ ModuleCat.extendScalars f :=
  NatIso.ofComponents (fun M ↦ Iso.refl ((ModuleCat.extendScalars f).obj M.carrier))
    fun φ ↦ (Category.comp_id _).trans
      ((extendScalars_map_hom_f f h φ).trans (Category.id_comp _).symm)

/-- The components of `extendScalarsCompForgetIso` are identities. -/
@[simp]
theorem extendScalarsCompForgetIso_hom_app (M : FrobeniusModuleCat σ) :
    (extendScalarsCompForgetIso f h).hom.app M = 𝟙 ((ModuleCat.extendScalars f).obj M.carrier) :=
  (rfl)

/-- The inverse components of `extendScalarsCompForgetIso` are identities. -/
@[simp]
theorem extendScalarsCompForgetIso_inv_app (M : FrobeniusModuleCat σ) :
    (extendScalarsCompForgetIso f h).inv.app M = 𝟙 ((ModuleCat.extendScalars f).obj M.carrier) :=
  (rfl)

section Functoriality

/-- A square of isomorphisms built by `isoMkOfFrobenius` commutes as soon as the square of
underlying module maps does. -/
private theorem isoMkOfFrobenius_hom_naturality {M M' N N' : FrobeniusModuleCat σ'}
    (e : M.carrier ≅ N.carrier) (he) (e' : M'.carrier ≅ N'.carrier) (he') (φ : M ⟶ M')
    (ψ : N ⟶ N') (hsq : φ.hom.f ≫ e'.hom = e.hom ≫ ψ.hom.f) :
    φ ≫ (isoMkOfFrobenius e' he').hom = (isoMkOfFrobenius e he).hom ≫ ψ :=
  hom_ext <| by simp only [comp_hom_f, isoMkOfFrobenius_hom_hom_f, hsq]

/-- Base change along the identity is the identity: `S ⊗_{S} M ≅ M`. -/
noncomputable def extendScalarsId (h : (RingHom.id S).comp σ = σ.comp (RingHom.id S)) :
    extendScalars (RingHom.id S) h ≅ 𝟭 (FrobeniusModuleCat σ) :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius ((ModuleCat.extendScalarsId S).app M.carrier)
      (map_extendScalars_frobenius _ h _ fun m ↦
        (ModuleCat.extendScalarsId_hom_app_one_tmul M.carrier (M.frobenius m)).trans
          (congrArg M.frobenius (ModuleCat.extendScalarsId_hom_app_one_tmul M.carrier m)).symm))
    fun φ ↦ isoMkOfFrobenius_hom_naturality _ _ _ _ _ _ <| by
      rw [extendScalars_map_hom_f]
      exact (ModuleCat.extendScalarsId S).hom.naturality φ.hom.f

/-- The components of `extendScalarsId` are those of `ModuleCat.extendScalarsId`. -/
@[simp]
theorem extendScalarsId_hom_app_hom_f (h : (RingHom.id S).comp σ = σ.comp (RingHom.id S))
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsId h).hom.app M).hom.f = (ModuleCat.extendScalarsId S).hom.app M.carrier :=
  isoMkOfFrobenius_hom_hom_f _ _

/-- The inverse components of `extendScalarsId` are those of `ModuleCat.extendScalarsId`. -/
@[simp]
theorem extendScalarsId_inv_app_hom_f (h : (RingHom.id S).comp σ = σ.comp (RingHom.id S))
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsId h).inv.app M).hom.f = (ModuleCat.extendScalarsId S).inv.app M.carrier :=
  isoMkOfFrobenius_inv_hom_f _ _

variable {S'' : Type u} [CommRing S''] {σ'' : S'' →+* S''} (g : S' →+* S'')
  (h' : g.comp σ' = σ''.comp g)

/-- Base change along a composite is the composite of the base changes:
`S'' ⊗_{S} M ≅ S'' ⊗_{S'} (S' ⊗_{S} M)`. -/
noncomputable def extendScalarsComp (h'' : (g.comp f).comp σ = σ''.comp (g.comp f)) :
    extendScalars (g.comp f) h'' ≅ extendScalars f h ⋙ extendScalars g h' :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius ((ModuleCat.extendScalarsComp f g).app M.carrier)
      (map_extendScalars_frobenius _ h'' _ fun m ↦ by
        -- Both sides are `1 ⊗ (1 ⊗ F m)`. The pure tensors are not type-correct at reducible
        -- transparency, so the computation is chained with `Eq.trans` rather than `rw`.
        refine (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M.carrier _).trans ?_
        refine Eq.trans ?_
          (congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M.carrier m)).symm
        refine Eq.trans ?_ (extendScalars_frobenius_tmul g h' ((extendScalars f h).obj M) 1 _).symm
        exact congrArg₂ (fun (a : S'') (x : ((extendScalars f h).obj M).carrier) ↦ a ⊗ₜ[S',g] x)
          (map_one σ'').symm ((extendScalars_frobenius_tmul f h M 1 m).trans
            (congrArg (· ⊗ₜ[S,f] M.frobenius m) (map_one σ'))).symm))
    fun φ ↦ isoMkOfFrobenius_hom_naturality _ _ _ _ _ _ <| by
      rw [Functor.comp_map, extendScalars_map_hom_f, extendScalars_map_hom_f,
        extendScalars_map_hom_f]
      exact (ModuleCat.extendScalarsComp f g).hom.naturality φ.hom.f

/-- The components of `extendScalarsComp` are those of `ModuleCat.extendScalarsComp`. -/
@[simp]
theorem extendScalarsComp_hom_app_hom_f (h'' : (g.comp f).comp σ = σ''.comp (g.comp f))
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsComp f h g h' h'').hom.app M).hom.f =
      (ModuleCat.extendScalarsComp f g).hom.app M.carrier :=
  isoMkOfFrobenius_hom_hom_f _ _

/-- The inverse components of `extendScalarsComp` are those of `ModuleCat.extendScalarsComp`. -/
@[simp]
theorem extendScalarsComp_inv_app_hom_f (h'' : (g.comp f).comp σ = σ''.comp (g.comp f))
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsComp f h g h' h'').inv.app M).hom.f =
      (ModuleCat.extendScalarsComp f g).inv.app M.carrier :=
  isoMkOfFrobenius_inv_hom_f _ _

end Functoriality

section Monoidal

variable (M N : FrobeniusModuleCat σ)

private theorem extendScalars_μ_frobenius_tmul_tmul (s t : S') (m : M.carrier) (n : N.carrier) :
    Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier
        (((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).frobenius
          (TensorProduct.tmul S' (M := ((extendScalars f h).obj M).carrier)
            (N := ((extendScalars f h).obj N).carrier) (s ⊗ₜ[S,f] m) (t ⊗ₜ[S,f] n))) =
      ((extendScalars f h).obj (M ⊗ N)).frobenius
        (Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier
          (TensorProduct.tmul S' (M := ((extendScalars f h).obj M).carrier)
            (N := ((extendScalars f h).obj N).carrier) (s ⊗ₜ[S,f] m) (t ⊗ₜ[S,f] n))) := by
  -- Both sides are `σ' (s * t) ⊗ (F m ⊗ F n)`. The pure tensors here are not type-correct at
  -- reducible transparency, so the computation is chained with `Eq.trans` rather than `rw`.
  refine (congrArg _ ((tensor_frobenius_tmul _ _ _ _).trans (congrArg₂ (TensorProduct.tmul S')
    (extendScalars_frobenius_tmul f h M s m) (extendScalars_frobenius_tmul f h N t n)))).trans ?_
  refine (ModuleCat.extendScalars_μ_tmul f M.carrier N.carrier _ _ _ _).trans ?_
  refine Eq.trans ?_
    (congrArg _ (ModuleCat.extendScalars_μ_tmul f M.carrier N.carrier _ _ _ _)).symm
  refine Eq.trans ?_ (extendScalars_frobenius_tmul f h (M ⊗ N) _ _).symm
  rw [map_mul]
  exact congrArg _ (tensor_frobenius_tmul M N m n).symm

private theorem extendScalars_μ_frobenius
    (x : ((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).carrier) :
    Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier
        (((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).frobenius x) =
      ((extendScalars f h).obj (M ⊗ N)).frobenius
        (Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier x) := by
  -- Both sides are additive in `x`, so it suffices to treat `(s ⊗ m) ⊗ (t ⊗ n)`.
  let P (z : ((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).carrier) : Prop :=
    Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier
        (((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).frobenius z) =
      ((extendScalars f h).obj (M ⊗ N)).frobenius
        (Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier z)
  have hadd (z z' : ((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).carrier) (hz : P z)
      (hz' : P z') : P (z + z') :=
    map_comp_semilinear_add _ _ _ hz hz'
  -- `P x` is the goal by definition; stating it through `P` lets the inner inductions transport it
  -- along `tmul_add`/`add_tmul` with `congrArg P`, since `rw` fails on these pure tensors.
  change P x
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    induction a using TensorProduct.inductionOn with
    | tmul s m =>
      induction b using TensorProduct.inductionOn with
      | tmul t n => exact extendScalars_μ_frobenius_tmul_tmul f h M N s t m n
      | add b b' hb hb' =>
        exact (congrArg P (TensorProduct.tmul_add (R := S')
          (M := ((extendScalars f h).obj M).carrier) (N := ((extendScalars f h).obj N).carrier)
            _ b b')).mpr (hadd _ _ hb hb')
    | add a a' ha ha' =>
      exact (congrArg P (TensorProduct.add_tmul (R := S')
        (M := ((extendScalars f h).obj M).carrier) (N := ((extendScalars f h).obj N).carrier)
          a a' b)).mpr (hadd _ _ ha ha')
  | add x y hx hy => exact hadd x y hx hy

private theorem extendScalars_ε_frobenius (r : S') :
    Functor.LaxMonoidal.ε (ModuleCat.extendScalars f) ((𝟙_ (FrobeniusModuleCat σ')).frobenius r) =
      ((extendScalars f h).obj (𝟙_ (FrobeniusModuleCat σ))).frobenius
        (Functor.LaxMonoidal.ε (ModuleCat.extendScalars f) r) := by
  -- Both sides are `σ' r ⊗ 1`, since `F 1 = σ 1 = 1` in the unit. Once `ε` is unfolded, the pure
  -- tensors are not type-correct at reducible transparency, so the last step uses `Eq.trans`.
  rw [tensorUnit_frobenius_apply, ModuleCat.extendScalars_ε_apply, ModuleCat.extendScalars_ε_apply]
  refine Eq.trans ?_ (extendScalars_frobenius_tmul f h (𝟙_ (FrobeniusModuleCat σ)) r _).symm
  exact congrArg _ ((map_one σ).symm.trans (tensorUnit_frobenius_apply 1).symm)

/-- The unit comparison of base change: the unit comparison `S' ≅ S' ⊗_{S,f} S` of extension of
scalars, `r ↦ r ⊗ 1`. -/
noncomputable def extendScalarsεIso :
    𝟙_ (FrobeniusModuleCat σ') ≅ (extendScalars f h).obj (𝟙_ (FrobeniusModuleCat σ)) :=
  isoMkOfFrobenius (Functor.Monoidal.εIso (ModuleCat.extendScalars f))
    (extendScalars_ε_frobenius f h)

/-- The tensor comparison of base change: the tensor comparison
`(S' ⊗_{S,f} M) ⊗ (S' ⊗_{S,f} N) ≅ S' ⊗_{S,f} (M ⊗ N)` of extension of scalars. -/
noncomputable def extendScalarsμIso :
    (extendScalars f h).obj M ⊗ (extendScalars f h).obj N ≅ (extendScalars f h).obj (M ⊗ N) :=
  isoMkOfFrobenius (Functor.Monoidal.μIso (ModuleCat.extendScalars f) M.carrier N.carrier)
    (extendScalars_μ_frobenius f h M N)

/-- The unit comparison of base change is that of extension of scalars. -/
@[simp]
theorem extendScalarsεIso_hom_hom_f :
    (extendScalarsεIso f h).hom.hom.f = Functor.LaxMonoidal.ε (ModuleCat.extendScalars f) :=
  isoMkOfFrobenius_hom_hom_f _ _

/-- The tensor comparison of base change is that of extension of scalars. -/
@[simp]
theorem extendScalarsμIso_hom_hom_f :
    (extendScalarsμIso f h M N).hom.hom.f =
      Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier :=
  isoMkOfFrobenius_hom_hom_f _ _

/-- Base change is a monoidal functor, with the unit and tensor comparisons of extension of
scalars. -/
noncomputable def extendScalarsCoreMonoidal : (extendScalars f h).CoreMonoidal where
  εIso := extendScalarsεIso f h
  μIso := extendScalarsμIso f h
  μIso_hom_natural_left φ X := by
    ext1
    simp only [comp_hom_f, whiskerRight_hom_f, extendScalars_map_hom_f, extendScalarsμIso_hom_hom_f]
    exact Functor.LaxMonoidal.μ_natural_left (ModuleCat.extendScalars f) φ.hom.f X.carrier
  μIso_hom_natural_right X φ := by
    ext1
    simp only [comp_hom_f, whiskerLeft_hom_f, extendScalars_map_hom_f, extendScalarsμIso_hom_hom_f]
    exact Functor.LaxMonoidal.μ_natural_right (ModuleCat.extendScalars f) X.carrier φ.hom.f
  associativity X Y Z := by
    ext1
    simp only [comp_hom_f, whiskerRight_hom_f, extendScalarsμIso_hom_hom_f, extendScalars_map_hom_f,
      associator_hom_hom_f, whiskerLeft_hom_f]
    exact Functor.LaxMonoidal.associativity (ModuleCat.extendScalars f) X.carrier Y.carrier
      Z.carrier
  left_unitality X := by
    ext1
    simp only [leftUnitor_hom_hom_f, comp_hom_f, whiskerRight_hom_f, extendScalarsεIso_hom_hom_f,
      extendScalarsμIso_hom_hom_f, extendScalars_map_hom_f]
    exact Functor.LaxMonoidal.left_unitality (ModuleCat.extendScalars f) X.carrier
  right_unitality X := by
    ext1
    simp only [rightUnitor_hom_hom_f, comp_hom_f, whiskerLeft_hom_f, extendScalarsεIso_hom_hom_f,
      extendScalarsμIso_hom_hom_f, extendScalars_map_hom_f]
    exact Functor.LaxMonoidal.right_unitality (ModuleCat.extendScalars f) X.carrier

/-- Base change is a strong monoidal functor. -/
noncomputable instance : (extendScalars f h).Monoidal :=
  (extendScalarsCoreMonoidal f h).toMonoidal

/-- The unit morphism of the monoidal functor `extendScalars f h` is that of extension of
scalars. -/
@[simp]
theorem extendScalars_ε_hom_f :
    (Functor.LaxMonoidal.ε (extendScalars f h)).hom.f =
      Functor.LaxMonoidal.ε (ModuleCat.extendScalars f) :=
  extendScalarsεIso_hom_hom_f f h

/-- The tensorator of the monoidal functor `extendScalars f h` is that of extension of scalars. -/
@[simp]
theorem extendScalars_μ_hom_f :
    (Functor.LaxMonoidal.μ (extendScalars f h) M N).hom.f =
      Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier N.carrier :=
  extendScalarsμIso_hom_hom_f f h M N

/-- The counit morphism of the monoidal functor `extendScalars f h` is that of extension of
scalars. -/
@[simp]
theorem extendScalars_η_hom_f :
    (Functor.OplaxMonoidal.η (extendScalars f h)).hom.f =
      Functor.OplaxMonoidal.η (ModuleCat.extendScalars f) :=
  isoMkOfFrobenius_inv_hom_f _ _

/-- The inverse tensorator of the monoidal functor `extendScalars f h` is that of extension of
scalars. -/
@[simp]
theorem extendScalars_δ_hom_f :
    (Functor.OplaxMonoidal.δ (extendScalars f h) M N).hom.f =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f) M.carrier N.carrier :=
  isoMkOfFrobenius_inv_hom_f _ _

end Monoidal

section Dual

variable (M : FrobeniusModuleCat σ) [Module.Finite S M.carrier] [Module.Projective S M.carrier]

/-- The base change of a finite module is finite. -/
instance : Module.Finite S' ((extendScalars f h).obj M).carrier :=
  ModuleCat.finite_extendScalars_obj f M.carrier

/-- The base change of a projective module is projective. -/
instance : Module.Projective S' ((extendScalars f h).obj M).carrier :=
  ModuleCat.projective_extendScalars_obj f M.carrier

/-- The base change of the dual of a finite projective linearized Frobenius module is the dual of
its base change: both are right duals of the base change of `M`, the first through the image
under the monoidal functor `extendScalars f h` of the exact pairing of `M` with its dual. -/
noncomputable def extendScalarsDualIso :
    (extendScalars f h).obj M.dual ≅ ((extendScalars f h).obj M).dual :=
  (extendScalars f h).mapRightDualIso M

/-- `extendScalarsDualIso` is the comparison `Functor.mapRightDualIso` of the monoidal functor
`extendScalars f h`, so the general lemmas about the latter, such as its naturality
`CategoryTheory.Functor.mapRightDualIso_hom_naturality`, apply to it. -/
theorem extendScalarsDualIso_eq :
    extendScalarsDualIso f h M = (extendScalars f h).mapRightDualIso M :=
  (rfl)

/-- Through `extendScalarsDualIso`, the evaluation of the base change is the base change of the
evaluation. This characterizes `extendScalarsDualIso`. -/
@[reassoc]
theorem extendScalarsDualIso_hom_whiskerRight_evaluation :
    (extendScalarsDualIso f h M).hom ▷ (extendScalars f h).obj M ≫
        ε_ ((extendScalars f h).obj M) ((extendScalars f h).obj M).dual =
      Functor.LaxMonoidal.μ (extendScalars f h) M.dual M ≫ (extendScalars f h).map (ε_ M M.dual) ≫
        Functor.OplaxMonoidal.η (extendScalars f h) :=
  Functor.mapRightDualIso_hom_whiskerRight_evaluation M

/-- Through the inverse of `extendScalarsDualIso`, the coevaluation of the base change is the base
change of the coevaluation. -/
@[reassoc]
theorem coevaluation_whiskerLeft_extendScalarsDualIso_inv :
    η_ ((extendScalars f h).obj M) ((extendScalars f h).obj M).dual ≫
        (extendScalars f h).obj M ◁ (extendScalarsDualIso f h M).inv =
      Functor.LaxMonoidal.ε (extendScalars f h) ≫ (extendScalars f h).map (η_ M M.dual) ≫
        Functor.OplaxMonoidal.δ (extendScalars f h) M M.dual :=
  Functor.coevaluation_whiskerLeft_mapRightDualIso_inv M

end Dual

end TauCeti.FrobeniusModuleCat
