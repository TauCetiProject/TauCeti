/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Square
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
public import TauCeti.Algebra.Ring.Hom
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
  a functor `FrobeniusModuleCat σ ⥤ FrobeniusModuleCat σ'`, with a `Functor.Braided` instance.
* `TauCeti.FrobeniusModuleCat.extendScalarsCompForgetIso`: base change lifts extension of scalars.
* `TauCeti.FrobeniusModuleCat.extendScalarsId` and `TauCeti.FrobeniusModuleCat.extendScalarsComp`:
  base change along the identity and along a composite.
* `TauCeti.FrobeniusModuleCat.extendScalarsBasis`: the basis `1 ⊗ bᵢ` of the base change of a module
  with basis `(bᵢ)`.
* `TauCeti.FrobeniusModuleCat.extendScalarsSquareIso`: the comparison of the two iterated base
  changes along a commutative square.
* `TauCeti.FrobeniusModuleCat.extendScalarsεIso` and `TauCeti.FrobeniusModuleCat.extendScalarsμIso`:
  the unit and tensor comparisons of base change.
* `TauCeti.FrobeniusModuleCat.extendScalarsEquivalence`: base change along an intertwining ring
  isomorphism is an equivalence of categories.

## Main results

* `TauCeti.FrobeniusModuleCat.extendScalars_frobenius_tmul`: the Frobenius of the base change sends
  `s ⊗ m` to `σ' s ⊗ F m`. In particular `1 ⊗ m` is fixed when `m` is.
* `TauCeti.FrobeniusModuleCat.map_extendScalars_frobenius`: a module map out of a base change
  commutes with the Frobenii as soon as it does on the elements `1 ⊗ m`.
* `TauCeti.FrobeniusModuleCat.map_comp_eq_extendScalarsSquareIso_hom_app_comp_map_iff`: a square of
  horizontal maps over the square comparison commutes exactly when it does on the elements
  `1 ⊗ (1 ⊗ dₖ)`, for a basis `(dₖ)`.
* `TauCeti.FrobeniusModuleCat.extendScalars_μ_hom_f` and
  `TauCeti.FrobeniusModuleCat.extendScalars_ε_hom_f`: the monoidal comparisons of base change are
  those of extension of scalars.
* The base change of a finite projective module is finite projective, so that the base change of
  its dual is the dual of its base change by the generic comparison
  `CategoryTheory.Functor.mapRightDualIso` of the monoidal functor `extendScalars f h`, through
  which the evaluation of the base change is the base change of the evaluation
  (`CategoryTheory.Functor.mapRightDualIso_hom_whiskerRight_evaluation`).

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

/-- **Base change of linearized Frobenius modules** along a ring morphism `f : S →+* S'` with
`f ∘ σ = σ' ∘ f`: the extension of scalars `S' ⊗_{S,f} M`, with Frobenius `s ⊗ m ↦ σ' s ⊗ F m`. -/
@[expose] noncomputable def extendScalars : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat σ' where
  obj := extendScalarsObj f h
  map {M N} φ := homMk ((ModuleCat.extendScalars f).map φ.hom.f) <| by
    -- Each of the three isomorphisms making up the linearization is natural.
    have n₁ := (ModuleCat.extendScalarsComp' f σ' (f.comp σ) h).inv.naturality φ.hom.f
    have n₂ := (ModuleCat.extendScalarsComp σ f).hom.naturality φ.hom.f
    simp only [Functor.comp_map] at n₁ n₂
    simp only [extendScalarsObj, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
      Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% n₁, reassoc_of% n₂, ← Functor.map_comp, map_hom_f_comp_linearization_hom,
      Functor.map_comp]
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

-- `simp↓`: `extendScalars_map_hom_f` would otherwise rewrite the underlying module map first.
/-- The scalar extension of a horizontal map sends `1 ⊗ x` to `1 ⊗ φ x`. -/
@[simp↓]
theorem extendScalars_map_hom_f_oneTmul {X Y : FrobeniusModuleCat σ} (φ : X ⟶ Y)
    (x : X.carrier) :
    ((extendScalars f h).map φ).hom.f.hom (ModuleCat.ExtendScalars.oneTmul f X.carrier x) =
      ModuleCat.ExtendScalars.oneTmul f Y.carrier (φ.hom.f.hom x) := by
  rw [extendScalars_map_hom_f]
  exact ModuleCat.ExtendScalars.map_oneTmul f φ.hom.f x

/-- The Frobenius of the base change sends `1 ⊗ m` to `1 ⊗ F m`. -/
theorem extendScalars_frobenius_one_tmul (M : FrobeniusModuleCat σ) (m : M.carrier) :
    ((extendScalars f h).obj M).frobenius ((1 : S') ⊗ₜ[S,f] m) =
      (1 : S') ⊗ₜ[S,f] M.frobenius m := by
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

/-- The canonical semilinear map to a scalar extension commutes with Frobenius. -/
@[simp] theorem extendScalars_frobenius_oneTmul (M : FrobeniusModuleCat σ) (m : M.carrier) :
    ((extendScalars f h).obj M).frobenius (ModuleCat.ExtendScalars.oneTmul f M.carrier m) =
      ModuleCat.ExtendScalars.oneTmul f M.carrier (M.frobenius m) := by
  -- The scalar extension and the carrier of its Frobenius module share the tensor product.
  erw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  exact extendScalars_frobenius_one_tmul f h M m

/-- The Frobenius of the base change sends `s ⊗ m` to `σ' s ⊗ F m`. -/
@[simp]
theorem extendScalars_frobenius_tmul (M : FrobeniusModuleCat σ) (s : S') (m : M.carrier) :
    ((extendScalars f h).obj M).frobenius (s ⊗ₜ[S,f] m) = σ' s ⊗ₜ[S,f] M.frobenius m := by
  -- `s ⊗ m = s • (1 ⊗ m)`, and the Frobenius is `σ'`-semilinear. The pure tensors here use the
  -- module `S'` over itself rather than its restriction of scalars along `f`, so the goal is not
  -- type-correct at reducible transparency and the steps are chained with `Eq.trans`, not `rw`.
  refine (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul f s m).symm).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  refine (congrArg _ (extendScalars_frobenius_one_tmul f h M m)).trans ?_
  exact ModuleCat.ExtendScalars.smul_one_tmul f _ _

/-- Iterated Frobenius commutes with the canonical map to scalar extension. -/
@[simp]
theorem extendScalars_frobenius_iterate_tmul_one (M : FrobeniusModuleCat σ)
    (j : ℕ) (x : M.carrier) :
    ((extendScalars f h).obj M).frobenius^[j] ((1 : S') ⊗ₜ[S,f] x) =
      (1 : S') ⊗ₜ[S,f] (M.frobenius^[j] x) := by
  have hs : Function.Semiconj
      (fun x ↦ (1 : S') ⊗ₜ[S,f] x) M.frobenius
      ((extendScalars f h).obj M).frobenius := by
    intro x
    have hstep := extendScalars_frobenius_tmul f h M 1 x
    rw [map_one σ'] at hstep
    exact hstep.symm
  exact (hs.iterate_right j x).symm

/-- Iterated Frobenius commutes with the canonical semilinear map to a scalar extension. -/
@[simp]
theorem extendScalars_frobenius_iterate_oneTmul (M : FrobeniusModuleCat σ) (j : ℕ)
    (x : M.carrier) :
    ((extendScalars f h).obj M).frobenius^[j] (ModuleCat.ExtendScalars.oneTmul f M.carrier x) =
      ModuleCat.ExtendScalars.oneTmul f M.carrier (M.frobenius^[j] x) :=
  have hs : Function.Semiconj (ModuleCat.ExtendScalars.oneTmul f M.carrier) M.frobenius
      ((extendScalars f h).obj M).frobenius :=
    fun m ↦ (extendScalars_frobenius_oneTmul f h M m).symm
  (hs.iterate_right j x).symm

/-- On the scalar extension, the operator `f a F ^ n` sends `1 ⊗ m` to `1 ⊗ a F ^ n m`. -/
theorem smul_extendScalars_frobenius_iterate_tmul_one (M : FrobeniusModuleCat σ) (a : S) (n : ℕ)
    (m : M.carrier) :
    f a • ((extendScalars f h).obj M).frobenius^[n] ((1 : S') ⊗ₜ[S,f] m) =
      (1 : S') ⊗ₜ[S,f] (a • M.frobenius^[n] m) := by
  -- The scalar `f a` moves across the tensor sign. As in `extendScalars_frobenius_tmul`, the goal
  -- is not type-correct at reducible transparency, so the steps are chained with `Eq.trans`.
  refine (congrArg (f a • ·) (extendScalars_frobenius_iterate_tmul_one f h M n m)).trans ?_
  exact (ModuleCat.ExtendScalars.smul_one_tmul f _ _).trans
    (ModuleCat.ExtendScalars.one_tmul_smul f _ a _).symm

/-- A module map out of a base change commutes with the Frobenii as soon as it does on the
elements `1 ⊗ m`, which span the base change. -/
theorem map_extendScalars_frobenius {M : FrobeniusModuleCat σ} {N : FrobeniusModuleCat σ'}
    (e : ((extendScalars f h).obj M).carrier ⟶ N.carrier)
    (he : ∀ m : M.carrier,
      e ((1 : S') ⊗ₜ[S,f] M.frobenius m) = N.frobenius (e ((1 : S') ⊗ₜ[S,f] m)))
    (x : ((extendScalars f h).obj M).carrier) :
    e (((extendScalars f h).obj M).frobenius x) = N.frobenius (e x) := by
  -- `s ⊗ m = s • (1 ⊗ m)`, and both sides are `σ'`-semilinear. As in
  -- `extendScalars_frobenius_tmul`, the goal is not type-correct at reducible transparency, so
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
    -- The locus where `e ∘ F = F ∘ e` is the equalizer of two additive maps.
    exact (AddMonoidHom.eqLocusM (e.hom.toAddMonoidHom.comp
      ((extendScalars f h).obj M).frobenius.toAddMonoidHom)
        (N.frobenius.toAddMonoidHom.comp e.hom.toAddMonoidHom)).add_mem hx hy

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

section Basis

variable {M : FrobeniusModuleCat σ} {ι : Type*} (b : Module.Basis ι S M.carrier)

/-- The basis `1 ⊗ bᵢ` of the base change along `f` of a linearized Frobenius module with basis
`(bᵢ)`. -/
noncomputable def extendScalarsBasis : Module.Basis ι S' ((extendScalars f h).obj M).carrier :=
  ModuleCat.ExtendScalars.basis f b

@[simp]
theorem extendScalarsBasis_apply (i : ι) :
    extendScalarsBasis f h b i = ModuleCat.ExtendScalars.oneTmul f M.carrier (b i) :=
  ModuleCat.ExtendScalars.basis_apply f b i

/-- With `S'` an `S`-algebra through `f`, the basis `1 ⊗ bᵢ` is the base change of `b`. -/
theorem extendScalarsBasis_eq_baseChange :
    letI := f.toAlgebra
    extendScalarsBasis f h b = b.baseChange S' := by
  let := f.toAlgebra
  exact Module.Basis.eq_of_apply_eq fun i ↦ (extendScalarsBasis_apply f h b i).trans
    ((ModuleCat.ExtendScalars.oneTmul_apply f _ _).trans (b.baseChange_apply S' i).symm)

end Basis

section Functoriality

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
        refine Eq.trans ?_
          (extendScalars_frobenius_one_tmul g h' ((extendScalars f h).obj M) _).symm
        exact congrArg (fun x : ((extendScalars f h).obj M).carrier ↦ (1 : S'') ⊗ₜ[S',g] x)
          (extendScalars_frobenius_one_tmul f h M m).symm))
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

/-- Equal equivariant ring maps induce equal scalar-extension functors. -/
theorem extendScalars_congr {f g : S →+* S'} {hf : f.comp σ = σ'.comp f}
    {hg : g.comp σ = σ'.comp g} (e : f = g) : extendScalars f hf = extendScalars g hg := by
  subst g
  rfl

section NamedComposite

variable {S'' : Type u} [CommRing S''] {σ'' : S'' →+* S''}
  (g : S' →+* S'') (hg : g.comp σ' = σ''.comp g)
  (fg : S →+* S'') (hfg : fg = g.comp f) (hfgσ : fg.comp σ = σ''.comp fg)

/-- Scalar extension along a ring map equal to a composite is naturally isomorphic to
successive scalar extension along the two factors. -/
noncomputable def extendScalarsComp' :
    extendScalars fg hfgσ ≅ extendScalars f h ⋙ extendScalars g hg := by
  subst fg
  exact extendScalarsComp f h g hg hfgσ

@[simp]
theorem extendScalarsComp'_rfl (hcomp : (g.comp f).comp σ = σ''.comp (g.comp f)) :
    extendScalarsComp' f h g hg (g.comp f) rfl hcomp = extendScalarsComp f h g hg hcomp :=
  (rfl)

@[simp]
theorem extendScalarsComp'_hom_app_hom_f (M : FrobeniusModuleCat σ) :
    ((extendScalarsComp' f h g hg fg hfg hfgσ).hom.app M).hom.f =
      (ModuleCat.extendScalarsComp' f g fg hfg).hom.app M.carrier := by
  subst fg
  rw [extendScalarsComp'_rfl, ModuleCat.extendScalarsComp'_rfl, extendScalarsComp_hom_app_hom_f]

@[simp]
theorem extendScalarsComp'_inv_app_hom_f (M : FrobeniusModuleCat σ) :
    ((extendScalarsComp' f h g hg fg hfg hfgσ).inv.app M).hom.f =
      (ModuleCat.extendScalarsComp' f g fg hfg).inv.app M.carrier := by
  subst fg
  rw [extendScalarsComp'_rfl, ModuleCat.extendScalarsComp'_rfl, extendScalarsComp_inv_app_hom_f]

end NamedComposite

section Square

open ModuleCat.ExtendScalars (oneTmul)

variable {T T' : Type u} [CommRing T] [CommRing T']
  {τ : T →+* T} {τ' : T' →+* T'}
  {f : S →+* T} {hf : f.comp σ = τ.comp f}
  {f' : S' →+* T'} {hf' : f'.comp σ' = τ'.comp f'}
  {i : S →+* S'} {hi : i.comp σ = σ'.comp i}
  {j : T →+* T'} {hj : j.comp τ = τ'.comp j}

/-- The two iterated scalar extensions along a commuting square of equivariant ring maps
are canonically isomorphic. -/
noncomputable def extendScalarsSquareIso (hsq : f'.comp i = j.comp f) :
    extendScalars i hi ⋙ extendScalars f' hf' ≅ extendScalars f hf ⋙ extendScalars j hj :=
  (extendScalarsComp i hi f' hf' (RingHom.comp_intertwines hi hf')).symm ≪≫
    eqToIso (extendScalars_congr (hf := RingHom.comp_intertwines hi hf')
      (hg := RingHom.comp_intertwines hf hj) hsq) ≪≫
    extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)

/-- The square comparison first composes extensions, transports the composite ring map,
then separates the extensions along the other side. -/
theorem extendScalarsSquareIso_hom (hsq : f'.comp i = j.comp f) :
    (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom =
      (extendScalarsComp i hi f' hf' (RingHom.comp_intertwines hi hf')).inv ≫
        eqToHom (extendScalars_congr
          (hf := RingHom.comp_intertwines hi hf') (hg := RingHom.comp_intertwines hf hj) hsq) ≫
        (extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)).hom :=
  (rfl)

/-- The forward square comparison composes the inverse composition comparison, transport
along the square equality, and the forward composition comparison. -/
@[simp]
theorem extendScalarsSquareIso_hom_app (hsq : f'.comp i = j.comp f) (M : FrobeniusModuleCat σ) :
    (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M =
      (extendScalarsComp i hi f' hf' (RingHom.comp_intertwines hi hf')).inv.app M ≫
        eqToHom (congrArg (fun F : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat τ' ↦ F.obj M)
          (extendScalars_congr (hf := RingHom.comp_intertwines hi hf')
            (hg := RingHom.comp_intertwines hf hj) hsq)) ≫
        (extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)).hom.app M := by
  simp only [extendScalarsSquareIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    eqToIso.hom, eqToHom_app]

-- `simp↓`: `extendScalarsSquareIso_hom_app` would otherwise expand the comparison first.
/-- The underlying module map of the square comparison is that of
`ModuleCat.extendScalarsSquareIso`. -/
@[simp↓]
theorem extendScalarsSquareIso_hom_app_hom_f (hsq : f'.comp i = j.comp f)
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app M).hom.f =
      (ModuleCat.extendScalarsSquareIso i f' f j hsq).hom.app M.carrier := by
  -- Name the composite `f' ∘ i`, so that the transport along `hsq` can be eliminated.
  have key (k : S →+* T') (hk : k = j.comp f) (hkσ : k.comp σ = τ'.comp k) :
      (eqToHom (congrArg (fun F : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat τ' ↦ F.obj M)
          (extendScalars_congr (hf := hkσ) (hg := RingHom.comp_intertwines hf hj) hk)) ≫
        (extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)).hom.app M).hom.f =
      (ModuleCat.extendScalarsComp' f j k hk).hom.app M.carrier := by
    subst hk
    rw [eqToHom_refl, Category.id_comp, ModuleCat.extendScalarsComp'_rfl]
    exact extendScalarsComp_hom_app_hom_f _ _ _ _ _ _
  rw [extendScalarsSquareIso_hom_app, comp_hom_f, key _ hsq,
    ModuleCat.extendScalarsSquareIso_hom_app]
  -- The two composites are taken in `ModuleCat` through definitionally equal carriers.
  exact congrArg (· ≫ (ModuleCat.extendScalarsComp' f j (f'.comp i) hsq).hom.app M.carrier)
    (extendScalarsComp_inv_app_hom_f _ _ _ _ _ _)

-- `simp↓`: `extendScalarsSquareIso_inv_app` would otherwise expand the comparison first.
/-- The underlying module map of the inverse square comparison is that of
`ModuleCat.extendScalarsSquareIso`. -/
@[simp↓]
theorem extendScalarsSquareIso_inv_app_hom_f (hsq : f'.comp i = j.comp f)
    (M : FrobeniusModuleCat σ) :
    ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app M).hom.f =
      (ModuleCat.extendScalarsSquareIso i f' f j hsq).inv.app M.carrier :=
  -- The two isomorphisms of underlying modules have the same forward map.
  congrArg Iso.inv (Iso.ext (extendScalarsSquareIso_hom_app_hom_f hsq M) :
    (forget τ').mapIso ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj)
      hsq).app M) = (ModuleCat.extendScalarsSquareIso i f' f j hsq).app M.carrier)

-- `simp↓`: `extendScalarsSquareIso_hom_app` would otherwise expand the comparison first.
/-- The square comparison sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
@[simp↓]
theorem extendScalarsSquareIso_hom_app_oneTmul_oneTmul (hsq : f'.comp i = j.comp f)
    (M : FrobeniusModuleCat σ) (m : M.carrier) :
    ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).hom.app
        M).hom.f.hom (ModuleCat.ExtendScalars.oneTmul f' _
          (ModuleCat.ExtendScalars.oneTmul i M.carrier m)) =
      ModuleCat.ExtendScalars.oneTmul j _ (ModuleCat.ExtendScalars.oneTmul f M.carrier m) := by
  rw [extendScalarsSquareIso_hom_app_hom_f]
  exact ModuleCat.extendScalarsSquareIso_hom_app_oneTmul_oneTmul _ _ _ _ hsq M.carrier m

-- `simp↓`: `extendScalarsSquareIso_inv_app` would otherwise expand the comparison first.
/-- The inverse square comparison sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`. -/
@[simp↓]
theorem extendScalarsSquareIso_inv_app_oneTmul_oneTmul (hsq : f'.comp i = j.comp f)
    (M : FrobeniusModuleCat σ) (m : M.carrier) :
    ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app
        M).hom.f.hom (ModuleCat.ExtendScalars.oneTmul j _
          (ModuleCat.ExtendScalars.oneTmul f M.carrier m)) =
      ModuleCat.ExtendScalars.oneTmul f' _ (ModuleCat.ExtendScalars.oneTmul i M.carrier m) := by
  rw [extendScalarsSquareIso_inv_app_hom_f]
  exact ModuleCat.extendScalarsSquareIso_inv_app_oneTmul_oneTmul _ _ _ _ hsq M.carrier m

/-- The inverse square comparison uses transport along the reversed square equality. -/
@[simp]
theorem extendScalarsSquareIso_inv_app (hsq : f'.comp i = j.comp f) (M : FrobeniusModuleCat σ) :
    (extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) (hj := hj) hsq).inv.app M =
      (extendScalarsComp f hf j hj (RingHom.comp_intertwines hf hj)).inv.app M ≫
        eqToHom (congrArg (fun F : FrobeniusModuleCat σ ⥤ FrobeniusModuleCat τ' ↦ F.obj M)
          (extendScalars_congr (hf := RingHom.comp_intertwines hf hj)
            (hg := RingHom.comp_intertwines hi hf') hsq.symm)) ≫
        (extendScalarsComp i hi f' hf' (RingHom.comp_intertwines hi hf')).hom.app M := by
  simp only [extendScalarsSquareIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    eqToIso.inv, eqToHom_app, Category.assoc]

/-- A square of horizontal maps over the square comparison of `M` commutes exactly when the basis
vectors `1 ⊗ dₖ` of the two scalar extensions of `M` have the same images over `T'`. -/
theorem map_comp_eq_extendScalarsSquareIso_hom_app_comp_map_iff {ι : Type*}
    {M : FrobeniusModuleCat σ} (d : Module.Basis ι S M.carrier) (hsq : f'.comp i = j.comp f)
    {N₂ : FrobeniusModuleCat σ'} {N₃ : FrobeniusModuleCat τ}
    (θ : (extendScalars f' hf').obj N₂ ⟶ (extendScalars j hj).obj N₃)
    (u : (extendScalars i hi).obj M ⟶ N₂) (v : (extendScalars f hf).obj M ⟶ N₃) :
    (extendScalars f' hf').map u ≫ θ =
        (extendScalarsSquareIso (hf := hf) (hi := hi) hsq).hom.app M ≫ (extendScalars j hj).map v ↔
      ∀ k, θ.hom.f.hom (oneTmul f' _ (u.hom.f.hom (oneTmul i M.carrier (d k)))) =
        oneTmul j _ (v.hom.f.hom (oneTmul f M.carrier (d k))) := by
  let B := extendScalarsBasis f' hf' (extendScalarsBasis i hi d)
  have hB (k : ι) : B k = oneTmul f' _ (oneTmul i M.carrier (d k)) :=
    (extendScalarsBasis_apply f' hf' _ k).trans
      (congrArg (oneTmul f' _) (extendScalarsBasis_apply i hi d k))
  have hcomp {X Y Z : FrobeniusModuleCat τ'} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (x : X.carrier) :
      (φ ≫ ψ).hom.f.hom x = ψ.hom.f.hom (φ.hom.f.hom x) := by
    rw [comp_hom_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  -- The values of the two composites on the basis `1 ⊗ (1 ⊗ dₖ)`.
  have hl (k : ι) : ((extendScalars f' hf').map u ≫ θ).hom.f.hom (B k) =
      θ.hom.f.hom (oneTmul f' _ (u.hom.f.hom (oneTmul i M.carrier (d k)))) := by
    refine (congrArg _ (hB k)).trans ((hcomp _ _ _).trans ?_)
    exact congrArg θ.hom.f.hom (extendScalars_map_hom_f_oneTmul f' hf' u _)
  have hr (k : ι) : ((extendScalarsSquareIso (hf := hf) (hf' := hf') (hi := hi) hsq).hom.app M ≫
      (extendScalars j hj).map v).hom.f.hom (B k) =
        oneTmul j _ (v.hom.f.hom (oneTmul f M.carrier (d k))) := by
    refine (congrArg _ (hB k)).trans ((hcomp _ _ _).trans ?_)
    exact (congrArg ((extendScalars j hj).map v).hom.f.hom
      (extendScalarsSquareIso_hom_app_oneTmul_oneTmul hsq M (d k))).trans
        (extendScalars_map_hom_f_oneTmul j hj v _)
  refine ⟨fun h k ↦ (hl k).symm.trans (h ▸ hr k), fun h ↦ ?_⟩
  exact hom_ext (ModuleCat.hom_ext (B.ext fun k ↦ (hl k).trans ((h k).trans (hr k).symm)))

end Square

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
    -- `P` is the equalizer of two additive maps.
    (AddMonoidHom.eqLocusM ((Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier
      N.carrier).hom.toAddMonoidHom.comp
        ((extendScalars f h).obj M ⊗ (extendScalars f h).obj N).frobenius.toAddMonoidHom)
      (((extendScalars f h).obj (M ⊗ N)).frobenius.toAddMonoidHom.comp
        (Functor.LaxMonoidal.μ (ModuleCat.extendScalars f) M.carrier
          N.carrier).hom.toAddMonoidHom)).add_mem hz hz'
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

/-- The inverse unit comparison of base change is that of extension of scalars. -/
@[simp]
theorem extendScalarsεIso_inv_hom_f :
    (extendScalarsεIso f h).inv.hom.f = Functor.OplaxMonoidal.η (ModuleCat.extendScalars f) :=
  isoMkOfFrobenius_inv_hom_f _ _

/-- The inverse tensor comparison of base change is that of extension of scalars. -/
@[simp]
theorem extendScalarsμIso_inv_hom_f :
    (extendScalarsμIso f h M N).inv.hom.f =
      Functor.OplaxMonoidal.δ (ModuleCat.extendScalars f) M.carrier N.carrier :=
  isoMkOfFrobenius_inv_hom_f _ _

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

/-- Scalar extension of linearized Frobenius modules is braided (symmetric) monoidal. -/
noncomputable instance : (extendScalars f h).Braided where
  braided M N := hom_ext <| by
    have hb := Functor.LaxBraided.braided (F := ModuleCat.extendScalars f)
      (X := M.carrier) (Y := N.carrier)
    simp only [comp_hom_f, extendScalars_μ_hom_f, extendScalars_map_hom_f, braiding_hom_hom_f]
    exact hb

end Monoidal

section Dual

/-- The base change of a finite module is finite. -/
instance (M : FrobeniusModuleCat σ) [Module.Finite S M.carrier] :
    Module.Finite S' ((extendScalars f h).obj M).carrier :=
  ModuleCat.finite_extendScalars_obj f M.carrier

/-- The base change of a projective module is projective. -/
instance (M : FrobeniusModuleCat σ) [Module.Projective S M.carrier] :
    Module.Projective S' ((extendScalars f h).obj M).carrier :=
  ModuleCat.projective_extendScalars_obj f M.carrier

end Dual

/-- The base change of a free module is free. -/
instance (M : FrobeniusModuleCat σ) [Module.Free S M.carrier] :
    Module.Free S' ((extendScalars f h).obj M).carrier :=
  ModuleCat.free_extendScalars_obj f M.carrier

/-- The scalar extension of a horizontal map acts on pure tensors on the second factor. -/
theorem extendScalars_map_hom_f_tmul {X Y : FrobeniusModuleCat σ}
    (φ : X ⟶ Y) (a : S') (x : X.carrier) :
    ((extendScalars f h).map φ).hom.f (a ⊗ₜ[S, f] x) =
      a ⊗ₜ[S, f] φ.hom.f x := by
  rw [extendScalars_map_hom_f]
  exact ModuleCat.ExtendScalars.map_tmul f φ.hom.f a x

/-- If the scalar extension of a module map `g` is horizontal, then `g` commutes with the Frobenii
after passing to the elements `1 ⊗ n`. -/
theorem oneTmul_map_frobenius {M N : FrobeniusModuleCat σ} (g : M.carrier ⟶ N.carrier)
    (w : (extendScalars f h).obj M ⟶ (extendScalars f h).obj N)
    (hw : (ModuleCat.extendScalars f).map g = w.hom.f) (m : M.carrier) :
    ModuleCat.ExtendScalars.oneTmul f N.carrier (g (M.frobenius m)) =
      ModuleCat.ExtendScalars.oneTmul f N.carrier (N.frobenius (g m)) := by
  have hg (x : M.carrier) : ModuleCat.ExtendScalars.oneTmul f N.carrier (g x) =
      w.hom.f (ModuleCat.ExtendScalars.oneTmul f M.carrier x) :=
    (ModuleCat.ExtendScalars.map_oneTmul f g x).symm.trans
      congr(($hw).hom (ModuleCat.ExtendScalars.oneTmul f _ x))
  rw [hg, ← extendScalars_frobenius_oneTmul f h N, hg]
  exact (congrArg _ (extendScalars_frobenius_oneTmul f h M m).symm).trans (map_frobenius w _)

/-- The unit comparison of scalar extension sends `a` to `a ⊗ 1`. -/
theorem extendScalarsεIso_hom_hom_f_apply
    (a : (𝟙_ (FrobeniusModuleCat σ')).carrier) :
    (extendScalarsεIso f h).hom.hom.f a = a ⊗ₜ[S, f] (1 : S) := by
  rw [extendScalarsεIso_hom_hom_f]
  exact ModuleCat.extendScalars_ε_apply f a

/-- The tensor comparison of scalar extension multiplies the coefficients of pure tensors. -/
theorem extendScalarsμIso_hom_hom_f_tmul (X Y : FrobeniusModuleCat σ)
    (a b : S') (x : X.carrier) (y : Y.carrier) :
    (extendScalarsμIso f h X Y).hom.hom.f
        (TensorProduct.tmul S'
          (M := ((extendScalars f h).obj X).carrier)
          (N := ((extendScalars f h).obj Y).carrier)
          (a ⊗ₜ[S, f] x) (b ⊗ₜ[S, f] y)) =
      (a * b) ⊗ₜ[S, f] (x ⊗ₜ[S] y) := by
  rw [extendScalarsμIso_hom_hom_f]
  exact ModuleCat.extendScalars_μ_tmul f X.carrier Y.carrier a b x y

section RingEquiv

variable {R S : Type u} [CommRing R] [CommRing S] {σ : R →+* R} {τ : S →+* S}

/-- Scalar extension along an intertwining ring isomorphism is an equivalence of categories of
linearized Frobenius modules. -/
-- Exposed so that restricted equivalences in `Subcategory` can use `unitIso`/`counitIso` directly
-- without `eqToIso` transport.
@[expose] noncomputable def extendScalarsEquivalence (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    FrobeniusModuleCat σ ≌ FrobeniusModuleCat τ :=
  let h' := (RingHom.comp_symm_eq_symm_comp (f := σ) (g := τ) (σ := e) (τ := e) h.symm).symm
  CategoryTheory.Equivalence.mk (extendScalars e.toRingHom h) (extendScalars e.symm.toRingHom h')
    ((extendScalarsId (σ := σ) rfl).symm ≪≫
      eqToIso (extendScalars_congr (f := RingHom.id R) (σ := σ) (σ' := σ)
        (hf := rfl) (hg := RingHom.comp_intertwines h h') e.symm_comp.symm) ≪≫
      extendScalarsComp e.toRingHom h e.symm.toRingHom h' (RingHom.comp_intertwines h h'))
    ((extendScalarsComp e.symm.toRingHom h' e.toRingHom h
        (RingHom.comp_intertwines h' h)).symm ≪≫
      eqToIso (extendScalars_congr (g := RingHom.id S) (σ := τ) (σ' := τ)
        (hf := RingHom.comp_intertwines h' h) (hg := rfl) e.comp_symm) ≪≫
      extendScalarsId (σ := τ) rfl)

/-- The forward functor of `extendScalarsEquivalence` is scalar extension along `e`. -/
@[simp]
theorem extendScalarsEquivalence_functor (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (extendScalarsEquivalence e h).functor = extendScalars e.toRingHom h :=
  (rfl)

/-- The inverse functor of `extendScalarsEquivalence` is scalar extension along `e.symm`. -/
@[simp]
theorem extendScalarsEquivalence_inverse (e : R ≃+* S)
    (h : e.toRingHom.comp σ = τ.comp e.toRingHom) :
    (extendScalarsEquivalence e h).inverse =
      extendScalars e.symm.toRingHom
        (RingHom.comp_symm_eq_symm_comp (f := σ) (g := τ) (σ := e) (τ := e) h.symm).symm :=
  (rfl)

end RingEquiv

end TauCeti.FrobeniusModuleCat

namespace TauCeti.FrobeniusModuleCat

section ExtendScalarsCarriers

/-! The carrier of a scalar extension of difference modules is the module scalar extension
`L ⊗[K] X` only after unfolding `extendScalars`. -/

variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L] {σ : K →+* K} {τ : L →+* L}
  (h : (algebraMap K L).comp σ = τ.comp (algebraMap K L))

/-- The comparison between `L ⊗[K] X` and the carrier of the scalar extension of `X`. -/
noncomputable def extendScalarsCarrierIso (X : FrobeniusModuleCat σ) :
    ModuleCat.of L (L ⊗[K] X.carrier) ≅ ((extendScalars (algebraMap K L) h).obj X).carrier :=
  (ModuleCat.extendScalarsAlgebraMapIso (S := L) X.carrier).symm ≪≫
    (extendScalarsCompForgetIso (algebraMap K L) h).symm.app X

/-- The carrier comparison preserves pure tensors. -/
theorem extendScalarsCarrierIso_hom_tmul (X : FrobeniusModuleCat σ) (a : L)
    (x : X.carrier) :
    (extendScalarsCarrierIso h X).hom (a ⊗ₜ[K] x) = a ⊗ₜ[K, algebraMap K L] x :=
  (ModuleCat.comp_apply _ _ _).trans <|
    (congrArg ((extendScalarsCompForgetIso (algebraMap K L) h).inv.app X)
      (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := L) X.carrier a x)).trans
      (by rw [extendScalarsCompForgetIso_inv_app]; exact ModuleCat.id_apply _ _)

end ExtendScalarsCarriers

end TauCeti.FrobeniusModuleCat
