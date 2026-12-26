/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Basic
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Elements
import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.CategoryTheory.Elements
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# The exterior algebras at the points of a corepresentable functor

Hodge cohomology of functors on commutative `k`-algebras is computed on the category of Hodge
pairs `(A, A^ι)`, with coefficients in the exterior algebras `⋀_A A^ι`. For a functor `R`
corepresented by `(A, A^ι)`, this file makes these coefficients at the points of `R` into modules
over `A`.

* `TauCeti.CommAlgCat.HodgePair.exteriorModule`: the exterior algebras `⋀_B B^κ` at the points
  `(A, A^ι) ⟶ (B, B^κ)` of `R`, as modules over `A`; `exteriorModuleIso` identifies their
  underlying groups with the coefficients `⋀`.
* `TauCeti.CommAlgCat.HodgePair.exists_universal_arrow_isUnit`: for `a ∈ A`, inverting `a` gives a
  universal arrow out of each point of `R` among those making `a` a unit, and `exteriorModule`
  sends it to a localization away from `a`.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/DepthVanishing.lean`. The module structures over `A` are adapted from
  the proof of `New.Variety.isCohomEquiv_someUnitLocus_of_span_eq_top` there.
-/

public section

open CategoryTheory

universe w u

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k] {R : HodgePair.{u} k ⥤ Type w} {c : HodgePair.{u} k}

/-- The exterior algebra `⋀_B B^κ` as a module over `A`, for a point `(A, A^ι) ⟶ (B, B^κ)` of a
functor corepresented by the pair `c = (A, A^ι)`. -/
@[expose] noncomputable def exteriorModuleObj (e : R.CorepresentableBy c) (p : R.Elements) :
    ModuleCat.{u} c.baseAlg :=
  (ModuleCat.restrictScalars (e.homEquiv.symm p.val).alg.hom.toRingHom).obj
    (ModuleCat.of p.obj.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)))

/-- The functor from the points `(A, A^ι) ⟶ (B, B^κ)` of `R` to modules over `A` with values the
exterior algebras `⋀_B B^κ`, on which `A` acts through the ring map of the point
(`exteriorModule_obj`), and with the maps induced by the arrows of pairs
(`exteriorModule_map_apply`). -/
@[expose] noncomputable def exteriorModule (e : R.CorepresentableBy c) :
    R.Elements ⥤ ModuleCat.{u} c.baseAlg where
  obj := exteriorModuleObj e
  map {p q} f := ModuleCat.ofHom (X := exteriorModuleObj e p) (Y := exteriorModuleObj e q)
    { toFun := ExteriorAlgebra.semilinearMap f.hom.mod
      map_add' := map_add (ExteriorAlgebra.semilinearMap f.hom.mod)
      map_smul' a x := by
        have h := Functor.Elements.homEquiv_symm_val_comp_hom e f
        -- `a` acts on the two sides through the ring maps of the points `p` and `q`, by definition
        -- of `exteriorModuleObj`.
        exact (ExteriorAlgebra.semilinearMap_smul f.hom.mod _ _).trans
          (congrArg (fun g : c ⟶ q.obj ↦ g.alg a • ExteriorAlgebra.semilinearMap f.hom.mod x) h) }
  map_id p := by
    ext x
    exact DFunLike.congr_fun ExteriorAlgebra.semilinearMap_id x
  map_comp {p q r} f g := by
    have := instRingHomCompTripleComp f.hom g.hom
    ext x
    exact ExteriorAlgebra.semilinearMap_comp_apply g.hom.mod f.hom.mod x

/-- The value of `exteriorModule e` at a point `p` is `⋀_B B^κ`, on which `A` acts through the ring
map `A → B` of `p`. -/
lemma exteriorModule_obj (e : R.CorepresentableBy c) (p : R.Elements) :
    (exteriorModule e).obj p =
      (ModuleCat.restrictScalars (e.homEquiv.symm p.val).alg.hom.toRingHom).obj (ModuleCat.of
        p.obj.baseAlg (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg))) :=
  (rfl)

/-- An element `a` of `A` acts on the value of `exteriorModule e` at a point `p` through the ring
map `A → B` of `p`. -/
@[simp]
lemma exteriorModule_smul (e : R.CorepresentableBy c) (p : R.Elements) (a : c.baseAlg)
    (x : (exteriorModule e).obj p) :
    a • x = (e.homEquiv.symm p.val).alg a •
      (show ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg) from x) :=
  (rfl)

/-- The map of `exteriorModule e` along an arrow of points is the map of exterior algebras induced
by the underlying arrow of pairs. -/
@[simp]
lemma exteriorModule_map_apply (e : R.CorepresentableBy c) {p q : R.Elements} (f : p ⟶ q)
    (x : ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :
    ((exteriorModule e).map f).hom x = ExteriorAlgebra.semilinearMap f.hom.mod x :=
  (rfl)

/-- Forgetting the action of `A`, the functor `exteriorModule e` is the restriction of the exterior
algebra coefficients to the points of `R`. Its components are identities
(`exteriorModuleIso_hom_app_apply`, `exteriorModuleIso_inv_app_apply`). -/
noncomputable def exteriorModuleIso (e : R.CorepresentableBy c) :
    Functor.Elements.π R ⋙ exteriorAddCommGrp ≅ Functor.moduleCoeff (exteriorModule e) :=
  NatIso.ofComponents (fun p ↦ AddEquiv.toAddCommGrpIso
    (AddEquiv.refl (ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg))))
    fun f ↦ by
      ext x
      exact exteriorAddCommGrp_map_apply f.hom x

/-- The components of `exteriorModuleIso e` are identities. -/
@[simp]
lemma exteriorModuleIso_hom_app_apply (e : R.CorepresentableBy c) (p : R.Elements)
    (x : ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :
    dsimp% only [Functor.comp_obj, Functor.Elements.π_obj, AlgCat.forget₂_module_obj,
      ModuleCat.forget₂_obj]
    (exteriorModuleIso e).hom.app p x = x :=
  (rfl)

/-- The components of the inverse of `exteriorModuleIso e` are identities. -/
@[simp]
lemma exteriorModuleIso_inv_app_apply (e : R.CorepresentableBy c) (p : R.Elements)
    (x : ExteriorAlgebra p.obj.baseAlg (p.obj.Index → p.obj.baseAlg)) :
    dsimp% only [Functor.comp_obj, Functor.Elements.π_obj, AlgCat.forget₂_module_obj,
      ModuleCat.forget₂_obj]
    (exteriorModuleIso e).inv.app p x = x :=
  (rfl)

/-- For `a ∈ A`, the arrow `(B, B^κ) ⟶ (B[1/a], B[1/a]^κ)` is universal among the arrows between
points of `R` that make `a` a unit, and it induces a localization away from `a` on exterior
algebras. -/
theorem exists_universal_arrow_isUnit (e : R.CorepresentableBy c) (a : c.baseAlg)
    (p : R.Elements) :
    ∃ (p' : R.Elements) (η : p ⟶ p'), IsUnit ((e.homEquiv.symm p'.val).alg a) ∧
      (∀ ⦃q : R.Elements⦄, IsUnit ((e.homEquiv.symm q.val).alg a) →
        ∀ g : p ⟶ q, ∃! g' : p' ⟶ q, η ≫ g' = g) ∧
      IsLocalizedModule (.powers a) ((exteriorModule e).map η).hom := by
  let A := p.obj.baseAlg
  let φ : c ⟶ p.obj := e.homEquiv.symm p.val
  let b : A := φ.alg a
  let B := Localization.Away b
  let f : A ⟶ _root_.CommAlgCat.of k B := _root_.CommAlgCat.ofHom (IsScalarTower.toAlgHom k A B)
  let η : p.obj ⟶ (withIndex p.obj.Index).obj (.of k B) := (withIndex p.obj.Index).map f
  have hf : (Submonoid.powers b).IsLocalizationMap f.hom.toRingHom :=
    (isLocalization_iff_isLocalizationMap (.powers b) B).1 inferInstance
  let p' : R.Elements := .mk (R.map η p.val)
  have hp' : e.homEquiv.symm p'.val = φ ≫ η := (e.homEquiv_symm_comp p.val η).symm
  refine ⟨p', Functor.Elements.homMk η rfl, ?_, fun q hq g ↦ ?_, ?_⟩
  · have hb : IsUnit (algebraMap A B b) := IsLocalization.Away.algebraMap_isUnit b
    rw [hp']
    -- `(φ ≫ η).alg a` is by definition the image of `b` in `B`.
    exact hb
  · have hg : φ ≫ g.hom = e.homEquiv.symm q.val := Functor.Elements.homEquiv_symm_val_comp_hom e g
    rw [← hg] at hq
    obtain ⟨y, hy, hy'⟩ : ∃! y : p'.obj ⟶ q.obj, η ≫ y = g.hom :=
      (existsUnique_lift_away_iff f b hf g.hom).2 hq
    refine ⟨Functor.Elements.homMk y ?_, Functor.Elements.hom_ext hy,
      fun z hz ↦ Functor.Elements.hom_ext (hy' _ (congrArg (·.hom) hz))⟩
    have h : R.map (η ≫ y) p.val = q.val := by rw [hy, g.map_val]
    rwa [Functor.map_comp_apply] at h
  · -- `η` is semilinear over `A → B` and sends a basis to a basis; the actions of `c.baseAlg` are
    -- those of `exteriorModuleObj`, through the points `p` and `p'`.
    let : Module c.baseAlg (ExteriorAlgebra A (p.obj.Index → A)) := (exteriorModuleObj e p).isModule
    let : Module c.baseAlg (ExteriorAlgebra B (p.obj.Index → B)) :=
      (exteriorModuleObj e p').isModule
    have : IsLocalization ((Submonoid.powers a).map φ.alg.hom.toRingHom) B := by
      rw [Submonoid.map_powers]
      exact (inferInstance : IsLocalization.Away b B)
    exact Module.Basis.isLocalizedModule_of_map_basis_of_smul_eq φ.alg.hom.toRingHom (.powers a)
      (fun _ _ ↦ rfl) (fun r x ↦ (congrArg (fun g : c ⟶ p'.obj ↦ (show B from g.alg r) • x) hp'))
      (Pi.basisFun A p.obj.Index).ExteriorAlgebra (Pi.basisFun B p.obj.Index).ExteriorAlgebra
      ((exteriorModule e).map (Functor.Elements.homMk η rfl : p ⟶ p')).hom
      (ExteriorAlgebra.semilinearMap_smul η.mod)
      fun s ↦ (semilinearMap_mod_basis η (RelEmbedding.refl _) (withIndex_map_mod_single f)
        s).trans (congrArg _ Finset.map_refl)

end TauCeti.CommAlgCat.HodgePair
