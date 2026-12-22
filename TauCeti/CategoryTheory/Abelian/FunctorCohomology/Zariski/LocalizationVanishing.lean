/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.CategoryTheory.Adjunction.Whiskering
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapAdjunction
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Basic

/-!
# Vanishing of functor cohomology by localization

Let `N, F : C ⥤ AddCommGrpCat`. This file gives two criteria for all the groups `Extⁿ(N, F)` to
vanish.

* `CategoryTheory.Adjunction.subsingleton_ext_of_isIso_map_unit`: this holds if there is an
  adjunction `L ⊣ R` with `L : C ⥤ D` such that `N` is zero on the image of `R` and `F` inverts
  the unit `c ⟶ R (L c)`.
* `CategoryTheory.ObjectProperty.subsingleton_ext_of_existsUnique_fac`: the same statement for the
  inclusion of a full subcategory, in terms of a universal arrow out of each object.
* `CategoryTheory.Functor.subsingleton_ext_tensorCoeff_of_span_eq_top` and
  `CategoryTheory.Functor.subsingleton_ext_moduleCoeff_of_span_eq_top`: let `F` be the functor
  underlying `Φ : C ⥤ ModuleCat S`, and let `s ⊆ S` generate the unit ideal. The groups vanish if,
  for each `a ∈ s`, there is a full subcategory on which `N` is zero and into which each object of
  `C` has a universal arrow that `Φ` sends to a localization away from `a`.

The last criterion is a form of Zariski descent. If `C` is a category of algebras over `S`, the
arrows `A ⟶ A[1/a]` are universal among those making `a` a unit, and `N` may be the relative
chains `ℤ[Y] / ℤ[U]` of a subfunctor `U` that contains every point over an algebra in which some
element of `s` is a unit.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6`, file
  `src/Lib/Cohomology/Hodge/DepthVanishing.lean` (declaration
  `New.Variety.hasZariskiDescent_hodgeCoeff`): Zariski descent for exterior algebra coefficients,
  the motivating application. The argument here is a different one.
-/

public section

open CategoryTheory Abelian TensorProduct

universe t w v v' u u'

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Let `L ⊣ R` be an adjunction with `L : C ⥤ D`. If `N` is zero on the image of `R` and `F`
inverts the unit of the adjunction, then `Extⁿ(N, F)` is zero for every `n`. -/
theorem Adjunction.subsingleton_ext_of_isIso_map_unit [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {D : Type u'} [Category.{v'} D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    {N F : C ⥤ AddCommGrpCat.{w}} (hN : ∀ d, Subsingleton (N.obj (R.obj d)))
    (hF : ∀ c, IsIso (F.map (adj.unit.app c))) (n : ℕ) :
    Subsingleton (Ext.{t} N F n) := by
  let := HasExt.standard (D ⥤ AddCommGrpCat.{w})
  have : IsIso (Functor.whiskerRight adj.unit F) :=
    have (c : C) : IsIso ((Functor.whiskerRight adj.unit F).app c) := hF c
    NatIso.isIso_of_isIso_app _
  let e : F ≅ ((Functor.whiskeringLeft C D AddCommGrpCat.{w}).obj L).obj (R ⋙ F) :=
    F.leftUnitor.symm ≪≫ asIso (Functor.whiskerRight adj.unit F) ≪≫ Functor.associator _ _ _
  have hZ : Limits.IsZero (((Functor.whiskeringLeft D C AddCommGrpCat.{w}).obj R).obj N) :=
    Functor.isZero _ fun d ↦ @AddCommGrpCat.isZero_of_subsingleton _ (hN d)
  have := TauCeti.subsingleton_ext_of_isZero_left hZ (R ⋙ F) n
  exact ((TauCeti.extAddEquivOfIso (Iso.refl N) e n).trans
    (adj.whiskerLeft AddCommGrpCat.{w}).extEquiv.symm).injective.subsingleton

/-- Let `P` be a property of objects of `C` such that each object `c` has a universal arrow
`c ⟶ c'` to an object satisfying `P`. If `N` is zero on the objects satisfying `P` and `F` inverts
these arrows, then `Extⁿ(N, F)` is zero for every `n`. -/
theorem ObjectProperty.subsingleton_ext_of_existsUnique_fac [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    (P : ObjectProperty C) {N F : C ⥤ AddCommGrpCat.{w}}
    (hN : ∀ c, P c → Subsingleton (N.obj c))
    (h : ∀ c, ∃ (c' : C) (η : c ⟶ c'), P c' ∧
      (∀ ⦃d : C⦄, P d → ∀ g : c ⟶ d, ∃! g' : c' ⟶ d, η ≫ g' = g) ∧ IsIso (F.map η)) (n : ℕ) :
    Subsingleton (Ext.{t} N F n) := by
  choose L η hL hη hF using h
  let e (c : C) (d : P.FullSubcategory) :
      ((⟨L c, hL c⟩ : P.FullSubcategory) ⟶ d) ≃ (c ⟶ P.ι.obj d) :=
    P.fullyFaithfulι.homEquiv.trans
      (Equiv.ofBijective (η c ≫ ·) ((Function.bijective_iff_existsUnique _).2 (hη c d.property)))
  have he (c : C) (d d' : P.FullSubcategory) (g : d ⟶ d') (g' : ⟨L c, hL c⟩ ⟶ d) :
      e c d' (g' ≫ g) = e c d g' ≫ P.ι.map g := by
    simp [e, Functor.FullyFaithful.homEquiv]
  refine (Adjunction.adjunctionOfEquivLeft e he).subsingleton_ext_of_isIso_map_unit
    (fun d ↦ hN _ d.property) (fun c ↦ ?_) n
  have : (Adjunction.adjunctionOfEquivLeft e he).unit.app c = η c := by
    rw [Adjunction.adjunctionOfEquivLeft_unit_app]
    simp [e, Functor.FullyFaithful.homEquiv]
  rw [this]
  exact hF c

namespace Functor

variable {S : Type w} [CommRing S] {s : Set S}

/-- Let `Φ : C ⥤ ModuleCat S` and let `s ⊆ S` generate the unit ideal. For each `a ∈ s` let `P a`
be a property of objects on which `N` is zero, such that each object of `C` has a universal arrow
to an object satisfying `P a`, and `Φ` sends this arrow to a localization away from `a`. Then
`Extⁿ(N, M ⊗ Φ)` is zero for every `S`-module `M` and every `n`. -/
theorem subsingleton_ext_tensorCoeff_of_span_eq_top [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {N : C ⥤ AddCommGrpCat.{w}} (Φ : C ⥤ ModuleCat.{w} S) (hs : Ideal.span s = ⊤)
    (P : S → ObjectProperty C) (hN : ∀ a ∈ s, ∀ c, P a c → Subsingleton (N.obj c))
    (h : ∀ a ∈ s, ∀ c, ∃ (c' : C) (η : c ⟶ c'), P a c' ∧
      (∀ ⦃d : C⦄, P a d → ∀ g : c ⟶ d, ∃! g' : c' ⟶ d, η ≫ g' = g) ∧
        IsLocalizedModule (.powers a) (Φ.map η).hom)
    (M : Type w) [AddCommGroup M] [Module S M] (n : ℕ) :
    Subsingleton (Ext.{t} N (tensorCoeff Φ M) n) := by
  obtain ⟨r, hrs, hr⟩ := (Ideal.span_eq_top_iff_finite s).1 hs
  induction n using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  -- Embed `M` in the finite product of its localizations `M a`, for `a` in the finite set `r`.
  let Q (a : r) : Type w := LocalizedModule (.powers a.val) M
  let j : M →ₗ[S] Π a, Q a := LinearMap.pi fun a ↦ LocalizedModule.mkLinearMap (.powers a.val) M
  -- `Extⁿ(N, M a ⊗ Φ)` is zero because `M a ⊗ Φ` inverts the universal arrows for `a`.
  have hQ (a : r) : Subsingleton (Ext.{t} N (tensorCoeff Φ (Q a)) n) := by
    refine (P a).subsingleton_ext_of_existsUnique_fac (hN a (hrs a.property)) (fun c ↦ ?_) n
    obtain ⟨c', η, hc', hη, hloc⟩ := h a (hrs a.property) c
    refine ⟨c', η, hc', hη, ?_⟩
    rw [isIso_tensorCoeff_map_iff, IsLocalizedModule.bijective_iff_forall_isUnit (.powers a.val)]
    intro b
    -- `b` acts on `M a ⊗ Φ(c)` through its invertible action on `M a`.
    simpa using (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (.powers a.val) M) b).map
      (Module.End.rTensorAlgHom S (Q a) (Φ.obj c))
  have := subsingleton_ext_tensorCoeff_pi N Φ n Q hQ
  refine (tensorPush_injective_of_exact N Φ (f := j) (g := (LinearMap.range j).mkQ)
    (LinearMap.exact_map_mkQ_range j) (Submodule.mkQ_surjective _) (fun c ↦ ?_)
    fun m hm ↦ ih m (by lia) _).subsingleton
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  have (a : (r : Set S)) : IsLocalizedModule.Away a.val
      ((LocalizedModule.mkLinearMap (.powers a.val) M).rTensor (Φ.obj c)) :=
    IsLocalizedModule.rTensor (R := S) S (.powers a.val) (LocalizedModule.mkLinearMap _ M)
  refine Module.eq_zero_of_isLocalized_span (r : Set S) hr (fun a ↦ Q a ⊗[S] Φ.obj c)
    (fun a ↦ (LocalizedModule.mkLinearMap (.powers a.val) M).rTensor (Φ.obj c)) x fun a ↦ ?_
  have hj : LocalizedModule.mkLinearMap (.powers a.val) M = LinearMap.proj a ∘ₗ j := rfl
  rw [hj, LinearMap.rTensor_comp, LinearMap.comp_apply, hx, _root_.map_zero]

/-- Let `Φ : C ⥤ ModuleCat S` and let `s ⊆ S` generate the unit ideal. For each `a ∈ s` let `P a`
be a property of objects on which `N` is zero, such that each object of `C` has a universal arrow
to an object satisfying `P a`, and `Φ` sends this arrow to a localization away from `a`. Then
`Extⁿ(N, Φ)` is zero for every `n`. -/
theorem subsingleton_ext_moduleCoeff_of_span_eq_top [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]
    {N : C ⥤ AddCommGrpCat.{w}} (Φ : C ⥤ ModuleCat.{w} S) (hs : Ideal.span s = ⊤)
    (P : S → ObjectProperty C) (hN : ∀ a ∈ s, ∀ c, P a c → Subsingleton (N.obj c))
    (h : ∀ a ∈ s, ∀ c, ∃ (c' : C) (η : c ⟶ c'), P a c' ∧
      (∀ ⦃d : C⦄, P a d → ∀ g : c ⟶ d, ∃! g' : c' ⟶ d, η ≫ g' = g) ∧
        IsLocalizedModule (.powers a) (Φ.map η).hom) (n : ℕ) :
    Subsingleton (Ext.{t} N (moduleCoeff Φ) n) := by
  let e : moduleCoeff Φ ≅ tensorCoeff Φ S :=
    isoWhiskerRight (Φ.rightUnitor.symm ≪≫
      isoWhiskerLeft Φ (MonoidalCategory.leftUnitorNatIso (ModuleCat.{w} S)).symm)
      (forget₂ (ModuleCat.{w} S) AddCommGrpCat.{w})
  have := subsingleton_ext_tensorCoeff_of_span_eq_top.{t} Φ hs P hN h S n
  exact (TauCeti.extAddEquivOfIso (Iso.refl N) e n).injective.subsingleton

end Functor

end CategoryTheory
