/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.RingTheory.Ideal.Span
public import TauCeti.Algebra.Category.ModuleCat.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.Algebra.Module.LocalizedModule.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Basic
import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Adjunction

/-!
# Vanishing of functor cohomology by localization

Let `N : C ⥤ AddCommGrpCat` and let `F` be the functor underlying `Φ : C ⥤ ModuleCat S`. This
file gives a criterion for all the groups `Extⁿ(N, F)` to vanish.

* `CategoryTheory.Functor.subsingleton_ext_tensorCoeff_of_span_eq_top` and
  `CategoryTheory.Functor.subsingleton_ext_moduleCoeff_of_span_eq_top`: let `s ⊆ S` generate the
  unit ideal. The groups vanish if, for each `a ∈ s`, there is a full subcategory on which `N` is
  zero and into which each object of `C` has a universal arrow that `Φ` sends to a localization
  away from `a`.

For an `S`-module `M`, the proof applies
`CategoryTheory.ObjectProperty.subsingleton_ext_of_existsUnique_fac` (from
`TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.Adjunction`) to the coefficients
`M[1/a] ⊗ Φ`, then returns to `M ⊗ Φ` by induction on the degree, embedding `M` in the product of
its localizations.

This criterion is a form of Zariski descent. If `C` is a category of algebras over `S`, the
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

universe t w v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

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
  have hj : LocalizedModule.mkLinearMap (.powers a.val) M = LinearMap.proj a ∘ₗ j :=
    (LinearMap.proj_pi (fun a : r ↦ LocalizedModule.mkLinearMap (.powers a.val) M) a).symm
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
