/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.AlgebraicGeometry.GroupScheme.Separated

/-!
# The degree of an isogeny of abelian schemes

Let `f : A ⟶ B` be an isogeny of abelian schemes over an arbitrary base `S`. Its
scheme-theoretic kernel is a finite locally free closed subgroup scheme of `A`, and the
**degree** of `f` is the rank of this kernel, the function `S → ℕ` given by
`TauCeti.GroupScheme.degree (toGrpFunctor.map f)`. This file specializes the group-scheme
degree theory of `TauCeti.AlgebraicGeometry.GroupScheme.Degree` to abelian schemes and compares
it with the degree `TauCeti.AlgebraicGeometry.AbelianVariety.deg` of isogenies of abelian
varieties.

The degree counts inseparable degree: it is the rank of the finite locally free morphism
underlying `f` (`Scheme.Hom.finrank`) at any point over `s`, not a count of geometric points of
the kernel. It is locally constant on `S` but need not be constant when `S` is disconnected; it
is multiplicative under composition and stable under arbitrary base change, and `f` is an
isomorphism exactly when its degree is `1`.

Over a field the degree is the degree of the corresponding isogeny of abelian varieties
(`IsIsogeny.degree_eq_deg`). Combined with base change, the degree of `f` at `s` is the degree
of the isogeny of abelian varieties that `f` induces on the fibres over `s`
(`IsIsogeny.degree_eq_deg_baseChange_fromSpecResidueField`), so degrees over a base can be
computed fibre by fibre.

## Main results

* `IsIsogeny.isFinite_kernel_hom` and `IsIsogeny.flat_kernel_hom`: the kernel of an isogeny is
  finite and flat over the base. It is locally of finite presentation
  (`TauCeti.GroupScheme.locallyOfFinitePresentation_kernel_hom`), so finite locally free, and a
  closed subscheme of the source (`TauCeti.GroupScheme.isClosedImmersion_kernel_ι_hom_hom_left`),
  both by instance search.
* `IsIsogeny.finrank_left_eq_degree`: the rank of `f` at a point of `B` over `s` is the degree
  of `f` at `s`.
* `IsIsogeny.isLocallyConstant_degree`: the degree is locally constant on `S`, and positive
  (`IsIsogeny.degree_pos`).
* `IsIsogeny.degree_comp`: the degree is multiplicative.
* `IsIsogeny.degree_baseChange`: the degree commutes with base change.
* `IsIsogeny.isIso_iff_degree_eq_one`: an isogeny is an isomorphism exactly when its degree
  is `1`.
* `IsIsogeny.degree_eq_deg`: over a field, the degree is that of the isogeny of abelian
  varieties.
* `IsIsogeny.degree_eq_deg_baseChange_fromSpecResidueField`: the degree at `s` is the degree of
  the isogeny induced on the fibres over `s`.

## References

* G. Faltings and C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter I, §1.
* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, §1.12 and §2.4.
-/

public section

open CategoryTheory Limits
open _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S T : Scheme.{u}} {A B C : AbelianScheme S}

namespace IsIsogeny

variable {f : A ⟶ B}

/-- The kernel of an isogeny of abelian schemes is finite over the base. -/
theorem isFinite_kernel_hom (hf : IsIsogeny f) : IsFinite (kernel (toGrpFunctor.map f)).X.hom :=
  have : IsFinite (toGrpFunctor.map f).hom.hom.left := hf.isFinite
  inferInstance

/-- The kernel of an isogeny of abelian schemes is flat over the base. -/
theorem flat_kernel_hom (hf : IsIsogeny f) : Flat (kernel (toGrpFunctor.map f)).X.hom :=
  have : Flat (toGrpFunctor.map f).hom.hom.left := hf.flat
  inferInstance

/-- **The rank of an isogeny is its degree.** The rank of the finite locally free morphism
underlying an isogeny `f : A ⟶ B` at a point `x` of `B` is the degree of `f` at the image of `x`
in `S`. -/
theorem finrank_left_eq_degree (hf : IsIsogeny f) (x : B.toScheme) :
    (toOverHom f).left.finrank x = GroupScheme.degree (toGrpFunctor.map f) (B.toOver.hom x) :=
  have : IsFinite (toGrpFunctor.map f).hom.hom.left := hf.isFinite
  have : Flat (toGrpFunctor.map f).hom.hom.left := hf.flat
  have : Surjective (toGrpFunctor.map f).hom.hom.left := hf.surjective
  GroupScheme.finrank_hom_hom_left (toGrpFunctor.map f) x

/-- **The degree of an isogeny is locally constant** on the base. Over a disconnected base it
need not be constant. -/
theorem isLocallyConstant_degree (hf : IsIsogeny f) :
    IsLocallyConstant (GroupScheme.degree (toGrpFunctor.map f)) :=
  have : IsFinite (toGrpFunctor.map f).hom.hom.left := hf.isFinite
  have : Flat (toGrpFunctor.map f).hom.hom.left := hf.flat
  GroupScheme.isLocallyConstant_degree _

/-- The degree of an isogeny is positive at every point of the base. -/
theorem degree_pos (hf : IsIsogeny f) (s : S) : 0 < GroupScheme.degree (toGrpFunctor.map f) s :=
  have : IsFinite (toGrpFunctor.map f).hom.hom.left := hf.isFinite
  have : Flat (toGrpFunctor.map f).hom.hom.left := hf.flat
  GroupScheme.degree_pos _ s

/-- **The degree is multiplicative.** The degree of a composite of isogenies of abelian schemes
is the product of their degrees. -/
theorem degree_comp {g : B ⟶ C} (hf : IsIsogeny f) (hg : IsIsogeny g) (s : S) :
    GroupScheme.degree (toGrpFunctor.map (f ≫ g)) s =
      GroupScheme.degree (toGrpFunctor.map f) s * GroupScheme.degree (toGrpFunctor.map g) s := by
  have : IsFinite (toGrpFunctor.map f).hom.hom.left := hf.isFinite
  have : Flat (toGrpFunctor.map f).hom.hom.left := hf.flat
  have : Surjective (toGrpFunctor.map f).hom.hom.left := hf.surjective
  have : IsFinite (toGrpFunctor.map g).hom.hom.left := hg.isFinite
  have : Flat (toGrpFunctor.map g).hom.hom.left := hg.flat
  rw [CategoryTheory.Functor.map_comp]
  exact GroupScheme.degree_comp _ _ s

/-- **The degree commutes with base change.** For `p : T ⟶ S`, the degree of the base change of
an isogeny `f` at `t` is the degree of `f` at `p t`. -/
theorem degree_baseChange (hf : IsIsogeny f) (p : T ⟶ S) (t : T) :
    GroupScheme.degree (toGrpFunctor.map ((baseChangeFunctor p).map f)) t =
      GroupScheme.degree (toGrpFunctor.map f) (p t) := by
  have : IsFinite (toGrpFunctor.map f).hom.hom.left := hf.isFinite
  have : Flat (toGrpFunctor.map f).hom.hom.left := hf.flat
  rw [toGrpFunctor_map_baseChangeFunctor_map]
  exact GroupScheme.degree_pullback_mapGrp_map (toGrpFunctor.map f) p t

/-- **An isogeny of degree one is an isomorphism.** An isogeny of abelian schemes is an
isomorphism exactly when its degree is `1` at every point of the base. -/
theorem isIso_iff_degree_eq_one (hf : IsIsogeny f) :
    IsIso f ↔ GroupScheme.degree (toGrpFunctor.map f) = 1 := by
  have : IsFinite (toGrpFunctor.map f).hom.hom.left := hf.isFinite
  have : Flat (toGrpFunctor.map f).hom.hom.left := hf.flat
  have : Surjective (toGrpFunctor.map f).hom.hom.left := hf.surjective
  have : (toGrpFunctor (S := S)).ReflectsIsomorphisms :=
    (fullyFaithfulInducedFunctor _).reflectsIsomorphisms
  exact (isIso_iff_of_reflects_iso f toGrpFunctor).symm.trans
    (GroupScheme.isIso_iff_degree_eq_one _)

/-- **Field comparison.** Over a field `K`, the degree of an isogeny of abelian schemes over
`Spec K` is the degree of the corresponding isogeny of abelian varieties. -/
theorem degree_eq_deg {K : Type u} [Field K] {A B : AbelianScheme (Spec (.of K))} {f : A ⟶ B}
    (hf : IsIsogeny f) (s : Spec (.of K)) :
    GroupScheme.degree (toGrpFunctor.map f) s =
      AbelianVariety.deg (toAbelianVarietyFunctor.map f) := by
  have hf' := (isIsogeny_toAbelianVarietyFunctor_map_iff f).mpr hf
  have h : AbelianVariety.Hom.toSchemeHom (toAbelianVarietyFunctor.map f) = (toOverHom f).left :=
    congrArg Over.Hom.left (toOverHom_toAbelianVarietyFunctor_map f)
  have hs : B.toOver.hom (B.zeroSection s) = s := by
    rw [← Scheme.Hom.comp_apply, zeroSection_comp_toOver_hom]
    rfl
  rw [AbelianVariety.deg_eq_finrank hf' (B.zeroSection s)]
  conv_lhs => rw [← hs]
  rw [← hf.finrank_left_eq_degree]
  -- `h` identifies the two underlying scheme morphisms, whose sources and targets agree only up
  -- to unfolding the field adapter, so it is applied under `congrArg` rather than by `rw`.
  exact congrArg (fun g ↦ Scheme.Hom.finrank g (B.zeroSection s)) h.symm

/-- **The degree is computed on fibres.** The degree at `s` of an isogeny of abelian schemes over
`S` is the degree of the isogeny of abelian varieties over the residue field `κ(s)` that it
induces on the fibres over `s`. -/
theorem degree_eq_deg_baseChange_fromSpecResidueField (hf : IsIsogeny f) (s : S) :
    GroupScheme.degree (toGrpFunctor.map f) s =
      AbelianVariety.deg
        (toAbelianVarietyFunctor.map ((baseChangeFunctor (S.fromSpecResidueField s)).map f)) := by
  let t : Spec (S.residueField s) := IsLocalRing.closedPoint _
  calc GroupScheme.degree (toGrpFunctor.map f) s
      = GroupScheme.degree (toGrpFunctor.map f) (S.fromSpecResidueField s t) := by
        rw [S.fromSpecResidueField_apply]
    _ = _ := (hf.degree_baseChange _ t).symm
    _ = _ := (hf.baseChange _).degree_eq_deg t

end IsIsogeny

end TauCeti.AlgebraicGeometry.AbelianScheme
