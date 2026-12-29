/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.GmGrp
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-!
# The sheaves `𝔾_m` and `μ_n` on the small étale site

Let `S` be a scheme. A sheaf on the big fpqc site `Over S` restricts to the small étale site
`S.Etale` of schemes étale over `S`, along the forgetful functor `S.Etale ⥤ Over S`: its value on
an étale `U ⟶ S` is its value on `U` as an `S`-scheme
(`AlgebraicGeometry.Scheme.restrictSmallEtale`, in `TauCeti.AlgebraicGeometry.Sites.Fpqc`). The
restriction is a sheaf for the small étale topology, since a sheaf for the fpqc topology is one
for the coarser étale topology and the forgetful functor is continuous for the étale topology
(`AlgebraicGeometry.Scheme.isContinuous_etaleForget_fpqcTopology`).

Restricting the sheaves `𝔾_m : T ↦ Γ(T, 𝒪_T)ˣ` and `μ_n : T ↦ {t ∈ Γ(T, 𝒪_T)ˣ | tⁿ = 1}` of the
big site gives `GmEtale S` and `muEtale S n` (Stacks, Section 59.28 (03PK)), with the inclusion
`μ_n ⟶ 𝔾_m` and the `n`-th power map of `𝔾_m`. Their values on an étale `U ⟶ S` are the units of
`Γ(U, 𝒪_U)` and their `n`-th roots of unity (`GmEtale_obj`, `muEtale_obj`): the restriction of
`𝔾_m` to the small étale site is `U ↦ Γ(U, 𝒪_U)ˣ`. Restriction preserves limits, so `μ_n` is still
the kernel of the `n`-th power map of `𝔾_m` on the small étale site
(`isLimitMuEtaleKernelFork`), for every `n`; it is a sheaf on the small étale site even when `n`
is not invertible on `S`.

## Main declarations

* `AlgebraicGeometry.Scheme.GmEtale S`, `AlgebraicGeometry.Scheme.muEtale S n`: the sheaves `𝔾_m`
  and `μ_n` on the small étale site of `S`, written additively.
* `AlgebraicGeometry.Scheme.unitsMulEquivEtaleH0` identifies the global units of `S` with
  `H⁰(S_ét, 𝔾_m)`. Its inverse evaluates a class at the terminal object. For the default
  `HasExt` instance, import `Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt`.
* `AlgebraicGeometry.Scheme.restrictSmallEtaleGmGrpIso`: the big étale group sheaf `𝔾_m`
  restricts to the group sheaf underlying `GmEtale S`.
* `AlgebraicGeometry.Scheme.muToGmEtale`, `AlgebraicGeometry.Scheme.powHomEtale`: the inclusion
  `μ_n ⟶ 𝔾_m` and the `n`-th power map `𝔾_m ⟶ 𝔾_m` on the small étale site.
* `AlgebraicGeometry.Scheme.isLimitMuEtaleKernelFork`: `μ_n` is the kernel of the `n`-th power
  map on the small étale site.

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK)
-/

public section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- The multiplicative group `𝔾_m : U ↦ Γ(U, 𝒪_U)ˣ` on the small étale site of `S`, written
additively: the restriction of the big-site `𝔾_m`. -/
noncomputable abbrev GmEtale : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj (Gm S)

/-- The sheaf `μ_n : U ↦ {t ∈ Γ(U, 𝒪_U)ˣ | tⁿ = 1}` of `n`-th roots of unity on the small étale
site of `S`, written additively: the restriction of the big-site `μ_n`. -/
noncomputable abbrev muEtale (n : ℕ) : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u} :=
  (restrictSmallEtale S).obj (mu S n)

/-- The value of `𝔾_m` on an étale `U ⟶ S` is the group of units of `Γ(U, 𝒪_U)`: the restriction
of `𝔾_m` to the small étale site is `U ↦ Γ(U, 𝒪_U)ˣ`. -/
lemma GmEtale_obj (U : S.Etale) :
    (GmEtale S).obj.obj (op U) = AddCommGrpCat.of (Additive Γ(U.left, ⊤)ˣ) :=
  rfl

section DegreeZero

universe w

variable (X : Scheme.{u}) [HasExt.{w} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})]

/-- Global units identify with degree-zero cohomology of the small étale sheaf of units. -/
noncomputable def unitsMulEquivEtaleH0 : Γ(X, ⊤)ˣ ≃* Multiplicative ((GmEtale X).H 0) :=
  -- By `GmEtale_obj` (rfl), sections over the terminal object `Etale.mk (𝟙 X)`
  -- are definitionally `Additive Γ(X, ⊤)ˣ`.
  AddEquiv.toMultiplicativeRight (Sheaf.H.equiv₀ (GmEtale X) (Etale.mkIdTerminal X)).symm

/-- The class of a global unit corresponds to its section over the terminal object. -/
@[simp low]
lemma unitsMulEquivEtaleH0_apply (x : Γ(X, ⊤)ˣ) :
    unitsMulEquivEtaleH0 X x =
      .ofAdd ((Sheaf.H.equiv₀ (GmEtale X) (Etale.mkIdTerminal X)).symm (Additive.ofMul x)) :=
  AddEquiv.toMultiplicativeRight_apply_apply _ x

/-- A class in degree zero corresponds to the unit given by its section over the terminal object. -/
@[simp low]
lemma unitsMulEquivEtaleH0_symm_apply (y : Multiplicative ((GmEtale X).H 0)) :
    (unitsMulEquivEtaleH0 X).symm y =
      (Sheaf.H.equiv₀ (GmEtale X) (Etale.mkIdTerminal X) y.toAdd : Additive Γ(X, ⊤)ˣ).toMul :=
  -- By `GmEtale_obj` (rfl), sections over the terminal object are `Additive Γ(X, ⊤)ˣ`.
  (rfl)

end DegreeZero

/-- The value of `μ_n` on an étale `U ⟶ S` is the group of `n`-th roots of unity of
`Γ(U, 𝒪_U)`. -/
lemma muEtale_obj (n : ℕ) (U : S.Etale) :
    (muEtale S n).obj.obj (op U) = AddCommGrpCat.of (Additive (rootsOfUnity n Γ(U.left, ⊤))) :=
  rfl

/-- The restriction map of `𝔾_m` along a morphism `f : U ⟶ V` of étale `S`-schemes is the map of
units induced by `f`. -/
lemma GmEtale_map_apply {U V : S.Etale} (f : U ⟶ V) (u : Additive Γ(V.left, ⊤)ˣ) :
    (GmEtale S).obj.map f.op u =
      Additive.ofMul (Units.map f.left.appTop.hom.toMonoidHom u.toMul) :=
  (rfl)

/-- The additive sheaf `𝔾_m` on the big étale site. -/
local notation "bigEtaleGm(" S ")" =>
  (ObjectProperty.FullSubcategory.mk (ObjectProperty.FullSubcategory.obj (Gm S))
    (isSheaf_Gm_of_le S
      (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)) :
    Sheaf (etaleTopology.over S) AddCommGrpCat)

/-- Restricting the big étale group sheaf to étale objects gives the underlying
group sheaf of the small étale multiplicative group. Both have the same presheaf. -/
noncomputable def restrictSmallEtaleGmGrpIso :
    ((Etale.forget S).sheafPushforwardContinuous GrpCat.{u}
      (smallEtaleTopology S) (etaleTopology.over S)).obj
        (GmGrp S etaleTopology
          (etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)) ≅
    (abelianSheafToGrpSheaf (smallEtaleTopology S)).obj (GmEtale S) :=
  -- The target restricts `Gm S` from the fpqc site, while this isomorphism restricts it from the
  -- étale site. Unfolding both pushforwards gives the same presheaf on `S.Etale`, and the two
  -- sheaf conditions agree by proof irrelevance, so the targets are definitionally equal.
  ((abelianSheafToGrpSheafPushforwardIso (smallEtaleTopology S) (etaleTopology.over S)
    (Etale.forget S)).app bigEtaleGm(S)).symm

/-- The comparison sends a unit on the big étale site to the same unit on the small étale
site. -/
@[simp↓]
lemma restrictSmallEtaleGmGrpIso_hom_app (U : S.Etaleᵒᵖ)
    (r : Γ(((Etale.forget S).obj U.unop).left, ⊤)ˣ) :
    (restrictSmallEtaleGmGrpIso S).hom.hom.app U
        (GmGrpObjEquiv
          (hJ := etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)
          ((Etale.forget S).obj U.unop) r) =
      abelianSheafToGrpSheafObjEquiv (GmEtale S) U (.ofAdd (.ofMul r)) := by
  rw [GmGrpObjEquiv_apply, restrictSmallEtaleGmGrpIso, Iso.symm_hom, Iso.app_inv]
  -- The cited formula ends in the restriction of `Gm S` from the étale site, and the goal in
  -- `GmEtale S`, its restriction from the fpqc site. As in the definition, unfolding both
  -- pushforwards gives the same sheaf, so the two section equivalences are definitionally equal.
  exact abelianSheafToGrpSheafPushforwardIso_inv_app_hom_app (smallEtaleTopology S)
    (etaleTopology.over S) (Etale.forget S) bigEtaleGm(S) U (.ofAdd (.ofMul r))

/-- The inverse comparison sends a unit on the small étale site to the same unit on the big
étale site. -/
@[simp↓]
lemma restrictSmallEtaleGmGrpIso_inv_app (U : S.Etaleᵒᵖ)
    (r : Γ(((Etale.forget S).obj U.unop).left, ⊤)ˣ) :
    (restrictSmallEtaleGmGrpIso S).inv.hom.app U
        (abelianSheafToGrpSheafObjEquiv (GmEtale S) U (.ofAdd (.ofMul r))) =
      GmGrpObjEquiv
        (hJ := etaleTopology_le_proetaleTopology.trans proetaleTopology_le_fpqcTopology)
        ((Etale.forget S).obj U.unop) r := by
  rw [GmGrpObjEquiv_apply, restrictSmallEtaleGmGrpIso, Iso.symm_inv, Iso.app_hom]
  -- The cited formula starts from the restriction of `Gm S` from the étale site, which is
  -- `GmEtale S` by the same unfolding as in the forward formula.
  exact abelianSheafToGrpSheafPushforwardIso_hom_app_hom_app (smallEtaleTopology S)
    (etaleTopology.over S) (Etale.forget S) bigEtaleGm(S) U (.ofAdd (.ofMul r))

/-- The restriction map of `μ_n` along a morphism `f : U ⟶ V` of étale `S`-schemes is the map of
`n`-th roots of unity induced by `f`. -/
lemma muEtale_map_apply (n : ℕ) {U V : S.Etale} (f : U ⟶ V)
    (u : Additive (rootsOfUnity n Γ(V.left, ⊤))) :
    (muEtale S n).obj.map f.op u =
      Additive.ofMul (restrictRootsOfUnity f.left.appTop.hom n u.toMul) :=
  (rfl)

/-- The inclusion `μ_n ⟶ 𝔾_m` on the small étale site. -/
noncomputable abbrev muToGmEtale (n : ℕ) : muEtale S n ⟶ GmEtale S :=
  (restrictSmallEtale S).map (muToGm S n)

/-- The `n`-th power map `𝔾_m ⟶ 𝔾_m`, `t ↦ tⁿ`, on the small étale site. -/
noncomputable abbrev powHomEtale (n : ℕ) : GmEtale S ⟶ GmEtale S :=
  (restrictSmallEtale S).map (powHom S n)

/-- The inclusion `μ_n ⟶ 𝔾_m` on the small étale site regards an `n`-th root of unity as a
unit. -/
lemma muToGmEtale_app_apply (n : ℕ) (U : S.Etale) (u : Additive (rootsOfUnity n Γ(U.left, ⊤))) :
    (muToGmEtale S n).hom.app (op U) u = Additive.ofMul (u.toMul : Γ(U.left, ⊤)ˣ) :=
  muToGm_app_apply S n ((Etale.forget S).obj U) u

/-- The `n`-th power map of `𝔾_m` on the small étale site sends `t` to `tⁿ`. -/
lemma powHomEtale_app_apply (n : ℕ) (U : S.Etale) (t : Additive Γ(U.left, ⊤)ˣ) :
    (powHomEtale S n).hom.app (op U) t = Additive.ofMul (t.toMul ^ n) :=
  powHom_app_apply S n ((Etale.forget S).obj U) t

/-- On the small étale site, raising units to the `n`-th power is multiplication by `n`
in additive notation. -/
lemma powHomEtale_eq_nsmul_id (n : ℕ) : powHomEtale S n = n • 𝟙 (GmEtale S) := by
  rw [powHomEtale, powHom_eq_nsmul_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]

/-- The inclusion `μ_n ⟶ 𝔾_m` followed by the `n`-th power map is zero. -/
@[reassoc (attr := simp)]
lemma muToGmEtale_comp_powHomEtale (n : ℕ) : muToGmEtale S n ≫ powHomEtale S n = 0 := by
  rw [← Functor.map_comp, muToGm_comp_powHom, Functor.map_zero]

/-- **`μ_n` is the kernel of the `n`-th power map on the small étale site.** -/
noncomputable def isLimitMuEtaleKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (muToGmEtale S n) (muToGmEtale_comp_powHomEtale S n)) :=
  KernelFork.mapIsLimit _ (isLimitMuKernelFork S n) (restrictSmallEtale S)

end AlgebraicGeometry.Scheme
