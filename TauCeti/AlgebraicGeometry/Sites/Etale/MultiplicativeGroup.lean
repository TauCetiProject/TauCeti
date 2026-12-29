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
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence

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
* `AlgebraicGeometry.Scheme.muPowEtale`, `AlgebraicGeometry.Scheme.muInclEtale`: for
  `k ∣ m * n`, the map `μ_k ⟶ μ_n`, `ζ ↦ ζ ^ m`, and for `n ∣ k`, the inclusion `μ_n ⟶ μ_k`, on
  the small étale site, restricted from the big site, with their composition laws.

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

section Cohomology

universe w

variable [HasExt.{w} (Sheaf (smallEtaleTopology S) AddCommGrpCat.{u})]

/-- The `m`-th power map of `𝔾_m` acts on cohomology in every degree as multiplication by `m`. -/
@[simp]
lemma map_powHomEtale_apply (m q : ℕ) (x : (GmEtale S).H q) :
    Sheaf.H.map (powHomEtale S m) q x = m • x := by
  rw [powHomEtale_eq_nsmul_id, Sheaf.H.map_nsmul_apply, Sheaf.H.map_id_apply]

end Cohomology

/-- The inclusion `μ_n ⟶ 𝔾_m` followed by the `n`-th power map is zero. -/
@[reassoc (attr := simp)]
lemma muToGmEtale_comp_powHomEtale (n : ℕ) : muToGmEtale S n ≫ powHomEtale S n = 0 := by
  rw [← Functor.map_comp, muToGm_comp_powHom, Functor.map_zero]

/-- **`μ_n` is the kernel of the `n`-th power map on the small étale site.** -/
noncomputable def isLimitMuEtaleKernelFork (n : ℕ) :
    IsLimit (KernelFork.ofι (muToGmEtale S n) (muToGmEtale_comp_powHomEtale S n)) :=
  KernelFork.mapIsLimit _ (isLimitMuKernelFork S n) (restrictSmallEtale S)

/-- Power maps of `𝔾_m` on the small étale site compose by multiplying the exponents. -/
lemma powHomEtale_mul (m n : ℕ) :
    powHomEtale S (m * n) = powHomEtale S m ≫ powHomEtale S n := by
  rw [powHomEtale, powHom_mul, Functor.map_comp]

/-- On the small étale site, the `l`-th power map kills `μ_k` whenever `k ∣ l`. -/
@[reassoc]
lemma muToGmEtale_comp_powHomEtale_of_dvd {k l : ℕ} (h : k ∣ l) :
    muToGmEtale S k ≫ powHomEtale S l = 0 := by
  rw [← Functor.map_comp, muToGm_comp_powHom_of_dvd S h, Functor.map_zero]

section Transition

variable {k l n p : ℕ}

/-- Two maps into `μ_n` on the small étale site agree when they agree after the inclusion
`μ_n ⟶ 𝔾_m`. -/
lemma muEtale_hom_ext {F : Sheaf (smallEtaleTopology S) AddCommGrpCat.{u}} {f g : F ⟶ muEtale S n}
    (h : f ≫ muToGmEtale S n = g ≫ muToGmEtale S n) : f = g :=
  Fork.IsLimit.hom_ext (isLimitMuEtaleKernelFork S n) h

/-- For `k ∣ m * n`, the map `μ_k ⟶ μ_n`, `ζ ↦ ζ ^ m`, on the small étale site: the restriction
of the big-site map. -/
noncomputable abbrev muPowEtale (m : ℕ) (h : k ∣ m * n) : muEtale S k ⟶ muEtale S n :=
  (restrictSmallEtale S).map (muPow S m h)

/-- For `n ∣ k`, the inclusion `μ_n ⟶ μ_k` on the small étale site: the restriction of the
big-site inclusion. -/
noncomputable abbrev muInclEtale (h : n ∣ k) : muEtale S n ⟶ muEtale S k :=
  (restrictSmallEtale S).map (muIncl S h)

/-- The map `ζ ↦ ζ ^ m` followed by the inclusion of `μ_n` is `u ↦ u ^ m` on `μ_k ⊂ 𝔾_m`. -/
@[reassoc (attr := simp)]
lemma muPowEtale_comp_muToGmEtale (m : ℕ) (h : k ∣ m * n) :
    muPowEtale S m h ≫ muToGmEtale S n = muToGmEtale S k ≫ powHomEtale S m := by
  rw [← Functor.map_comp, muPow_comp_muToGm, Functor.map_comp]

/-- The inclusion `μ_n ⟶ μ_k` is compatible with the inclusions into `𝔾_m`. -/
@[reassoc (attr := simp)]
lemma muInclEtale_comp_muToGmEtale (h : n ∣ k) :
    muInclEtale S h ≫ muToGmEtale S k = muToGmEtale S n := by
  rw [← Functor.map_comp, muIncl_comp_muToGm]

/-- On sections over an étale `U ⟶ S`, the map `μ_k ⟶ μ_n` raises a root of unity to the
`m`-th power. -/
lemma coe_muPowEtale_app_apply (m : ℕ) (h : k ∣ m * n) (U : S.Etale)
    (ζ : Additive (rootsOfUnity k Γ(U.left, ⊤))) :
    ((Additive.toMul (α := rootsOfUnity n Γ(U.left, ⊤))
      ((muPowEtale S m h).hom.app (op U) ζ) : Γ(U.left, ⊤)ˣ)) = (ζ.toMul : Γ(U.left, ⊤)ˣ) ^ m :=
  coe_muPow_app_apply S m h ((Etale.forget S).obj U) ζ

/-- On sections over an étale `U ⟶ S`, the inclusion `μ_n ⟶ μ_k` regards an `n`-th root of unity
as a `k`-th root of unity. -/
lemma coe_muInclEtale_app_apply (h : n ∣ k) (U : S.Etale)
    (ζ : Additive (rootsOfUnity n Γ(U.left, ⊤))) :
    ((Additive.toMul (α := rootsOfUnity k Γ(U.left, ⊤))
      ((muInclEtale S h).hom.app (op U) ζ) : Γ(U.left, ⊤)ˣ)) = (ζ.toMul : Γ(U.left, ⊤)ˣ) :=
  coe_muIncl_app_apply S h ((Etale.forget S).obj U) ζ

/-- Power maps between roots of unity on the small étale site compose by multiplying the
exponents. -/
@[reassoc (attr := simp)]
lemma muPowEtale_comp_muPowEtale (m m' : ℕ) (h : k ∣ m * n) (h' : n ∣ m' * p) :
    muPowEtale S m h ≫ muPowEtale S m' h' = muPowEtale S (m * m')
      (h.trans ((mul_dvd_mul_left m h').trans (mul_assoc m m' p).symm.dvd)) := by
  rw [← Functor.map_comp, muPow_comp_muPow]

/-- Inclusions of roots of unity on the small étale site compose to the inclusion. -/
@[reassoc (attr := simp)]
lemma muInclEtale_comp_muInclEtale (h : n ∣ k) (h' : k ∣ l) :
    muInclEtale S h ≫ muInclEtale S h' = muInclEtale S (h.trans h') := by
  rw [← Functor.map_comp, muIncl_comp_muIncl]

/-- The inclusion of `μ_n` into itself on the small étale site is the identity. -/
@[simp]
lemma muInclEtale_self (h : n ∣ n) : muInclEtale S h = 𝟙 (muEtale S n) := by
  rw [muInclEtale, muIncl_self, CategoryTheory.Functor.map_id]

/-- The map `ζ ↦ ζ ^ 1` from `μ_k` to `μ_n` on the small étale site is the inclusion. -/
@[simp]
lemma muPowEtale_one (h : k ∣ 1 * n) :
    muPowEtale S 1 h = muInclEtale S (h.trans (one_mul n).dvd) := by
  rw [muPowEtale, muPow_one]

/-- The inclusion `μ_n ⟶ μ_k` followed by `ζ ↦ ζ ^ m` is `ζ ↦ ζ ^ m` on `μ_n`. -/
@[reassoc (attr := simp)]
lemma muInclEtale_comp_muPowEtale (m : ℕ) (h : n ∣ k) (h' : k ∣ m * p) :
    muInclEtale S h ≫ muPowEtale S m h' = muPowEtale S m (h.trans h') := by
  rw [← Functor.map_comp, muIncl_comp_muPow]

/-- The map `ζ ↦ ζ ^ m` followed by the inclusion `μ_n ⟶ μ_l` is `ζ ↦ ζ ^ m` into `μ_l`. -/
@[reassoc (attr := simp)]
lemma muPowEtale_comp_muInclEtale (m : ℕ) (h : k ∣ m * n) (h' : n ∣ l) :
    muPowEtale S m h ≫ muInclEtale S h' =
      muPowEtale S m (h.trans (mul_dvd_mul_left m h')) := by
  rw [← Functor.map_comp, muPow_comp_muIncl]

/-- On `μ_n` on the small étale site, the map `ζ ↦ ζ ^ m` is multiplication by `m` in additive
notation. In particular, for `k = m * n`, the inclusion `μ_n ⟶ μ_k` followed by `ζ ↦ ζ ^ m` is
multiplication by `m`. -/
lemma muPowEtale_eq_nsmul_id (m : ℕ) (h : n ∣ m * n) : muPowEtale S m h = m • 𝟙 (muEtale S n) := by
  rw [muPowEtale, muPow_eq_nsmul_id, Functor.map_nsmul, CategoryTheory.Functor.map_id]

end Transition

end AlgebraicGeometry.Scheme
