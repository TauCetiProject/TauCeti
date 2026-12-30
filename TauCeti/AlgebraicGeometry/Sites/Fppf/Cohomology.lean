/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.AlgebraicGeometry.Sites.Fppf.SheafLift
public import TauCeti.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Terminal
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.Pushforward
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Fppf cohomology on the big site

Let `S` be a scheme in `Type u`. Abelian sheaves on the big fppf site `Over S` take values in
`AddCommGrpCat.{u + 1}`, where sheafification exists; the sheaves `𝔾_a`, `𝔾_m`, `μ_n` and those of
quasi-coherent modules are lifted to these coefficients by
`AlgebraicGeometry.Scheme.fppfSheafLift`. For such a sheaf `F`, an `S`-scheme `T` and `n : ℕ`, this
file defines the fppf cohomology group

`Hⁿ_fppf(T, F) = Extⁿ(ℤ_T, F)`,

where `ℤ_T` is the free abelian fppf sheaf on `T`, and proves its basic properties:

* `H⁰_fppf(T, F) = F(T)`, naturally in `T` and `F`;
* a morphism `T ⟶ T'` induces a restriction map, a morphism of sheaves a map of coefficients, and a
  short exact sequence of sheaves a long exact sequence, natural in `T` and in the sequence;
* `Hⁿ_fppf(T, F)` is Mathlib's cohomology `CategoryTheory.Sheaf.H` of the restriction of `F` to the
  slice site over `T`; for `T = S` it is `Sheaf.H F n`;
* it does not depend on the base: for `g : S' ⟶ S` and an `S'`-scheme `T`, the cohomology of `T`
  with coefficients in the restriction of `F` to `S'` is that of `T`, regarded as an `S`-scheme,
  with coefficients in `F`.

## Main declarations

* `AlgebraicGeometry.Scheme.fppfCohomology F T n`: the group `Hⁿ_fppf(T, F)`;
* `AlgebraicGeometry.Scheme.fppfCohomology.zeroEquiv`: `H⁰_fppf(T, F) ≃+ F(T)`, with the special
  case `fppfCohomology.zeroEquivFppfSheafLift` of lifted fpqc sheaves;
* `AlgebraicGeometry.Scheme.fppfCohomology.unitsAddEquivZero`: `𝒪(T)ˣ ≃+ H⁰_fppf(T, 𝔾_m)`;
* `AlgebraicGeometry.Scheme.fppfCohomology.subsingleton_of_isEmpty`: the cohomology of the empty
  scheme vanishes;
* `AlgebraicGeometry.Scheme.fppfCohomology.restrict`: the restriction maps in `T`;
* `AlgebraicGeometry.Scheme.fppfCohomology.restrictAddEquiv` and `fppfCohomology.mapAddEquiv`: the
  isomorphisms induced by an isomorphism of `S`-schemes and by one of coefficient sheaves;
* `AlgebraicGeometry.Scheme.fppfCohomology.map` and `fppfCohomology.δ`: the maps of the long exact
  sequence, whose exactness is `fppfCohomology.exact_map_map`, `fppfCohomology.exact_map_δ` and
  `fppfCohomology.exact_δ_map`;
* `AlgebraicGeometry.Scheme.fppfCohomology.equivOverH` and `fppfCohomology.equivH`: the comparison
  with `CategoryTheory.Sheaf.H`;
* `AlgebraicGeometry.Scheme.fppfCohomology.baseEquiv`: independence of the base;
* `AlgebraicGeometry.Scheme.fppfCohomology.equivHOfIso`: the comparison of `Hⁿ_fppf(T, F)` with
  `CategoryTheory.Sheaf.H` on the big fppf site of `T`, with the special case
  `AlgebraicGeometry.Scheme.fppfCohomologyGmAddEquivH` of `𝔾_m`.
-/

public section

universe u

open CategoryTheory Limits Opposite Abelian TauCeti.CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {S : Scheme.{u}}

/-! ### Instances

The instances below are found by instance search. Recording them as theorems keeps their large
proof terms out of the declarations of this file, whose type checking they would dominate. -/

/-- Presheaves of abelian groups in the universe `u + 1` on the big fppf site can be sheafified. -/
instance hasSheafify_fppfTopology_over :
    HasSheafify (fppfTopology.over S) AddCommGrpCat.{u + 1} :=
  inferInstance

/-- Abelian sheaves in the universe `u + 1` on the big fppf site have `Ext` groups in that
universe. -/
instance hasExt_fppfTopology_over :
    HasExt.{u + 1} (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) :=
  inferInstance

/-- Presheaves of abelian groups in the universe `u + 1` on a slice of the big fppf site can be
sheafified. -/
instance hasSheafify_fppfTopology_over_over (T : Over S) :
    HasSheafify ((fppfTopology.over S).over T) AddCommGrpCat.{u + 1} :=
  inferInstance

/-- Abelian sheaves in the universe `u + 1` on a slice of the big fppf site have `Ext` groups in
that universe. -/
instance hasExt_fppfTopology_over_over (T : Over S) :
    HasExt.{u + 1} (Sheaf ((fppfTopology.over S).over T) AddCommGrpCat.{u + 1}) :=
  inferInstance

/-- The free abelian fppf sheaf on an empty `S`-scheme is zero. -/
lemma isZero_uliftFreeYonedaSheaf_of_isEmpty (T : Over S) [IsEmpty T.left] :
    IsZero ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).obj T) := by
  refine isZero_uliftFreeYonedaSheaf_of_bot_mem _ ?_
  rw [GrothendieckTopology.mem_over_iff, map_bot]
  exact bot_mem_grothendieckTopology T.left

/-- **Fppf cohomology** `Hⁿ_fppf(T, F)` of an `S`-scheme `T` with coefficients in an abelian sheaf
`F` on the big fppf site of `S`: the group `Extⁿ(ℤ_T, F)`, where `ℤ_T` is the free abelian fppf
sheaf on `T`. -/
abbrev fppfCohomology (F : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}) (T : Over S)
    (n : ℕ) : Type (u + 1) :=
  Ext.{u + 1} ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).obj T) F n

namespace fppfCohomology

noncomputable section

variable (F G : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})

/-! ### Degree zero -/

/-- **Degree-zero fppf cohomology** is the group of sections: `H⁰_fppf(T, F) = F(T)`. -/
def zeroEquiv (T : Over S) : fppfCohomology F T 0 ≃+ F.obj.obj (op T) :=
  extZeroUliftFreeYonedaSheafEquiv.{u + 1, u + 1} F T

/-- The degree-zero identification is that of `Ext` out of the free sheaf `ℤ_T`. -/
lemma zeroEquiv_apply (T : Over S) (x : fppfCohomology F T 0) :
    zeroEquiv F T x = extZeroUliftFreeYonedaSheafEquiv.{u + 1, u + 1} F T x :=
  (rfl)

/-- The degree-zero class of a section `s` of `F` over `T` is the `Ext` class of the morphism
`ℤ_T ⟶ F` corresponding to `s`. -/
lemma zeroEquiv_symm_apply (T : Over S) (s : F.obj.obj (op T)) :
    (zeroEquiv F T).symm s =
      Ext.mk₀ ((uliftFreeYonedaSheafSectionsEquiv (fppfTopology.over S) T F).symm s) :=
  extZeroUliftFreeYonedaSheafEquiv_symm_apply F T s

/-- For the lift of an fpqc sheaf `F` with values in `AddCommGrpCat.{u}`, such as `𝔾_a`, `𝔾_m` or
`μ_n`, degree-zero fppf cohomology is the universe lift of `F(T)`. -/
def zeroEquivFppfSheafLift (F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u}) (T : Over S) :
    fppfCohomology ((fppfSheafLift S).obj F) T 0 ≃+ ULift.{u + 1} (F.obj.obj (op T)) :=
  zeroEquiv ((fppfSheafLift S).obj F) T

/-- Units on `T` are the degree-zero fppf cohomology of `𝔾_m`: `𝒪(T)ˣ = H⁰_fppf(T, 𝔾_m)`. -/
def unitsAddEquivZero (T : Over S) :
    Additive Γ(T.left, ⊤)ˣ ≃+ fppfCohomology ((fppfSheafLift S).obj (Gm S)) T 0 :=
  (AddEquiv.ulift.symm.trans (fppfSheafLiftGmObjEquiv S T)).trans
    (zeroEquiv ((fppfSheafLift S).obj (Gm S)) T).symm

/-- The degree-zero class of a unit on `T` is that of the corresponding section of `𝔾_m`. -/
lemma unitsAddEquivZero_apply {T : Over S} (a : Additive Γ(T.left, ⊤)ˣ) :
    unitsAddEquivZero T a =
      (zeroEquiv ((fppfSheafLift S).obj (Gm S)) T).symm
        (fppfSheafLiftGmObjEquiv S T (ULift.up a)) :=
  (rfl)

/-- The fppf cohomology of the empty scheme vanishes in every degree, since the empty family covers
it. -/
instance subsingleton_of_isEmpty (T : Over S) [IsEmpty T.left] (n : ℕ) :
    Subsingleton (fppfCohomology F T n) :=
  TauCeti.subsingleton_ext_of_isZero_left (isZero_uliftFreeYonedaSheaf_of_isEmpty T) F n

/-! ### Restriction and change of coefficients -/

/-- The restriction map `Hⁿ_fppf(T', F) ⟶ Hⁿ_fppf(T, F)` along a morphism `f : T ⟶ T'` of
`S`-schemes. -/
def restrict {T T' : Over S} (f : T ⟶ T') (n : ℕ) : fppfCohomology F T' n →+ fppfCohomology F T n :=
  (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).map f)).precomp F
    (zero_add n)

variable {F G}

lemma restrict_apply {T T' : Over S} (f : T ⟶ T') {n : ℕ} (x : fppfCohomology F T' n) :
    restrict F f n x =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).map f)).comp x
        (zero_add n) :=
  (rfl)

/-- Restriction in fppf cohomology is precomposition with the map of free sheaves. -/
lemma restrict_eq_precomp {T T' : Over S} (f : T ⟶ T') (n : ℕ) :
    restrict F f n =
      (Ext.mk₀ ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).map f)).precomp F
        (zero_add n) :=
  (rfl)

@[simp]
lemma restrict_id {T : Over S} {n : ℕ} (x : fppfCohomology F T n) : restrict F (𝟙 T) n x = x := by
  rw [restrict_apply, CategoryTheory.Functor.map_id, Ext.mk₀_id_comp]

@[simp]
lemma restrict_comp {T T' T'' : Over S} (f : T ⟶ T') (g : T' ⟶ T'') {n : ℕ}
    (x : fppfCohomology F T'' n) : restrict F (f ≫ g) n x = restrict F f n (restrict F g n x) := by
  rw [restrict_apply, restrict_apply, restrict_apply, CategoryTheory.Functor.map_comp,
    Ext.mk₀_comp_mk₀_assoc]

variable (F) in
/-- Restriction along an isomorphism `e : T ≅ T'` of `S`-schemes, as an isomorphism
`Hⁿ_fppf(T', F) ≃ Hⁿ_fppf(T, F)`. -/
def restrictAddEquiv {T T' : Over S} (e : T ≅ T') (n : ℕ) :
    fppfCohomology F T' n ≃+ fppfCohomology F T n :=
  TauCeti.extAddEquivOfIso
    ((uliftFreeYonedaSheafFunctor.{u + 1} (fppfTopology.over S)).mapIso e.symm) (Iso.refl F) n

@[simp]
lemma restrictAddEquiv_apply {T T' : Over S} (e : T ≅ T') {n : ℕ} (x : fppfCohomology F T' n) :
    restrictAddEquiv F e n x = restrict F e.hom n x := by
  simp [restrictAddEquiv, restrict_apply]

@[simp]
lemma restrictAddEquiv_symm_apply {T T' : Over S} (e : T ≅ T') {n : ℕ}
    (x : fppfCohomology F T n) : (restrictAddEquiv F e n).symm x = restrict F e.inv n x := by
  rw [AddEquiv.symm_apply_eq, restrictAddEquiv_apply, ← restrict_comp, e.hom_inv_id, restrict_id]

/-- `zeroEquivFppfSheafLift` is `zeroEquiv` for the lifted sheaf. -/
lemma zeroEquivFppfSheafLift_apply {F : Sheaf (fpqcTopology.over S) AddCommGrpCat.{u}}
    {T : Over S} (x : fppfCohomology ((fppfSheafLift S).obj F) T 0) :
    zeroEquivFppfSheafLift F T x = zeroEquiv ((fppfSheafLift S).obj F) T x :=
  (rfl)

/-- Under `H⁰_fppf(T, F) = F(T)`, restriction of cohomology classes is restriction of sections. -/
@[simp]
lemma zeroEquiv_restrict {T T' : Over S} (f : T ⟶ T') (x : fppfCohomology F T' 0) :
    zeroEquiv F T (restrict F f 0 x) = F.obj.map f.op (zeroEquiv F T' x) :=
  extZeroUliftFreeYonedaSheafEquiv_naturality_left.{u + 1, u + 1} F f x

/-- The map `Hⁿ_fppf(T, F) ⟶ Hⁿ_fppf(T, G)` induced by a morphism `φ : F ⟶ G` of coefficient
sheaves. -/
def map (φ : F ⟶ G) (T : Over S) (n : ℕ) : fppfCohomology F T n →+ fppfCohomology G T n :=
  (Ext.mk₀ φ).postcomp _ (add_zero n)

lemma map_apply (φ : F ⟶ G) {T : Over S} {n : ℕ} (x : fppfCohomology F T n) :
    map φ T n x = x.comp (Ext.mk₀ φ) (add_zero n) :=
  (rfl)

@[simp]
lemma map_id {T : Over S} {n : ℕ} (x : fppfCohomology F T n) : map (𝟙 F) T n x = x := by
  rw [map_apply, Ext.comp_mk₀_id]

@[simp]
lemma map_comp {H : Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1}} (φ : F ⟶ G) (ψ : G ⟶ H)
    {T : Over S} {n : ℕ} (x : fppfCohomology F T n) :
    map (φ ≫ ψ) T n x = map ψ T n (map φ T n x) := by
  simp [map_apply]

/-- The isomorphism `Hⁿ_fppf(T, F) ≃ Hⁿ_fppf(T, G)` induced by an isomorphism `e : F ≅ G` of
coefficient sheaves. -/
def mapAddEquiv (e : F ≅ G) (T : Over S) (n : ℕ) :
    fppfCohomology F T n ≃+ fppfCohomology G T n :=
  TauCeti.extAddEquivOfIso (Iso.refl _) e n

@[simp]
lemma mapAddEquiv_apply (e : F ≅ G) {T : Over S} {n : ℕ} (x : fppfCohomology F T n) :
    mapAddEquiv e T n x = map e.hom T n x := by
  simp [mapAddEquiv, map_apply]

@[simp]
lemma mapAddEquiv_symm_apply (e : F ≅ G) {T : Over S} {n : ℕ} (x : fppfCohomology G T n) :
    (mapAddEquiv e T n).symm x = map e.inv T n x := by
  rw [AddEquiv.symm_apply_eq, mapAddEquiv_apply, ← map_comp, e.inv_hom_id, map_id]

/-- Under `H⁰_fppf(T, F) = F(T)`, the map induced by `φ : F ⟶ G` is `φ` on sections over `T`. -/
@[simp]
lemma zeroEquiv_map (φ : F ⟶ G) {T : Over S} (x : fppfCohomology F T 0) :
    zeroEquiv G T (map φ T 0 x) = φ.hom.app (op T) (zeroEquiv F T x) :=
  extZeroUliftFreeYonedaSheafEquiv_naturality_right.{u + 1, u + 1} φ T x

/-- Restriction commutes with the maps induced by morphisms of coefficient sheaves. -/
lemma restrict_map (φ : F ⟶ G) {T T' : Over S} (f : T ⟶ T') {n : ℕ} (x : fppfCohomology F T' n) :
    restrict G f n (map φ T' n x) = map φ T n (restrict F f n x) := by
  rw [restrict_apply, map_apply, map_apply, restrict_apply,
    Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by lia)]

/-! ### The long exact sequence -/

section exact

variable {E : ShortComplex (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})}
  (hE : E.ShortExact)

/-- The connecting map `Hⁿ_fppf(T, E.X₃) ⟶ Hⁿ⁺¹_fppf(T, E.X₁)` of a short exact sequence `E` of
abelian fppf sheaves. -/
def δ (T : Over S) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁) :
    fppfCohomology E.X₃ T n₀ →+ fppfCohomology E.X₁ T n₁ :=
  hE.extClass.postcomp _ h

lemma δ_apply {T : Over S} {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁) (x : fppfCohomology E.X₃ T n₀) :
    δ hE T h x = x.comp hE.extClass h :=
  (rfl)

/-- The connecting maps commute with restriction. -/
lemma restrict_δ {T T' : Over S} (f : T ⟶ T') {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : fppfCohomology E.X₃ T' n₀) :
    restrict E.X₁ f n₁ (δ hE T' h x) = δ hE T h (restrict E.X₃ f n₀ x) := by
  rw [restrict_apply, δ_apply, δ_apply, restrict_apply,
    Ext.comp_assoc _ _ _ (zero_add n₀) h (by lia)]

/-- The connecting maps are natural in the short exact sequence. -/
lemma δ_map {E' : ShortComplex (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})}
    (hE' : E'.ShortExact) (φ : E ⟶ E') {T : Over S} {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : fppfCohomology E.X₃ T n₀) :
    δ hE' T h (map φ.τ₃ T n₀ x) = map φ.τ₁ T n₁ (δ hE T h x) := by
  rw [δ_apply, map_apply, map_apply, δ_apply, Ext.comp_assoc _ _ _ (add_zero n₀) (zero_add 1)
    (by lia), ← hE.extClass_naturality hE' φ, ← Ext.comp_assoc _ _ _ h (add_zero 1) (by lia)]

include hE

/-- The long exact sequence of fppf cohomology is exact at `Hⁿ_fppf(T, E.X₂)`. -/
theorem exact_map_map (T : Over S) (n : ℕ) :
    Function.Exact (map E.f T n) (map E.g T n) :=
  TauCeti.exact_postcomp hE _ n

/-- The long exact sequence of fppf cohomology is exact at `Hⁿ_fppf(T, E.X₃)`. -/
theorem exact_map_δ (T : Over S) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁) :
    Function.Exact (map E.g T n₀) (δ hE T h) :=
  TauCeti.exact_postcomp₃ hE _ n₀ n₁ h

/-- The long exact sequence of fppf cohomology is exact at `Hⁿ⁺¹_fppf(T, E.X₁)`. -/
theorem exact_δ_map (T : Over S) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁) :
    Function.Exact (δ hE T h) (map E.f T n₁) :=
  TauCeti.exact_postcomp₁ hE _ n₀ n₁ h

/-- The long exact sequence of fppf cohomology starts with an injection
`H⁰_fppf(T, E.X₁) ⟶ H⁰_fppf(T, E.X₂)`. -/
theorem map_injective (T : Over S) : Function.Injective (map E.f T 0) := by
  have := hE.mono_f
  exact Ext.postcomp_mk₀_injective_of_mono _ E.f

end exact

/-! ### Comparison with the cohomology of sites -/

section H

variable (F)

/-- **Fppf cohomology on the slice site.** The group `Hⁿ_fppf(T, F)` is Mathlib's cohomology of
the restriction of `F` to the slice site over `T`. -/
def equivOverH (T : Over S) (n : ℕ) : fppfCohomology F T n ≃+ Sheaf.H.{u + 1} (F.over T) n :=
  (AddEquiv.ofBijective
    ((Over.forget T).extUliftFreeYonedaSheafPushforward.{u + 1, u + 1, u + 1}
      ((fppfTopology.over S).over T) (fppfTopology.over S) F (Over.mk (𝟙 T)) n)
    (extUliftFreeYonedaSheafPushforward_bijective_overForget _ T F (Over.mk (𝟙 T)) n)).trans
  (Over.mkIdTerminal.extUliftFreeYonedaSheafEquivH.{u + 1, u + 1} (F.over T) n)

/-- For `T = S`, the group `Hⁿ_fppf(S, F)` is Mathlib's cohomology of the big fppf site of `S`. -/
def equivH (n : ℕ) : fppfCohomology F (Over.mk (𝟙 S)) n ≃+ Sheaf.H.{u + 1} F n :=
  Over.mkIdTerminal.extUliftFreeYonedaSheafEquivH.{u + 1, u + 1} F n

variable {F}

/-- The comparison with the cohomology of the slice site over `T` restricts a class to the slice
site and identifies the cohomology of its terminal object with that of the site. -/
lemma equivOverH_apply {T : Over S} {n : ℕ} (x : fppfCohomology F T n) :
    equivOverH F T n x =
      Over.mkIdTerminal.extUliftFreeYonedaSheafEquivH.{u + 1, u + 1} (F.over T) n
        ((Over.forget T).extUliftFreeYonedaSheafPushforward.{u + 1, u + 1, u + 1}
          ((fppfTopology.over S).over T) (fppfTopology.over S) F (Over.mk (𝟙 T)) n x) :=
  (rfl)

/-- The comparison with the cohomology of the slice site over `T` commutes with composition with
`Ext` classes of coefficient sheaves, which are restricted to the slice site. -/
lemma equivOverH_comp {T : Over S} {n p m : ℕ} (x : fppfCohomology F T n)
    (β : Ext.{u + 1} F G p) (h : n + p = m) :
    equivOverH G T m (x.comp β h) =
      Ext.comp (equivOverH F T n x)
        (β.mapExactFunctor ((fppfTopology.over S).overPullback AddCommGrpCat.{u + 1} T)) h := by
  rw [equivOverH_apply, equivOverH_apply]
  exact (congrArg _ ((Over.forget T).extUliftFreeYonedaSheafPushforward_comp.{u + 1, u + 1, u + 1}
    ((fppfTopology.over S).over T) (fppfTopology.over S) (V := Over.mk (𝟙 T)) x β h)).trans
    (Over.mkIdTerminal.extUliftFreeYonedaSheafEquivH_comp.{u + 1, u + 1} _ _ h)

/-- In degree zero, the comparison with the cohomology of the slice site over `T` is the identity
of the sections of `F` over `T`. -/
@[simp]
lemma equiv₀_equivOverH {T : Over S} (x : fppfCohomology F T 0) :
    Sheaf.H.equiv₀ (F.over T) Over.mkIdTerminal (equivOverH F T 0 x) = zeroEquiv F T x := by
  rw [equivOverH_apply, IsTerminal.equiv₀_extUliftFreeYonedaSheafEquivH]
  exact (Over.forget T).extZeroUliftFreeYonedaSheafEquiv_extUliftFreeYonedaSheafPushforward.{u + 1,
    u + 1, u + 1} ((fppfTopology.over S).over T) (fppfTopology.over S) (V := Over.mk (𝟙 T)) x

/-- The comparison with the cohomology of the slice site over `T` is natural in the coefficient
sheaf. -/
lemma equivOverH_map (φ : F ⟶ G) {T : Over S} {n : ℕ} (x : fppfCohomology F T n) :
    equivOverH G T n (map φ T n x) =
      Sheaf.H.map (((fppfTopology.over S).overPullback _ T).map φ) n (equivOverH F T n x) := by
  rw [map_apply, equivOverH_comp, Ext.mapExactFunctor_mk₀, Sheaf.H.map_apply]

/-- The comparison with the cohomology of the slice site over `T` commutes with the connecting maps
of the long exact sequences. -/
lemma equivOverH_δ {E : ShortComplex (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})}
    (hE : E.ShortExact) {T : Over S} {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : fppfCohomology E.X₃ T n₀) :
    equivOverH E.X₁ T n₁ (δ hE T h x) =
      Sheaf.H.δ (hE.map_of_exact ((fppfTopology.over S).overPullback AddCommGrpCat.{u + 1} T))
        n₀ n₁ h (equivOverH E.X₃ T n₀ x) := by
  rw [δ_apply, equivOverH_comp, Ext.mapExactFunctor_extClass, Sheaf.H.δ_apply]

/-- In degree zero, the comparison with the cohomology of the big fppf site of `S` is the identity
of the global sections of `F`. -/
@[simp]
lemma equiv₀_equivH (x : fppfCohomology F (Over.mk (𝟙 S)) 0) :
    Sheaf.H.equiv₀ F Over.mkIdTerminal (equivH F 0 x) = zeroEquiv F (Over.mk (𝟙 S)) x :=
  Over.mkIdTerminal.equiv₀_extUliftFreeYonedaSheafEquivH.{u + 1, u + 1} x

/-- The comparison with the cohomology of the big fppf site of `S` is the comparison of the
cohomology of a terminal object with that of the site. -/
lemma equivH_apply {n : ℕ} (x : fppfCohomology F (Over.mk (𝟙 S)) n) :
    equivH F n x = Over.mkIdTerminal.extUliftFreeYonedaSheafEquivH.{u + 1, u + 1} F n x :=
  (rfl)

/-- The comparison with the cohomology of the big fppf site of `S` is natural in the coefficient
sheaf. -/
lemma equivH_map (φ : F ⟶ G) {n : ℕ} (x : fppfCohomology F (Over.mk (𝟙 S)) n) :
    equivH G n (map φ _ n x) = Sheaf.H.map φ n (equivH F n x) := by
  rw [map_apply, equivH_apply, equivH_apply, IsTerminal.extUliftFreeYonedaSheafEquivH_comp,
    Sheaf.H.map_apply]

/-- The comparison with the cohomology of the big fppf site of `S` commutes with the connecting
maps of the long exact sequences. -/
lemma equivH_δ {E : ShortComplex (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})}
    (hE : E.ShortExact) {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : fppfCohomology E.X₃ (Over.mk (𝟙 S)) n₀) :
    equivH E.X₁ n₁ (δ hE _ h x) = Sheaf.H.δ hE n₀ n₁ h (equivH E.X₃ n₀ x) := by
  rw [δ_apply, equivH_apply, equivH_apply, IsTerminal.extUliftFreeYonedaSheafEquivH_comp,
    Sheaf.H.δ_apply]

end H

/-! ### Independence of the base -/

section base

variable {S' : Scheme.{u}} (g : S' ⟶ S)

variable (F) in
/-- **Fppf cohomology does not depend on the base.** For a morphism `g : S' ⟶ S` and an
`S'`-scheme `T`, the cohomology of `T`, regarded as an `S`-scheme through `g`, with coefficients
in `F` is the cohomology of `T` with coefficients in the restriction of `F` to the big fppf site
of `S'`. -/
def baseEquiv (T : Over S') (n : ℕ) :
    fppfCohomology F ((Over.map g).obj T) n ≃+
      fppfCohomology ((fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g).obj F) T n :=
  AddEquiv.ofBijective
    ((Over.map g).extUliftFreeYonedaSheafPushforward.{u + 1, u + 1, u + 1} (fppfTopology.over S')
      (fppfTopology.over S) F T n)
    (extUliftFreeYonedaSheafPushforward_bijective_overMap _ g F T n)

/-- The change of base restricts a class along `Over.map g`. -/
lemma baseEquiv_apply {T : Over S'} {n : ℕ} (x : fppfCohomology F ((Over.map g).obj T) n) :
    baseEquiv F g T n x =
      (Over.map g).extUliftFreeYonedaSheafPushforward.{u + 1, u + 1, u + 1} (fppfTopology.over S')
        (fppfTopology.over S) F T n x :=
  (rfl)

/-- The change of base commutes with composition with `Ext` classes of coefficient sheaves, which
are restricted to the big fppf site of `S'`. -/
lemma baseEquiv_comp {T : Over S'} {n p m : ℕ}
    (x : fppfCohomology F ((Over.map g).obj T) n) (β : Ext.{u + 1} F G p) (h : n + p = m) :
    baseEquiv G g T m (x.comp β h) =
      (baseEquiv F g T n x).comp
        (β.mapExactFunctor (fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g)) h := by
  rw [baseEquiv_apply, baseEquiv_apply]
  exact (Over.map g).extUliftFreeYonedaSheafPushforward_comp.{u + 1, u + 1, u + 1}
    (fppfTopology.over S') (fppfTopology.over S) x β h

/-- In degree zero, the change of base is the identity of `F(T)`. -/
@[simp]
lemma zeroEquiv_baseEquiv {T : Over S'} (x : fppfCohomology F ((Over.map g).obj T) 0) :
    zeroEquiv ((fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g).obj F) T
        (baseEquiv F g T 0 x) = zeroEquiv F ((Over.map g).obj T) x := by
  rw [baseEquiv_apply]
  exact (Over.map g).extZeroUliftFreeYonedaSheafEquiv_extUliftFreeYonedaSheafPushforward.{u + 1,
    u + 1, u + 1} (fppfTopology.over S') (fppfTopology.over S) x

/-- The change of base commutes with restriction along morphisms of `S'`-schemes. -/
lemma baseEquiv_restrict {T T' : Over S'} (f : T ⟶ T') {n : ℕ}
    (x : fppfCohomology F ((Over.map g).obj T') n) :
    baseEquiv F g T n (restrict F ((Over.map g).map f) n x) =
      restrict _ f n (baseEquiv F g T' n x) := by
  rw [restrict_apply, restrict_apply, baseEquiv_apply, baseEquiv_apply]
  exact (Over.map g).extUliftFreeYonedaSheafPushforward_mk₀_map_comp.{u + 1, u + 1, u + 1}
    (fppfTopology.over S') (fppfTopology.over S) f x

/-- The change of base is natural in the coefficient sheaf. -/
lemma baseEquiv_map (φ : F ⟶ G) {T : Over S'} {n : ℕ}
    (x : fppfCohomology F ((Over.map g).obj T) n) :
    baseEquiv G g T n (map φ _ n x) =
      map ((fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g).map φ) T n
        (baseEquiv F g T n x) := by
  rw [map_apply, baseEquiv_comp, Ext.mapExactFunctor_mk₀, map_apply]

/-- The change of base commutes with the connecting maps of the long exact sequences. -/
lemma baseEquiv_δ {E : ShortComplex (Sheaf (fppfTopology.over S) AddCommGrpCat.{u + 1})}
    (hE : E.ShortExact) {T : Over S'} {n₀ n₁ : ℕ} (h : n₀ + 1 = n₁)
    (x : fppfCohomology E.X₃ ((Over.map g).obj T) n₀) :
    baseEquiv E.X₁ g T n₁ (δ hE _ h x) =
      δ (hE.map_of_exact (fppfTopology.overMapPullback AddCommGrpCat.{u + 1} g)) T h
        (baseEquiv E.X₃ g T n₀ x) := by
  rw [δ_apply, baseEquiv_comp, Ext.mapExactFunctor_extClass, δ_apply]

end base

/-- Let `T` be an `S`-scheme and `G` a sheaf on the big fppf site of `T` isomorphic to the
restriction of `F`. The group `Hⁿ_fppf(T, F)` is Mathlib's cohomology of `G`. -/
def equivHOfIso {T : Over S} {G : Sheaf (fppfTopology.over T.left) AddCommGrpCat.{u + 1}}
    (e : (fppfTopology.overMapPullback AddCommGrpCat.{u + 1} T.hom).obj F ≅ G) (n : ℕ) :
    fppfCohomology F T n ≃+ Sheaf.H.{u + 1} G n :=
  -- the terminal `T`-scheme, regarded as an `S`-scheme, is `T`
  let j : (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T := Over.isoMk (Iso.refl _)
  (restrictAddEquiv F j n).trans <|
    (baseEquiv F T.hom (Over.mk (𝟙 T.left)) n).trans <|
      (mapAddEquiv e _ n).trans <| equivH _ n

/-- The comparison restricts a class to the terminal `T`-scheme, changes the base to `T` and
applies the isomorphism of coefficients. -/
lemma equivHOfIso_apply {T : Over S} {G : Sheaf (fppfTopology.over T.left) AddCommGrpCat.{u + 1}}
    (e : (fppfTopology.overMapPullback AddCommGrpCat.{u + 1} T.hom).obj F ≅ G) {n : ℕ}
    (x : fppfCohomology F T n) :
    equivHOfIso e n x =
      equivH G n (map e.hom _ n (baseEquiv F T.hom (Over.mk (𝟙 T.left)) n
        (restrict F (Over.isoMk (Iso.refl _) :
          (Over.map T.hom).obj (Over.mk (𝟙 T.left)) ≅ T).hom n x))) := by
  simp only [equivHOfIso, AddEquiv.trans_apply, restrictAddEquiv_apply, mapAddEquiv_apply]

end

end fppfCohomology

/-- For an `S`-scheme `T`, the fppf cohomology of `T` with coefficients in the lift of `𝔾_m` of `S`
is the cohomology of the big fppf site of `T` with coefficients in the lift of `𝔾_m` of `T`. -/
noncomputable def fppfCohomologyGmAddEquivH (T : Over S) (n : ℕ) :
    fppfCohomology ((fppfSheafLift S).obj (Gm S)) T n ≃+
      Sheaf.H.{u + 1} ((fppfSheafLift T.left).obj (Gm T.left)) n :=
  fppfCohomology.equivHOfIso (fppfSheafLiftGmOverMapPullbackIso T.hom) n

/-- The comparison for `𝔾_m` is `fppfCohomology.equivHOfIso` for the restriction of `𝔾_m`. -/
lemma fppfCohomologyGmAddEquivH_apply {T : Over S} {n : ℕ}
    (x : fppfCohomology ((fppfSheafLift S).obj (Gm S)) T n) :
    fppfCohomologyGmAddEquivH T n x =
      fppfCohomology.equivHOfIso (fppfSheafLiftGmOverMapPullbackIso T.hom) n x :=
  (rfl)

end AlgebraicGeometry.Scheme
