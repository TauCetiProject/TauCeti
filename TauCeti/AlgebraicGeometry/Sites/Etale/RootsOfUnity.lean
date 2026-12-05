/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.CategoryTheory.Sites.LocallyBijective
import TauCeti.AlgebraicGeometry.Sites.Small
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# Local constancy of `μ_n` on the small étale site

Let `S` be a scheme and `n` a natural number invertible on `S`. This file shows that the étale
sheaf `AlgebraicGeometry.Scheme.muEtale S n` of `n`-th roots of unity,
`U ↦ {t ∈ Γ(U, 𝒪_U)ˣ | tⁿ = 1}`, is étale locally isomorphic to the constant sheaf `ℤ/n`.
This is the local constancy behind the finite Tate twists
`Λ(1) = Λ ⊗ μ_n`: by `CategoryTheory.Sheaf.IsLocallyConstantIn.composeAndSheafify`, the
sheafified change of coefficients of `μ_n` along a left adjoint functor (such as extension of
scalars) is again étale locally constant.

A root `ζ ∈ Γ(S, 𝒪_S)` of the cyclotomic polynomial `Φ_n` is a primitive `n`-th root of unity in
every residue field of `S`, and gives a coordinate on `μ_n`: the map `k ↦ ζ ^ k` from the constant
sheaf `ℤ/n` to `μ_n` is an isomorphism (`AlgebraicGeometry.Scheme.constantSheafIsoMuEtale`). The
map is locally injective, because distinct powers `ζ ^ i ≠ ζ ^ j`, `0 ≤ i, j < n`, differ at every
point. It is locally surjective, because in the local ring at a point every `n`-th root of unity is
a power of `ζ` (`IsPrimitiveRoot.eq_pow_of_pow_eq_one_of_isLocalRing`), and an equality of germs
holds on an open neighbourhood.

Étale locally such a root always exists. Over an affine open `Spec R` of `S`, the algebra
`R[X]/(Φ_n)` is free of rank `φ(n)` and étale (`Polynomial.etale_adjoinRoot_cyclotomic`), so its
spectrum is an étale cover of `Spec R` on which the class of `X` is a root of `Φ_n`
(`CommRingCat.exists_etale_surjective_specMap_isRoot_cyclotomic`). As `μ_n` commutes with étale
base change (`AlgebraicGeometry.Scheme.smallEtalePullbackMuEtaleIso`), it becomes constant on this
cover (`AlgebraicGeometry.Scheme.isLocallyConstantIn_muEtale`).

The invertibility of `n` cannot be dropped: over `𝔽_p` the sheaf `μ_p` has only the trivial
global section `1`, while the constant sheaf `ℤ/p` has `p` of them.

## Main declarations

* `CommRingCat.exists_etale_surjective_specMap_isRoot_cyclotomic`: if `n` is invertible in `R`,
  some étale surjective `Spec B ⟶ Spec R` carries a root of `Φ_n` in `B`.
* `AlgebraicGeometry.Scheme.smallEtalePullbackMuEtaleIso`: for an étale `j : X ⟶ S`, the inverse
  image of `μ_n` along `j` is `μ_n` on `X`; its components are those of
  `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackIsoMapPushforward`
  (`AlgebraicGeometry.Scheme.smallEtalePullbackMuEtaleIso_hom_app`).
* `AlgebraicGeometry.Scheme.constantSheafIsoMuEtale`: a root of `Φ_n` in `Γ(S, 𝒪_S)`, with `n`
  invertible on `S`, identifies the constant sheaf `ℤ/n` with `μ_n`.
* `AlgebraicGeometry.Scheme.isLocallyConstantIn_muEtale`: `μ_n` is étale locally isomorphic to
  the constant sheaf `ℤ/n` when `n` is invertible on `S`.

## References

* The Stacks Project, Section 59.28 (03PK), for `μ_n` on the étale site, and Section 59.64 for
  locally constant sheaves.
-/

public section

open CategoryTheory Limits Opposite Polynomial

universe u

namespace CommRingCat

open AlgebraicGeometry

/-- **Adjoining a primitive root of unity.** If `n` is invertible in `R`, there is an étale
surjective `Spec B ⟶ Spec R` with a root of the cyclotomic polynomial `Φ_n` in `B` (for nontrivial
`R`, `B = R[X]/(Φ_n)` works). -/
theorem exists_etale_surjective_specMap_isRoot_cyclotomic (R : CommRingCat.{u}) {n : ℕ}
    (hn : IsUnit (n : R)) :
    ∃ (B : CommRingCat.{u}) (f : R ⟶ B), Etale (Spec.map f) ∧ Surjective (Spec.map f) ∧
      ∃ z : B, (cyclotomic n B).IsRoot z := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨R, 𝟙 R, by rw [Spec.map_id]; infer_instance, by rw [Spec.map_id]; infer_instance,
      0, Subsingleton.elim _ _⟩
  have : NeZero n := .of_neZero_natCast R (h := ⟨hn.ne_zero⟩)
  let f : R ⟶ CommRingCat.of (AdjoinRoot (cyclotomic n R)) := CommRingCat.ofHom (algebraMap _ _)
  have := etale_adjoinRoot_cyclotomic hn
  -- `R[X]/(Φ_n)` is free of rank `φ(n) > 0`, hence faithfully flat.
  have : Nontrivial (AdjoinRoot (cyclotomic n R)) := Module.nontrivial_of_finrank_pos (R := R) <| by
    rw [finrank_adjoinRoot_cyclotomic]
    exact Nat.totient_pos.2 (NeZero.pos n)
  refine ⟨_, f, (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance), ((flat_and_surjective_SpecMap_iff f).2
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)).2, AdjoinRoot.root _, ?_⟩
  simpa [map_cyclotomic] using AdjoinRoot.isRoot_root (cyclotomic n R)

end CommRingCat

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u}) (n : ℕ)

/-- **Étale base change of `μ_n`.** For an étale morphism `j : X ⟶ S`, the inverse image of
the sheaf `μ_n` of `S` along `j` is the sheaf `μ_n` of `X`. -/
noncomputable def smallEtalePullbackMuEtaleIso {X : Scheme.{u}} (j : X ⟶ S) [Etale j] :
    (j.smallEtalePullback AddCommGrpCat.{u}).obj (muEtale S n) ≅ muEtale X n :=
  -- For étale `j`, the inverse image is precomposition with `W ↦ W ⟶ X ⟶ S`, which does not
  -- change the scheme `W`, so the sections of both sheaves over `W` are the roots of unity of
  -- `Γ(W, 𝒪_W)`.
  (j.smallEtalePullbackIsoMapPushforward _).app _ ≪≫
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl)

/-- Over an étale `X`-scheme `W`, the base change isomorphism of `μ_n` is the comparison
`Hom.smallEtalePullbackIsoMapPushforward` between the inverse image along `j` and precomposition
with `W ↦ W ⟶ X ⟶ S`. -/
@[simp]
lemma smallEtalePullbackMuEtaleIso_hom_app {X : Scheme.{u}} (j : X ⟶ S) [Etale j]
    (W : X.Etaleᵒᵖ) :
    (smallEtalePullbackMuEtaleIso S n j).hom.hom.app W =
      ((j.smallEtalePullbackIsoMapPushforward _).hom.app (muEtale S n)).hom.app W :=
  -- By definition, the left side is the right side followed by the component at `W` of
  -- `NatIso.ofComponents (fun _ ↦ Iso.refl _)`, an identity.
  Category.comp_id _

variable {S n}

/-- Restricting the image of a global root of unity along a morphism of étale `S`-schemes gives
its image on the source. -/
private lemma restrictRootsOfUnity_appTop_comp {U V : S.Etale} (f : V ⟶ U)
    (ζ : rootsOfUnity n Γ(S, ⊤)) :
    restrictRootsOfUnity f.left.appTop.hom n (restrictRootsOfUnity U.hom.appTop.hom n ζ) =
      restrictRootsOfUnity V.hom.appTop.hom n ζ := by
  refine Subtype.ext (Units.ext ?_)
  simp only [restrictRootsOfUnity_coe_apply]
  rw [← CommRingCat.comp_apply, ← Hom.comp_appTop, MorphismProperty.Over.w f]

/-- Over an étale `U ⟶ S`, the homomorphism `ℤ/n → Γ(U, μ_n)` sending `k` to the image of
`ζ ^ k`. -/
private noncomputable def zmodToMuEtaleApp (ζ : rootsOfUnity n Γ(S, ⊤)) (U : S.Etale) :
    ULift.{u} (ZMod n) →+ Additive (rootsOfUnity n Γ(U.left, ⊤)) :=
  (MonoidHom.toAdditiveRight
    (TauCeti.zmodLift (restrictRootsOfUnity U.hom.appTop.hom n ζ) (Subtype.ext (by simp))
      fun _ ↦ Group.isUnit _)).comp AddEquiv.ulift.toAddMonoidHom

/-- `zmodToMuEtaleApp ζ U` sends the class of `k : ℤ` to `ζ ^ k`. -/
private lemma zmodToMuEtaleApp_intCast (ζ : rootsOfUnity n Γ(S, ⊤)) (U : S.Etale) (k : ℤ) :
    zmodToMuEtaleApp ζ U (ULift.up (k : ZMod n)) =
      Additive.ofMul (restrictRootsOfUnity U.hom.appTop.hom n ζ ^ k) :=
  -- By definition, `zmodToMuEtaleApp ζ U` evaluates `zmodLift` at `ofAdd k`.
  congrArg Additive.ofMul
    (TauCeti.zmodLift_ofAdd_intCast (G := rootsOfUnity n Γ(U.left, ⊤)) _ _ _ k)

/-- The map from the constant presheaf `ℤ/n` to `μ_n` sending `k` to `ζ ^ k`. -/
private noncomputable def constToMuEtale (ζ : rootsOfUnity n Γ(S, ⊤)) :
    (Functor.const S.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} (ZMod n))) ⟶ (muEtale S n).obj where
  app U := AddCommGrpCat.ofHom (zmodToMuEtaleApp ζ U.unop)
  naturality U V f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun k ↦ by
    obtain ⟨m, hm⟩ := ZMod.intCast_surjective k.down
    obtain rfl : ULift.up (m : ZMod n) = k := ULift.ext hm
    -- Both sides are, by definition, values of `zmodToMuEtaleApp`.
    refine (zmodToMuEtaleApp_intCast ζ V.unop m).trans <| .trans (congrArg Additive.ofMul ?_)
      ((muEtale_map_apply S n f.unop _).symm.trans
        (congrArg ((muEtale S n).obj.map f) (zmodToMuEtaleApp_intCast ζ U.unop m).symm))
    -- `toMul (ofMul x)` is `x` by definition.
    exact (congrArg (· ^ m) (restrictRootsOfUnity_appTop_comp f.unop ζ).symm).trans
      (map_zpow (restrictRootsOfUnity _ n) _ m).symm

/-- `constToMuEtale ζ` sends the class of `k : ℤ` over `U` to `ζ ^ k`. -/
private lemma constToMuEtale_app_intCast (ζ : rootsOfUnity n Γ(S, ⊤)) (U : S.Etaleᵒᵖ) (k : ℤ) :
    (constToMuEtale ζ).app U (ULift.up (k : ZMod n)) =
      Additive.ofMul (restrictRootsOfUnity U.unop.hom.appTop.hom n ζ ^ k) :=
  zmodToMuEtaleApp_intCast ζ U.unop k

/-- `constToMuEtale ζ` sends the class of `k : ℕ` over `U` to `ζ ^ k`. -/
private lemma constToMuEtale_app_natCast (ζ : rootsOfUnity n Γ(S, ⊤)) (U : S.Etaleᵒᵖ) (k : ℕ) :
    (constToMuEtale ζ).app U (ULift.up (k : ZMod n)) =
      Additive.ofMul (restrictRootsOfUnity U.unop.hom.appTop.hom n ζ ^ k) := by
  simpa using constToMuEtale_app_intCast ζ U k

/-- On a scheme on which `n` is invertible, an `n`-th root of unity agrees near every point with
a power of a given root `z` of `Φ_n`. -/
private lemma exists_opens_appTop_eq_pow {X : Scheme.{u}} (hn : IsUnit (n : Γ(X, ⊤)))
    {z t : Γ(X, ⊤)} (hz : (cyclotomic n Γ(X, ⊤)).IsRoot z) (ht : t ^ n = 1) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ i : ℕ, V.ι.appTop t = V.ι.appTop z ^ i := by
  let g := (X.presheaf.germ ⊤ x (by simp)).hom
  have hn' : IsUnit (n : X.presheaf.stalk x) := by
    simpa only [map_natCast] using hn.map g
  obtain ⟨i, -, h⟩ := IsPrimitiveRoot.eq_pow_of_pow_eq_one_of_isLocalRing hn'
    (isPrimitiveRoot_of_isRoot_cyclotomic hn' (hz.map_cyclotomic g)) (u := g t)
    (by rw [← map_pow, ht, map_one])
  obtain ⟨W, hx, j, k, hW⟩ := X.presheaf.germ_eq x (by simp) (by simp) t (z ^ i)
    (by rw [map_pow]; exact h.symm)
  obtain rfl : j = k := Subsingleton.elim _ _
  let V : X.Opens := W
  refine ⟨V, hx, i, ?_⟩
  -- `V.ι.appTop` is restriction to `V.ι ''ᵁ ⊤ = V`, which factors through restriction along `j`.
  have key (a : Γ(X, ⊤)) :
      V.ι.appTop a = X.presheaf.map (homOfLE V.ι_image_top.le).op (X.presheaf.map j.op a) := by
    rw [Opens.ι_appTop, ← CommRingCat.comp_apply, ← Functor.map_comp]
    rfl
  rw [key, key, hW, map_pow, map_pow]
  -- The two sides differ only in how `W` is coerced to `X.Opens`.
  rfl

variable [IsInvertibleOn n S] {ζ : rootsOfUnity n Γ(S, ⊤)}

/-- Over an étale `S`-scheme with a point, distinct elements of `ℤ/n` give distinct powers of
`ζ`: `constToMuEtale ζ` is injective there. -/
private lemma constToMuEtale_app_injective
    (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot (ζ : Γ(S, ⊤)ˣ)) {U : S.Etaleᵒᵖ} (x : U.unop.left) :
    Function.Injective ((constToMuEtale ζ).app U) := by
  intro a b h
  let g := (U.unop.left.presheaf.germ ⊤ x (by simp)).hom.comp U.unop.hom.appTop.hom
  have : IsInvertibleOn n U.unop.left := .of_hom (X := S) U.unop.hom
  have hn := IsInvertibleOn.isUnit_stalk (n := n) x
  have : NeZero n := .of_neZero_natCast _ (h := ⟨hn.ne_zero⟩)
  have hp := isPrimitiveRoot_of_isRoot_cyclotomic hn (hζ.map_cyclotomic g)
  have h' : Additive.ofMul (restrictRootsOfUnity U.unop.hom.appTop.hom n ζ ^ a.down.val) =
      Additive.ofMul (restrictRootsOfUnity U.unop.hom.appTop.hom n ζ ^ b.down.val) := by
    rw [← constToMuEtale_app_natCast, ← constToMuEtale_app_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
    exact h
  have h'' := congrArg (fun w ↦ (U.unop.left.presheaf.germ ⊤ x (by simp)).hom
    (((w.toMul : rootsOfUnity n Γ(U.unop.left, ⊤)) : Γ(U.unop.left, ⊤)ˣ) :
      Γ(U.unop.left, ⊤))) h'
  simp only [toMul_ofMul, Subgroup.coe_pow, Units.val_pow_eq_pow_val,
    restrictRootsOfUnity_coe_apply, map_pow] at h''
  exact ULift.ext (ZMod.val_injective n (hp.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h''))

/-- Distinct elements of `ℤ/n` give powers of `ζ` that differ over every nonempty étale
`S`-scheme, so `constToMuEtale ζ` is locally injective. -/
private lemma isLocallyInjective_constToMuEtale
    (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot (ζ : Γ(S, ⊤)ˣ)) :
    Presheaf.IsLocallyInjective (smallEtaleTopology S) (constToMuEtale ζ) where
  equalizerSieve_mem {U} a b h := by
    by_cases hab : a = b
    · subst hab
      simp
    · have : IsEmpty U.unop.left := ⟨fun x ↦ hab (constToMuEtale_app_injective hζ x h)⟩
      exact (smallEtaleTopology S).superset_covering bot_le (bot_mem_smallGrothendieckTopology _)

/-- Every `n`-th root of unity is locally a power of `ζ`, so `constToMuEtale ζ` is locally
surjective. -/
private lemma isLocallySurjective_constToMuEtale
    (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot (ζ : Γ(S, ⊤)ˣ)) :
    Presheaf.IsLocallySurjective (smallEtaleTopology S) (constToMuEtale ζ) where
  imageSieve_mem {U} t := by
    let φ : Γ(S, ⊤) →+* Γ(U.left, ⊤) := U.hom.appTop.hom
    have : IsInvertibleOn n U.left := .of_hom (X := S) U.hom
    have hn := (isInvertibleOn_iff_isUnit n U.left).1 this
    let t' : rootsOfUnity n Γ(U.left, ⊤) := Additive.toMul t
    choose V hV i hc using fun x ↦ exists_opens_appTop_eq_pow hn
      (z := φ ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) (hζ.map_cyclotomic φ)
      (t := ((t' : Γ(U.left, ⊤)ˣ) : Γ(U.left, ⊤)))
      (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n _).1 t'.property, Units.val_one]) x
    let f (x : U.left) : Etale.mk ((V x).ι ≫ U.hom) ⟶ U := MorphismProperty.Over.homMk (V x).ι
    refine (smallEtaleTopology S).superset_covering ?_
      ((ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
    · rw [Sieve.ofArrows_le_iff]
      intro x
      refine ⟨ULift.up (i x : ZMod n), ?_⟩
      rw [constToMuEtale_app_natCast]
      refine (congrArg Additive.ofMul (Subtype.ext (Units.ext ?_))).trans
        (muEtale_map_apply S n (f x) t).symm
      simp only [Subgroup.coe_pow, Units.val_pow_eq_pow_val, restrictRootsOfUnity_coe_apply]
      exact (hc x).symm
    · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, ⟨x, hV x⟩, rfl⟩

variable (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot (ζ : Γ(S, ⊤)ˣ))

/-- The map from the constant sheaf `ℤ/n` to `μ_n` sending `k` to `ζ ^ k`. -/
private noncomputable def constantSheafToMuEtale (ζ : rootsOfUnity n Γ(S, ⊤)) :
    (constantSheaf (smallEtaleTopology S) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod n))) ⟶ muEtale S n :=
  ⟨sheafifyLift _ (constToMuEtale ζ) (muEtale S n).property⟩

include hζ in
private lemma isIso_constantSheafToMuEtale : IsIso (constantSheafToMuEtale ζ) :=
  -- On presheaves, the map precomposed with `toSheafify` is the locally bijective
  -- `constToMuEtale ζ`, so it is a weak equivalence by two-out-of-three.
  have := isLocallyInjective_constToMuEtale hζ
  have := isLocallySurjective_constToMuEtale hζ
  ((smallEtaleTopology S).W_sheafToPresheaf_map_iff_isIso _).1 <|
    (smallEtaleTopology S).W.of_precomp _ _ ((smallEtaleTopology S).W_toSheafify _) <| by
      rw [ObjectProperty.ι_map, constantSheafToMuEtale, toSheafify_sheafifyLift]
      exact (smallEtaleTopology S).W_of_isLocallyBijective (constToMuEtale ζ)

/-- **A primitive root of unity is a coordinate on `μ_n`.** If `n` is invertible on `S` and the
`n`-th root of unity `ζ ∈ Γ(S, 𝒪_S)` is a root of the cyclotomic polynomial `Φ_n`, that is a
primitive `n`-th root of unity in every residue field, then `k ↦ ζ ^ k` identifies the constant
sheaf `ℤ/n` with `μ_n` on the small étale site of `S`. -/
noncomputable def constantSheafIsoMuEtale :
    (constantSheaf (smallEtaleTopology S) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod n))) ≅ muEtale S n :=
  have := isIso_constantSheafToMuEtale hζ
  asIso (constantSheafToMuEtale ζ)

/-- The coordinate isomorphism sends the class of `k : ℤ` over an étale `U ⟶ S` to the image of
`ζ ^ k` in `Γ(U, μ_n)`. -/
@[simp]
lemma constantSheafIsoMuEtale_hom_app_toSheafify (U : S.Etale) (k : ℤ) :
    (dsimp% (constantSheafIsoMuEtale hζ).hom.hom.app (op U)
      ((toSheafify (smallEtaleTopology S) ((Functor.const _).obj
        (AddCommGrpCat.of (ULift.{u} (ZMod n))))).app (op U) (k : ULift.{u} (ZMod n)))) =
      Additive.ofMul (restrictRootsOfUnity U.hom.appTop.hom n ζ ^ k) :=
  congr($(toSheafify_sheafifyLift (smallEtaleTopology S) (constToMuEtale ζ)
    (muEtale S n).property).app (op U) (ULift.up (k : ZMod n))).trans
    (constToMuEtale_app_intCast ζ (op U) k)

variable (S n) in
/-- **`μ_n` is étale locally constant.** If `n` is invertible on `S`, the sheaf `μ_n` on the
small étale site of `S` is étale locally isomorphic to the constant sheaf `ℤ/n`. -/
theorem isLocallyConstantIn_muEtale :
    (muEtale S n).IsLocallyConstantIn (smallEtaleTopology S)
      (.singleton (AddCommGrpCat.of (ULift.{u} (ZMod n)))) := by
  rcases eq_zero_or_neZero n with rfl | _
  · -- `0` is invertible only on the empty scheme, whose étale `S`-schemes are covered by the
    -- empty sieve.
    have hS : IsEmpty S := (isInvertibleOn_zero_iff S).1 ‹_›
    refine (Sheaf.isLocallyConstantIn_iff _ _).2 fun U ↦
      (smallEtaleTopology S).superset_covering bot_le ?_
    have : IsEmpty U.left := ⟨fun x ↦ hS.false (U.hom x)⟩
    exact bot_mem_smallGrothendieckTopology _
  let 𝒱 := S.affineOpenCover
  have hn (i : 𝒱.I₀) : IsUnit (n : 𝒱.X i) := by
    have := IsInvertibleOn.of_hom (n := n) (𝒱.f i)
    exact (isInvertibleOn_Spec_iff n _).1 this
  choose B f het hsur z hz using fun i ↦
    (𝒱.X i).exists_etale_surjective_specMap_isRoot_cyclotomic (hn i)
  have (i : 𝒱.I₀) : Etale (Spec.map (f i)) := het i
  refine Sheaf.IsLocallyConstantIn.of_etaleCover_constantSheaf (fun i ↦ Spec.map (f i) ≫ 𝒱.f i)
    (Set.eq_univ_of_forall fun x ↦ ?_) fun i ↦ ?_
  · obtain ⟨i, y, rfl⟩ := 𝒱.openCover.exists_eq x
    obtain ⟨w, rfl⟩ := (hsur i).surj y
    exact Set.mem_iUnion.2 ⟨i, w, rfl⟩
  · have : IsInvertibleOn n (Spec (B i)) := IsInvertibleOn.of_hom (n := n) (Spec.map (f i) ≫ 𝒱.f i)
    let z' : Γ(Spec (B i), ⊤) := (ΓSpecIso (B i)).inv (z i)
    have hz' : (cyclotomic n Γ(Spec (B i), ⊤)).IsRoot z' := (hz i).map_cyclotomic _
    have hpow : z' ^ n = 1 := ((isRoot_cyclotomic_iff_isUnit_pow_sub_one
      ((isInvertibleOn_iff_isUnit n _).1 this)).1 hz').1
    exact ⟨_, ObjectProperty.ofObj_apply _ (), ⟨smallEtalePullbackMuEtaleIso S n _ ≪≫
      (constantSheafIsoMuEtale (ζ := rootsOfUnity.mkOfPowEq z' hpow) (by simpa using hz')).symm⟩⟩

end AlgebraicGeometry.Scheme
