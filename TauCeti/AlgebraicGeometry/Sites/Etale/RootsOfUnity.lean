/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility
public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.MultiplicativeGroup
public import TauCeti.AlgebraicGeometry.Sites.Etale.LocallyConstant.Basic
public import TauCeti.AlgebraicGeometry.Sites.Etale.MultiplicativeGroup
public import TauCeti.RingTheory.RootsOfUnity.ZMod

import Mathlib.AlgebraicGeometry.Morphisms.Flat
import TauCeti.Algebra.AlgebraicGroup.RootsOfUnity.Primitive
import TauCeti.AlgebraicGeometry.Frobenius.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.AlgebraicGeometry.Sites.Small
import TauCeti.CategoryTheory.Sites.LocallyBijective
import TauCeti.CategoryTheory.Sites.Sieves.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Separable
import TauCeti.RingTheory.RootsOfUnity.LocalRing

/-!
# The sheaf `μ_n` is étale locally constant

Let `S` be a scheme on which `n` is invertible. This file shows that the sheaf `μ_n` of `n`-th
roots of unity on the small étale site of `S` is étale locally isomorphic to the constant sheaf
`ℤ/n`, so that it is a locally constant sheaf in the sense of SGA 4, Exposé IX. This is the input
for the Tate twists `Λ(1) = Λ ⊗ μ_n` of étale sheaves of modules over a ring `Λ` killed by `n`.

A global root `ζ` of the cyclotomic polynomial `Φ_n` trivializes `μ_n`: the map
`ℤ/n ⟶ μ_n`, `c ↦ ζ ^ c`, is an isomorphism of sheaves
(`AlgebraicGeometry.Scheme.constantSheafZModIsoMuEtale`). Since `n` is invertible, the image of
`ζ` in every residue field is a primitive `n`-th root of unity, so the map is injective on the
sections over every nonempty étale `S`-scheme. It is locally surjective: in a local ring in which
`n` is invertible, every `n`-th root of unity is a power of `ζ`
(`TauCeti.exists_pow_eq_of_isRoot_cyclotomic`), so every section of `μ_n` is a power of `ζ` on a
Zariski open neighbourhood of each point.

Such roots exist étale locally: when `n` is invertible in `R`, there is an étale surjection
`Spec B ⟶ Spec R` such that `Φ_n` has a root in `B` which is an `n`-th root of unity
(`CommRingCat.exists_etale_specMap_isRoot_cyclotomic`). Inverse image along an étale
morphism `j : X ⟶ Y` sends `μ_n` on `Y` to `μ_n` on `X`
(`AlgebraicGeometry.Scheme.Hom.smallEtalePullbackMuEtaleIso`), so `μ_n` is locally constant with
value `ℤ/n` (`AlgebraicGeometry.Scheme.isLocallyConstantIn_muEtale`).

## Main declarations

* `AlgebraicGeometry.Scheme.isZero_muEtale_prime_pow_of_natCast_eq_zero` and
  `AlgebraicGeometry.Scheme.subsingleton_H_muEtale_prime_pow_of_natCast_eq_zero` give vanishing of
  `μ_{p^j}` and its cohomology in every degree on a reduced scheme where the prime `p` vanishes.
  The cohomology result accepts any `HasExt` instance. For the default instance, import
  `Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt`.
* `CommRingCat.exists_etale_specMap_isRoot_cyclotomic`: when `n` is invertible in `R`, some étale
  surjection `Spec B ⟶ Spec R` has `Φ_n` acquiring a root in `B`.
* `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackMuEtaleIso`: `μ_n` is stable under inverse
  image along étale morphisms; by `AlgebraicGeometry.Scheme.Hom.smallEtalePullbackMuEtaleIso_hom`
  this isomorphism is the comparison map `j⁻¹ μ_n ⟶ μ_n` defined for every morphism.
* `AlgebraicGeometry.Scheme.zmodToMuEtale`: the map `ℤ/n ⟶ μ_n`, `c ↦ ζ ^ c`, attached to an
  `n`-th root of unity `ζ`.
* `AlgebraicGeometry.Scheme.constantSheafZModIsoMuEtale`: for a root `ζ` of `Φ_n`, this map is an
  isomorphism.
* `AlgebraicGeometry.Scheme.isLocallyConstantIn_muEtale`: `μ_n` is étale locally isomorphic to the
  constant sheaf `ℤ/n`.

## References

* [Stacks Project, Section 59.28 (03PK)](https://stacks.math.columbia.edu/tag/03PK), for `μ_n`
  on the étale site of a scheme on which `n` is invertible.
* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4*, Exposé IX, §2, for locally constant sheaves.
-/

public section

open CategoryTheory Limits Polynomial Opposite AlgebraicGeometry

universe u

namespace CommRingCat

open Scheme

/-- **The cyclotomic étale cover of an affine scheme.** If `n` is invertible in `R`, then there
is an étale surjection `Spec B ⟶ Spec R` such that the cyclotomic polynomial `Φ_n` has a root in
`B` which is an `n`-th root of unity. -/
theorem exists_etale_specMap_isRoot_cyclotomic (R : CommRingCat.{u}) {n : ℕ}
    (hn : IsUnit (n : R)) :
    ∃ (B : CommRingCat.{u}) (f : R ⟶ B), Etale (Spec.map f) ∧ Surjective (Spec.map f) ∧
      ∃ ζ : rootsOfUnity n B, (cyclotomic n B).IsRoot ((ζ : Bˣ) : B) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨R, 𝟙 R, by rw [Spec.map_id]; infer_instance, by rw [Spec.map_id]; infer_instance,
      1, IsRoot.def.mpr (Subsingleton.elim _ _)⟩
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  let q : R[X] := cyclotomic n R
  let B := CommRingCat.of (AdjoinRoot q)
  let f : R ⟶ B := CommRingCat.ofHom (algebraMap R B)
  -- `R[X]/(Φ_n)` is free of rank `φ(n) > 0`, hence faithfully flat over `R`.
  have : Nontrivial (AdjoinRoot q) := Module.nontrivial_of_finrank_pos (R := R) (by
    rw [finrank_adjoinRoot_cyclotomic]
    exact Nat.totient_pos.mpr (NeZero.pos n))
  have : Algebra.Etale R (AdjoinRoot q) := etale_adjoinRoot_cyclotomic hn
  have heta : Etale (Spec.map f) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  have hsurj : Surjective (Spec.map f) := ((flat_and_surjective_SpecMap_iff f).2
    (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)).2
  have hroot : (cyclotomic n B).IsRoot (AdjoinRoot.root q) := by
    rw [← map_cyclotomic n (AdjoinRoot.of q)]
    exact AdjoinRoot.isRoot_root _
  exact ⟨B, f, heta, hsurj, TauCeti.RootsOfUnityGroup.universalPrimitiveRoot R n,
    by rwa [TauCeti.RootsOfUnityGroup.coe_universalPrimitiveRoot]⟩

end CommRingCat

namespace AlgebraicGeometry.Scheme

section Vanishing

universe w

variable (X : Scheme.{u})

/-- On a reduced scheme where the prime `p` vanishes,
the small étale sheaf of `pʲ`-th roots of unity is zero. -/
theorem isZero_muEtale_prime_pow_of_natCast_eq_zero [IsReduced X] (p j : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) : Limits.IsZero (muEtale X (p ^ j)) := by
  apply Limits.IsZero.of_full_of_faithful_of_isZero (sheafToPresheaf _ _)
  refine Functor.isZero (muEtale X (p ^ j)).obj fun ⟨U⟩ ↦ ?_
  rw [muEtale_obj X (p ^ j) U]
  refine @AddCommGrpCat.isZero_of_subsingleton _ ?_
  rcases subsingleton_or_charP (X := U.left) (natCast_eq_zero_of_hom U.hom hp) ⊤ with h | h
  · infer_instance
  · have : IsReduced U.left := Scheme.Hom.isReduced_of_smooth (Y := X) U.hom
    have := TauCeti.subsingleton_rootsOfUnity_prime_pow (R := Γ(U.left, ⊤)) p j
    infer_instance

/-- On a reduced scheme where the prime `p` vanishes, small étale cohomology of `μ_{p^j}`
vanishes in every degree. -/
theorem subsingleton_H_muEtale_prime_pow_of_natCast_eq_zero [IsReduced X]
    [HasExt.{w} (Sheaf (smallEtaleTopology X) AddCommGrpCat.{u})] (p j : ℕ) [Fact p.Prime]
    (hp : (p : Γ(X, ⊤)) = 0) (q : ℕ) : Subsingleton ((muEtale X (p ^ j)).H q) :=
  Sheaf.subsingleton_H_of_isZero (isZero_muEtale_prime_pow_of_natCast_eq_zero X p j hp) q

end Vanishing

section Pullback

variable {X Y : Scheme.{u}}

/-- **`μ_n` is stable under étale inverse image.** For an étale morphism `j : X ⟶ Y`, the inverse
image of the sheaf `μ_n` on the small étale site of `Y` is the sheaf `μ_n` of `X`: both have the
`n`-th roots of unity of `Γ(W, 𝒪_W)` as sections over an étale `X`-scheme `W`. -/
noncomputable def Hom.smallEtalePullbackMuEtaleIso (j : X ⟶ Y) [Etale j] (n : ℕ) :
    (j.smallEtalePullback AddCommGrpCat.{u}).obj (muEtale Y n) ≅ muEtale X n :=
  (j.smallEtalePullbackIsoMapPushforward AddCommGrpCat.{u}).app (muEtale Y n) ≪≫
    (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl))

/-- On sections over an étale `X`-scheme `W`, the isomorphism
`Hom.smallEtalePullbackMuEtaleIso` is the component of the comparison
`Hom.smallEtalePullbackIsoMapPushforward` between inverse image and precomposition with the
étale map: the target is the group of `n`-th roots of unity of `Γ(W, 𝒪_W)` on both sides. -/
@[simp]
lemma Hom.smallEtalePullbackMuEtaleIso_hom_hom_app (j : X ⟶ Y) [Etale j] (n : ℕ) (W : X.Etale) :
    (j.smallEtalePullbackMuEtaleIso n).hom.hom.app (op W) =
      ((j.smallEtalePullbackIsoMapPushforward AddCommGrpCat.{u}).hom.app (muEtale Y n)).hom.app
        (op W) :=
  Category.comp_id _

/-- On sections over an étale `X`-scheme `W`, the inverse of
`Hom.smallEtalePullbackMuEtaleIso` is the component of the inverse of the comparison
`Hom.smallEtalePullbackIsoMapPushforward`. -/
@[simp]
lemma Hom.smallEtalePullbackMuEtaleIso_inv_hom_app (j : X ⟶ Y) [Etale j] (n : ℕ) (W : X.Etale) :
    (j.smallEtalePullbackMuEtaleIso n).inv.hom.app (op W) =
      ((j.smallEtalePullbackIsoMapPushforward AddCommGrpCat.{u}).inv.app (muEtale Y n)).hom.app
        (op W) :=
  Category.id_comp _

/-- For an étale morphism `j`, the isomorphism `Hom.smallEtalePullbackMuEtaleIso` is the comparison
map `j⁻¹ μ_n ⟶ μ_n` of `Hom.smallEtalePullbackToMuEtale`, which is defined for every morphism of
schemes. In particular, that comparison map is invertible for étale `j`. -/
lemma Hom.smallEtalePullbackMuEtaleIso_hom (j : X ⟶ Y) [Etale j] (n : ℕ) :
    (j.smallEtalePullbackMuEtaleIso n).hom = j.smallEtalePullbackToMuEtale n := by
  -- Compare the composites with `μ_n ⟶ 𝔾_m`, transposed along `j⁻¹ ⊣ j_*`.
  apply muEtale_hom_ext
  apply (j.smallEtaleAdjunction AddCommGrpCat.{u}).homEquiv _ _ |>.injective
  simp only [Adjunction.homEquiv_unit, Hom.smallEtalePullbackToMuEtale_comp_muToGmEtale,
    Functor.map_comp, Adjunction.unit_naturality_assoc,
    Hom.unit_app_comp_map_smallEtalePullbackToGmEtale, Hom.smallEtalePullbackMuEtaleIso,
    Iso.trans_hom, Iso.app_hom, Hom.smallEtalePullbackIsoMapPushforward, Category.assoc]
  rw [Adjunction.unit_sheafPullbackIso_hom_app_assoc]
  ext ⟨V⟩ ζ
  -- On sections over `V`, the unit of precomposition with `j.smallEtaleMap` restricts along the
  -- counit `V ×_Y X ⟶ V`, and the identification of `μ_n` on both sides has identity components.
  change (muToGmEtale X n).hom.app (op (j.smallEtaleBaseChange.obj V))
      ((muEtale Y n).obj.map (j.smallEtaleMapBaseChangeAdj.counit.app V).op ζ) =
    j.gmEtaleRestrict.hom.app (op V) ((muToGmEtale Y n).hom.app (op V) ζ)
  refine (muToGmEtale_app_apply X n _ _).trans (Eq.trans ?_ ((congrArg _
    (muToGmEtale_app_apply Y n V ζ)).trans (Hom.gmEtaleRestrict_app_apply j V _)).symm)
  simp only [muEtale_map_apply Y n (j.smallEtaleMapBaseChangeAdj.counit.app V) ζ]
  rw [Hom.smallEtaleMapBaseChangeAdj_counit_app_left]
  -- The restriction of a root of unity is, as a unit, its image under `Units.map`.
  exact congrArg Additive.ofMul (Units.ext (restrictRootsOfUnity_coe_apply _ _))

end Pullback

variable {S : Scheme.{u}} {n : ℕ}

section Comparison

variable (S n) in
/-- The constant presheaf with value `ℤ/n` on the small étale site of `S`. -/
private noncomputable abbrev zmodConstants : S.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Functor.const _).obj (AddCommGrpCat.of (ULift.{u} (ZMod n)))

/-- The restriction of an `n`-th root of unity `ζ` of `Γ(S, 𝒪_S)` to an étale `S`-scheme. -/
private noncomputable abbrev restrictRoot (ζ : rootsOfUnity n Γ(S, ⊤)) (U : S.Etale) :
    rootsOfUnity n Γ(U.left, ⊤) :=
  restrictRootsOfUnity U.hom.appTop.hom n ζ

/-- Restricting `restrictRoot ζ U` along a morphism `f : V ⟶ U` of étale `S`-schemes gives
`restrictRoot ζ V`. -/
private lemma restrictRootsOfUnity_restrictRoot (ζ : rootsOfUnity n Γ(S, ⊤)) {U V : S.Etale}
    (f : V ⟶ U) :
    restrictRootsOfUnity f.left.appTop.hom n (restrictRoot ζ U) = restrictRoot ζ V := by
  refine Subtype.ext (Units.ext ?_)
  simp only [restrictRootsOfUnity_coe_apply]
  rw [← CommRingCat.comp_apply, ← Hom.comp_appTop, MorphismProperty.Over.w f]

/-- The map of presheaves `ℤ/n ⟶ μ_n`, `c ↦ ζ ^ c`, on the small étale site. -/
private noncomputable def zmodConstToMuEtale (ζ : rootsOfUnity n Γ(S, ⊤)) :
    zmodConstants S n ⟶ (muEtale S n).obj where
  app U := AddCommGrpCat.ofHom
    ((LinearMap.toSpanSingleton (ZMod n) (Additive (rootsOfUnity n Γ(U.unop.left, ⊤)))
      (Additive.ofMul (restrictRoot ζ U.unop))).toAddMonoidHom.comp AddEquiv.ulift.toAddMonoidHom)
  naturality U V f := by
    ext c
    -- Unfold the `app` field being defined; `ℤ/n` is constant, so its restriction is the identity.
    change c.down • Additive.ofMul (restrictRoot ζ V.unop) =
      (muEtale S n).obj.map f (c.down • Additive.ofMul (restrictRoot ζ U.unop))
    -- Restriction in `μ_n` is the additive map induced by `f`, hence `ℤ/n`-linear.
    refine Eq.trans ?_ (muEtale_map_apply S n f.unop _).symm
    rw [← MonoidHom.toAdditive_apply_apply, ZMod.map_smul, MonoidHom.toAdditive_apply_apply,
      toMul_ofMul, restrictRootsOfUnity_restrictRoot]

private lemma zmodConstToMuEtale_app_apply (ζ : rootsOfUnity n Γ(S, ⊤)) (U : S.Etale)
    (c : ULift.{u} (ZMod n)) :
    (zmodConstToMuEtale ζ).app (op U) c = c.down • Additive.ofMul (restrictRoot ζ U) :=
  rfl

/-- The restriction of a root of `Φ_n` is a root of `Φ_n`. -/
private lemma isRoot_cyclotomic_restrictRoot {ζ : rootsOfUnity n Γ(S, ⊤)}
    (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) (U : S.Etale) :
    (cyclotomic n Γ(U.left, ⊤)).IsRoot ((restrictRoot ζ U : Γ(U.left, ⊤)ˣ) : Γ(U.left, ⊤)) := by
  rw [restrictRootsOfUnity_coe_apply]
  exact hζ.map_cyclotomic U.hom.appTop.hom

/-- Over a nonempty scheme on which `n` is invertible, distinct elements of `ℤ/n` give distinct
powers of a root of `Φ_n`, since it is a primitive `n`-th root of unity. -/
private lemma smul_ofMul_injective {X : Scheme.{u}} [IsInvertibleOn n X] (x : X)
    {ζ : rootsOfUnity n Γ(X, ⊤)} (hζ : (cyclotomic n Γ(X, ⊤)).IsRoot ((ζ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) :
    Function.Injective fun c : ZMod n ↦ c • Additive.ofMul ζ := by
  have : Nontrivial Γ(X, ⊤) := (X.evaluation ⊤ x trivial).hom.domain_nontrivial
  have hn : IsUnit (n : Γ(X, ⊤)) := (isInvertibleOn_iff_isUnit n X).mp inferInstance
  have : NeZero n := ⟨by rintro rfl; simp at hn⟩
  have hp := isPrimitiveRoot_of_isRoot_cyclotomic hn hζ
  intro c d hcd
  rw [← sub_eq_zero]
  have h0 : (c - d).val • Additive.ofMul ζ = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val, sub_smul]
    exact sub_eq_zero.mpr hcd
  have h1 : ((ζ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) ^ (c - d).val = 1 := by
    simpa using congrArg (fun u : Additive (rootsOfUnity n Γ(X, ⊤)) ↦
      ((u.toMul : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) h0
  exact (ZMod.val_eq_zero _).mp
    (Nat.eq_zero_of_dvd_of_lt (hp.dvd_of_pow_eq_one _ h1) (ZMod.val_lt _))

private theorem zmodConstToMuEtale_isLocallyInjective [IsInvertibleOn n S]
    {ζ : rootsOfUnity n Γ(S, ⊤)} (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) :
    Presheaf.IsLocallyInjective (smallEtaleTopology S) (zmodConstToMuEtale ζ) where
  equalizerSieve_mem {U} c d h := by
    by_cases he : c = d
    · subst d
      simp
    · -- Distinct constants only agree over the empty scheme.
      have : IsEmpty U.unop.left := ⟨fun x ↦ he ?_⟩
      · exact (smallEtaleTopology S).superset_covering bot_le
          (bot_mem_smallGrothendieckTopology _)
      have : IsInvertibleOn n U.unop.left := IsInvertibleOn.of_hom (X := S) U.unop.hom
      exact ULift.ext (smul_ofMul_injective x (isRoot_cyclotomic_restrictRoot hζ U.unop) h)

/-- On a scheme on which `n` is invertible, every `n`-th root of unity is a power of a given root
of `Φ_n` on a Zariski open neighbourhood of each point. -/
private lemma exists_opens_pow_eq {X : Scheme.{u}} [IsInvertibleOn n X]
    {ζ : rootsOfUnity n Γ(X, ⊤)} (hζ : (cyclotomic n Γ(X, ⊤)).IsRoot ((ζ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)))
    (t : rootsOfUnity n Γ(X, ⊤)) (x : X) :
    ∃ V : X.Opens, x ∈ V ∧ ∃ i : ℕ,
      restrictRootsOfUnity V.ι.appTop.hom n t = restrictRootsOfUnity V.ι.appTop.hom n ζ ^ i := by
  let g := (X.presheaf.germ ⊤ x (by simp)).hom
  have hn : IsUnit (n : X.presheaf.stalk x) := IsInvertibleOn.isUnit_stalk x
  have hgζ : (cyclotomic n (X.presheaf.stalk x)).IsRoot (g ((ζ : Γ(X, ⊤)ˣ) : Γ(X, ⊤))) :=
    hζ.map_cyclotomic g
  have hgt : g ((t : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) ^ n = 1 := by
    rw [← map_pow, (mem_rootsOfUnity' n (t : Γ(X, ⊤)ˣ)).mp t.property, map_one]
  -- In the local ring at `x`, the germ of `t` is a power of the germ of `ζ`.
  obtain ⟨i, -, hi⟩ := TauCeti.exists_pow_eq_of_isRoot_cyclotomic hn hgζ hgt
  obtain ⟨V, hx, hV⟩ := X.exists_mem_opens_appTop_eq_of_germ_eq
    (a := ((ζ : Γ(X, ⊤)ˣ) : Γ(X, ⊤)) ^ i) (b := ((t : Γ(X, ⊤)ˣ) : Γ(X, ⊤)))
    (by rw [map_pow]; exact hi)
  refine ⟨V, hx, i, Subtype.ext (Units.ext ?_)⟩
  simp only [restrictRootsOfUnity_coe_apply, Subgroup.coe_pow, Units.val_pow_eq_pow_val, ← map_pow]
  exact hV.symm

private theorem zmodConstToMuEtale_isLocallySurjective [IsInvertibleOn n S]
    {ζ : rootsOfUnity n Γ(S, ⊤)} (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) :
    Presheaf.IsLocallySurjective (smallEtaleTopology S) (zmodConstToMuEtale ζ) where
  imageSieve_mem {U} t := by
    have : IsInvertibleOn n U.left := IsInvertibleOn.of_hom (X := S) U.hom
    choose V hV i hi using
      exists_opens_pow_eq (isRoot_cyclotomic_restrictRoot hζ U) t.toMul
    let f (x : U.left) : Etale.mk ((V x).ι ≫ U.hom) ⟶ U :=
      MorphismProperty.Over.homMk (V x).ι
    refine (smallEtaleTopology S).superset_covering ?_
      ((ofArrows_mem_smallEtaleTopology_iff f).2 ?_)
    · rw [Sieve.ofArrows_le_iff]
      intro x
      refine ⟨ULift.up (i x : ZMod n), ?_⟩
      -- Restricting `ζ` to `U` and then to `V x` is restricting it to `V x`.
      refine Eq.trans ?_ (muEtale_map_apply S n (f x) t).symm
      rw [zmodConstToMuEtale_app_apply, Nat.cast_smul_eq_nsmul, ← ofMul_pow,
        ← restrictRootsOfUnity_restrictRoot ζ (f x), ← map_pow]
      -- On underlying schemes `f x` is the open immersion `(V x).ι`, by definition of
      -- `MorphismProperty.Over.homMk`.
      have hfx : (f x).left = (V x).ι := rfl
      rw [hfx, map_pow]
      exact congrArg Additive.ofMul (hi x).symm
    · exact Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ⟨x, ⟨x, hV x⟩, rfl⟩

/-- The map of sheaves `ℤ/n ⟶ μ_n` on the small étale site of `S` attached to an `n`-th root of
unity `ζ` of `Γ(S, 𝒪_S)`: it sends a constant `c` to `ζ ^ c`. -/
noncomputable def zmodToMuEtale (ζ : rootsOfUnity n Γ(S, ⊤)) :
    (constantSheaf (smallEtaleTopology S) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod n))) ⟶ muEtale S n :=
  ⟨sheafifyLift _ (zmodConstToMuEtale ζ) (muEtale S n).property⟩

/-- The map `ℤ/n ⟶ μ_n` sends the constant section `c` over an étale `S`-scheme `U` to the
restriction of `ζ ^ c`. -/
@[simp]
lemma zmodToMuEtale_app_toSheafify (ζ : rootsOfUnity n Γ(S, ⊤)) (U : S.Etale)
    (c : ULift.{u} (ZMod n)) :
    dsimp% only [Functor.const_obj_obj]
      ((zmodToMuEtale ζ).hom.app (op U)
        ((toSheafify (smallEtaleTopology S)
          ((Functor.const _).obj (AddCommGrpCat.of (ULift.{u} (ZMod n))))).app (op U) c) =
        c.down • Additive.ofMul (restrictRootsOfUnity U.hom.appTop.hom n ζ)) := by
  have h : toSheafify (smallEtaleTopology S) (zmodConstants S n) ≫ (zmodToMuEtale ζ).hom =
      zmodConstToMuEtale ζ :=
    toSheafify_sheafifyLift _ _ _
  exact DFunLike.congr_fun (congrArg (fun m ↦ (m.app (op U)).hom) h) c

/-- Replacing `ζ` by `ζ ^ k` multiplies the map `ℤ/n ⟶ μ_n`, `c ↦ ζ ^ c`, by `k`. -/
lemma zmodToMuEtale_pow (ζ : rootsOfUnity n Γ(S, ⊤)) (k : ℕ) :
    zmodToMuEtale (ζ ^ k) = k • zmodToMuEtale ζ := by
  apply (fullyFaithfulSheafToPresheaf _ _).map_injective
  apply sheafify_hom_ext _ _ _ (muEtale S n).property
  rw [Functor.map_nsmul, Preadditive.comp_nsmul]
  ext U c
  have h1 := zmodToMuEtale_app_toSheafify (ζ ^ k) U.unop c
  have h2 := zmodToMuEtale_app_toSheafify ζ U.unop c
  simp only [NatTrans.comp_app, NatTrans.app_nsmul] at h1 h2 ⊢
  simp only [Functor.const_obj_obj, ObjectProperty.ι_map, AddCommGrpCat.hom_comp,
    AddMonoidHom.coe_comp, Function.comp_apply, AddCommGrpCat.hom_nsmul, smul_apply, h1, h2,
    map_pow, ofMul_pow]
  -- The sections of `μ_n` over `U` are the `ℤ/n`-module `Additive (rootsOfUnity n Γ(U, 𝒪_U))`.
  exact (smul_comm (α := Additive (rootsOfUnity n Γ(U.unop.left, ⊤))) k c.down _).symm

/-- **A root of `Φ_n` trivializes `μ_n`.** If `n` is invertible on `S` and `ζ` is an `n`-th root of
unity of `Γ(S, 𝒪_S)` which is a root of the cyclotomic polynomial `Φ_n`, so that its image in
every residue field is a primitive `n`-th root of unity, then `c ↦ ζ ^ c` is an isomorphism from
the constant sheaf `ℤ/n` to `μ_n` on the small étale site of `S`. -/
theorem isIso_zmodToMuEtale [IsInvertibleOn n S] {ζ : rootsOfUnity n Γ(S, ⊤)}
    (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) :
    IsIso (zmodToMuEtale ζ) :=
  have := zmodConstToMuEtale_isLocallyInjective hζ
  have := zmodConstToMuEtale_isLocallySurjective hζ
  isIso_homMk_sheafifyLift (F := muEtale S n) _ (zmodConstToMuEtale ζ)

/-- The isomorphism `ℤ/n ≅ μ_n`, `c ↦ ζ ^ c`, on the small étale site of a scheme `S` on which
`n` is invertible, attached to a root `ζ` of the cyclotomic polynomial `Φ_n` in `Γ(S, 𝒪_S)`. -/
noncomputable def constantSheafZModIsoMuEtale [IsInvertibleOn n S] (ζ : rootsOfUnity n Γ(S, ⊤))
    (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) :
    (constantSheaf (smallEtaleTopology S) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} (ZMod n))) ≅ muEtale S n :=
  have := isIso_zmodToMuEtale hζ
  asIso (zmodToMuEtale ζ)

@[simp]
lemma constantSheafZModIsoMuEtale_hom [IsInvertibleOn n S] (ζ : rootsOfUnity n Γ(S, ⊤))
    (hζ : (cyclotomic n Γ(S, ⊤)).IsRoot ((ζ : Γ(S, ⊤)ˣ) : Γ(S, ⊤))) :
    (constantSheafZModIsoMuEtale ζ hζ).hom = zmodToMuEtale ζ :=
  (rfl)

end Comparison

variable (S n) in
/-- **`μ_n` is étale locally constant.** If `n` is invertible on `S`, then the sheaf `μ_n` of
`n`-th roots of unity on the small étale site of `S` is étale locally isomorphic to the constant
sheaf with value `ℤ/n`. -/
theorem isLocallyConstantIn_muEtale [IsInvertibleOn n S] :
    (muEtale S n).IsLocallyConstantIn (smallEtaleTopology S)
      (.singleton (AddCommGrpCat.of (ULift.{u} (ZMod n)))) := by
  -- The question is Zariski local, so it suffices to treat the affine opens `Spec R` of `S`.
  let 𝒱 := S.affineOpenCover
  rw [Sheaf.isLocallyConstantIn_smallEtaleTopology_iff_of_openCover _ _ 𝒱.openCover]
  intro i
  have : IsInvertibleOn n (Spec (𝒱.X i)) := .of_hom (𝒱.openCover.f i)
  refine .of_iso ((𝒱.openCover.f i).smallEtalePullbackMuEtaleIso n).symm ?_
  -- Over `Spec R`, some étale cover `Spec B` carries a root of `Φ_n`.
  obtain ⟨B, f, _, _, ζ, hζ⟩ := (𝒱.X i).exists_etale_specMap_isRoot_cyclotomic
    ((isInvertibleOn_Spec_iff n (𝒱.X i)).mp inferInstance)
  rw [AffineOpenCover.openCover_X 𝒱 i]
  rw [Sheaf.isLocallyConstantIn_smallEtaleTopology_iff_of_etale_of_surjective _ _ (Spec.map f)]
  have : IsInvertibleOn n (Spec B) := .of_hom (Spec.map f)
  let g : B →+* Γ(Spec B, ⊤) := (ΓSpecIso B).inv.hom
  have hζ' : (cyclotomic n Γ(Spec B, ⊤)).IsRoot
      ((restrictRootsOfUnity g n ζ : Γ(Spec B, ⊤)ˣ) : Γ(Spec B, ⊤)) := by
    rw [restrictRootsOfUnity_coe_apply]
    exact hζ.map_cyclotomic g
  refine .of_iso (constantSheafZModIsoMuEtale _ hζ' ≪≫
    ((Spec.map f).smallEtalePullbackMuEtaleIso n).symm) ?_
  exact Sheaf.isLocallyConstantIn_constantSheaf ((ObjectProperty.singleton_iff _ _).mpr rfl)

end AlgebraicGeometry.Scheme
