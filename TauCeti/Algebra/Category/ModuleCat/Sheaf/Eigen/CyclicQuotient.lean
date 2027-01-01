/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.ShortExact
public import TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient
public import TauCeti.Geometry.RingedSpace.SheafedSpace.Pushforward

import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import TauCeti.Topology.Category.TopCat.CyclicQuotient
import TauCeti.Topology.Sheaves.CyclicQuotient

/-!
# Eigensheaves on the quotient of a ringed space by an automorphism

Let `φ` be an endomorphism of a ringed space `X`, let `q : X ⟶ Z` be a morphism with `q ∘ φ = q`,
and let `c` be a global function on `Z`. The functions `f` on the opens `q⁻¹ U` with

```text
φ f = c * f
```

form a sheaf of `𝒪_Z`-modules, an eigensheaf in the sense of
`TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.Basic` for the endomorphism of `q_* 𝒪_X` given by
`φ`. When `c` is invertible, these are the functions invariant under the semilinear endomorphism
`c⁻¹ φ` of the structure sheaf of `X`.

Suppose now that `φ` is an automorphism, that `q` is the quotient by `φ`, a coequalizer of `𝟙 X` and
`φ`, and that `c` is invertible. The functions on `Z` are then the `φ`-invariant functions on `X`.
If moreover every point of `X` lies in a wandering open, there are local eigenunits: on the image
of a wandering open `V` there is an invertible function `u` with `φ u = c * u`, equal to `c⁻ᵏ` on
`φ⁻ᵏ V`. So under this hypothesis the eigensheaf is invertible, the descent to `Z` of the free
module of rank one on `X` with the semilinear automorphism `c⁻¹ φ`, and over the image of `V` its
sections are the functions on `V`, by restriction. For the local eigenunits, `q` with `q ∘ φ = q`
need only be the quotient on points and `φ` a homeomorphism on points. The statements on a single
wandering open `V` do not use that `q` is a quotient: they hold for every open `U` of `Z` whose
preimage is the union of the translates of `V`.

If `φ` is an automorphism of the ringed space `X` without non-wandering points, `q` is the quotient
on points and `c` is invertible, then the eigensheaf is the kernel of an epimorphism, the
endomorphism `c⁻¹ φ - 1` of `q_* 𝒪_X`.

As in `TauCeti.Geometry.RingedSpace.PresheafedSpace.CyclicQuotient`, the colimit property of `q` is
a hypothesis, so the results apply to every construction of the quotient.

## Main definitions

* `TauCeti.SheafOfModules.eigensheafRestrict`: the restriction of eigensections over `U` to an open
  `V ⊆ q⁻¹ U`.

## Main results

* `TauCeti.SheafOfModules.isFixedSubsheaf_sheafMap`: if `q` is the quotient by `φ`, then `𝒪_Z` is
  the subsheaf of `φ`-invariant sections of `q_* 𝒪_X`.
* `TauCeti.SheafOfModules.hasLocalEigenunits_sheafMap`: there are local eigenunits for
  every global function on `Z` with invertible pullback to `X`, when `φ` is a homeomorphism on
  points without non-wandering points and `q` is the quotient on points.
* `TauCeti.SheafOfModules.shortExact_eigensheafShortComplex_sheafMap`: the sequence
  `0 ⟶ eigensheaf ⟶ q_* 𝒪_X ⟶ q_* 𝒪_X ⟶ 0` with second map `c⁻¹ φ - 1` is exact, for an invertible
  global function `c` on `Z`, when `φ` is an automorphism without non-wandering points and `q` is
  the quotient on points.
* `TauCeti.SheafOfModules.bijective_eigensheafRestrict`: if `φ` is an automorphism, restriction
  to a wandering open `V` is bijective on the eigensections over an open whose preimage is the union
  of the translates of `V`.
* `TauCeti.SheafOfModules.preimage_basicOpen_eq_of_isEigensection`: if `φ` is surjective on points
  and local on stalks, for instance an automorphism, then the locus in `X` where an eigensection is
  invertible is stable under `φ`.
* `TauCeti.SheafOfModules.preimage_basicOpen_pushforwardRingedSpace`: if moreover `q` is the
  quotient on points, then this locus is the preimage of an open of `Z`.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2, where the line bundles `𝒪(n)` on the
  Fargues–Fontaine curve are obtained in this way.
* `TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Twist` and
  `TauCeti.AlgebraicGeometry.AdicSpace.FarguesFontaine.Ramified.Twist` apply this file to the
  Fargues–Fontaine curves for `p`-typical and for ramified Witt vectors.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace CategoryTheory CategoryTheory.Limits Opposite
  TopologicalSpace Topology

namespace TauCeti

universe v

noncomputable section

namespace SheafOfModules

variable {X Z : SheafedSpace.{_, _, v} CommRingCat.{v}} {φ : X ⟶ X} {q : X ⟶ Z}

variable {w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom}

section Quotient

variable (hq : IsColimit (Cofork.ofπ q.hom w))
include hq

/-! ### Functions on the quotient -/

/-- **The functions on the quotient are the invariant functions**: if `q` is the quotient by `φ`,
then `𝒪_Z` is the fixed subsheaf of `φ` on `q_* 𝒪_X`. -/
theorem isFixedSubsheaf_sheafMap :
    IsFixedSubsheaf (sheafMap q) (pushforwardSheafEnd w) := by
  have h (U : (Opens Z)ᵒᵖ) (s : (pushforwardSheaf q).obj.obj U)
      (hs : s = (pushforwardSheafEnd w).hom.app U s) :
      ∃! r, (sheafMap q).hom.app U r = s := by
    rw [pushforwardSheafEnd_hom_app] at hs
    rw [sheafMap_hom_app]
    -- the forgetful functor to types sends a ring homomorphism to its underlying function
    exact Types.unique_of_type_equalizer _ _ (isLimitForkMapOfIsLimit
      (CategoryTheory.forget CommRingCat.{v}) _
      (PresheafedSpace.isLimitInvariantSectionsFork hq U.unop)) s hs
  exact ⟨fun U r r' hr ↦
    (h U _ (pushforwardSheafEnd_hom_app_sheafMap w r').symm).unique hr rfl, fun U ↦ Set.ext fun s ↦
    ⟨fun ⟨r, hr⟩ ↦ hr ▸ pushforwardSheafEnd_hom_app_sheafMap w r, fun hs ↦ (h U s hs.symm).exists⟩⟩

end Quotient

/-! ### Local eigenunits -/

variable (w) in
/-- **Eigenunits over the image of a wandering open**, where `φ` need only be a homeomorphism `e` on
points. Let `V` be a wandering open of `X` and `U` an open of `Z` whose preimage in `X` is the union
of the translates of `V` by the integer powers of `φ`, for instance the image of `V` if `q` is the
quotient by `φ` on points. Then for every global function `c` on `Z` whose pullback to `q⁻¹ U` is
invertible there is an invertible function `u` on `q⁻¹ U` with `φ u = c * u` that restricts to `1`
on `V`. -/
theorem exists_isUnit_isEigensection_of_isWanderingOpen {e : X ≃ₜ X} (he : ⇑φ.hom.base = e)
    {V : Opens X} (hV : IsWanderingOpen e V) {U : Opens Z}
    (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    {c : Z.sheaf.obj.obj (op ⊤)}
    (hc : IsUnit ((sheafMap q).hom.app (op U)
      (Z.sheaf.obj.map (isTerminalTop.from U).op c))) :
    ∃ u : (pushforwardSheaf q).obj.obj (op U), IsUnit u ∧
      IsEigensection (sheafMap q) (pushforwardSheafEnd w) isTerminalTop c u ∧
        pushforwardSheafRestrict q hVU u = 1 := by
  obtain ⟨u, hu, hφ, hu1⟩ := PresheafedSpace.exists_isUnit_appLE_eq_mul_of_isWanderingOpen
    X.IsSheaf he hV hU hVU (PresheafedSpace.map_base_obj_le_of_comp_eq w U) hc
    (by rw [← pushforwardSheafEnd_hom_app w (op U)]; exact pushforwardSheafEnd_hom_app_sheafMap w _)
  exact ⟨u, hu, isEigensection_iff.mpr <| by rwa [pushforwardSheafEnd_hom_app],
    (pushforwardSheafRestrict_apply ..).trans hu1⟩

/-- **Local eigenunits.** If `φ` is a homeomorphism on points, `q` is the quotient by `φ` on points
and every point of `X` lies in a wandering open, then for every global function `c` on `Z` with
invertible pullback to `X` there are, locally on `Z`, invertible functions `u` on `X` with
`φ u = c * u`. -/
theorem hasLocalEigenunits_sheafMap [IsIso φ.hom.base]
    (hq : IsColimit (Cofork.ofπ (f := 𝟙 _) (g := φ.hom.base) q.hom.base
      (congrArg PresheafedSpace.Hom.base w)))
    (hφ : nonwanderingSet φ.hom.base = ∅) {c : Z.sheaf.obj.obj (op ⊤)}
    (hc : IsUnit ((sheafMap q).hom.app (op ⊤) c)) :
    HasLocalEigenunits (sheafMap q) (pushforwardSheafEnd w) isTerminalTop c := by
  -- the homeomorphism underlying `φ`, whose underlying function is `φ.hom.base` by definition
  let e : X ≃ₜ X := TopCat.homeoOfIso (asIso φ.hom.base)
  have he : ⇑φ.hom.base = e := rfl
  have hopen : IsOpenQuotientMap q.hom.base :=
    TopCat.isOpenQuotientMap_of_isColimit_cyclicQuotient hq he
  -- the images of the wandering opens cover `Z`
  choose V hV hx using fun x : X ↦ notMem_nonwanderingSet_iff.mp (hφ ▸ Set.notMem_empty x)
  let U (x : X) : Opens Z := ⟨q.hom.base '' V x, hopen.isOpenMap _ (hV x).isOpen⟩
  have hU : (Opens.grothendieckTopology Z).CoversTop U := by
    refine (Opens.coversTop_iff _ U).mpr (top_unique fun z _ ↦ ?_)
    obtain ⟨x, rfl⟩ := hopen.surjective z
    exact Opens.mem_iSup.mpr ⟨x, x, hx x, rfl⟩
  refine .of_coversTop hU fun x ↦ ?_
  have hVU : V x ⊆ q.hom.base ⁻¹' U x := fun y hy ↦ ⟨y, hy, rfl⟩
  obtain ⟨u, hu, hφ, -⟩ := exists_isUnit_isEigensection_of_isWanderingOpen w he
    (V := ⟨V x, (hV x).isOpen⟩) (hV x) (U := U x) hVU
    (e.preimage_eq_iUnion_preimage_zpow
      (fun _ _ ↦ TopCat.apply_eq_apply_iff_of_isColimit_cyclicQuotient hq he) hVU subset_rfl)
    (NatTrans.naturality_apply (sheafMap q).hom (isTerminalTop.from (U x)).op c ▸
      hc.map ((pushforwardSheaf q).obj.map _).hom)
  exact ⟨u, hu, hφ⟩

/-! ### The short exact sequence -/

/-- If `q : X ⟶ Z` is the quotient on points by an automorphism `φ` without non-wandering points,
then `φ - 1` is an epimorphism on `q_* 𝒪_X`. -/
theorem epi_scaledEnd_one_sub_id_sheafMap [IsIso φ]
    (hq : IsColimit (Cofork.ofπ (f := 𝟙 _) (g := φ.hom.base) q.hom.base
      (congrArg PresheafedSpace.Hom.base w)))
    (hφ : nonwanderingSet φ.hom.base = ∅) :
    Epi (scaledEnd.{v} (sheafMap q) (pushforwardSheafEnd w) (sheafMap_comp_pushforwardSheafEnd w)
      isTerminalTop 1 - 𝟙 _) := by
  let G := forget₂ CommRingCat.{v} RingCat.{v} ⋙ forget₂ RingCat.{v} AddCommGrpCat.{v}
  let F : TopCat.Sheaf AddCommGrpCat.{v} X := (sheafCompose _ G).obj X.sheaf
  let Φ₀ : X.sheaf ⟶ (TopCat.Sheaf.pushforward _ φ.hom.base).obj X.sheaf := ⟨φ.hom.c⟩
  -- direct images commute with forgetting the ring structures, by definition
  let Φ : F ⟶ (TopCat.Sheaf.pushforward _ φ.hom.base).obj F := (sheafCompose _ G).map Φ₀
  -- the morphism of presheaves underlying `Φ₀` is `φ.hom.c`
  have : IsIso Φ₀ := (isIso_iff_of_reflects_iso Φ₀ (sheafToPresheaf _ _)).mp
    (inferInstanceAs (IsIso φ.hom.c))
  have : IsIso Φ := inferInstanceAs (IsIso ((sheafCompose _ G).map Φ₀))
  have hw : 𝟙 _ ≫ q.hom.base = φ.hom.base ≫ q.hom.base := congrArg PresheafedSpace.Hom.base w
  refine (_root_.SheafOfModules.toSheaf.{v} _).epi_of_epi_map ?_
  -- on the underlying abelian sheaf `q_* 𝒪_X`, the endomorphism is the one induced by `φ`
  have h : (_root_.SheafOfModules.toSheaf.{v} _).map (scaledEnd.{v} (sheafMap q)
      (pushforwardSheafEnd w) (sheafMap_comp_pushforwardSheafEnd w) isTerminalTop 1 - 𝟙 _) =
        TopCat.Sheaf.pushforwardEnd hw Φ - 𝟙 _ := by
    ext U (s : F.obj.obj (op ((Opens.map q.hom.base).obj U.unop)))
    refine (scaledEnd_sub_id_val_app.{v} (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) isTerminalTop 1 (U := U) s).trans ?_
    rw [map_one, map_one, one_mul, pushforwardSheafEnd_def]
    -- forgetting the ring structures does not change sections
    have hΦ := TopCat.Sheaf.sheafCompose_map_pushforwardEnd hw G Φ₀
    exact congrArg (· - s) (ConcreteCategory.congr_hom congr(($hΦ).hom.app U) s)
  rw [h]
  exact TopCat.Sheaf.epi_pushforwardEnd_sub_id hq Φ hφ

/-- **The short exact sequence of an eigensheaf on a quotient**: if `q : X ⟶ Z` is the quotient on
points by an automorphism `φ` without non-wandering points, then for every invertible global
function `c` on `Z` the sequence `0 ⟶ eigensheaf ⟶ q_* 𝒪_X ⟶ q_* 𝒪_X ⟶ 0` with second map
`c⁻¹ φ - 1` is exact. -/
theorem shortExact_eigensheafShortComplex_sheafMap [IsIso φ]
    (hq : IsColimit (Cofork.ofπ (f := 𝟙 _) (g := φ.hom.base) q.hom.base
      (congrArg PresheafedSpace.Hom.base w)))
    (hφ : nonwanderingSet φ.hom.base = ∅) (c : (Z.sheaf.obj.obj (op ⊤))ˣ) :
    (eigensheafShortComplex.{v} (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) isTerminalTop c).ShortExact :=
  have := epi_scaledEnd_one_sub_id_sheafMap hq hφ
  shortExact_eigensheafShortComplex.{v} (hasLocalEigenunits_sheafMap hq hφ
    (c.isUnit.map ((sheafMap q).hom.app _).hom))

/-! ### Restriction to opens of the covering space -/

variable (w) in
/-- **Restriction of eigensections to an open `V` of `X`** lying over an open `U` of `Z`: an
eigensection over `U` is a function on `q⁻¹ U ⊇ V`. It is semilinear over the pullback of functions
`𝒪_Z(U) → 𝒪_X(V)`. Here `q : X ⟶ Z` can be any `φ`-invariant morphism. -/
def eigensheafRestrict (c : Z.sheaf.obj.obj (op ⊤)) {U : Opens Z} {V : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) :
    (eigensheaf.{v} (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) isTerminalTop c).val.obj (op U)
      →ₛₗ[(q.hom.appLE U V hVU).hom] X.presheaf.obj (op V) where
  toFun s := pushforwardSheafRestrict q hVU (eigensheaf.coe.{v} s)
  map_add' s t := by rw [eigensheaf.coe_add.{v}, map_add]
  map_smul' r s := by
    rw [eigensheaf.coe_smul.{v}, map_mul, pushforwardSheafRestrict_sheafMap, smul_eq_mul]

variable {c : Z.sheaf.obj.obj (op ⊤)} {U : Opens Z} {V : Opens X}

@[simp]
theorem eigensheafRestrict_apply (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (s : (eigensheaf.{v} (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) isTerminalTop c).val.obj (op U)) :
    eigensheafRestrict w c hVU s = pushforwardSheafRestrict q hVU (eigensheaf.coe.{v} s) :=
  (rfl)

/-- Restriction of eigensections to opens of `X` is compatible with shrinking both opens. -/
theorem map_eigensheafRestrict {U' : Opens Z} {V' : Opens X}
    (hVU : V ≤ (Opens.map q.hom.base).obj U) (hVU' : V' ≤ (Opens.map q.hom.base).obj U')
    (i : U' ⟶ U) (j : V' ⟶ V)
    (s : (eigensheaf.{v} (sheafMap q) (pushforwardSheafEnd w)
      (sheafMap_comp_pushforwardSheafEnd w) isTerminalTop c).val.obj (op U)) :
    X.presheaf.map j.op (eigensheafRestrict w c hVU s) =
      eigensheafRestrict w c hVU' ((eigensheaf.{v} (sheafMap q) (pushforwardSheafEnd w)
        (sheafMap_comp_pushforwardSheafEnd w) isTerminalTop c).val.map i.op s) := by
  rw [eigensheafRestrict_apply, map_pushforwardSheafRestrict hVU hVU' i j]
  -- `rw` cannot be used on the right, where the restriction maps of the eigensheaf take values in a
  -- restriction of scalars of the module of sections
  exact ((eigensheafRestrict_apply hVU' _).trans <|
    congrArg (pushforwardSheafRestrict q hVU') (eigensheaf.coe_map.{v} _ s)).symm

/-- **Eigensheaves are trivial on wandering opens**, where `φ` is an automorphism. Let `V` be a
wandering open of `X` and `U` an open of `Z` whose preimage in `X` is the union of the translates of
`V` by the integer powers of `φ`, for instance the image of `V` if `q` is the quotient by `φ` on
points. Then restriction from the eigensections over `U` to the functions on `V` is bijective, for
every eigenvalue `c` whose pullback to `q⁻¹ U` is invertible. -/
theorem bijective_eigensheafRestrict [IsIso φ] {e : X ≃ₜ X} (he : ⇑φ.hom.base = e)
    (hV : IsWanderingOpen e V) (hVU : V ≤ (Opens.map q.hom.base).obj U)
    (hU : ((Opens.map q.hom.base).obj U : Set X) = ⋃ k : ℤ, ⇑(e ^ k) ⁻¹' V)
    (hc : IsUnit ((sheafMap q).hom.app (op U)
      (Z.sheaf.obj.map (isTerminalTop.from U).op c))) :
    Function.Bijective (eigensheafRestrict w c hVU) := by
  -- the eigensections over `U` are the products of `u` with the invariant functions on `q⁻¹ U`, and
  -- `u` restricts to `1`
  obtain ⟨u, hu, hφ, hu1⟩ := exists_isUnit_isEigensection_of_isWanderingOpen w he hV hVU hU hc
  have hinv (r : X.presheaf.obj (op V)) :
      ∃! s : (pushforwardSheaf q).obj.obj (op U),
        IsEigensection (sheafMap q) (pushforwardSheafEnd w) isTerminalTop 1 s ∧
          pushforwardSheafRestrict q hVU s = r := by
    simp only [isEigensection_one_iff, pushforwardSheafEnd_hom_app, pushforwardSheafRestrict_apply]
    -- the forgetful functor to types sends a ring homomorphism to its underlying function
    exact PresheafedSpace.existsUnique_appLE_eq_and_map_eq_of_isWanderingOpen
      (CategoryTheory.forget CommRingCat.{v}) X.IsSheaf he hV hU hVU _ r
  have hmul (s) : pushforwardSheafRestrict q hVU (u * s) = pushforwardSheafRestrict q hVU s := by
    rw [map_mul, hu1, one_mul]
  refine ⟨fun s s' h ↦ eigensheaf.ext.{v} ?_, fun r ↦ ?_⟩
  · obtain ⟨t, ht, hs⟩ := hφ.exists_mul_eq (b := 1) hu
      (by rw [mul_one]; exact eigensheaf.isEigensection_coe.{v} s)
    obtain ⟨t', ht', hs'⟩ := hφ.exists_mul_eq (b := 1) hu
      (by rw [mul_one]; exact eigensheaf.isEigensection_coe.{v} s')
    rw [eigensheafRestrict_apply, eigensheafRestrict_apply, ← hs, ← hs', hmul, hmul] at h
    rw [← hs, ← hs', (hinv _).unique ⟨ht, h⟩ ⟨ht', rfl⟩]
  · obtain ⟨t, ⟨ht, rfl⟩, -⟩ := hinv r
    refine ⟨eigensheaf.mk.{v} (u * t) (by simpa only [mul_one] using hφ.mul ht), ?_⟩
    rw [eigensheafRestrict_apply, eigensheaf.coe_mk.{v}, hmul]

/-! ### The nonvanishing locus of an eigensection -/

/-- **The locus where an eigensection is invertible is stable under `φ`**, for `φ` surjective on
points and local on stalks. Here `q : X ⟶ Z` can be any `φ`-invariant morphism. -/
theorem preimage_basicOpen_eq_of_isEigensection [Epi φ.hom.base]
    [∀ x, IsLocalHom (φ.hom.stalkMap x).hom] {U : Opens Z}
    {s : (pushforwardSheaf q).obj.obj (op U)}
    (hs : IsEigensection (sheafMap q) (pushforwardSheafEnd w) isTerminalTop c s) :
    (Opens.map φ.hom.base).obj
        (RingedSpace.basicOpen X (pushforwardSheafRestrict q le_rfl s)) =
      RingedSpace.basicOpen X (pushforwardSheafRestrict q le_rfl s) := by
  rw [isEigensection_iff] at hs
  -- the locus `D` where the eigenvalue is invertible satisfies `q⁻¹ U ⊓ φ⁻¹ D = D`, and the locus
  -- `W` where `s` is invertible satisfies `q⁻¹ U ⊓ φ⁻¹ W = D ⊓ W`
  have hc := inf_preimage_basicOpen_eq_basicOpen_pushforwardSheafEnd w
    ((sheafMap q).hom.app (op U) (Z.sheaf.obj.map (isTerminalTop.from U).op c))
  have h := inf_preimage_basicOpen_eq_basicOpen_pushforwardSheafEnd w s
  rw [pushforwardSheafEnd_hom_app_sheafMap] at hc
  rw [hs, map_mul, RingedSpace.basicOpen_mul] at h
  -- `φ⁻¹ W ⊆ q⁻¹ U`, as `W ⊆ q⁻¹ U` and `φ` is a map over `Z`
  have hWU := ((Opens.map φ.hom.base).map (homOfLE (RingedSpace.basicOpen_le X
    (pushforwardSheafRestrict q le_rfl s)))).le.trans
      (PresheafedSpace.map_base_obj_le_map_base_obj_of_comp_eq w.symm U)
  replace h := (inf_eq_right.mpr hWU).symm.trans h
  refine h.trans (inf_eq_right.mpr fun x hx ↦ ?_)
  -- so `W ⊆ D`, as `φ` is surjective
  obtain ⟨y, rfl⟩ := (TopCat.epi_iff_surjective φ.hom.base).mp inferInstance x
  exact (hc.ge (h.le hx).1).2

/-- **The nonvanishing locus of an eigensection.** Let `φ` be surjective on points and local on
stalks, for instance an automorphism, let `q` be the quotient by `φ` on points, and let `s` be a
function on `q⁻¹ U` with `φ s = c * s`. Then the locus in `q⁻¹ U` where `s` is invertible is the
preimage of an open of `Z`, the basic open of `s` as a section of `q_* 𝒪_X`. -/
theorem preimage_basicOpen_pushforwardRingedSpace [Epi φ.hom.base]
    [∀ x, IsLocalHom (φ.hom.stalkMap x).hom]
    (hq : IsColimit (Cofork.ofπ (f := 𝟙 _) (g := φ.hom.base) q.hom.base
      (congrArg PresheafedSpace.Hom.base w)))
    {U : Opens Z} {s : (pushforwardSheaf q).obj.obj (op U)}
    (hs : IsEigensection (sheafMap q) (pushforwardSheafEnd w) isTerminalTop c s) :
    (Opens.map q.hom.base).obj ((pushforwardRingedSpace q).basicOpen s) =
      RingedSpace.basicOpen X (pushforwardSheafRestrict q le_rfl s) := by
  refine le_antisymm (preimage_basicOpen_pushforwardRingedSpace_le q s) ?_
  set W := RingedSpace.basicOpen X (pushforwardSheafRestrict q le_rfl s)
  have hW : φ.hom.base ⁻¹' W = W :=
    congrArg (fun V : Opens X ↦ (V : Set X)) (preimage_basicOpen_eq_of_isEigensection hs)
  -- the open set `W` is stable under `φ`, so it is the preimage of its image `V`, which is
  -- therefore open
  have hqW : q.hom.base ⁻¹' (q.hom.base '' W) = W :=
    -- the forgetful functor to types sends a continuous map to its underlying function
    Types.coequalizer_preimage_image_eq_of_preimage_eq _ _ _ _
      (isColimitCoforkMapOfIsColimit (CategoryTheory.forget TopCat) _ hq) W hW.symm
  let V : Opens Z := ⟨q.hom.base '' W,
    (TopCat.isOpen_iff_of_isColimit_cofork _ hq _).mpr (hqW.symm ▸ W.isOpen)⟩
  have hV : (Opens.map q.hom.base).obj V = W := Opens.ext hqW
  have hVU : V ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact RingedSpace.basicOpen_le X _ hx
  exact hV.ge.trans ((Opens.map q.hom.base).map (homOfLE
    ((le_basicOpen_pushforwardRingedSpace_iff q hVU s).mpr hV.le))).le

end SheafOfModules

end

end TauCeti
