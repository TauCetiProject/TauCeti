/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Eigen.CyclicQuotient
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

import TauCeti.CategoryTheory.Sites.LocallyBijective
import TauCeti.Topology.Sheaves.CyclicQuotient

/-!
# The short exact sequence of an eigensheaf

Let `φ` be an endomorphism of a sheaf of commutative rings `B` on a site, let `ι : A ⟶ B` be a
morphism with `ι ≫ φ = ι`, and let `c` be a unit of the global sections of `A`. The eigensheaf for
`c`, the sheaf of `A`-modules of sections `s` of `B` with `φ s = c * s`, is the kernel of the
`A`-linear endomorphism `c⁻¹ φ - 1` of `B`. If `c` has local eigenunits and `φ - 1` is an
epimorphism, then so is `c⁻¹ φ - 1`: for a unit `u` with `φ u = c * u`,

```text
(c⁻¹ φ - 1) (u * s) = u * (φ s - s).
```

So there is then a short exact sequence `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` of sheaves of `A`-modules, with
second map `c⁻¹ φ - 1`.

The hypotheses hold for the quotient `q : X ⟶ Z` of a ringed space by an automorphism `φ` without
non-wandering points, where `B = q_* 𝒪_X` and `A = 𝒪_Z`.

## Main definitions

* `TauCeti.SheafOfModules.scaledEnd`: the `A`-linear endomorphism `a φ` of `B`, for a global section
  `a` of `A`.
* `TauCeti.SheafOfModules.eigensheafShortComplex`: the complex `eigensheaf ⟶ B ⟶ B`.
* `TauCeti.SheafOfModules.isLimitEigensheafKernelFork`: the eigensheaf is the kernel of
  `c⁻¹ φ - 1`, on every site.

## Main results

* `TauCeti.SheafOfModules.exact_eigensheafShortComplex`: the complex `eigensheaf ⟶ B ⟶ B` is exact.
* `TauCeti.SheafOfModules.shortExact_eigensheafShortComplex`: the sequence is short exact if `c` has
  local eigenunits and `φ - 1` is an epimorphism.
* `TauCeti.SheafOfModules.shortExact_eigensheafShortComplex_sheafMap`: the sequence is short exact
  for the quotient of a ringed space by an automorphism without non-wandering points.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  [arXiv:2102.13459](https://arxiv.org/abs/2102.13459), §II.2.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.SheafedSpace CategoryTheory CategoryTheory.Limits Opposite
  TopologicalSpace Topology

namespace TauCeti

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] {A B : Sheaf J CommRingCat.{u}}

section

variable (ι : A ⟶ B) (φ : B ⟶ B) (hφ : ι ≫ φ = ι) {T : C} (hT : IsTerminal T)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})] in
/-- The pullback to `V` of a global section of `A`, restricted from `U` to `V`. -/
private theorem map_hom_app_map_from (a : A.obj.obj (op T)) {U V : Cᵒᵖ} (f : U ⟶ V) :
    B.obj.map f (ι.hom.app U (A.obj.map (hT.from U.unop).op a)) =
      ι.hom.app V (A.obj.map (hT.from V.unop).op a) := by
  rw [← NatTrans.naturality_apply, ← ConcreteCategory.comp_apply (A.obj.map _) (A.obj.map _),
    ← Functor.map_comp,
    show (hT.from U.unop).op ≫ f = (hT.from V.unop).op from Quiver.Hom.unop_inj (hT.hom_ext _ _)]

/-- The endomorphism `a φ` of `B`, for a global section `a` of `A`: it is `A`-linear because `φ`
fixes the image of `A`. For a unit `c` of the global sections, the eigensheaf of `φ` for `c` is the
sheaf of fixed sections of `c⁻¹ φ`. -/
def scaledEnd (a : A.obj.obj (op T)) : restrictedUnit ι ⟶ restrictedUnit ι where
  val := PresheafOfModules.homMk
    { app U := AddCommGrpCat.ofHom ((AddMonoidHom.mulLeft
        (ι.hom.app U (A.obj.map (hT.from U.unop).op a))).comp (φ.hom.app U).hom.toAddMonoidHom)
      naturality U V f := by
        ext (s : B.obj.obj U)
        have h : ι.hom.app V (A.obj.map (hT.from V.unop).op a) * φ.hom.app V (B.obj.map f s) =
            B.obj.map f (ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s) := by
          rw [map_mul, map_hom_app_map_from, NatTrans.naturality_apply φ.hom]
        -- the map is evaluated on sections by definition
        exact h }
    fun U r (s : B.obj.obj U) ↦ by
      have h : ι.hom.app U (A.obj.map (hT.from U.unop).op a) *
          φ.hom.app U (ι.hom.app U r * s) =
            ι.hom.app U r * (ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s) := by
        rw [map_mul, isEigensection_one_iff.mp (isEigensection_app (hT := hT) hφ r), mul_left_comm]
      -- a section `r` of `A` acts on `restrictedUnit ι` as multiplication by `ι r`, by definition
      exact h

/-- On sections, `scaledEnd ι φ hφ hT a` is `s ↦ a * φ s`. -/
@[simp]
theorem scaledEnd_val_app (a : A.obj.obj (op T)) {U : Cᵒᵖ} (s : B.obj.obj U) :
    (scaledEnd ι φ hφ hT a).val.app U s =
      ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s :=
  (rfl)

/-- The sections fixed by `c⁻¹ φ` are the eigensections of `φ` for `c`. -/
theorem scaledEnd_inv_app_eq_iff (c : (A.obj.obj (op T))ˣ) {U : Cᵒᵖ} (s : B.obj.obj U) :
    (scaledEnd ι φ hφ hT ↑c⁻¹).val.app U s = s ↔
      IsEigensection ι φ hT (c : A.obj.obj (op T)) s := by
  let ψ : A.obj.obj (op T) →+* B.obj.obj U :=
    (ι.hom.app U).hom.comp (A.obj.map (hT.from U.unop).op).hom
  rw [scaledEnd_val_app, isEigensection_iff]
  -- the values of `ι` at the restrictions of `c` and `c⁻¹` are those of the unit `ψ c` and of its
  -- inverse, by definition
  exact Units.inv_mul_eq_iff_eq_mul (Units.map ψ.toMonoidHom c)

/-- On sections, `scaledEnd ι φ hφ hT a - 𝟙` is `s ↦ a * φ s - s`. -/
theorem scaledEnd_sub_id_val_app (a : A.obj.obj (op T)) {U : Cᵒᵖ} (s : B.obj.obj U) :
    (scaledEnd ι φ hφ hT a - 𝟙 (restrictedUnit ι)).val.app U s =
      ι.hom.app U (A.obj.map (hT.from U.unop).op a) * φ.hom.app U s - s :=
  (rfl)

/-- The sections on which `c⁻¹ φ - 1` vanishes are the eigensections of `φ` for `c`. -/
theorem scaledEnd_sub_id_val_app_eq_zero_iff (c : (A.obj.obj (op T))ˣ) {U : Cᵒᵖ}
    (s : B.obj.obj U) :
    (scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 (restrictedUnit ι)).val.app U s = 0 ↔
      IsEigensection ι φ hT (c : A.obj.obj (op T)) s := by
  rw [← scaledEnd_inv_app_eq_iff ι φ hφ hT c s, scaledEnd_sub_id_val_app, scaledEnd_val_app]
  exact sub_eq_zero

/-- The endomorphism `c⁻¹ φ - 1` vanishes on the eigensheaf for `c`. -/
theorem eigenSubmodule_ι_comp_scaledEnd_sub_id (c : (A.obj.obj (op T))ˣ) :
    (eigenSubmodule ι φ hφ hT ↑c).ι ≫ (scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 _) = 0 := by
  ext U s
  -- a composite is evaluated on sections one morphism at a time, by definition
  exact (scaledEnd_sub_id_val_app_eq_zero_iff ι φ hφ hT c _).mpr
    ((mem_eigenSubmodule_iff ι φ hφ hT _ U _).mp s.property)

/-- The complex `eigensheaf ⟶ B ⟶ B` of sheaves of `A`-modules, given by the inclusion of the
eigensheaf for the unit `c` and the endomorphism `c⁻¹ φ - 1`. -/
abbrev eigensheafShortComplex (c : (A.obj.obj (op T))ˣ) :
    ShortComplex (_root_.SheafOfModules.{u} (ringCatSheaf A)) :=
  .mk _ _ (eigenSubmodule_ι_comp_scaledEnd_sub_id ι φ hφ hT c)

/-- **The eigensheaf is a kernel**: the inclusion of the eigensheaf for `c` into `B` is a kernel of
`c⁻¹ φ - 1`. -/
def isLimitEigensheafKernelFork (c : (A.obj.obj (op T))ˣ) :
    IsLimit (KernelFork.ofι _ (eigenSubmodule_ι_comp_scaledEnd_sub_id ι φ hφ hT c)) :=
  have : Mono (eigenSubmodule ι φ hφ hT ↑c).ι := inferInstance
  -- as above, `hg` is evaluated on sections one morphism at a time
  KernelFork.IsLimit.ofι' _ _ fun g hg ↦
    ⟨(eigenSubmodule ι φ hφ hT ↑c).lift g fun U s ↦
      (mem_eigenSubmodule_iff ι φ hφ hT _ U _).mpr
        ((scaledEnd_sub_id_val_app_eq_zero_iff ι φ hφ hT c _).mp congr(($hg).val.app U s)),
      _root_.SheafOfModules.Submodule.lift_ι _ _ _⟩

/-- The sequence `eigensheaf ⟶ B ⟶ B` is exact. -/
theorem exact_eigensheafShortComplex [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J AddCommGrpCat.{u}] (c : (A.obj.obj (op T))ˣ) :
    (eigensheafShortComplex ι φ hφ hT c).Exact :=
  have := hasSheafify_of_hasWeakSheafify J AddCommGrpCat.{u}
  ShortComplex.exact_of_f_is_kernel _ (isLimitEigensheafKernelFork ι φ hφ hT c)

variable {ι φ hφ hT} in
/-- If `φ - 1` is an epimorphism and the unit `c` has local eigenunits, then `c⁻¹ φ - 1` is an
epimorphism. -/
theorem epi_scaledEnd_sub_id [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J AddCommGrpCat.{u}] {c : (A.obj.obj (op T))ˣ}
    (hc : HasLocalEigenunits ι φ hT (c : A.obj.obj (op T)))
    [Epi (scaledEnd ι φ hφ hT 1 - 𝟙 _)] : Epi (scaledEnd ι φ hφ hT ↑c⁻¹ - 𝟙 _) := by
  refine (_root_.SheafOfModules.epi_iff_isLocallySurjective _).mpr
    ⟨fun {U} (t : B.obj.obj (op U)) ↦ ?_⟩
  obtain ⟨S, hS, h⟩ := hc.exists_sieve U
  refine J.transitive hS _ fun V f hf ↦ ?_
  obtain ⟨u, hu, hφu⟩ := h f hf
  obtain ⟨t', ht'⟩ := hu.dvd (a := B.obj.map f.op t)
  refine J.superset_covering ?_ (Presheaf.imageSieve_mem J ((PresheafOfModules.toPresheaf _).map
    (scaledEnd ι φ hφ hT 1 - 𝟙 _).val) (U := op V) t')
  -- over `W` we have `t = u * t'` and `t' = φ s - s`, so `u * s` is mapped to `t`
  rintro W g ⟨(s : B.obj.obj (op W)), hs⟩
  -- the sections and restriction maps of `restrictedUnit ι` are those of `B`, by definition
  replace hs : φ.hom.app (op W) s - s = B.obj.map g.op t' := by
    refine .trans ?_ hs
    refine .trans ?_ (scaledEnd_sub_id_val_app ι φ hφ hT 1 s).symm
    rw [map_one, map_one, one_mul]
  refine ⟨(B.obj.map g.op u * s : B.obj.obj (op W)), ?_⟩
  refine (scaledEnd_sub_id_val_app ι φ hφ hT _ _).trans ?_
  have hcc := (scaledEnd_inv_app_eq_iff ι φ hφ hT c (B.obj.map g.op u)).mpr (hφu.map g.op)
  rw [scaledEnd_val_app] at hcc
  rw [map_mul, ← mul_assoc, hcc, ← mul_sub, hs, ← map_mul, ← ht']
  exact congr($(B.obj.map_comp f.op g.op) t).symm

variable {ι φ hφ hT} in
/-- **The short exact sequence of an eigensheaf**: if `φ - 1` is an epimorphism and the unit `c` has
local eigenunits, then `0 ⟶ eigensheaf ⟶ B ⟶ B ⟶ 0` is exact, where the second map is
`c⁻¹ φ - 1`. -/
theorem shortExact_eigensheafShortComplex [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify J AddCommGrpCat.{u}] {c : (A.obj.obj (op T))ˣ}
    (hc : HasLocalEigenunits ι φ hT (c : A.obj.obj (op T)))
    [Epi (scaledEnd ι φ hφ hT 1 - 𝟙 _)] : (eigensheafShortComplex ι φ hφ hT c).ShortExact where
  exact := exact_eigensheafShortComplex ι φ hφ hT c
  mono_f := inferInstanceAs (Mono (eigenSubmodule ι φ hφ hT ↑c).ι)
  epi_g := epi_scaledEnd_sub_id hc

end

/-! ### The quotient of a ringed space by an automorphism -/

section CyclicQuotient

variable {X Z : SheafedSpace.{_, _, v} CommRingCat.{v}} {φ : X ⟶ X} {q : X ⟶ Z}
  {w : 𝟙 X.toPresheafedSpace ≫ q.hom = φ.hom ≫ q.hom}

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
  let Φ : F ⟶ (TopCat.Sheaf.pushforward _ φ.hom.base).obj F := (sheafCompose _ G).map Φ₀
  have : IsIso Φ.hom := inferInstanceAs (IsIso (Functor.whiskerRight φ.hom.c G))
  have : IsIso Φ := (isIso_iff_of_reflects_iso Φ (sheafToPresheaf _ _)).mp this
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

end CyclicQuotient

end SheafOfModules

end

end TauCeti
