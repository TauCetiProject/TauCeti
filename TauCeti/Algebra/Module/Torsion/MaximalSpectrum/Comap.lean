/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import TauCeti.Algebra.Module.Torsion.MaximalSpectrum.Basic
import Mathlib.LinearAlgebra.DFinsupp

/-!
# Localizing a locally finite module along an algebra map

Let `A → R` be a map of commutative rings and `M` an `R`-module that is a union of finite
submodules, for instance the cohomology with finite coefficients of a Shimura variety or of an
Igusa variety, acted on by a Hecke algebra `R` and by a subalgebra `A` of it. This file compares
the localizations of `M` at maximal ideals of `A` and of `R`.

* A maximal ideal `𝔐` of `R` at which `M` does not vanish has finite residue field
  (`MaximalSpectrum.finite_quotient_of_primaryComponent_ne_bot`), and its contraction `𝔐 ∩ A` is a
  maximal ideal of `A`.
* For a maximal ideal `𝔪` of `A`, the localization `M_𝔪` is the direct sum of the localizations
  `M_𝔐` over the maximal ideals `𝔐` of `R` with `𝔐 ∩ A = 𝔪`. Concretely, the direct sum of the
  primary components `Γ_𝔐(M)` over these `𝔐` maps isomorphically onto `M_𝔪`, and each `Γ_𝔐(M)` is
  `M_𝔐` (`MaximalSpectrum.primaryComponentEquivLocalizedModule`). The resulting isomorphism
  `M_𝔪 ≅ ⨁ M_𝔐` (`MaximalSpectrum.localizedModuleEquivDirectSum`) is the natural map, induced by
  the localization maps `M_𝔪 → M_𝔐`.
* Consequently `M_𝔪 = 0` exactly when `M_𝔐 = 0` for every `𝔐` over `𝔪`.

The last two statements hold for any module that is the sum of its primary components at the
maximal ideals of `R` and of `A`, which is the case for a union of finite submodules
(`MaximalSpectrum.iSup_primaryComponent_eq_top_of_finite`). Some such hypothesis is needed: for
`A = 𝔽_ℓ` and `M = R = 𝔽_ℓ[U, U⁻¹]`, every component `Γ_𝔐(M)` is zero, while the localization of
`M` at the zero ideal of `A` is `M`. The maximality of `𝔐 ∩ A` and the vanishing criterion only
need the hypothesis over `A`.

## Main results

* `Ideal.primaryComponent_eq_restrictScalars_iSup_comap`: for a module that is the sum of its
  primary components over `R`, the `𝔪`-primary component, for an ideal `𝔪` of `A`, is the sum of
  the `Γ_𝔐(M)` with `𝔪` contained in the contraction of `𝔐`.
* `Ideal.primaryComponent_eq_restrictScalars_iSup_comap_eq`: for a maximal ideal `𝔪`, it is the
  sum of the `Γ_𝔐(M)` over the maximal ideals `𝔐` with `𝔐 ∩ A = 𝔪`.
* `MaximalSpectrum.isMaximal_comap_of_primaryComponent_ne_bot`: for a module that is the sum of its
  primary components over `A`, the contraction of a maximal ideal of `R` with nonzero component is
  maximal.
* `MaximalSpectrum.bijective_comp_coeLinearMap_primaryComponent`: every localization map at `𝔪`
  is bijective on the direct sum of the `Γ_𝔐(M)` with `𝔐 ∩ A = 𝔪`, and
  `MaximalSpectrum.directSumPrimaryComponentEquivLocalizedModule` is the resulting isomorphism.
* `MaximalSpectrum.directSumPrimaryComponentEquivLocalizedModule_symm_mk_apply`: this isomorphism is
  natural, since, composed with `Γ_𝔐(M) ≅ M_𝔐`, its inverse is the map `M_𝔪 → M_𝔐` on each
  summand.
* `MaximalSpectrum.localizedModuleEquivDirectSum`: the natural isomorphism `M_𝔪 ≅ ⨁ M_𝔐` over the
  maximal ideals `𝔐` with `𝔐 ∩ A = 𝔪`, which sends `x / 1` to `x / 1` in every summand.
* `MaximalSpectrum.subsingleton_localizedModule_iff_forall_comap_eq`: `M_𝔪 = 0` if and only if
  `M_𝔐 = 0` for every `𝔐` over `𝔪`.

## References

* The Stacks Project, Lemma 10.53.6, Tag 00JB.
* A. Caraiani, P. Scholze, *On the generic part of the cohomology of non-compact unitary Shimura
  varieties*, arXiv:1909.01898v2, §2.8.
-/

public section

open Submodule

variable {A R M : Type*} [CommRing A] [CommRing R] [Algebra A R]

section AddCommGroup

variable [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M]

/-- For a module that is the sum of its primary components at the maximal ideals of `R`, the
primary component at an ideal `𝔪` of `A` is the sum of the components `Γ_𝔐(M)` over the maximal
ideals `𝔐` of `R` whose contraction to `A` contains `𝔪`. -/
theorem Ideal.primaryComponent_eq_restrictScalars_iSup_comap
    (h : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) (𝔪 : Ideal A) :
    𝔪.primaryComponent M = (⨆ (𝔐 : MaximalSpectrum R)
      (_ : 𝔪 ≤ 𝔐.asIdeal.comap (algebraMap A R)),
        𝔐.asIdeal.primaryComponent M).restrictScalars A := by
  rw [← Ideal.restrictScalars_primaryComponent_map (S := R) 𝔪,
    Ideal.primaryComponent_eq_iSup_maximalSpectrum h]
  simp_rw [Ideal.map_le_iff_le_comap]

/-- **For a module that is the sum of its primary components at the maximal ideals of `R`, the
primary component at a maximal ideal `𝔪` of `A` is the sum of the components `Γ_𝔐(M)` over the
maximal ideals `𝔐` of `R` with `𝔐 ∩ A = 𝔪`.** -/
theorem Ideal.primaryComponent_eq_restrictScalars_iSup_comap_eq
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤) (𝔪 : Ideal A)
    [𝔪.IsMaximal] :
    𝔪.primaryComponent M = (⨆ (𝔐 : MaximalSpectrum R)
      (_ : 𝔐.asIdeal.comap (algebraMap A R) = 𝔪),
        𝔐.asIdeal.primaryComponent M).restrictScalars A := by
  rw [Ideal.primaryComponent_eq_restrictScalars_iSup_comap hR]
  congr 1
  refine iSup_congr fun 𝔐 ↦ iSup_congr_Prop ⟨fun h ↦ (IsMaximal.eq_of_le ‹_›
    (Ideal.comap_ne_top _ 𝔐.isMaximal.ne_top) h).symm, fun h ↦ h.symm.le⟩ fun _ ↦ rfl

namespace MaximalSpectrum

/-- **The localization at a maximal ideal `𝔪` of `A` of a module that is the sum of its primary
components at the maximal ideals of both `R` and `A` is the direct sum of the components
`Γ_𝔐(M)`, that is of the localizations at `𝔐`, over the maximal ideals `𝔐` of `R` with
`𝔐 ∩ A = 𝔪`**: every localization map at `𝔪` is bijective on this direct sum. Both hypotheses
hold for a union of finite submodules (`iSup_primaryComponent_eq_top_of_finite`). -/
theorem bijective_comp_coeLinearMap_primaryComponent
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤)
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A)
    [DecidableEq {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}]
    {M' : Type*} [AddCommMonoid M'] [Module A M'] (f : M →ₗ[A] M')
    [IsLocalizedModule 𝔪.asIdeal.primeCompl f] :
    Function.Bijective (f ∘ₗ (DirectSum.coeLinearMap fun 𝔐 : {𝔐 : MaximalSpectrum R //
      𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal} ↦
        𝔐.val.asIdeal.primaryComponent M).restrictScalars A) := by
  set c := DirectSum.coeLinearMap fun 𝔐 : {𝔐 : MaximalSpectrum R //
    𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal} ↦ 𝔐.val.asIdeal.primaryComponent M
  have hinj : Function.Injective c :=
    ((iSupIndep_primaryComponent R M).comp Subtype.val_injective).dfinsupp_lsum_injective
  have hmem (x : M) : x ∈ 𝔪.asIdeal.primaryComponent M ↔ x ∈ LinearMap.range c := by
    rw [Ideal.primaryComponent_eq_restrictScalars_iSup_comap_eq hR, restrictScalars_mem,
      DirectSum.range_coeLinearMap, iSup_subtype']
  -- `c` is a bijection onto `Γ_𝔪(M)`, on which `f` is bijective.
  let e : _ → 𝔪.asIdeal.primaryComponent M := fun y ↦ ⟨c y, (hmem _).mpr ⟨y, rfl⟩⟩
  have he : Function.Bijective e := ⟨fun y z h ↦ hinj (congrArg Subtype.val h), fun x ↦
    let ⟨y, hy⟩ := (hmem x).mp x.property; ⟨y, Subtype.ext hy⟩⟩
  exact (bijective_comp_subtype_primaryComponent hA 𝔪 f).comp he

/-- **The localization at a maximal ideal `𝔪` of `A` of a module that is the sum of its primary
components at the maximal ideals of both `R` and `A` is the direct sum of the components
`Γ_𝔐(M)` over the maximal ideals `𝔐` of `R` with `𝔐 ∩ A = 𝔪`.** Each `Γ_𝔐(M)` is the
localization at `𝔐` (`primaryComponentEquivLocalizedModule`). -/
noncomputable def directSumPrimaryComponentEquivLocalizedModule
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤)
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A)
    [DecidableEq {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}] :
    (DirectSum {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}
      fun 𝔐 ↦ 𝔐.val.asIdeal.primaryComponent M) ≃ₗ[A] LocalizedModule 𝔪.asIdeal.primeCompl M :=
  .ofBijective _
    (bijective_comp_coeLinearMap_primaryComponent hR hA 𝔪 (LocalizedModule.mkLinearMap _ M))

/-- The isomorphism `directSumPrimaryComponentEquivLocalizedModule` sends a family to the image of
its sum in `M_𝔪`. -/
theorem directSumPrimaryComponentEquivLocalizedModule_apply
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤)
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A)
    [DecidableEq {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}]
    (y : DirectSum {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}
      fun 𝔐 ↦ 𝔐.val.asIdeal.primaryComponent M) :
    directSumPrimaryComponentEquivLocalizedModule hR hA 𝔪 y =
      LocalizedModule.mk (DirectSum.coeLinearMap (fun 𝔐 : {𝔐 : MaximalSpectrum R //
        𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal} ↦ 𝔐.val.asIdeal.primaryComponent M) y) 1 := by
  rw [directSumPrimaryComponentEquivLocalizedModule, LinearEquiv.ofBijective_apply,
    LinearMap.comp_apply, LinearMap.restrictScalars_apply, LocalizedModule.mkLinearMap_apply]

@[simp]
theorem directSumPrimaryComponentEquivLocalizedModule_of
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤)
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A)
    [DecidableEq {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}]
    (𝔐 : {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal})
    (x : 𝔐.val.asIdeal.primaryComponent M) :
    directSumPrimaryComponentEquivLocalizedModule hR hA 𝔪 (DirectSum.of _ 𝔐 x) =
      LocalizedModule.mk (x : M) 1 := by
  rw [directSumPrimaryComponentEquivLocalizedModule_apply, DirectSum.coeLinearMap_of]

/-- **The inverse of `directSumPrimaryComponentEquivLocalizedModule`, composed with the
isomorphisms `Γ_𝔐(M) ≅ M_𝔐`, is the natural map `M_𝔪 → ⨁ M_𝔐`.** For a maximal ideal `𝔐` of `R`
over `𝔪`, the `𝔐`-component of the image of `x / 1 ∈ M_𝔪` under this inverse is the element of
`Γ_𝔐(M)` that `primaryComponentEquivLocalizedModule` sends to `x / 1 ∈ M_𝔐`. The resulting
`A`-linear map `M_𝔪 → M_𝔐` is therefore the one induced by localization, the unique `A`-linear map
sending `x / 1` to `x / 1` (`IsLocalizedModule.ext`). The composite isomorphism is
`localizedModuleEquivDirectSum`. -/
theorem directSumPrimaryComponentEquivLocalizedModule_symm_mk_apply
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤)
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A)
    [DecidableEq {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}]
    (𝔐 : {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}) (x : M) :
    (directSumPrimaryComponentEquivLocalizedModule hR hA 𝔪).symm (LocalizedModule.mk x 1) 𝔐 =
      (primaryComponentEquivLocalizedModule hR 𝔐.val).symm (LocalizedModule.mk x 1) := by
  rw [LinearEquiv.eq_symm_apply]
  set c := DirectSum.coeLinearMap fun 𝔐 : {𝔐 : MaximalSpectrum R //
    𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal} ↦ 𝔐.val.asIdeal.primaryComponent M
  set f := LocalizedModule.mkLinearMap 𝔐.val.asIdeal.primeCompl M
  -- In `M_𝔐`, an element of the direct sum has the same image as its `𝔐`-component.
  have hc (z) : f (c z) = f (z 𝔐) := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of 𝔑 w =>
      rw [DirectSum.coeLinearMap_of]
      by_cases h : 𝔑 = 𝔐
      · subst h
        rw [DirectSum.of_eq_same]
      rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), ZeroMemClass.coe_zero, map_zero]
      exact map_eq_zero_of_mem_iSup_primaryComponent_ne 𝔐.val f
        (mem_iSup_of_mem 𝔑.val (mem_iSup_of_mem (Subtype.coe_ne_coe.mpr h) w.property))
    | add z z' hz hz' => rw [map_add, map_add, hz, hz', DirectSum.add_apply, coe_add, map_add]
  obtain ⟨y, hy⟩ :=
    (directSumPrimaryComponentEquivLocalizedModule hR hA 𝔪).surjective (LocalizedModule.mk x 1)
  rw [← hy, LinearEquiv.symm_apply_apply]
  rw [directSumPrimaryComponentEquivLocalizedModule_apply, ← LocalizedModule.mkLinearMap_apply,
    ← LocalizedModule.mkLinearMap_apply _ _ x,
    IsLocalizedModule.eq_iff_exists 𝔪.asIdeal.primeCompl] at hy
  obtain ⟨t, ht⟩ := hy
  rw [primaryComponentEquivLocalizedModule_apply, ← LocalizedModule.mkLinearMap_apply _ _ x,
    ← LocalizedModule.mkLinearMap_apply, ← hc,
    IsLocalizedModule.eq_iff_exists 𝔐.val.asIdeal.primeCompl]
  refine ⟨⟨algebraMap A R t, Ideal.mem_primeCompl_iff.mpr fun h ↦
    Ideal.mem_primeCompl_iff.mp t.property (𝔐.property.le (Ideal.mem_comap.mpr h))⟩, ?_⟩
  rw [Submonoid.mk_smul, Submonoid.mk_smul, algebraMap_smul, algebraMap_smul]
  exact ht

/-- **The localization at a maximal ideal `𝔪` of `A` of a module that is the sum of its primary
components at the maximal ideals of both `R` and `A` is the direct sum of its localizations at the
maximal ideals `𝔐` of `R` with `𝔐 ∩ A = 𝔪`**, by the natural map `M_𝔪 → ⨁ M_𝔐`, which sends
`x / 1` to `x / 1` in every summand (`localizedModuleEquivDirectSum_mk_apply`). -/
noncomputable def localizedModuleEquivDirectSum
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤)
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A) :
    LocalizedModule 𝔪.asIdeal.primeCompl M ≃ₗ[A]
      DirectSum {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}
        fun 𝔐 ↦ LocalizedModule 𝔐.val.asIdeal.primeCompl M :=
  letI := Classical.decEq
    {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}
  (directSumPrimaryComponentEquivLocalizedModule hR hA 𝔪).symm ≪≫ₗ
    DirectSum.congrLinearEquiv fun 𝔐 ↦
      (primaryComponentEquivLocalizedModule hR 𝔐.val).restrictScalars A

@[simp]
theorem localizedModuleEquivDirectSum_mk_apply
    (hR : ⨆ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.primaryComponent M = ⊤)
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A)
    (x : M) (𝔐 : {𝔐 : MaximalSpectrum R // 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal}) :
    localizedModuleEquivDirectSum hR hA 𝔪 (LocalizedModule.mk x 1) 𝔐 =
      LocalizedModule.mk x 1 := by
  rw [localizedModuleEquivDirectSum, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_apply, directSumPrimaryComponentEquivLocalizedModule_symm_mk_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply, LinearEquiv.apply_symm_apply]

end MaximalSpectrum

end AddCommGroup

section AddCommMonoid

variable [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower A R M]

namespace MaximalSpectrum

/-- **For a module that is the sum of its primary components at the maximal ideals of `A`, the
contraction to `A` of a maximal ideal `𝔐` of `R` with `Γ_𝔐(M) ≠ 0` is maximal.** The hypothesis
holds for a union of finite submodules (`iSup_primaryComponent_eq_top_of_finite`). -/
theorem isMaximal_comap_of_primaryComponent_ne_bot
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) {𝔐 : MaximalSpectrum R}
    (h : 𝔐.asIdeal.primaryComponent M ≠ ⊥) :
    (𝔐.asIdeal.comap (algebraMap A R)).IsMaximal := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp h
  -- Otherwise no maximal ideal of `A` lies in `𝔐 ∩ A`, so some `s ∉ 𝔐 ∩ A` kills `x`. But `s`
  -- acts injectively on `Γ_𝔐(M)`.
  by_contra hmax
  obtain ⟨s, hs, hsx⟩ := Ideal.exists_notMem_smul_eq_zero_of_mem_iSup_primaryComponent
    (P := 𝔐.asIdeal.comap (algebraMap A R)) (p := asIdeal) (fun 𝔪 hle ↦ hmax
      (𝔪.isMaximal.eq_of_le (Ideal.comap_ne_top _ 𝔐.isMaximal.ne_top) hle ▸ 𝔪.isMaximal))
    (hA ▸ mem_top : x ∈ _)
  have hunit := Ideal.isUnit_algebraMap_end_primaryComponent (M := M) (mt Ideal.mem_comap.mpr hs)
  refine hx0 (congrArg Subtype.val (((Module.End.isUnit_iff _).mp hunit).injective
    (a₁ := ⟨x, hx⟩) (a₂ := 0) (Subtype.ext ?_)))
  simpa [Module.algebraMap_end_apply] using hsx

/-- **For a module that is the sum of its primary components at the maximal ideals of `A`, the
localization at a maximal ideal `𝔪` of `A` vanishes exactly when the localization at every
maximal ideal `𝔐` of `R` with `𝔐 ∩ A = 𝔪` vanishes.** The hypothesis holds for a union of
finite submodules (`iSup_primaryComponent_eq_top_of_finite`). -/
theorem subsingleton_localizedModule_iff_forall_comap_eq
    (hA : ⨆ 𝔪 : MaximalSpectrum A, 𝔪.asIdeal.primaryComponent M = ⊤) (𝔪 : MaximalSpectrum A) :
    Subsingleton (LocalizedModule 𝔪.asIdeal.primeCompl M) ↔
      ∀ 𝔐 : MaximalSpectrum R, 𝔐.asIdeal.comap (algebraMap A R) = 𝔪.asIdeal →
        Subsingleton (LocalizedModule 𝔐.asIdeal.primeCompl M) := by
  simp_rw [LocalizedModule.subsingleton_iff]
  refine ⟨fun h 𝔐 h𝔐 x ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨a, ha, hax⟩ := h x
    refine ⟨algebraMap A R a, fun ha' ↦ ha ?_, by rwa [algebraMap_smul]⟩
    exact h𝔐 ▸ Ideal.mem_comap.mpr ha'
  -- It suffices that the `𝔪`-primary component vanishes.
  rw [← LocalizedModule.subsingleton_iff, ←
    (primaryComponentEquivLocalizedModule hA 𝔪).subsingleton_congr, subsingleton_iff_eq_bot,
    eq_bot_iff]
  intro x hx
  obtain ⟨k, hk⟩ := (Ideal.primaryComponent_mem M _ x).mp hx
  by_contra hx0
  obtain ⟨𝔐, h𝔐, hle⟩ := Ideal.exists_le_maximal (Ideal.torsionOf R M x)
    (by rwa [Ne, Ideal.torsionOf_eq_top_iff])
  -- The maximal ideal `𝔐` containing the annihilator of `x` lies over `𝔪`.
  have hcomap : (𝔐.comap (algebraMap A R)) = 𝔪.asIdeal := by
    refine (𝔪.isMaximal.eq_of_le (Ideal.comap_ne_top _ h𝔐.ne_top) ?_).symm
    refine Ideal.IsPrime.le_of_pow_le (n := k) fun a ha ↦ hle ?_
    rw [Ideal.mem_torsionOf_iff, algebraMap_smul]
    exact (mem_torsionBySet_iff _ _).mp hk ⟨a, ha⟩
  obtain ⟨r, hr, hrx⟩ := h ⟨𝔐, h𝔐⟩ hcomap x
  exact hr (hle ((Ideal.mem_torsionOf_iff x r).mpr hrx))

end MaximalSpectrum

end AddCommMonoid
