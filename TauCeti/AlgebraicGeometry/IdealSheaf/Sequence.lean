/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
/- Copyright (c) 2026 The QPainleve contributors. All rights reserved. -/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# The exact sequence of a closed subscheme

Let `I ⊆ 𝒪_X` be an ideal sheaf on a scheme `X`, cutting out the closed subscheme
`ι : V(I) ⟶ X`. Restricting regular functions to `V(I)` is the morphism of `𝒪_X`-modules
`𝒪_X ⟶ ι_* 𝒪_{V(I)}`, whose kernel is `I` by definition of the sections of `I`. It is an
epimorphism because on every affine open `U` the restriction `Γ(X, U) ⟶ Γ(V(I), U ∩ V(I))` is the
quotient map by `I(U)`. This gives the short exact sequence of `𝒪_X`-modules

  `0 ⟶ I ⟶ 𝒪_X ⟶ ι_* 𝒪_{V(I)} ⟶ 0`,

through which the cohomology of `I` is compared with the cohomology of `𝒪_X` and of the closed
subscheme `V(I)`. Since `ι` is affine, `ι_* 𝒪_{V(I)}` is quasi-coherent, and hence so is the kernel
`I` of a morphism between quasi-coherent sheaves.

## Main declarations

* `Scheme.IdealSheafData.pushforwardSubscheme`: the direct image `ι_* 𝒪_{V(I)}`, with the
  restriction `Scheme.IdealSheafData.toPushforwardSubscheme : 𝒪_X ⟶ ι_* 𝒪_{V(I)}`, given on
  sections by restriction of functions (`Scheme.IdealSheafData.toPushforwardSubscheme_app`).
* `Scheme.IdealSheafData.sheafι_toPushforwardSubscheme_of_le`: for `I ≤ J`, the composite
  `I ⟶ 𝒪_X ⟶ ι_* 𝒪_{V(J)}` vanishes.
* `Scheme.IdealSheafData.shortExact_toPushforwardSubscheme`: the sequence
  `I ⟶ 𝒪_X ⟶ ι_* 𝒪_{V(I)}` is short exact.
* `Scheme.IdealSheafData.pushforwardSubschemeMap`: for `I ≤ J`, the restriction
  `ι_* 𝒪_{V(I)} ⟶ ι_* 𝒪_{V(J)}` of functions to the smaller closed subscheme, through which
  `𝒪_X ⟶ ι_* 𝒪_{V(J)}` factors
  (`Scheme.IdealSheafData.toPushforwardSubscheme_pushforwardSubschemeMap`). On sections it is the
  pullback of functions along the inclusion `V(J) ⟶ V(I)`
  (`Scheme.IdealSheafData.pushforwardSubschemeMap_app`).
* `Scheme.IdealSheafData.exact_app_toPushforwardSubscheme_iff`: for `φ : M ⟶ 𝒪_X` that vanishes on
  `V(I)`, the sections of `M ⟶ 𝒪_X ⟶ ι_* 𝒪_{V(I)}` over `U` are exact if and only if every section
  of `I` over `U` is a value of `φ`.
* `Scheme.IdealSheafData.isQuasicoherent_pushforwardSubscheme` and
  `Scheme.IdealSheafData.isQuasicoherent_sheaf`: the direct image `ι_* 𝒪_{V(I)}` and the ideal sheaf
  `I` are quasi-coherent.
* `Scheme.IdealSheafData.isFiniteType_sheaf`: on a locally Noetherian scheme, `I` is of finite
  type.

## References

* R. Hartshorne, *Algebraic Geometry*, Section II.5: the ideal sheaf `𝓘_Y` of a closed subscheme
  `Y` is the kernel of `𝒪_X ⟶ i_* 𝒪_Y`, which is surjective (Proposition II.5.9).
* The section formula `Scheme.IdealSheafData.pushforwardSubschemeMap_app` is adapted from
  [QPainleve's quotients of ideal sheaves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/Quotient.lean)
  (Apache-2.0).
* The instance `Scheme.IdealSheafData.isFiniteType_sheaf` is adapted from
  [QPainleve's finite-type ideal sheaves](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/IdealSheaf/FiniteType.lean)
  (Apache-2.0).
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

noncomputable section

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The direct image `ι_* 𝒪_{V(I)}` on `X` of the structure sheaf of the closed subscheme
`V(I)`. -/
abbrev pushforwardSubscheme : X.Modules :=
  (Scheme.Modules.pushforward I.subschemeι).obj (SheafOfModules.unit I.subscheme.ringCatSheaf)

/-- The restriction `𝒪_X ⟶ ι_* 𝒪_{V(I)}` of regular functions to the closed subscheme `V(I)`, as
a morphism of `𝒪_X`-modules. Its target is pinned to `Scheme.Modules.pushforward`: `simp` does not
identify sections of it with those of the defeq target `SheafOfModules.pushforward` that Mathlib
gives `SheafOfModules.unitToPushforwardObjUnit`, and no zero morphism is synthesized there. -/
def toPushforwardSubscheme : Scheme.Modules.unit X ⟶ I.pushforwardSubscheme :=
  SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom

/-- The restriction `𝒪_X ⟶ ι_* 𝒪_{V(I)}` is Mathlib's unit map `𝒪_X ⟶ ι_* 𝒪_{V(I)}` of the
direct image along `ι`, through which its `SheafOfModules.unitToPushforwardObjUnit` API applies. -/
lemma toPushforwardSubscheme_def :
    I.toPushforwardSubscheme =
      SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom := by
  rfl

/-- On sections over `U`, the restriction `𝒪_X ⟶ ι_* 𝒪_{V(I)}` is the restriction
`Γ(X, U) ⟶ Γ(V(I), ι⁻¹ U)` of regular functions. It is not `@[simp]`: rewriting with it would
preempt the simp lemma `subschemeι_app_eq_zero_iff`. -/
lemma toPushforwardSubscheme_app {U : X.Opens} (s : Γ(X, U)) :
    Scheme.Modules.Hom.app I.toPushforwardSubscheme U s = I.subschemeι.app U s := by
  rfl

/-- A section of `𝒪_X` restricts to zero on `V(I)` exactly when it is a section of `I`. -/
@[simp]
lemma subschemeι_app_eq_zero_iff {U : X.Opens} {s : Γ(X, U)} :
    Scheme.Modules.Hom.app I.toPushforwardSubscheme U s = 0 ↔ s ∈ I.sections U :=
  I.mem_sections_iff.symm

/-- Regular functions in `I` vanish on `V(I)`. -/
@[simp, reassoc]
lemma sheafι_toPushforwardSubscheme : I.sheafι ≫ I.toPushforwardSubscheme = 0 := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_
  -- The components of a composite and of the zero morphism are computed sectionwise
  -- (`Scheme.Modules.Hom.comp_app` and `Scheme.Modules.Hom.zero_app` hold by `rfl`). Neither
  -- `rw` nor `simp` can apply `comp_app` here: the goal is ill-typed at `implicit` transparency,
  -- where the ring sheaf of `V(I)` is a `TopCat.Sheaf` rather than a sheaf on the site.
  exact (I.subschemeι_app_eq_zero_iff).mpr (I.sheafι_app_mem U t)

variable {I} in
/-- For `I ≤ J`, regular functions in `I` vanish on the smaller closed subscheme `V(J)`. -/
@[simp, reassoc]
lemma sheafι_toPushforwardSubscheme_of_le {J : X.IdealSheafData} (h : I ≤ J) :
    (I.sheafι : I.sheaf ⟶ Scheme.Modules.unit X) ≫ J.toPushforwardSubscheme = 0 :=
  Scheme.Modules.hom_ext _ _ fun U ↦ ConcreteCategory.hom_ext _ _ fun t ↦
    (J.subschemeι_app_eq_zero_iff).mpr (sections_mono h U (I.sheafι_app_mem U t))

/-- Let `φ : M ⟶ 𝒪_X` be a morphism that vanishes on `V(I)`. The sequence of sections
`Γ(M, U) → Γ(X, U) → Γ(V(I), ι⁻¹ U)` over an open `U` is exact if and only if every section of `I`
over `U` is a value of `φ`. -/
theorem exact_app_toPushforwardSubscheme_iff {M : X.Modules} {φ : M ⟶ Scheme.Modules.unit X}
    (hφ : φ ≫ I.toPushforwardSubscheme = 0) (U : X.Opens) :
    Function.Exact (Scheme.Modules.Hom.app φ U)
        (Scheme.Modules.Hom.app I.toPushforwardSubscheme U) ↔
      ∀ a ∈ I.sections U, ∃ m, Scheme.Modules.Hom.app φ U m = a := by
  refine ⟨fun h a ha ↦ (h a).1 (I.subschemeι_app_eq_zero_iff.2 ha), fun h a ↦
    ⟨fun ha ↦ h a (I.subschemeι_app_eq_zero_iff.1 ha), ?_⟩⟩
  rintro ⟨m, rfl⟩
  have hm := ConcreteCategory.congr_hom (congrArg (Scheme.Modules.Hom.app · U) hφ) m
  rwa [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Modules.Hom.zero_app,
    AddCommGrpCat.zero_apply] at hm

/-- `I` is the kernel of the restriction `𝒪_X ⟶ ι_* 𝒪_{V(I)}`. -/
def isLimitKernelForkSheafι :
    IsLimit (KernelFork.ofι I.sheafι I.sheafι_toPushforwardSubscheme) :=
  KernelFork.IsLimit.ofι _ _
    -- The components of a composite, and of the zero morphism, are computed sectionwise.
    (fun φ hφ ↦ I.sheafLift φ fun U s ↦
      (I.subschemeι_app_eq_zero_iff).mp
        (ConcreteCategory.congr_hom (congrArg (fun η ↦ Scheme.Modules.Hom.app η U) hφ) s))
    (fun φ hφ ↦ I.sheafLift_ι _ _)
    (fun φ hφ m hm ↦ by
      rw [← cancel_mono I.sheafι, sheafLift_ι]
      exact hm)

/-- The restriction `𝒪_X ⟶ ι_* 𝒪_{V(I)}` is an epimorphism: on an affine open it is the
quotient map `Γ(X, U) ⟶ Γ(X, U) ⧸ I(U)`, and affine opens form a basis. -/
instance epi_toPushforwardSubscheme : Epi I.toPushforwardSubscheme :=
  Scheme.Modules.Hom.epi_of_surjective_on_affineOpens _ fun U hU ↦
    I.subschemeι_app_surjective ⟨U, hU⟩

/-- **The exact sequence of a closed subscheme**
`0 ⟶ I ⟶ 𝒪_X ⟶ ι_* 𝒪_{V(I)} ⟶ 0`. -/
theorem shortExact_toPushforwardSubscheme :
    (ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).ShortExact where
  exact := ShortComplex.exact_of_f_is_kernel _ I.isLimitKernelForkSheafι
  mono_f := inferInstanceAs (Mono I.sheafι)
  epi_g := I.epi_toPushforwardSubscheme

section PushforwardSubschemeMap

/-! ### Restriction to a smaller closed subscheme -/

variable {I} {J : X.IdealSheafData}

/-- For `I ≤ J`, the restriction `ι_* 𝒪_{V(I)} ⟶ ι_* 𝒪_{V(J)}` of functions on `V(I)` to the
smaller closed subscheme `V(J)`. It is the morphism through which the restriction
`𝒪_X ⟶ ι_* 𝒪_{V(J)}` factors (`toPushforwardSubscheme_pushforwardSubschemeMap`). -/
def pushforwardSubschemeMap (h : I ≤ J) : I.pushforwardSubscheme ⟶ J.pushforwardSubscheme :=
  (CokernelCofork.IsColimit.desc' I.shortExact_toPushforwardSubscheme.gIsCokernel
    J.toPushforwardSubscheme (sheafι_toPushforwardSubscheme_of_le h)).val

/-- Restricting functions from `X` to `V(I)` and then to `V(J)` is restricting them to `V(J)`. -/
@[reassoc (attr := simp)]
lemma toPushforwardSubscheme_pushforwardSubschemeMap (h : I ≤ J) :
    I.toPushforwardSubscheme ≫ pushforwardSubschemeMap h = J.toPushforwardSubscheme :=
  (CokernelCofork.IsColimit.desc' I.shortExact_toPushforwardSubscheme.gIsCokernel
    J.toPushforwardSubscheme (sheafι_toPushforwardSubscheme_of_le h)).property

/-- The restriction `ι_* 𝒪_{V(I)} ⟶ ι_* 𝒪_{V(J)}` is an epimorphism. -/
instance epi_pushforwardSubschemeMap (h : I ≤ J) : Epi (pushforwardSubschemeMap h) :=
  have : Epi (I.toPushforwardSubscheme ≫ pushforwardSubschemeMap h) := by
    rw [toPushforwardSubscheme_pushforwardSubschemeMap]
    infer_instance
  epi_of_epi I.toPushforwardSubscheme _

variable (I) in
/-- Restricting functions from `V(I)` to `V(I)` is the identity. -/
@[simp]
lemma pushforwardSubschemeMap_refl : pushforwardSubschemeMap (le_refl I) = 𝟙 _ := by
  rw [← cancel_epi I.toPushforwardSubscheme, toPushforwardSubscheme_pushforwardSubschemeMap,
    Category.comp_id]

/-- Restriction from `V(I)` to `V(J)` and then to `V(K)` is restriction to `V(K)`. -/
@[reassoc (attr := simp)]
lemma pushforwardSubschemeMap_comp {K : X.IdealSheafData} (h : I ≤ J) (h' : J ≤ K) :
    pushforwardSubschemeMap h ≫ pushforwardSubschemeMap h' =
      pushforwardSubschemeMap (h.trans h') := by
  rw [← cancel_epi I.toPushforwardSubscheme, toPushforwardSubscheme_pushforwardSubschemeMap_assoc,
    toPushforwardSubscheme_pushforwardSubschemeMap, toPushforwardSubscheme_pushforwardSubschemeMap]

/-- On sections over `U`, the restriction `ι_* 𝒪_{V(I)} ⟶ ι_* 𝒪_{V(J)}` is the pullback of
functions along the inclusion `V(J) ⟶ V(I)` of closed subschemes. -/
lemma pushforwardSubschemeMap_app (h : I ≤ J) (U : X.Opens)
    (s : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U)) :
    (pushforwardSubschemeMap h).app U s =
      (inclusion h).appLE (I.subschemeι ⁻¹ᵁ U) (J.subschemeι ⁻¹ᵁ U)
        (le_of_eq (by rw [← Scheme.Hom.comp_preimage, inclusion_subschemeι])) s := by
  -- The pullback of functions along `inclusion h`, pushed forward to `X`, is a morphism `ψ`
  -- with the same composite from `𝒪_X` as `pushforwardSubschemeMap h`.
  have hab : inclusion h ≫ I.subschemeι = J.subschemeι := inclusion_subschemeι h
  let ψ : I.pushforwardSubscheme ⟶ J.pushforwardSubscheme :=
    (Scheme.Modules.pushforward I.subschemeι).map
        (SheafOfModules.unitToPushforwardObjUnit (inclusion h).toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp (inclusion h) I.subschemeι).hom.app
        (SheafOfModules.unit J.subscheme.ringCatSheaf) ≫
      (Scheme.Modules.pushforwardCongr hab).hom.app (SheafOfModules.unit J.subscheme.ringCatSheaf)
  have happ (V : X.Opens) (t : Γ(I.subscheme, I.subschemeι ⁻¹ᵁ V)) :
      ψ.app V t = (inclusion h).appLE (I.subschemeι ⁻¹ᵁ V) (J.subschemeι ⁻¹ᵁ V)
        (le_of_eq (by rw [← Scheme.Hom.comp_preimage, hab])) t :=
    TauCeti.AlgebraicGeometry.pushforward_composite_app (inclusion h) I.subschemeι J.subschemeι hab
      (SheafOfModules.unit J.subscheme.ringCatSheaf) (SheafOfModules.unit I.subscheme.ringCatSheaf)
      (SheafOfModules.unitToPushforwardObjUnit (inclusion h).toRingCatSheafHom) V t
  have hψ : pushforwardSubschemeMap h = ψ := by
    refine (cancel_epi I.toPushforwardSubscheme).mp
      ((toPushforwardSubscheme_pushforwardSubschemeMap h).trans ?_)
    refine (Scheme.Modules.hom_ext _ _ fun V ↦ ConcreteCategory.hom_ext _ _ fun t ↦ ?_).symm
    have hle : J.subschemeι ⁻¹ᵁ V ≤ inclusion h ⁻¹ᵁ I.subschemeι ⁻¹ᵁ V :=
      le_of_eq (by rw [← Scheme.Hom.comp_preimage, hab])
    have hcomp : I.subschemeι.app V ≫ (inclusion h).appLE (I.subschemeι ⁻¹ᵁ V)
        (J.subschemeι ⁻¹ᵁ V) hle = J.subschemeι.app V :=
      (Scheme.Hom.comp_appLE (inclusion h) I.subschemeι V (J.subschemeι ⁻¹ᵁ V) hle).symm.trans
        (by simpa only [hab] using Scheme.Hom.appLE_eq_app (f := J.subschemeι) (U := V))
    exact (congrArg (ψ.app V) (I.toPushforwardSubscheme_app t)).trans ((happ V _).trans
      ((DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomp) t).trans
        (J.toPushforwardSubscheme_app t).symm))
  exact (congrArg (fun f ↦ f.app U s) hψ).trans (happ U s)

end PushforwardSubschemeMap

/-- The direct image `ι_* 𝒪_{V(I)}` is quasi-coherent, as `ι` is affine. -/
-- Instance search does not find `Scheme.Modules.isQuasicoherent_pushforward` for it.
instance isQuasicoherent_pushforwardSubscheme : I.pushforwardSubscheme.IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_pushforward _ I.subschemeι

/-- An ideal sheaf is quasi-coherent: it is the kernel of the morphism `𝒪_X ⟶ ι_* 𝒪_{V(I)}`
between quasi-coherent sheaves, the target being quasi-coherent as `ι` is affine. -/
instance isQuasicoherent_sheaf : I.sheaf.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (IsLimit.conePointUniqueUpToIso (kernelIsKernel _) I.isLimitKernelForkSheafι)
    (Scheme.Modules.isQuasicoherent_kernel (N := I.pushforwardSubscheme) I.toPushforwardSubscheme)

/-- On a locally Noetherian scheme an ideal sheaf is of finite type: over an affine open `U` its
sections form an ideal of the Noetherian ring `Γ(X, U)`. -/
instance isFiniteType_sheaf [IsLocallyNoetherian X] : I.sheaf.IsFiniteType :=
  Scheme.Modules.isFiniteType_of_finite_sections I.sheaf fun U hU ↦ by
    have := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    -- The sections of `𝒪_X` over `U` are the ring `Γ(X, U)` itself, as a module over itself.
    have : _root_.IsNoetherian Γ(X, U)
        ((Scheme.Modules.sectionsFunctor U).obj (SheafOfModules.unit X.ringCatSheaf)) :=
      inferInstanceAs (IsNoetherianRing Γ(X, U))
    exact Module.Finite.of_injective
      ((Scheme.Modules.sectionsFunctor U).map I.sheafι).hom (I.sheafι_app_injective U)

end

end AlgebraicGeometry.Scheme.IdealSheafData
