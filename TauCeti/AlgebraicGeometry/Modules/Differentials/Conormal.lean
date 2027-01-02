/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Conormal

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Modules.Differentials.ClosedImmersion
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
import TauCeti.RingTheory.Kaehler.Conormal

/-!
# The conormal sequence of a closed subscheme

Let `X` be a scheme over `Spec R`, let `I` be an ideal sheaf on `X`, and let `i : Z ⟶ X` be the
closed subscheme `I.subscheme` it cuts out. The *conormal sequence* is the sequence of
`𝒪_Z`-modules

`i^* I ⟶ i^* Ω_{X/R} ⟶ Ω_{Z/R} ⟶ 0`.

Its first term `i^* I` is the conormal sheaf `I/I²`. The first map sends the class of a local
section `f` of `I` to the restriction of its differential `df`; it is `𝒪_X`-linear by the Leibniz
rule, because `f` vanishes on `Z`. The second map is the cotangent map of `i`, which is
surjective. The sequence is exact at `i^* Ω_{X/R}` with no hypothesis
([Stacks, Tag 01UZ](https://stacks.math.columbia.edu/tag/01UZ)), and when `Z` is smooth over `R`
the first map is injective, so the sequence is short exact. For a smooth curve `C` on a
smooth surface `S`, this short exact sequence is the input for the adjunction formula
`ω_C ≅ ω_S ⊗ 𝒪_S(C)|_C`.

On an affine open `U` of `X` with `A = Γ(X, U)` and `B = Γ(Z, i⁻¹ U) = A/J`, the sections of the
sequence over `i⁻¹ U` are the algebraic conormal sequence `J/J² → B ⊗[A] Ω[A⁄R] → Ω[B⁄R] → 0`,
which is exact by `KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange`, and whose first
map is injective for `B` formally smooth over `R` by
`KaehlerDifferential.kerCotangentToTensor_injective_of_formallySmooth`. The sheaf statements
follow because the opens `i⁻¹ U` form a basis of `Z`.

## Main declarations

* `AlgebraicGeometry.Scheme.IdealSheafData.conormalMap`: the conormal map
  `i^* I ⟶ i^* Ω_{X/R}`, characterized on pulled-back sections by
  `AlgebraicGeometry.Scheme.IdealSheafData.conormalMap_app_pullbackSections`. It is the general
  conormal map `AlgebraicGeometry.Scheme.Hom.conormalMap` for `s = i` and the structure morphism
  `X ⟶ Spec R`, followed by the pullback along `i` of
  `AlgebraicGeometry.Scheme.relativeDifferentialsOverSpecIso`. See
  `AlgebraicGeometry.Scheme.IdealSheafData.conormalMap_comp_map_relativeDifferentialsOverSpecIso_hom`.
* `AlgebraicGeometry.Scheme.IdealSheafData.conormalSequence`: the short complex
  `i^* I ⟶ i^* Ω_{X/R} ⟶ Ω_{Z/R}`.
* `AlgebraicGeometry.Scheme.IdealSheafData.exact_conormalSequence`: it is exact.
* `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_conormalSequence`: it is short exact when
  `Z` is smooth over `R`.

## References

* [Stacks Project, Tag 01UZ](https://stacks.math.columbia.edu/tag/01UZ), the conormal sequence
  of an immersion.
* [Stacks Project, Tag 031I](https://stacks.math.columbia.edu/tag/031I), injectivity of the
  conormal map for a formally smooth quotient.
* R. Hartshorne, *Algebraic Geometry*, II, Proposition 8.12 and Theorem 8.17.
* Adapted from the conormal sequence in
  [QPainleve](https://github.com/q-painleve-lean/QPainleve/blob/fbf24d0498f093cb364f38006b99a5182db89c71/QPainleve/AlgebraicGeometry/Modules/Differentials/Conormal.lean)
  (Apache-2.0).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
open Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData) (R : Type u) [CommRing R]
  [X.Over (Spec (.of R))]

local notation "i" => I.subschemeι
local notation "Ωₓ" => X.relativeDifferentials R

/-- The conormal map of a closed subscheme sends the pullback of a local ideal section
to its differential in the restricted ambient cotangent sheaf. It is the conormal map
`AlgebraicGeometry.Scheme.Hom.conormalMap` over `Spec R`, carried over to the differentials
over `R`. -/
def conormalMap : (pullback i).obj I.sheaf ⟶ (pullback i).obj Ωₓ :=
  (i).conormalMap (X ↘ Spec (.of R)) I.ker_subschemeι.ge ≫
    (pullback i).map (X.relativeDifferentialsOverSpecIso R).hom

/-- The conormal map over `Spec R`, for the differentials of the structure morphism, corresponds
to the conormal map for the differentials over `R`. -/
@[reassoc (attr := simp)]
theorem conormalMap_comp_map_relativeDifferentialsOverSpecIso_hom :
    (i).conormalMap (X ↘ Spec (.of R)) I.ker_subschemeι.ge ≫
        (pullback i).map (X.relativeDifferentialsOverSpecIso R).hom =
      I.conormalMap R := by
  rw [conormalMap]

/-- Over an open `V ≤ i⁻¹ U`, the conormal map takes the class of an ideal section over `U` to the
restricted differential of its image in the structure sheaf. -/
@[simp]
theorem conormalMap_app_pullbackSectionsLE (U : X.Opens) (V : I.subscheme.Opens)
    (hV : V ≤ i ⁻¹ᵁ U) (s : Γ(I.sheaf, U)) :
    (I.conormalMap R).app V ((i).pullbackSectionsLE I.sheaf U V hV s) =
      (i).pullbackSectionsLE Ωₓ U V hV ((X.universalDerivation R).d (I.sheafι.app U s)) := by
  rw [conormalMap, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.conormalMap_app_pullbackSectionsLE]
  -- `d s` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact ((i).pullbackSectionsLE_naturality _ U V hV _ _).trans
    (congrArg ((i).pullbackSectionsLE Ωₓ U V hV) ((Scheme.Modules.Hom.app_apply _ U _).trans
      (X.relativeDifferentialsOverSpecIso_hom_app_d R (U := op U) _)))

/-- The conormal map takes the class of a local ideal section to the restricted differential
of its image in the structure sheaf. -/
@[simp]
theorem conormalMap_app_pullbackSections (U : X.Opens) (s : Γ(I.sheaf, U)) :
    (I.conormalMap R).app (i ⁻¹ᵁ U) ((i).pullbackSections I.sheaf U s) =
      (i).pullbackSections Ωₓ U ((X.universalDerivation R).d (I.sheafι.app U s)) := by
  rw [← Scheme.Hom.pullbackSectionsLE_self, conormalMap_app_pullbackSectionsLE]
  -- `d s` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact (i).pullbackSectionsLE_self Ωₓ U _

section Affine

variable (U : X.affineOpens)

local notation3 (prettyPrint := false) "V" => (i ⁻¹ᵁ U.val)
local notation3 (prettyPrint := false) "A" => Γ(X, U.val)
local notation3 (prettyPrint := false) "B" => Γ(I.subscheme, V)
local notation3 (prettyPrint := false) "J" => RingHom.ker (algebraMap A B)

private local instance preimageSectionsAlgebra : Algebra A B :=
  ((i).appLE U.val V le_rfl).hom.toAlgebra
private local instance ambientSectionsBaseAlgebra : Algebra R A :=
  ((X.baseRingToStructurePresheaf R).app (op U.val)).hom.toAlgebra
private local instance subschemeSectionsBaseAlgebra : Algebra R B :=
  ((I.subscheme.baseRingToStructurePresheaf R).app (op V)).hom.toAlgebra

private local instance preimageSectionsScalarTower : IsScalarTower R A B :=
  Scheme.Modules.isScalarTower_baseRingToStructurePresheaf_appLE R i U.val V le_rfl

private theorem algebraMap_sections_apply (a : A) : algebraMap A B a = (i).app U.val a := by
  rw [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE]

private theorem surjective_algebraMap_sections : Function.Surjective (algebraMap A B) := by
  intro b
  obtain ⟨a, ha⟩ := I.subschemeι_app_surjective U b
  exact ⟨a, (I.algebraMap_sections_apply U a).trans ha⟩

private def idealSectionsEquiv : Γ(I.sheaf, U.val) ≃ₗ[A] J :=
  (I.sheafSectionsEquiv U.val).trans (LinearEquiv.ofEq _ _ (by
    rw [RingHom.algebraMap_toAlgebra, ← Scheme.Hom.app_eq_appLE, I.sections_eq_ideal U,
      I.ker_subschemeι_app U]))

private def quotientEquivSections : (A ⧸ J) ≃ₗ[A] B :=
  (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B)
    (I.surjective_algebraMap_sections U)).toLinearEquiv

private local instance pullbackIdealSectionsModule : Module A Γ((pullback i).obj I.sheaf, V) :=
  Module.compHom _ (algebraMap A B)
private local instance pullbackIdealSectionsScalarTower :
    IsScalarTower A B Γ((pullback i).obj I.sheaf, V) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

private def affinePullbackIdeal :
    Γ(I.sheaf, U.val) →ₗ[A] Γ((pullback i).obj I.sheaf, V) where
  toFun := (i).pullbackSectionsLE I.sheaf U.val V le_rfl
  map_add' := map_add _
  map_smul' := (i).pullbackSectionsLE I.sheaf U.val V le_rfl |>.map_smulₛₗ

private theorem isBaseChange_affinePullbackIdeal : IsBaseChange B (I.affinePullbackIdeal U) :=
  (i).isBaseChange_pullbackSectionsLE I.sheaf U.property (U.property.preimage i) le_rfl
    (fun _ ↦ rfl) _ (fun _ ↦ rfl)

private def affineConormalEquiv :
    Ideal.Cotangent J ≃ₗ[A] Γ((pullback i).obj I.sheaf, V) :=
  (TensorProduct.quotTensorEquivQuotSMul J J).symm.trans
    ((TensorProduct.congr (I.quotientEquivSections U) (I.idealSectionsEquiv U).symm).trans
      ((I.isBaseChange_affinePullbackIdeal U).equiv.restrictScalars A))

private theorem affineConormalEquiv_toCotangent (s : Γ(I.sheaf, U.val)) :
    I.affineConormalEquiv U (Ideal.toCotangent J (I.idealSectionsEquiv U s)) =
      (i).pullbackSections I.sheaf U.val s := by
  have h₁ : I.quotientEquivSections U 1 = 1 :=
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A B)
      (I.surjective_algebraMap_sections U)).map_one
  have h₂ (y : J) :
      (TensorProduct.quotTensorEquivQuotSMul J J).symm (Ideal.toCotangent J y) = 1 ⊗ₜ[A] y :=
    TensorProduct.quotTensorEquivQuotSMul_symm_mk J y
  simp only [affineConormalEquiv, LinearEquiv.trans_apply, h₂, TensorProduct.congr_tmul, h₁,
    LinearEquiv.restrictScalars_apply, LinearEquiv.symm_apply_apply, IsBaseChange.equiv_tmul,
    one_smul]
  exact Scheme.Hom.pullbackSectionsLE_self i I.sheaf U.val s

private theorem conormalMap_app_affineConormalEquiv (x : Ideal.Cotangent J) :
    (I.conormalMap R).app V (I.affineConormalEquiv U x) =
      pullbackRelativeDifferentialsSectionsEquiv R i U ⟨V, U.property.preimage i⟩ le_rfl
        (KaehlerDifferential.kerCotangentToTensor R A B x) := by
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective J x
  obtain ⟨s, rfl⟩ := (I.idealSectionsEquiv U).surjective x
  rw [affineConormalEquiv_toCotangent, conormalMap_app_pullbackSections,
    KaehlerDifferential.kerCotangentToTensor_toCotangent,
    pullbackRelativeDifferentialsSectionsEquiv_tmul_D, one_smul,
    idealSectionsEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    coe_sheafSectionsEquiv_apply]
  -- `d s` is typed as a section of `.val`, which is by definition a section of `.presheaf`.
  exact (Scheme.Hom.pullbackSectionsLE_self i Ωₓ U.val
    ((X.universalDerivation R).d (X := op U.val) (I.sheafι.app U.val s))).symm

private theorem conormalMap_exact_on_affine :
    Function.Exact ((I.conormalMap R).app V) ((cotangentMap R i).app V) := by
  intro y
  let e := pullbackRelativeDifferentialsSectionsEquiv R i U ⟨V, U.property.preimage i⟩ le_rfl
  obtain ⟨ω, rfl⟩ := e.surjective y
  rw [cotangentMap_app_pullbackRelativeDifferentialsSectionsEquiv R i U
    ⟨V, U.property.preimage i⟩ le_rfl, ← map_zero (relativeDifferentialsSectionsEquiv R _
    ⟨V, U.property.preimage i⟩), (relativeDifferentialsSectionsEquiv R _
    ⟨V, U.property.preimage i⟩).injective.eq_iff,
    KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange R A B
      (I.surjective_algebraMap_sections U) ω]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨I.affineConormalEquiv U x, I.conormalMap_app_affineConormalEquiv R U x⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := (I.affineConormalEquiv U).surjective y
    rw [conormalMap_app_affineConormalEquiv] at hy
    exact ⟨x, e.injective hy⟩

private theorem conormalMap_injective_on_affine [Smooth (I.subscheme ↘ Spec (.of R))] :
    Function.Injective ((I.conormalMap R).app V) := by
  have hSmooth : Algebra.Smooth R B :=
    RingHom.smooth_algebraMap.mp (smooth_baseRingToStructurePresheaf_app R (U.property.preimage i))
  let := hSmooth.formallySmooth
  intro x y h
  obtain ⟨a, rfl⟩ := (I.affineConormalEquiv U).surjective x
  obtain ⟨b, rfl⟩ := (I.affineConormalEquiv U).surjective y
  rw [conormalMap_app_affineConormalEquiv, conormalMap_app_affineConormalEquiv] at h
  exact congrArg (I.affineConormalEquiv U)
    (KaehlerDifferential.kerCotangentToTensor_injective_of_formallySmooth
      (I.surjective_algebraMap_sections U)
      ((pullbackRelativeDifferentialsSectionsEquiv R i U
        ⟨V, U.property.preimage i⟩ le_rfl).injective h))

end Affine

/-- Differentiating a section of the ideal gives zero in the differentials of its
closed subscheme. -/
@[reassoc (attr := simp)]
theorem conormalMap_comp_cotangentMap :
    I.conormalMap R ≫ cotangentMap R i = 0 := by
  let C := (i).commSq_specMap_algebraMap_self R
  rw [cotangentMap_eq_relativeDifferentialsPullbackHom R i C, conormalMap, Category.assoc,
    ← C.relativeDifferentialsPullbackHom_comp_relativeDifferentialsOverSpecIso_hom,
    C.conormalMap_comp_relativeDifferentialsPullbackHom_assoc, Limits.zero_comp]

/-- The conormal sequence of a closed subscheme over the base ring. -/
abbrev conormalSequence : ShortComplex I.subscheme.Modules :=
  ShortComplex.mk (I.conormalMap R) (cotangentMap R i) (I.conormalMap_comp_cotangentMap R)

open CategoryTheory.Limits in
private theorem conormalKernelLift_ι_app (V : I.subscheme.Opens)
    (x : Γ((Scheme.Modules.pullback i).obj I.sheaf, V)) :
    (kernel.ι (cotangentMap R i)).app V
        ((kernel.lift (cotangentMap R i) (I.conormalMap R)
          (I.conormalMap_comp_cotangentMap R)).app V x) = (I.conormalMap R).app V x := by
  have h := congrArg (fun f ↦ f.app V)
    (kernel.lift_ι (cotangentMap R i) (I.conormalMap R) (I.conormalMap_comp_cotangentMap R))
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using
    ConcreteCategory.congr_hom h x

open CategoryTheory.Limits in
private theorem surjective_conormalKernelLift_app (U : X.affineOpens) :
    Function.Surjective ((kernel.lift (cotangentMap R i) (I.conormalMap R)
      (I.conormalMap_comp_cotangentMap R)).app (i ⁻¹ᵁ U.val)) := by
  let V := i ⁻¹ᵁ U.val
  let g := cotangentMap R i
  intro y
  have hy : g.app V ((kernel.ι g).app V y) = 0 := by
    have h := congrArg (fun f ↦ f.app V) (kernel.condition g)
    rw [Scheme.Modules.Hom.comp_app, Hom.zero_app] at h
    simpa only [ConcreteCategory.comp_apply, AddCommGrpCat.hom_zero, zero_apply] using
      ConcreteCategory.congr_hom h y
  obtain ⟨x, hx⟩ := (I.conormalMap_exact_on_affine R U _).mp hy
  exact ⟨x, (kernel.ι g).app_injective_of_mono V
    ((I.conormalKernelLift_ι_app R V x).trans hx)⟩

/-- The conormal sequence of a closed subscheme is exact at the restricted ambient
differentials, without a smoothness assumption. -/
theorem exact_conormalSequence : (I.conormalSequence R).Exact := by
  apply (I.conormalSequence R).exact_iff_epi_kernel_lift.mpr
  exact Scheme.Modules.Hom.epi_of_surjective_app_of_isBasis _
    ((i).isBasis_range_preimage_affineOpens_of_isInducing (i).isEmbedding.isInducing)
    (I.surjective_conormalKernelLift_app R)

open CategoryTheory.Limits in
/-- When the closed subscheme is smooth over the base, its conormal sequence is short
exact. The ambient scheme need not be smooth. -/
theorem shortExact_conormalSequence [Smooth (I.subscheme ↘ Spec (.of R))] :
    (I.conormalSequence R).ShortExact := by
  let g := cotangentMap R i
  let l := kernel.lift g (I.conormalMap R) (I.conormalMap_comp_cotangentMap R)
  have : IsIso l := by
    apply Scheme.Modules.Hom.isIso_of_isBasis l
      ((i).isBasis_range_preimage_affineOpens_of_isInducing (i).isEmbedding.isInducing)
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨fun x y h ↦ I.conormalMap_injective_on_affine R U ?_,
      I.surjective_conormalKernelLift_app R U⟩
    exact (I.conormalKernelLift_ι_app R _ x).symm.trans
      ((congrArg ((kernel.ι g).app _) h).trans (I.conormalKernelLift_ι_app R _ y))
  refine ShortComplex.ShortExact.mk' (I.exact_conormalSequence R) ?_ ?_
  · -- The first arrow is the kernel lift followed by the kernel inclusion.
    have : Mono (l ≫ kernel.ι g) := inferInstance
    rwa [kernel.lift_ι] at this
  · exact epi_cotangentMap_of_isClosedImmersion R i

end AlgebraicGeometry.Scheme.IdealSheafData
