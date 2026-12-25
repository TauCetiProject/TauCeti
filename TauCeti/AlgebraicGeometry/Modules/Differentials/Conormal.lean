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
public import TauCeti.AlgebraicGeometry.NormalCone.Basic

import Mathlib.LinearAlgebra.TensorProduct.Quotient
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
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
  `AlgebraicGeometry.Scheme.IdealSheafData.conormalMap_app_pullbackSections`.
* `AlgebraicGeometry.Scheme.IdealSheafData.conormalSequence`: the short complex
  `i^* I ⟶ i^* Ω_{X/R} ⟶ Ω_{Z/R}`.
* `AlgebraicGeometry.Scheme.IdealSheafData.exact_conormalSequence`: it is exact.
* `AlgebraicGeometry.Scheme.IdealSheafData.shortExact_conormalSequence`: it is short exact when
  `Z` is smooth over `R`.
* `AlgebraicGeometry.Scheme.Hom.conormalMap`: the conormal map `C_i ⟶ i^* Ω_{X/R}` of a closed
  immersion `i : Y ⟶ X`, obtained from that of its ideal sheaf through `Y ≅ V(ker i)`, and killed
  by the cotangent map (`AlgebraicGeometry.Scheme.Hom.conormalMap_comp_cotangentMap`). It sends
  the class of a local section of `ker i` to the restriction of its differential
  (`AlgebraicGeometry.Scheme.Hom.conormalMap_app_pullbackSections`).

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

private def conormalMapAdjointApp (U : X.Opens) :
    Γ(I.sheaf, U) →ₗ[Γ(X, U)] Γ((pushforward i).obj ((pullback i).obj Ωₓ), U) where
  toFun s := (i).pullbackSections Ωₓ U ((X.universalDerivation R).d (I.sheafι.app U s))
  map_add' s t := by
    rw [map_add]
    exact (congrArg _ ((X.universalDerivation R).d.map_add _ _)).trans (map_add _ _ _)
  map_smul' a s := by
    let x : Γ(X, U) := I.sheafι.app U s
    have hx : (i).app U x = 0 := I.subschemeι_app_sheafι_app U s
    have h : (I.sheafι.app U (a • s) : Γ(X, U)) = a * x :=
      Scheme.Modules.Hom.app_smul I.sheafι (U := U) a s
    let d : Γ(X, U) →+ Γ(Ωₓ, U) := (X.universalDerivation R).d
    let p := (i).pullbackSections Ωₓ U
    -- Scalars on the pushforward act through restriction of functions.
    change p (d (I.sheafι.app U (a • s))) = (i).app U a • p (d x)
    have hd : d (a * x) = a • d x + x • d a :=
      (X.universalDerivation R).d_mul (X := op U) a x
    rw [h, hd, map_add, p.map_smulₛₗ, p.map_smulₛₗ]
    simp [hx]

private def conormalMapAdjoint : I.sheaf ⟶ (pushforward i).obj ((pullback i).obj Ωₓ) where
  val :=
    { app := fun U ↦ ConcreteCategory.ofHom (I.conormalMapAdjointApp R U.unop)
      naturality := fun {U V} f ↦ by
        ext s
        -- Both restriction maps here are the underlying maps of presheaves.
        change (i).pullbackSections Ωₓ V.unop
            ((X.universalDerivation R).d (I.sheafι.app V.unop (I.sheaf.presheaf.map f s))) =
          ((pullback i).obj Ωₓ).presheaf.map ((TopologicalSpace.Opens.map (i).base).map f.unop).op
            ((i).pullbackSections Ωₓ U.unop ((X.universalDerivation R).d (I.sheafι.app U.unop s)))
        symm
        exact (i).pullbackSections_restrict Ωₓ U.unop f.unop _ |>.trans
          (congrArg ((i).pullbackSections Ωₓ V.unop)
            (((X.universalDerivation R).d_map f _).symm.trans
              (congrArg (X.universalDerivation R).d (I.sheafι_app_map f.unop s).symm))) }

/-- The conormal map of a closed subscheme sends the pullback of a local ideal section
to its differential in the restricted ambient cotangent sheaf. -/
def conormalMap : (pullback i).obj I.sheaf ⟶ (pullback i).obj Ωₓ :=
  ((pullbackPushforwardAdjunction i).homEquiv _ _).symm (I.conormalMapAdjoint R)

/-- The conormal map takes the class of a local ideal section to the restricted differential
of its image in the structure sheaf. -/
@[simp]
theorem conormalMap_app_pullbackSections (U : X.Opens) (s : Γ(I.sheaf, U)) :
    (I.conormalMap R).app (i ⁻¹ᵁ U) ((i).pullbackSections I.sheaf U s) =
      (i).pullbackSections Ωₓ U ((X.universalDerivation R).d (I.sheafι.app U s)) := by
  have h := (pullbackPushforwardAdjunction i).homEquiv I.sheaf
    ((pullback i).obj Ωₓ) |>.apply_symm_apply (I.conormalMapAdjoint R)
  rw [Adjunction.homEquiv_unit] at h
  rw [Scheme.Hom.pullbackSections_apply]
  have h' := congrArg (fun f : I.sheaf ⟶ (pushforward i).obj ((pullback i).obj Ωₓ) ↦ f.app U) h
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h'
  exact ConcreteCategory.congr_hom h' s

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
  let adj := pullbackPushforwardAdjunction i
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right]
  have hzero : adj.homEquiv I.sheaf (I.subscheme.relativeDifferentials R) 0 = 0 := by
    rw [Adjunction.homEquiv_unit, Functor.map_zero, CategoryTheory.Limits.comp_zero]
  rw [hzero]
  have hAdj : adj.homEquiv I.sheaf ((pullback i).obj Ωₓ) (I.conormalMap R) =
      I.conormalMapAdjoint R := Equiv.apply_symm_apply _ _
  rw [hAdj]
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro s
  -- A section of the pushforward over U is a section over the inverse image of U.
  change (cotangentMap R i).app (i ⁻¹ᵁ U) ((i).pullbackSections Ωₓ U
    ((X.universalDerivation R).d (I.sheafι.app U s))) = 0
  let d : Γ(I.subscheme, i ⁻¹ᵁ U) →+ Γ(I.subscheme.relativeDifferentials R, i ⁻¹ᵁ U) :=
    (I.subscheme.universalDerivation R).d
  exact (cotangentMap_app_pullbackSections_d R i U (I.sheafι.app U s)).trans
    ((congrArg d (I.subschemeι_app_sheafι_app U s)).trans d.map_zero)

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
  refine ⟨x, ?_⟩
  apply (ModuleCat.mono_iff_injective ((sectionsFunctor V).map (kernel.ι g))).mp inferInstance
  exact (I.conormalKernelLift_ι_app R V x).trans hx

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

namespace AlgebraicGeometry.Scheme.Hom

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))] (i : Y ⟶ X)
  [IsClosedImmersion i]

/-- The conormal map `C_i ⟶ i^* Ω_{X/R}` of a closed immersion `i : Y ⟶ X`, sending the class of
a local function vanishing on `Y` to the restriction of its differential. It is the conormal map
of the ideal sheaf of `i`, pulled back along the isomorphism from `Y` to the closed subscheme cut
out by `i`, composed with the identifications of the conormal sheaf of `i` with `i^* (ker i)` and
of pullbacks along `i = (Y ≅ V(ker i)) ≫ (V(ker i) ⟶ X)`. -/
def conormalMap : i.conormal.obj ⟶ (Modules.pullback i).obj (X.relativeDifferentials R) :=
  i.conormalObjIsoPullbackKer.hom ≫
    ((Modules.pullbackCongr i.toImage_imageι.symm).app i.ker.sheaf).hom ≫
    ((Modules.pullbackComp i.toImage i.imageι).app i.ker.sheaf).inv ≫
    (Modules.pullback i.toImage).map (i.ker.conormalMap R) ≫
    ((Modules.pullbackComp i.toImage i.imageι).app (X.relativeDifferentials R)).hom ≫
    ((Modules.pullbackCongr i.toImage_imageι).app (X.relativeDifferentials R)).hom

/-- The conormal map of a closed immersion `i` is the conormal map of the ideal sheaf of `i`,
pulled back along `Y ⟶ V(ker i)` and composed with the comparison isomorphisms. -/
theorem conormalMap_def :
    i.conormalMap R = i.conormalObjIsoPullbackKer.hom ≫
      ((Modules.pullbackCongr i.toImage_imageι.symm).app i.ker.sheaf).hom ≫
      ((Modules.pullbackComp i.toImage i.imageι).app i.ker.sheaf).inv ≫
      (Modules.pullback i.toImage).map (i.ker.conormalMap R) ≫
      ((Modules.pullbackComp i.toImage i.imageι).app (X.relativeDifferentials R)).hom ≫
      ((Modules.pullbackCongr i.toImage_imageι).app (X.relativeDifferentials R)).hom :=
  (rfl)

/-- After the comparison `C_i ≅ i^* (ker i)`, the conormal map of a closed immersion `i` is the
conormal map of the ideal sheaf of `i`, pulled back along `Y ⟶ V(ker i)` and composed with the
identifications of pullbacks along `i = (Y ≅ V(ker i)) ≫ (V(ker i) ⟶ X)`. -/
theorem conormalObjIsoPullbackKer_inv_comp_conormalMap :
    (i.conormalObjIsoPullbackKer.inv ≫ i.conormalMap R :
      (Modules.pullback i).obj i.ker.sheaf ⟶ (Modules.pullback i).obj (X.relativeDifferentials R)) =
      ((Modules.pullbackCongr i.toImage_imageι.symm).app i.ker.sheaf).hom ≫
        ((Modules.pullbackComp i.toImage i.imageι).app i.ker.sheaf).inv ≫
        (Modules.pullback i.toImage).map (i.ker.conormalMap R) ≫
        ((Modules.pullbackComp i.toImage i.imageι).app (X.relativeDifferentials R)).hom ≫
        ((Modules.pullbackCongr i.toImage_imageι).app (X.relativeDifferentials R)).hom := by
  rw [conormalMap_def]
  exact Iso.inv_hom_id_assoc _ _

/-- The conormal map of a closed immersion `i` sends the class in the conormal sheaf of a local
section `s` of the ideal sheaf of `i` to the restriction along `i` of its differential `ds`. -/
theorem conormalMap_app_pullbackSections (U : X.Opens) (s : Γ(i.ker.sheaf, U)) :
    -- The conormal sheaf is typed as a sheaf of modules, so `Modules.Hom.app` is not found by
    -- dot notation on these morphisms.
    Modules.Hom.app (i.conormalMap R) (i ⁻¹ᵁ U)
        (Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ U)
          (i.pullbackSections i.ker.sheaf U s)) =
      i.pullbackSections (X.relativeDifferentials R) U
        ((X.universalDerivation R).d (i.ker.sheafι.app U s)) := by
  have hV : i ⁻¹ᵁ U ≤ i.toImage ⁻¹ᵁ (i.imageι ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, i.toImage_imageι]
  -- Rewriting `conormalMap_def` inside the sections is not type-correct, because the conormal
  -- sheaf is typed as a sheaf of modules, so the composite is computed as a morphism first.
  refine (ConcreteCategory.congr_hom (congrArg (Modules.Hom.app · (i ⁻¹ᵁ U))
    (conormalObjIsoPullbackKer_inv_comp_conormalMap R i)) _).trans ?_
  rw [← Scheme.Hom.pullbackSectionsLE_self]
  simp only [Modules.Hom.comp_app, ConcreteCategory.comp_apply, Iso.app_hom, Iso.app_inv]
  rw [Scheme.Hom.pullbackSectionsLE_congr _ _ _ _ _ i.toImage_imageι.symm,
    Scheme.Hom.pullbackSectionsLE_comp _ _ _ _ (i.imageι ⁻¹ᵁ U) le_rfl hV,
    Scheme.Hom.pullbackSectionsLE_naturality, Scheme.Hom.pullbackSectionsLE_self,
    IdealSheafData.conormalMap_app_pullbackSections]
  -- The rest is the comparison of iterated and direct pullback of sections; `rw` cannot see these
  -- patterns because of the mismatch between `SheafOfModules` and `Scheme.Modules`.
  let x := (X.universalDerivation R).d (i.ker.sheafι.app U s)
  let c := ((Modules.pullbackCongr i.toImage_imageι).hom.app (X.relativeDifferentials R)).app
    (i ⁻¹ᵁ U)
  exact (congrArg (fun z ↦ c (((Modules.pullbackComp i.toImage i.imageι).hom.app
      (X.relativeDifferentials R)).app (i ⁻¹ᵁ U) (i.toImage.pullbackSectionsLE _ _ _ hV z)))
      (Scheme.Hom.pullbackSectionsLE_self i.imageι _ U x).symm).trans
    ((congrArg c
      (Scheme.Hom.pullbackSectionsLE_comp_hom i.imageι _ U i.toImage _ le_rfl hV x)).trans
      ((Scheme.Hom.pullbackSectionsLE_congr _ _ U _ _ i.toImage_imageι x).trans
        (Scheme.Hom.pullbackSectionsLE_self i _ U x)))

/-- Differentiating a local function vanishing on `Y` gives zero in the differentials of `Y`:
the conormal map of a closed immersion `i` composed with its cotangent map is zero. -/
@[simp]
theorem conormalMap_comp_cotangentMap [Y.Over (Spec (.of R))] [i.IsOver (Spec (.of R))] :
    i.conormalMap R ≫ TauCeti.AlgebraicGeometry.cotangentMap R i =
      -- `i.conormal.obj` is typed as a sheaf of modules over `Y.ringCatSheaf`, the differentials
      -- as an object of `Y.Modules`; zero morphisms are only found in `Y.Modules`.
      (0 : (show Y.Modules from i.conormal.obj) ⟶ Y.relativeDifferentials R) := by
  have key : TauCeti.AlgebraicGeometry.cotangentMap R i =
      (Modules.pullbackCongr i.toImage_imageι).inv.app (X.relativeDifferentials R) ≫
        (Modules.pullbackComp i.toImage i.imageι).inv.app (X.relativeDifferentials R) ≫
        (Modules.pullback i.toImage).map
          (TauCeti.AlgebraicGeometry.cotangentMap R i.imageι) ≫
        TauCeti.AlgebraicGeometry.cotangentMap R i.toImage := by
    rw [← TauCeti.AlgebraicGeometry.cotangentMap_comp,
      ← TauCeti.AlgebraicGeometry.cotangentMap_congr R i.toImage_imageι]
    simp
  -- After the comparison `C_i ≅ i^* (ker i)`, the composite is the pullback along `i.toImage` of
  -- the vanishing composite of the conormal and cotangent maps of the ideal sheaf `ker i`.
  have hg : (i.conormalObjIsoPullbackKer.inv ≫ i.conormalMap R :
      (Modules.pullback i).obj i.ker.sheaf ⟶ (Modules.pullback i).obj (X.relativeDifferentials R)) ≫
        TauCeti.AlgebraicGeometry.cotangentMap R i = 0 := by
    rw [conormalObjIsoPullbackKer_inv_comp_conormalMap]
    simp [key, ← Functor.map_comp_assoc]
  -- `rw [Category.assoc]` fails here: the composite has source the `SheafOfModules` object
  -- `i.conormal.obj` but target in `Y.Modules`, and the motive is not type-correct at
  -- instance transparency, so reassociate by a term instead.
  exact (congrArg (· ≫ _) (Iso.hom_inv_id_assoc _ _).symm).trans
    ((Category.assoc _ _ _).trans ((congrArg _ hg).trans Limits.comp_zero))

/-- The conormal map of a closed immersion `i` composed with its cotangent map and any further
morphism is zero. This is stated by hand rather than generated by `@[reassoc]`, whose output keeps
the composite `(i.conormalMap R ≫ cotangentMap R i) ≫ h` unnormalised because of the mismatch
between `SheafOfModules` and `Y.Modules`. -/
@[simp]
theorem conormalMap_comp_cotangentMap_assoc [Y.Over (Spec (.of R))] [i.IsOver (Spec (.of R))]
    {Z : Y.Modules} (h : Y.relativeDifferentials R ⟶ Z) :
    i.conormalMap R ≫ TauCeti.AlgebraicGeometry.cotangentMap R i ≫ h =
      (0 : (show Y.Modules from i.conormal.obj) ⟶ Z) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ h) (conormalMap_comp_cotangentMap R i)).trans Limits.zero_comp)

end AlgebraicGeometry.Scheme.Hom
