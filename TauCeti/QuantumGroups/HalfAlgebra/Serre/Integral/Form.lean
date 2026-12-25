/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.BaseChange
public import TauCeti.QuantumGroups.HalfAlgebra.Serre.CoefficientRing
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Generator
public import TauCeti.RingTheory.GradedAlgebra.Generators

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.LinearAlgebra.FreeModule.PID
import TauCeti.Algebra.Algebra.Subalgebra.Adjoin
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Group.Units.Hom
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.LinearAlgebra.Dimension.BaseChange
import TauCeti.QuantumGroups.HalfAlgebra.WordPairing

/-!
# The localized integral form of Lusztig's half algebra

Over the Serre coefficient ring, the simple Cartan braiding scalars are integer powers of the
unit parameter. The radical quotient for this pairing embeds in its fraction-field counterpart.
Its image is the subalgebra generated over the coefficient ring by the simple generators.
This identifies the pairing with simple generator norms one on the integral form, and each
multidegree word span is a finite free module whose rank is the dimension of the generic span.

The radical quotient uses the form of Lusztig, *Introduction to Quantum Groups*, §1.2.
-/

public section

noncomputable section

open scoped nonZeroDivisors

namespace TauCeti.SerreCoefficientRing

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CartanDatum I X Y)

local notation "𝓡" => SerreCoefficientRing
local notation "𝓕" => FractionRing SerreCoefficientRing

/-- The simple Cartan braiding scalars over the localized coefficient ring. -/
def braiding (i j : I) : 𝓡 :=
  ↑(parameter ^ ((D.symmetrizer i : ℤ) * D.cartan i j))

/-- The Cartan braiding is given by the symmetrized Cartan exponent. -/
theorem braiding_apply (i j : I) :
    braiding D i j = (↑(parameter ^ ((D.symmetrizer i : ℤ) * D.cartan i j)) : 𝓡) :=
  (rfl)

/-- Symmetrizability gives symmetry of the localized braiding. -/
theorem braiding_symm (i j : I) : braiding D i j = braiding D j i := by
  rw [braiding_apply, braiding_apply, D.symmetrizer_mul_cartan]

/-- A coefficient homomorphism to a field evaluates the braiding at the image of the
parameter. -/
@[simp]
theorem map_braiding {K : Type*} [Field K] (f : 𝓡 →+* K) (i j : I) :
    f (braiding D i j) = cartanBraiding D (f parameter) i j := by
  rw [braiding_apply, map_units_zpow, cartanBraiding_apply, zpow_mul, zpow_natCast]

variable [DecidableEq I]

local notation "χ₀" => braiding D
local notation "h₀" => braiding_symm D
local notation "χF" => fun i j => algebraMap 𝓡 𝓕 (braiding D i j)
local notation "hF" => fun i j => congrArg (algebraMap 𝓡 𝓕) (braiding_symm D i j)
local notation "θ" => halfGenerator χF hF
local notation "deg" => fun i : I => Finsupp.single i 1

/-- Lusztig's half over the fraction field of the Serre coefficient ring. -/
abbrev GenericHalf := Half χF hF

section CartanComparison

variable {K : Type*} [Field K] (f : 𝓡 →+* K)

local notation "χf" => fun i j => f (braiding D i j)
local notation "hf" => fun i j => congrArg f (braiding_symm D i j)
local notation "χC" => cartanBraiding D (f parameter)
local notation "hC" => cartanBraiding_symm D (f parameter)
local notation "θf" => halfGenerator χf hf
local notation "θC" => halfGenerator χC hC

omit [DecidableEq I] in
private theorem map_braiding_eq_cartanBraiding : χf = χC :=
  funext fun i => funext (map_braiding D f i)

private theorem halfIdeal_map_braiding : halfIdeal χf hf = halfIdeal χC hC := by
  ext x
  simp only [mem_halfIdeal, map_braiding_eq_cartanBraiding]

/-- Over a field equipped with a coefficient map, the specialized half is the Cartan half
at the image of the parameter. -/
def halfEquivCartanHalf : Half χf hf ≃ₐ[K] Half χC hC :=
  Ideal.quotientEquivAlgOfEq K (halfIdeal_map_braiding D f)

/-- The comparison with the Cartan half commutes with the free-algebra quotient maps. -/
@[simp]
theorem halfEquivCartanHalf_halfMk (x : FreeAlgebra K I) :
    halfEquivCartanHalf D f (halfMk χf hf x) = halfMk χC hC x := by
  simp only [halfEquivCartanHalf, halfMk_def, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.quotientEquivAlgOfEq_mk]

/-- The inverse Cartan comparison commutes with the free-algebra quotient maps. -/
@[simp]
theorem halfEquivCartanHalf_symm_halfMk (x : FreeAlgebra K I) :
    (halfEquivCartanHalf D f).symm (halfMk χC hC x) = halfMk χf hf x :=
  (halfEquivCartanHalf D f).symm_apply_eq.mpr (halfEquivCartanHalf_halfMk D f x).symm

/-- The comparison with the Cartan half identifies the simple generators. -/
@[simp]
theorem halfEquivCartanHalf_generator (i : I) :
    halfEquivCartanHalf D f (θf i) = θC i := by
  rw [← halfMk_ι, halfEquivCartanHalf_halfMk, halfMk_ι]

/-- The comparison with the Cartan half identifies the two descended pairings. -/
@[simp↓]
theorem halfPairing_halfEquivCartanHalf (x y : Half χf hf) :
    halfPairing χC hC (halfEquivCartanHalf D f x) (halfEquivCartanHalf D f y) =
      halfPairing χf hf x y := by
  obtain ⟨x, rfl⟩ := halfMk_surjective χf hf x
  obtain ⟨y, rfl⟩ := halfMk_surjective χf hf y
  simp only [halfEquivCartanHalf_halfMk, halfPairing_halfMk, map_braiding_eq_cartanBraiding]

/-- The comparison with the Cartan half restricts to the word spans of each multidegree. -/
def halfWordSpanEquivCartanHalf (ν : I →₀ ℕ) :
    GradedAlgebra.wordSpan K θf deg ν ≃ₗ[K] GradedAlgebra.wordSpan K θC deg ν := by
  refine (halfEquivCartanHalf D f).toLinearEquiv.ofSubmodules _ _ ?_
  rw [← AlgEquiv.toAlgHom_toLinearMap, (halfEquivCartanHalf D f).toAlgHom.map_wordSpan]
  simp only [Function.comp_def, AlgEquiv.toAlgHom_apply, halfEquivCartanHalf_generator]

/-- On a word span, the comparison acts by the ambient equivalence. -/
@[simp]
theorem coe_halfWordSpanEquivCartanHalf (ν : I →₀ ℕ) (x : GradedAlgebra.wordSpan K θf deg ν) :
    (halfWordSpanEquivCartanHalf D f ν x : Half χC hC) = halfEquivCartanHalf D f x := by
  simp only [halfWordSpanEquivCartanHalf, LinearEquiv.ofSubmodules_apply,
    AlgEquiv.toLinearEquiv_apply]

/-- On a Cartan word span, the inverse comparison acts by the ambient inverse. -/
@[simp]
theorem coe_halfWordSpanEquivCartanHalf_symm (ν : I →₀ ℕ) (x : GradedAlgebra.wordSpan K θC deg ν) :
    ((halfWordSpanEquivCartanHalf D f ν).symm x : Half χf hf) =
      (halfEquivCartanHalf D f).symm x := by
  simp only [halfWordSpanEquivCartanHalf, LinearEquiv.ofSubmodules_symm_apply,
    ← AlgEquiv.toLinearEquiv_symm, AlgEquiv.toLinearEquiv_apply]

end CartanComparison

/-- The localized integral form, generated by the simple generators inside the generic half. -/
def halfIntegralForm : Subalgebra 𝓡 (GenericHalf D) :=
  Algebra.adjoin 𝓡 (Set.range θ)

/-- The integral form is the coefficient subalgebra generated by the simple generators. -/
theorem halfIntegralForm_def :
    halfIntegralForm D = Algebra.adjoin 𝓡 (Set.range θ) :=
  (rfl)

/-- The simple generator of the localized integral form. -/
def halfIntegralGenerator (i : I) : halfIntegralForm D :=
  ⟨θ i, halfIntegralForm_def D ▸ Algebra.subset_adjoin (Set.mem_range_self i)⟩

/-- The integral simple generator has the corresponding generic simple generator as its value. -/
@[simp]
theorem coe_halfIntegralGenerator (i : I) :
    (halfIntegralGenerator D i : GenericHalf D) = θ i :=
  (rfl)

/-- The simple generators belong to the localized integral form. -/
@[simp]
theorem halfGenerator_mem_halfIntegralForm (i : I) : θ i ∈ halfIntegralForm D :=
  coe_halfIntegralGenerator D i ▸ (halfIntegralGenerator D i).property

/-- The radical quotient over the coefficient ring identifies with the localized integral
form inside the generic half. -/
def halfIntegralFormEquiv : Half χ₀ h₀ ≃ₐ[𝓡] halfIntegralForm D :=
  (AlgEquiv.ofInjective (halfMap 𝓕 χ₀ h₀)
    (halfMap_injective 𝓕 χ₀ h₀ (IsFractionRing.injective 𝓡 𝓕))).trans
      (Subalgebra.equivOfEq _ _ ((halfMap_range 𝓕 χ₀ h₀).trans (halfIntegralForm_def D).symm))

/-- The integral comparison followed by the inclusion is the coefficient-extension map. -/
@[simp]
theorem coe_halfIntegralFormEquiv (x : Half χ₀ h₀) :
    (halfIntegralFormEquiv D x : GenericHalf D) = halfMap 𝓕 χ₀ h₀ x := by
  simp only [halfIntegralFormEquiv, AlgEquiv.trans_apply, Subalgebra.equivOfEq_apply,
    AlgEquiv.ofInjective_apply]

/-- The integral comparison sends each simple generator to its integral counterpart. -/
@[simp]
theorem halfIntegralFormEquiv_generator (i : I) :
    halfIntegralFormEquiv D (halfGenerator χ₀ h₀ i) = halfIntegralGenerator D i := by
  apply Subtype.ext
  simp only [coe_halfIntegralFormEquiv, halfMap_generator, coe_halfIntegralGenerator]

/-- The pairing with simple generator norms one on the localized integral form. -/
def halfIntegralPairing : LinearMap.BilinForm 𝓡 (halfIntegralForm D) :=
  (halfPairing χ₀ h₀).compl₁₂ (halfIntegralFormEquiv D).symm.toLinearMap
    (halfIntegralFormEquiv D).symm.toLinearMap

/-- The coefficient-ring radical quotient identifies the integral form and its pairing. -/
@[simp]
theorem halfIntegralPairing_halfIntegralFormEquiv (x y : Half χ₀ h₀) :
    halfIntegralPairing D (halfIntegralFormEquiv D x) (halfIntegralFormEquiv D y) =
      halfPairing χ₀ h₀ x y := by
  simp only [halfIntegralPairing, LinearMap.compl₁₂_apply, AlgEquiv.toLinearMap_apply,
    AlgEquiv.symm_apply_apply]

/-- The simple generators are orthonormal for the pairing on the integral form. -/
@[simp]
theorem halfIntegralPairing_generator_generator (i j : I) :
    halfIntegralPairing D (halfIntegralGenerator D i) (halfIntegralGenerator D j) =
      if i = j then 1 else 0 := by
  rw [← halfIntegralFormEquiv_generator D i, ← halfIntegralFormEquiv_generator D j,
    halfIntegralPairing_halfIntegralFormEquiv, halfPairing_generator_generator]

/-- The pairing on the integral form restricts the pairing on the generic half. -/
@[simp]
theorem algebraMap_halfIntegralPairing (x y : halfIntegralForm D) :
    algebraMap 𝓡 𝓕 (halfIntegralPairing D x y) = halfPairing χF hF x y := by
  obtain ⟨x, rfl⟩ := (halfIntegralFormEquiv D).surjective x
  obtain ⟨y, rfl⟩ := (halfIntegralFormEquiv D).surjective y
  simpa only [halfIntegralPairing_halfIntegralFormEquiv, coe_halfIntegralFormEquiv]
    using (halfPairing_halfMap 𝓕 χ₀ h₀ x y).symm

/-- Extension of the localized integral form along the inclusion into the fraction field
recovers the generic half. -/
theorem isBaseChange_halfIntegralForm :
    IsBaseChange 𝓕 (halfIntegralForm D).val.toLinearMap := by
  rw [AlgHom.toLinearMap_eq_coe, ← Subalgebra.toSubmodule_subtype]
  apply (halfIntegralForm D).toSubmodule.isBaseChange_subtype_of_span_eq_top 𝓡⁰
  rw [Subalgebra.coe_toSubmodule, halfIntegralForm_def,
    TauCeti.Algebra.span_adjoin_eq_toSubmodule_adjoin, adjoin_range_halfGenerator,
    Algebra.top_toSubmodule]

/-- The homogeneous word span of the integral form, viewed inside the generic half. -/
abbrev halfIntegralPiece (ν : I →₀ ℕ) : Submodule 𝓡 (GenericHalf D) :=
  GradedAlgebra.wordSpan 𝓡 θ deg ν

/-- The homogeneous integral word spans together span the localized integral form. -/
theorem iSup_halfIntegralPiece :
    (⨆ ν, halfIntegralPiece D ν) = (halfIntegralForm D).toSubmodule := by
  rw [halfIntegralForm_def, GradedAlgebra.iSup_wordSpan]

/-- The homogeneous integral word span is a finite module over the coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Finite 𝓡 (halfIntegralPiece D ν) :=
  GradedAlgebra.finite_wordSpan_single 𝓡 θ ν

/-- The homogeneous integral word span is free over the localized coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Free 𝓡 (halfIntegralPiece D ν) := by
  have : Module.IsTorsionFree 𝓡 (GenericHalf D) := Module.IsTorsionFree.trans 𝓕
  have : Module.IsTorsionFree 𝓡 (halfIntegralPiece D ν) := Submodule.instIsTorsionFree _
  exact Module.free_of_finite_type_torsion_free' (R := 𝓡) (M := halfIntegralPiece D ν)

private theorem halfIntegralPiece_le (ν : I →₀ ℕ) :
    halfIntegralPiece D ν ≤ (GradedAlgebra.wordSpan 𝓕 θ deg ν).restrictScalars 𝓡 := by
  rw [halfIntegralPiece, GradedAlgebra.wordSpan_def, GradedAlgebra.wordSpan_def]
  exact Submodule.span_le_restrictScalars _ _ _

private theorem disjoint_halfIntegralPiece_iSup_ne (ν : I →₀ ℕ) :
    Disjoint ((GradedAlgebra.wordSpan 𝓕 θ deg ν).restrictScalars 𝓡)
      (⨆ μ, ⨆ _ : μ ≠ ν, halfIntegralPiece D μ) := by
  let G := GradedAlgebra.wordSpan 𝓕 θ deg
  have hdisjoint : Disjoint (G ν) (⨆ μ, ⨆ _ : μ ≠ ν, G μ) := by
    rw [Submodule.disjoint_def]
    intro x hx hrest
    apply (halfPairing_nondegenerate χF hF).1
    intro y
    have htop : (⨆ μ, G μ) = ⊤ := by
      dsimp only [G]
      rw [GradedAlgebra.iSup_wordSpan, adjoin_range_halfGenerator, Algebra.top_toSubmodule]
    suffices h : (⨆ μ, G μ) ≤ LinearMap.ker (halfPairing χF hF x) from
      LinearMap.mem_ker.mp (h (htop.symm ▸ Submodule.mem_top))
    refine iSup_le fun μ => (GradedAlgebra.wordSpan_le_iff _ _).mpr fun w hw => ?_
    let f := LinearMap.flip (halfPairing χF hF) (w.map θ).prod
    have hker (η : I →₀ ℕ) (hη : η ≠ μ) : G η ≤ LinearMap.ker f := by
      refine (GradedAlgebra.wordSpan_le_iff _ _).mpr fun u hu => ?_
      rw [LinearMap.mem_ker]
      dsimp only [f]
      rw [LinearMap.flip_apply, halfPairing_list_prod_map_halfGenerator]
      exact freePairing_list_prod_map_ι_eq_zero_of_multidegree_ne χF
        (fun he => hη (hu.symm.trans (he.trans hw)))
    rw [LinearMap.mem_ker, ← LinearMap.flip_apply]
    by_cases hμ : ν = μ
    · exact LinearMap.mem_ker.mp ((iSup₂_le fun η hη => hker η (hμ ▸ hη)) hrest)
    · exact LinearMap.mem_ker.mp (hker ν hμ hx)
  apply (Submodule.disjoint_restrictScalars_iff 𝓡).mpr hdisjoint |>.mono_right
  simp_rw [Submodule.restrictScalars_iSup]
  exact iSup_mono fun μ => iSup_mono fun _ => halfIntegralPiece_le D μ

/-- The integral word spans of distinct multidegrees form an independent family. -/
theorem iSupIndep_halfIntegralPiece : iSupIndep (halfIntegralPiece D) :=
  fun ν => (disjoint_halfIntegralPiece_iSup_ne D ν).mono_left (halfIntegralPiece_le D ν)

/-- The degree-ν component of the localized integral form as a submodule of that algebra. -/
abbrev halfIntegralGradedPiece (ν : I →₀ ℕ) : Submodule 𝓡 (halfIntegralForm D) :=
  GradedAlgebra.wordSpan 𝓡 (halfIntegralGenerator D) deg ν

/-- The inclusion takes each integral graded component onto its ambient word span. -/
@[simp]
theorem map_halfIntegralGradedPiece (ν : I →₀ ℕ) :
    (halfIntegralGradedPiece D ν).map (halfIntegralForm D).val.toLinearMap =
      halfIntegralPiece D ν := by
  rw [halfIntegralGradedPiece, (halfIntegralForm D).val.map_wordSpan]
  simp only [Function.comp_def, Subalgebra.val_apply, coe_halfIntegralGenerator, halfIntegralPiece]

/-- The group structure on a graded component of the integral form. Instance search does not find it
from that of the integral form. -/
instance instAddCommGroupHalfIntegralGradedPiece (ν : I →₀ ℕ) :
    AddCommGroup (halfIntegralGradedPiece D ν) :=
  Submodule.addCommGroup (R := 𝓡) (M := halfIntegralForm D) (halfIntegralGradedPiece D ν)

/-- The integral multidegree pieces are finite modules over the coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Finite 𝓡 (halfIntegralGradedPiece D ν) :=
  GradedAlgebra.finite_wordSpan_single 𝓡 (halfIntegralGenerator D) ν

/-- The multidegree pieces of the integral form, inside the form and inside the generic half. -/
def halfIntegralGradedPieceEquiv (ν : I →₀ ℕ) :
    halfIntegralGradedPiece D ν ≃ₗ[𝓡] halfIntegralPiece D ν :=
  ((halfIntegralGradedPiece D ν).equivMapOfInjective (halfIntegralForm D).val.toLinearMap
    Subtype.val_injective).trans (LinearEquiv.ofEq _ _ (map_halfIntegralGradedPiece D ν))

/-- The two descriptions of an integral multidegree piece have the same underlying elements. -/
@[simp]
theorem coe_halfIntegralGradedPieceEquiv (ν : I →₀ ℕ) (x : halfIntegralGradedPiece D ν) :
    (halfIntegralGradedPieceEquiv D ν x : GenericHalf D) = (x : halfIntegralForm D) :=
  (rfl)

/-- The integral multidegree pieces are free modules over the coefficient ring. -/
instance (ν : I →₀ ℕ) : Module.Free 𝓡 (halfIntegralGradedPiece D ν) :=
  .of_equiv (halfIntegralGradedPieceEquiv D ν).symm

/-- The integral graded components form an internal direct sum. -/
theorem isInternal_halfIntegralGradedPiece : DirectSum.IsInternal (halfIntegralGradedPiece D) := by
  have hinj : Function.Injective (halfIntegralForm D).val.toLinearMap := Subtype.val_injective
  have htrace (ν : I →₀ ℕ) :
      (halfIntegralPiece D ν).comap (halfIntegralForm D).toSubmodule.subtype =
        halfIntegralGradedPiece D ν := by
    rw [Subalgebra.toSubmodule_subtype, ← AlgHom.toLinearMap_eq_coe,
      ← map_halfIntegralGradedPiece, Submodule.comap_map_eq_of_injective hinj]
  simpa only [htrace] using DirectSum.isInternal_submodule_comap_subtype
    (iSupIndep_halfIntegralPiece D) (iSup_halfIntegralPiece D)

/-- The integral form is graded by the multidegrees of its simple generators. -/
instance : _root_.GradedAlgebra (halfIntegralGradedPiece D) :=
  (isInternal_halfIntegralGradedPiece D).gradedAlgebra

/-- The localized integral form `f_R` of Lusztig's half algebra is a free `R`-module. -/
instance : Module.Free 𝓡 (halfIntegralForm D) := by
  have (ν : I →₀ ℕ) : Module.Free 𝓡 (halfIntegralGradedPiece D ν) :=
    .of_equiv (((Submodule.equivMapOfInjective (halfIntegralForm D).val.toLinearMap
      Subtype.val_injective _).trans
        (LinearEquiv.ofEq _ _ (map_halfIntegralGradedPiece D ν))).symm)
  exact .of_equiv (DirectSum.decomposeLinearEquiv (halfIntegralGradedPiece D)).symm

/-- The half algebra over the localized coefficient ring is a free module. -/
instance : Module.Free 𝓡 (Half χ₀ h₀) :=
  .of_equiv (halfIntegralFormEquiv D).symm.toLinearEquiv

/-- Each integral word span is the intersection of the integral form with the generic span
of the same multidegree. -/
theorem halfIntegralPiece_eq_inf (ν : I →₀ ℕ) :
    halfIntegralPiece D ν = (halfIntegralForm D).toSubmodule ⊓
      (GradedAlgebra.wordSpan 𝓕 θ deg ν).restrictScalars 𝓡 := by
  rw [← iSup_halfIntegralPiece D, iSup_split_single _ ν]
  refine le_antisymm (le_inf le_sup_left (halfIntegralPiece_le D ν)) ?_
  rintro x ⟨hx, hxν⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have hbν := Submodule.sub_mem _ hxν (halfIntegralPiece_le D ν ha)
  rw [add_sub_cancel_left] at hbν
  have hb0 := Submodule.disjoint_def.mp (disjoint_halfIntegralPiece_iSup_ne D ν) b hbν hb
  simpa only [hb0, add_zero] using ha

/-- The inclusion of an integral word span in the corresponding fraction-field word span. -/
def halfIntegralPieceInclusion (ν : I →₀ ℕ) :
    halfIntegralPiece D ν →ₗ[𝓡] GradedAlgebra.wordSpan 𝓕 θ deg ν :=
  Submodule.inclusion (halfIntegralPiece_le D ν)

/-- Inclusion of the integral word span leaves its value in the generic half unchanged. -/
@[simp]
theorem coe_halfIntegralPieceInclusion (ν : I →₀ ℕ) (x : halfIntegralPiece D ν) :
    (halfIntegralPieceInclusion D ν x : GenericHalf D) = x :=
  Submodule.coe_inclusion (halfIntegralPiece_le D ν) x

/-- Extending scalars along the inclusion recovers the generic word span degree by degree. -/
theorem isBaseChange_halfIntegralPieceInclusion (ν : I →₀ ℕ) :
    IsBaseChange 𝓕 (halfIntegralPieceInclusion D ν) := by
  let f := halfIntegralPieceInclusion D ν
  have hf : Function.Injective f := Submodule.inclusion_injective (halfIntegralPiece_le D ν)
  have hspan : Submodule.span 𝓕 (Set.range f) = ⊤ := by
    apply Submodule.span_range_inclusion_eq_top (R := 𝓡) (S := 𝓕)
      (halfIntegralPiece D ν) (GradedAlgebra.wordSpan 𝓕 θ deg ν) (halfIntegralPiece_le D ν)
    simp only [halfIntegralPiece, GradedAlgebra.wordSpan_def, Submodule.span_span_of_tower, le_refl]
  have h := (LinearMap.range f).isBaseChange_subtype_of_span_eq_top 𝓡⁰ hspan
  have hcomp : (LinearMap.range f).subtype ∘ₗ (LinearEquiv.ofInjective f hf).toLinearMap = f := by
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.ofInjective_apply,
      Submodule.subtype_apply]
  have h' := h.comp_equiv (LinearEquiv.ofInjective f hf) (LinearMap.range f).subtype
  rw [hcomp] at h'
  exact h'

/-- Each integral word span has rank equal to the dimension of the generic span in the same
multidegree. -/
theorem finrank_halfIntegralPiece (ν : I →₀ ℕ) :
    Module.finrank 𝓡 (halfIntegralPiece D ν) =
      Module.finrank 𝓕 (GradedAlgebra.wordSpan 𝓕 θ deg ν) :=
  (isBaseChange_halfIntegralPieceInclusion D ν).finrank_eq_of_free.symm

end TauCeti.SerreCoefficientRing
