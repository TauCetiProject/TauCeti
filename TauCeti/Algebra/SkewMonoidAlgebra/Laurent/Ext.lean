/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Resolution
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# `Ext` groups for skew Laurent modules

Let `D = R[Φ, Φ⁻¹; σ]` be the skew Laurent operator ring over a ring `R` with an action of
`Multiplicative ℤ`. Using the two-term resolution `ModuleCat.skewLaurentShortComplex M` of
a left `D`-module `M`, this file computes `Ext⁰_D(M, N)` and `Ext¹_D(M, N)` in terms of the
`R`-linear operator

`skewLaurentHomDiff M N f m = Φ • f (Φ⁻¹ • m) - f m`

on `R`-linear maps `M → N`, together with the vanishing of `Ext^{n + 2}_D(M, N)` when `M` is
projective over `R`. We also record the covariant and contravariant naturality of `Ext¹_D` under
`D`-linear maps and the computation of the extension class of a short exact sequence from an
`R`-linear splitting.

## Main definitions

* `ModuleCat.skewLaurentHomDiff`: the operator `f ↦ Φ ∘ f ∘ Φ⁻¹ - f` on `R`-linear maps.
* `ModuleCat.skewLaurentHomAddEquivKer`: `Hom_D(M, N) ≃+ ker (skewLaurentHomDiff M N)`.
* `ModuleCat.skewLaurentExtZeroAddEquiv`: `Ext⁰_D(M, N) ≃+ ker (skewLaurentHomDiff M N)`.
* `ModuleCat.skewLaurentExtOneAddEquiv`:
  `Ext¹_D(M, N) ≃+ Hom_R(M, N) ⧸ range (skewLaurentHomDiff M N)`.

## Main results

* `ModuleCat.subsingleton_ext_of_projective_restrictScalars`: `Ext^{n + 2}_D(M, N) = 0` when `M`
  is projective over `R`.
* `ModuleCat.skewLaurentExtOneAddEquiv_symm_mk_comp_mk₀` and
  `ModuleCat.mk₀_comp_skewLaurentExtOneAddEquiv_symm_mk`: covariant and contravariant naturality.
* `ModuleCat.extClass_eq_comp_skewLaurentInducedHom_of_splitting` and
  `ModuleCat.skewLaurentExtOneAddEquiv_extClass_of_splitting`: the `Ext¹_D` class of a short
  exact sequence computed from an `R`-linear splitting.

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque 355 (2013), Appendix A.7.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Multiplicative
  SkewMonoidAlgebra TauCeti

namespace ModuleCat

universe u v w

variable {R : Type u} [Ring R] [MulSemiringAction (Multiplicative ℤ) R]

local notation "D" => SkewMonoidAlgebra R (Multiplicative ℤ)
local notation "C" => (singleOneRingHom : R →+* D)
local notation "res" => ModuleCat.restrictScalars C
local notation "Φ" => (shiftUnit R : D)
local notation "Φinv" => (Units.val ((shiftUnit R)⁻¹) : D)
local notation "adj" => BalancedExtension.adjunction C

section HomDiff

private abbrev InducedObj (M : ModuleCat.{max u v} D) : ModuleCat.{max u v} D :=
  ModuleCat.of D (BalancedExtension C (ModuleCat.carrier (Functor.obj res M)))

private def skewLaurentAdjLinearEquiv (M N : ModuleCat.{max u v} D) :
    (InducedObj M ⟶ N) ≃ₗ[ℤ] ((res).obj M ⟶ (res).obj N) :=
  have := (adj).left_adjoint_additive
  ((adj).homAddEquiv ((res).obj M) N :
    (InducedObj M ⟶ N) ≃+ ((res).obj M ⟶ (res).obj N)).toIntLinearEquiv

private theorem skewLaurentAdjLinearEquiv_apply (M N : ModuleCat.{max u v} D)
    (φ : InducedObj M ⟶ N) :
    skewLaurentAdjLinearEquiv M N φ = (adj).homEquiv ((res).obj M) N φ :=
  rfl

private theorem skewLaurentAdjLinearEquiv_symm_apply (M N : ModuleCat.{max u v} D)
    (f : (res).obj M ⟶ (res).obj N) :
    (skewLaurentAdjLinearEquiv M N).symm f =
      (((adj).homEquiv ((res).obj M) N).symm f : InducedObj M ⟶ N) :=
  rfl

/-- The `D`-linear map `(skewLaurentShortComplex M).X₁ ⟶ N` corresponding by adjunction to an
`R`-linear map `(restrictScalars singleOneRingHom).obj M ⟶
(restrictScalars singleOneRingHom).obj N`. -/
def skewLaurentInducedHom {M N : ModuleCat.{max u v} D} (f : (res).obj M ⟶ (res).obj N) :
    (skewLaurentShortComplex M).X₁ ⟶ N :=
  ((adj).homEquiv ((res).obj M) N).symm f

@[simp]
theorem skewLaurentInducedHom_tmul {M N : ModuleCat.{max u v} D}
    (f : (res).obj M ⟶ (res).obj N) (d : D) (m : (res).obj M) :
    skewLaurentInducedHom f (BalancedExtension.tmul C d m) = d • f m :=
  BalancedExtension.adjunction_homEquiv_symm_apply_tmul C f d m

@[simp]
theorem skewLaurentInducedHom_add {M N : ModuleCat.{max u v} D}
    (f g : (res).obj M ⟶ (res).obj N) :
    skewLaurentInducedHom (f + g) = skewLaurentInducedHom f + skewLaurentInducedHom g :=
  map_add (skewLaurentAdjLinearEquiv M N).symm f g

/-- The difference operator `f ↦ Φ ∘ f ∘ Φ⁻¹ - f` on `R`-linear maps between the underlying
modules of two skew Laurent modules. -/
def skewLaurentHomDiff (M N : ModuleCat.{max u v} D) :
    ((res).obj M ⟶ (res).obj N) →ₗ[ℤ] ((res).obj M ⟶ (res).obj N) :=
  (skewLaurentAdjLinearEquiv M N).toLinearMap ∘ₗ
    Linear.leftComp ℤ N (skewLaurentDifferential M) ∘ₗ
    (skewLaurentAdjLinearEquiv M N).symm.toLinearMap

@[simp]
theorem skewLaurentHomDiff_apply {M N : ModuleCat.{max u v} D}
    (f : (res).obj M ⟶ (res).obj N) (m : (res).obj M) :
    skewLaurentHomDiff M N f m = Φ • f (Φinv • m) - f m :=
  homEquiv_skewLaurentDifferential_comp_homEquiv_symm_apply M f m

@[simp]
theorem skewLaurentHomDiff_comp_map {M N N' : ModuleCat.{max u v} D}
    (f : (res).obj M ⟶ (res).obj N) (g : N ⟶ N') :
    skewLaurentHomDiff M N' (f ≫ (res).map g) = skewLaurentHomDiff M N f ≫ (res).map g := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun m ↦ ?_
  simp only [skewLaurentHomDiff_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  let y₁ : N := f (Φinv • m)
  let y₂ : N := f m
  -- Restriction of scalars keeps the underlying elements and maps.
  change Φ • g.hom y₁ - g.hom y₂ = g.hom (Φ • y₁ - y₂)
  rw [map_sub, map_smul]

@[simp]
theorem skewLaurentHomDiff_map_comp {M' M N : ModuleCat.{max u v} D}
    (h : M' ⟶ M) (f : (res).obj M ⟶ (res).obj N) :
    skewLaurentHomDiff M' N ((res).map h ≫ f) = (res).map h ≫ skewLaurentHomDiff M N f := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun m ↦ ?_
  simp only [skewLaurentHomDiff_apply, ModuleCat.hom_comp, LinearMap.comp_apply]
  let m' : M' := m
  have hh : h.hom (Φinv • m') = Φinv • h.hom m' := map_smul h.hom Φinv m'
  -- Restriction of scalars keeps the underlying elements and maps.
  change Φ • f.hom (h.hom (Φinv • m')) - f.hom (h.hom m') =
    Φ • f.hom (Φinv • h.hom m') - f.hom (h.hom m')
  rw [hh]

end HomDiff

section DegreeZero

private theorem restrictScalars_map_mem_ker_skewLaurentHomDiff (M N : ModuleCat.{max u v} D)
    (f : M ⟶ N) :
    (res).map f ∈ LinearMap.ker (skewLaurentHomDiff M N) := by
  rw [LinearMap.mem_ker]
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun m ↦ ?_
  rw [skewLaurentHomDiff_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  let m' : M := m
  -- Restriction of scalars keeps the underlying element and `D`-action of `M`.
  change Φ • f.hom (Φinv • m') - f.hom m' = 0
  rw [map_smul, ← mul_smul, Units.mul_inv, one_smul, sub_self]

private def descOfMemKerSkewLaurentHomDiff (M N : ModuleCat.{max u v} D)
    (f : LinearMap.ker (skewLaurentHomDiff M N)) : M ⟶ N :=
  (Cofork.IsColimit.desc' (skewLaurentShortComplex_shortExact M).gIsCokernel
    ((skewLaurentAdjLinearEquiv M N).symm f.val) <| by
      have hdiff : skewLaurentHomDiff M N f.val = 0 := LinearMap.mem_ker.mp f.property
      dsimp only [skewLaurentHomDiff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at hdiff
      rw [Linear.leftComp_apply] at hdiff
      have hker := (skewLaurentAdjLinearEquiv M N).injective (hdiff.trans (map_zero _).symm)
      simpa only [zero_comp] using hker).val

private theorem augmentation_comp_descOfMemKerSkewLaurentHomDiff (M N : ModuleCat.{max u v} D)
    (f : LinearMap.ker (skewLaurentHomDiff M N)) :
    skewLaurentAugmentation M ≫ descOfMemKerSkewLaurentHomDiff M N f =
      ((adj).homEquiv ((res).obj M) N).symm f.val :=
  (Cofork.IsColimit.desc' (skewLaurentShortComplex_shortExact M).gIsCokernel _ _).property

private theorem restrictScalars_map_descOfMemKerSkewLaurentHomDiff (M N : ModuleCat.{max u v} D)
    (f : LinearMap.ker (skewLaurentHomDiff M N)) :
    (res).map (descOfMemKerSkewLaurentHomDiff M N f) = f.val := by
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun m ↦ ?_
  have h := congrArg (fun φ : _ ⟶ N ↦ φ.hom (BalancedExtension.tmul C 1 m))
    (augmentation_comp_descOfMemKerSkewLaurentHomDiff M N f)
  -- Restriction of scalars keeps the underlying map on elements, and `1 ⊗ m` evaluates to `m`.
  change (descOfMemKerSkewLaurentHomDiff M N f).hom m = f.val.hom m
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentAugmentation_tmul M 1 m, one_smul] at h
  -- The source of the adjoint map is `InducedObj M` only up to unfolding the left adjoint.
  erw [BalancedExtension.adjunction_homEquiv_symm_apply_tmul C f.val 1 m] at h
  simpa only [one_smul] using h

/-- `D`-linear morphisms `M ⟶ N` are `R`-linear maps annihilated by `skewLaurentHomDiff M N`. -/
def skewLaurentHomAddEquivKer (M N : ModuleCat.{max u v} D) :
    (M ⟶ N) ≃+ LinearMap.ker (skewLaurentHomDiff M N) where
  toFun f := ⟨(res).map f, restrictScalars_map_mem_ker_skewLaurentHomDiff M N f⟩
  invFun := descOfMemKerSkewLaurentHomDiff M N
  left_inv f := by
    apply (res).map_injective
    exact restrictScalars_map_descOfMemKerSkewLaurentHomDiff M N _
  right_inv f := Subtype.ext (restrictScalars_map_descOfMemKerSkewLaurentHomDiff M N f)
  map_add' _ _ := Subtype.ext ((res).map_add)

@[simp]
theorem coe_skewLaurentHomAddEquivKer_apply {M N : ModuleCat.{max u v} D} (f : M ⟶ N) :
    (skewLaurentHomAddEquivKer M N f : (res).obj M ⟶ (res).obj N) = (res).map f :=
  (rfl)

variable [HasExt.{w} (ModuleCat.{max u v} (SkewMonoidAlgebra R (Multiplicative ℤ)))]

/-- `Ext⁰_D(M, N)` is the kernel of `skewLaurentHomDiff M N`. -/
def skewLaurentExtZeroAddEquiv (M N : ModuleCat.{max u v} D) :
    Ext.{w} M N 0 ≃+ LinearMap.ker (skewLaurentHomDiff M N) :=
  Ext.addEquiv₀.trans (skewLaurentHomAddEquivKer M N)

@[simp]
theorem coe_skewLaurentExtZeroAddEquiv_mk₀ {M N : ModuleCat.{max u v} D} (f : M ⟶ N) :
    (skewLaurentExtZeroAddEquiv M N (Ext.mk₀ f) : (res).obj M ⟶ (res).obj N) = (res).map f := by
  rw [skewLaurentExtZeroAddEquiv, AddEquiv.trans_apply, Ext.addEquiv₀_mk₀,
    coe_skewLaurentHomAddEquivKer_apply]

@[simp]
theorem skewLaurentExtZeroAddEquiv_symm_apply {M N : ModuleCat.{max u v} D}
    (f : LinearMap.ker (skewLaurentHomDiff M N)) :
    (skewLaurentExtZeroAddEquiv M N).symm f = Ext.mk₀ ((skewLaurentHomAddEquivKer M N).symm f) := by
  rw [skewLaurentExtZeroAddEquiv, AddEquiv.symm_trans_apply, Ext.addEquiv₀_symm_apply]

end DegreeZero

section PositiveDegree

variable [HasExt.{w} (ModuleCat.{max u v} (SkewMonoidAlgebra R (Multiplicative ℤ)))]

/-- Higher `Ext` groups out of a skew Laurent module that is projective over `R` vanish in
degrees at least `2`. -/
theorem subsingleton_ext_of_projective_restrictScalars (M N : ModuleCat.{max u v} D)
    [Module.Projective R ((res).obj M)] (n : ℕ) :
    Subsingleton (Ext.{w} M N (n + 2)) :=
  have : HasProjectiveDimensionLT M 2 :=
    hasProjectiveDimensionLT_two_of_projective_restrictScalars M
  HasProjectiveDimensionLT.subsingleton M 2 (n + 2) (by omega) N

private def quotientRangeHomDiffAddEquivHomCokernel (M N : ModuleCat.{max u v} D) :
    (((res).obj M ⟶ (res).obj N) ⧸ LinearMap.range (skewLaurentHomDiff M N)) ≃+
      HomCokernel ℤ (skewLaurentDifferential M) N :=
  (Submodule.Quotient.equiv _ _ (skewLaurentAdjLinearEquiv M N).symm <| by
    have h : (skewLaurentAdjLinearEquiv M N).symm.toLinearMap ∘ₗ skewLaurentHomDiff M N =
        Linear.leftComp ℤ N (skewLaurentDifferential M) ∘ₗ
          (skewLaurentAdjLinearEquiv M N).symm.toLinearMap := by
      refine LinearMap.ext fun f ↦ ?_
      dsimp only [skewLaurentHomDiff, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      exact (skewLaurentAdjLinearEquiv M N).symm_apply_apply _
    rw [← LinearMap.range_comp, h]
    exact LinearMap.range_comp_of_range_eq_top
      (Linear.leftComp ℤ N (skewLaurentDifferential M)) (LinearEquiv.range _)).toAddEquiv

/-- `Ext¹_D(M, N)` is the cokernel of `skewLaurentHomDiff M N` when `M` is projective over `R`. -/
def skewLaurentExtOneAddEquiv (M N : ModuleCat.{max u v} D)
    [Module.Projective R ((res).obj M)] :
    Ext.{w} M N 1 ≃+
      (((res).obj M ⟶ (res).obj N) ⧸ LinearMap.range (skewLaurentHomDiff M N)) :=
  AddEquiv.trans
    (AddEquiv.symm (homCokernelEquivExt ℤ (skewLaurentShortComplex_shortExact M) N :
      HomCokernel ℤ (skewLaurentDifferential M) N ≃+ Ext.{w} M N 1))
    (quotientRangeHomDiffAddEquivHomCokernel M N).symm

@[simp]
theorem skewLaurentExtOneAddEquiv_symm_mk {M N : ModuleCat.{max u v} D}
    [Module.Projective R ((res).obj M)] (f : (res).obj M ⟶ (res).obj N) :
    (skewLaurentExtOneAddEquiv M N).symm (Submodule.Quotient.mk f) =
      (skewLaurentShortComplex_shortExact M).extClass.comp
        (Ext.mk₀ (skewLaurentInducedHom f)) (add_zero 1) := by
  rw [skewLaurentExtOneAddEquiv, AddEquiv.symm_trans_apply, AddEquiv.symm_symm,
    AddEquiv.symm_symm]
  -- Unfold the quotient equivalence to `homCokernelEquivExt`, matching the induced object carrier.
  dsimp only [quotientRangeHomDiffAddEquivHomCokernel]
  change (homCokernelEquivExt ℤ (skewLaurentShortComplex_shortExact M) N :
      HomCokernel ℤ (skewLaurentDifferential M) N ≃+ Ext.{w} M N 1)
      (Submodule.Quotient.mk ((skewLaurentAdjLinearEquiv M N).symm f)) =
    (skewLaurentShortComplex_shortExact M).extClass.comp
      (Ext.mk₀ (skewLaurentInducedHom f)) (add_zero 1)
  exact homCokernelEquivExt_mk ℤ (skewLaurentShortComplex_shortExact M) N _

/-- Covariant naturality of `skewLaurentExtOneAddEquiv` in `N`: composing the class of `f` with
`Ext.mk₀ g` gives the class of `f ≫ (restrictScalars singleOneRingHom).map g`. -/
theorem skewLaurentExtOneAddEquiv_symm_mk_comp_mk₀ {M N N' : ModuleCat.{max u v} D}
    [Module.Projective R ((res).obj M)] (f : (res).obj M ⟶ (res).obj N) (g : N ⟶ N') :
    ((skewLaurentExtOneAddEquiv M N).symm (Submodule.Quotient.mk f)).comp (Ext.mk₀ g)
        (add_zero 1) =
      (skewLaurentExtOneAddEquiv M N').symm (Submodule.Quotient.mk (f ≫ (res).map g)) := by
  rw [skewLaurentExtOneAddEquiv_symm_mk, skewLaurentExtOneAddEquiv_symm_mk,
    Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero 1)]
  rw [Ext.mk₀_comp_mk₀]
  congr 2
  exact (Adjunction.homEquiv_naturality_right_symm adj f g).symm

/-- Functoriality of the two-term skew Laurent resolution in the module `M`. -/
def skewLaurentShortComplexMap {M' M : ModuleCat.{max u v} D} (h : M' ⟶ M) :
    skewLaurentShortComplex M' ⟶ skewLaurentShortComplex M where
  τ₁ := ModuleCat.ofHom (BalancedExtension.map C ((res).map h).hom)
  τ₂ := ModuleCat.ofHom (BalancedExtension.map C ((res).map h).hom)
  τ₃ := h
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply BalancedExtension.hom_ext (f := C) (P := (res).obj M')
    intro m
    let m' : M' := m
    have hm : Φinv • ((res).map h).hom m = ((res).map h).hom (Φinv • m) :=
      (map_smul h.hom Φinv m').symm
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, BalancedExtension.map_tmul, skewLaurentDifferential_tmul,
      skewLaurentDifferential_tmul, map_sub, BalancedExtension.map_tmul,
      BalancedExtension.map_tmul]
    rw [hm]
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply BalancedExtension.hom_ext (f := C) (P := (res).obj M')
    intro m
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
      ModuleCat.hom_ofHom, BalancedExtension.map_tmul, skewLaurentAugmentation_tmul,
      skewLaurentAugmentation_tmul, one_smul, one_smul]
    -- Restriction of scalars keeps the underlying map of `h` on elements.
    rfl

omit [HasExt.{w} (ModuleCat.{max u v} D)] in
@[simp]
theorem skewLaurentShortComplexMap_τ₁ {M' M : ModuleCat.{max u v} D} (h : M' ⟶ M) :
    (skewLaurentShortComplexMap h).τ₁ =
      ModuleCat.ofHom (BalancedExtension.map C ((res).map h).hom) := by
  unfold skewLaurentShortComplexMap
  rfl

omit [HasExt.{w} (ModuleCat.{max u v} D)] in
@[simp]
theorem skewLaurentShortComplexMap_τ₂ {M' M : ModuleCat.{max u v} D} (h : M' ⟶ M) :
    (skewLaurentShortComplexMap h).τ₂ =
      ModuleCat.ofHom (BalancedExtension.map C ((res).map h).hom) := by
  unfold skewLaurentShortComplexMap
  rfl

omit [HasExt.{w} (ModuleCat.{max u v} D)] in
@[simp]
theorem skewLaurentShortComplexMap_τ₃ {M' M : ModuleCat.{max u v} D} (h : M' ⟶ M) :
    (skewLaurentShortComplexMap h).τ₃ = h := by
  unfold skewLaurentShortComplexMap
  rfl

/-- Contravariant naturality of `skewLaurentExtOneAddEquiv` in `M`: precomposing the class of `f`
with `Ext.mk₀ h` for `h : M' ⟶ M` gives the class of
`(restrictScalars singleOneRingHom).map h ≫ f`. -/
theorem mk₀_comp_skewLaurentExtOneAddEquiv_symm_mk {M' M N : ModuleCat.{max u v} D}
    [Module.Projective R ((res).obj M')] [Module.Projective R ((res).obj M)]
    (h : M' ⟶ M) (f : (res).obj M ⟶ (res).obj N) :
    (Ext.mk₀ h).comp ((skewLaurentExtOneAddEquiv M N).symm (Submodule.Quotient.mk f))
        (zero_add 1) =
      (skewLaurentExtOneAddEquiv M' N).symm (Submodule.Quotient.mk ((res).map h ≫ f)) := by
  have hcomm : (skewLaurentShortComplexMap h).τ₁ ≫ skewLaurentInducedHom f =
      skewLaurentInducedHom ((res).map h ≫ f) := by
    apply ModuleCat.hom_ext
    apply BalancedExtension.hom_ext (f := C) (P := (res).obj M')
    intro m
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, skewLaurentShortComplexMap_τ₁,
      ModuleCat.hom_ofHom, BalancedExtension.map_tmul, skewLaurentInducedHom_tmul,
      skewLaurentInducedHom_tmul, one_smul, one_smul]
    -- Restriction of scalars keeps the underlying map of `h` on elements.
    rfl
  rw [skewLaurentExtOneAddEquiv_symm_mk, skewLaurentExtOneAddEquiv_symm_mk,
    ← Ext.comp_assoc_of_first_deg_zero _ _ _ (add_zero 1)]
  have hnat := (skewLaurentShortComplex_shortExact M').extClass_naturality
    (skewLaurentShortComplex_shortExact M) (skewLaurentShortComplexMap h)
  rw [skewLaurentShortComplexMap_τ₃] at hnat
  rw [← hnat, Ext.comp_assoc_of_third_deg_zero _ _ _ (add_zero 1), Ext.mk₀_comp_mk₀, hcomm]

/-- Given an `R`-linear splitting `s` of a short exact sequence `S` of `D`-modules and `c` with
`c ≫ S.f = skewLaurentHomDiff S.X₃ S.X₂ s`, the extension class `hS.extClass` is the class of the
two-term resolution of `S.X₃` composed with the `D`-linear map induced by `c`. -/
theorem extClass_eq_comp_skewLaurentInducedHom_of_splitting
    {S : ShortComplex (ModuleCat.{max u v} D)} (hS : S.ShortExact)
    (s : (res).obj S.X₃ ⟶ (res).obj S.X₂) (hs : s ≫ (res).map S.g = 𝟙 ((res).obj S.X₃))
    (c : (res).obj S.X₃ ⟶ (res).obj S.X₁)
    (hc : c ≫ (res).map S.f = skewLaurentHomDiff S.X₃ S.X₂ s) :
    hS.extClass = (skewLaurentShortComplex_shortExact S.X₃).extClass.comp
      (Ext.mk₀ (skewLaurentInducedHom c)) (add_zero 1) := by
  let φ : skewLaurentShortComplex S.X₃ ⟶ S :=
    { τ₁ := (skewLaurentAdjLinearEquiv S.X₃ S.X₁).symm c
      τ₂ := (skewLaurentAdjLinearEquiv S.X₃ S.X₂).symm s
      τ₃ := 𝟙 S.X₃
      comm₁₂ := by
        apply (skewLaurentAdjLinearEquiv S.X₃ S.X₂).injective
        -- `skewLaurentAdjLinearEquiv` is the adjunction bijection, and `skewLaurentHomDiff` is
        -- its conjugate of composition with the differential.
        change (adj).homEquiv ((res).obj S.X₃) S.X₂
            (((adj).homEquiv ((res).obj S.X₃) S.X₁).symm c ≫ S.f) =
          (skewLaurentAdjLinearEquiv S.X₃ S.X₂)
            (skewLaurentDifferential S.X₃ ≫ (skewLaurentAdjLinearEquiv S.X₃ S.X₂).symm s)
        rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
        change c ≫ (res).map S.f = skewLaurentHomDiff S.X₃ S.X₂ s
        exact hc
      comm₂₃ := by
        apply (skewLaurentAdjLinearEquiv S.X₃ S.X₃).injective
        rw [Category.comp_id]
        have heq : (skewLaurentAdjLinearEquiv S.X₃ S.X₃)
            ((skewLaurentAdjLinearEquiv S.X₃ S.X₂).symm s ≫ S.g) = s ≫ (res).map S.g := by
          -- `skewLaurentAdjLinearEquiv` is the adjunction bijection.
          change (adj).homEquiv ((res).obj S.X₃) S.X₃
              (((adj).homEquiv ((res).obj S.X₃) S.X₂).symm s ≫ S.g) = s ≫ (res).map S.g
          rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
        rw [heq, hs]
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun m ↦ ?_
        rw [ModuleCat.hom_id, LinearMap.id_apply]
        symm
        -- The adjoint of the augmentation evaluates it on `1 ⊗ m`; its source is the induced
        -- module only up to unfolding the left adjoint, so `rw` cannot match.
        change (adj).homEquiv ((res).obj S.X₃) S.X₃ (skewLaurentShortComplex S.X₃).g m = m
        erw [BalancedExtension.adjunction_homEquiv_apply]
        change skewLaurentAugmentation S.X₃ (BalancedExtension.tmul C 1 m) = m
        rw [skewLaurentAugmentation_tmul, one_smul] }
  have hnat := (skewLaurentShortComplex_shortExact S.X₃).extClass_naturality hS φ
  rw [Ext.mk₀_id_comp] at hnat
  exact hnat.symm

/-- Given an `R`-linear splitting `s` of a short exact sequence `S` of `D`-modules, the extension
class `hS.extClass` corresponds under `skewLaurentExtOneAddEquiv` to any `c` satisfying
`c ≫ S.f = skewLaurentHomDiff S.X₃ S.X₂ s`. -/
theorem skewLaurentExtOneAddEquiv_extClass_of_splitting
    {S : ShortComplex (ModuleCat.{max u v} D)} (hS : S.ShortExact)
    [Module.Projective R ((res).obj S.X₃)]
    (s : (res).obj S.X₃ ⟶ (res).obj S.X₂) (hs : s ≫ (res).map S.g = 𝟙 ((res).obj S.X₃))
    (c : (res).obj S.X₃ ⟶ (res).obj S.X₁)
    (hc : c ≫ (res).map S.f = skewLaurentHomDiff S.X₃ S.X₂ s) :
    skewLaurentExtOneAddEquiv S.X₃ S.X₁ hS.extClass = Submodule.Quotient.mk c := by
  apply (skewLaurentExtOneAddEquiv S.X₃ S.X₁).symm.injective
  rw [AddEquiv.symm_apply_apply, skewLaurentExtOneAddEquiv_symm_mk,
    extClass_eq_comp_skewLaurentInducedHom_of_splitting hS s hs c hc]

end PositiveDegree

end ModuleCat
