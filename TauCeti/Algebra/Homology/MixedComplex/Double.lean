/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Module.Torsion.Basic
public import TauCeti.Algebra.Homology.MixedComplex.HomologyB
import TauCeti.Algebra.Homology.HomologicalComplex.Double

/-!
# Mixed complexes concentrated in two consecutive degrees

Two maps `d : X₁ ⟶ X₀` and `β : X₀ ⟶ X₁` with `d β = 0` and `β d = 0` form a mixed complex with
`X₀` in degree `n`, `X₁` in degree `n + 1` and zero in the other degrees, whose operators `b` and
`B` are `d` and `β`. This file constructs it, on top of Mathlib's `HomologicalComplex.double`,
describes the morphisms out of it, and computes its homology for modules: the cokernel of `d` in
degree `n` and the kernel of `d` in degree `n + 1`, with Connes' operator induced by `β`.

## Main definitions

* `TauCeti.MixedComplex.double n d β`: the two-term mixed complex.
* `TauCeti.MixedComplex.doubleDesc`, `TauCeti.MixedComplex.doubleMap`: morphisms from a two-term
  mixed complex to a mixed complex and to another two-term mixed complex.
* `TauCeti.MixedComplex.doubleHomologyEquiv`, `TauCeti.MixedComplex.doubleHomologySuccEquiv`: the
  homology of a two-term mixed complex of modules.
* `TauCeti.MixedComplex.scalarDouble n h`: the two-term mixed complex of `k`-modules `k`, `k` given
  by two elements `a`, `b` of `k` with `a b = 0`.
* `TauCeti.MixedComplex.scalarDoubleHomologyEquiv`,
  `TauCeti.MixedComplex.scalarDoubleHomologySuccEquiv`: its homology is `k / a` in degree `n` and
  the `a`-torsion of `k` in degree `n + 1`.

## Main results

* `TauCeti.MixedComplex.isZero_double_homology`: the homology vanishes in the other degrees.
* `TauCeti.MixedComplex.coe_doubleHomologySuccEquiv_homologyB`,
  `TauCeti.MixedComplex.coe_scalarDoubleHomologySuccEquiv_homologyB`: Connes' operator on homology
  is induced by `β`, and is the multiplication by `b` for `scalarDouble`.
* `TauCeti.MixedComplex.doubleHomologyEquiv_homologyMap_doubleMap`,
  `TauCeti.MixedComplex.coe_doubleHomologySuccEquiv_homologyMap_doubleMap`: the maps on homology
  induced by a morphism of two-term mixed complexes of modules.
* `TauCeti.MixedComplex.quasiIso_doubleMap`: a criterion for a morphism of two-term mixed complexes
  of modules to be a quasi-isomorphism.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace TauCeti.MixedComplex

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] {X₀ X₁ : C} (n : ℤ)
  (d : X₁ ⟶ X₀) (β : X₀ ⟶ X₁) (hdβ : d ≫ β = 0) (hβd : β ≫ d = 0)

private lemma down_rel (n : ℤ) : (ComplexShape.down ℤ).Rel (n + 1) n :=
  ComplexShape.down_mk _ _ rfl

/-- The mixed complex with `X₀` in degree `n`, `X₁` in degree `n + 1` and zero in the other degrees,
with `b` given by `d : X₁ ⟶ X₀` and `B` given by `β : X₀ ⟶ X₁`. -/
@[implicit_reducible]
noncomputable def double : MixedComplex C where
  complex := HomologicalComplex.double d (down_rel n)
  B i j :=
    if h : i = n ∧ j = n + 1 then
      (XIsoOfEq _ h.1).hom ≫ (doubleXIso₁ d (down_rel n) (by simp)).hom ≫ β ≫
        (doubleXIso₀ d (down_rel n)).inv ≫ (XIsoOfEq _ h.2).inv
    else 0
  shape_B i j h := dite_eq_right (by omega)
  B_B i j l := by
    by_cases h : i = n ∧ j = n + 1
    · rw [dite_eq_left h, dite_eq_right, comp_zero]
      omega
    · rw [dite_eq_right h, zero_comp]
  d_B_add_B_d i := by
    by_cases h₀ : i = n
    · subst h₀
      rw [HomologicalComplex.double_d d (down_rel i) (by simp)]
      simp [reassoc_of% hβd]
    by_cases h₁ : i = n + 1
    · subst h₁
      -- The degree `n + 1 - 1` below `n + 1` has to be named before it can be replaced by `n`.
      obtain ⟨m, hm⟩ : ∃ m, m = n + 1 - 1 := ⟨_, rfl⟩
      rw [← hm]
      obtain rfl : m = n := by omega
      rw [HomologicalComplex.double_d d (down_rel m) (by simp)]
      simp [reassoc_of% hdβ]
    · exact (isZero_double_X d (down_rel n) i h₁ h₀).eq_of_src _ _

/-- The term of degree `n` of `double n d β` is `X₀`. -/
noncomputable def doubleXIso : (double n d β hdβ hβd).complex.X n ≅ X₀ :=
  doubleXIso₁ d (down_rel n) (by simp)

/-- The term of degree `n + 1` of `double n d β` is `X₁`. -/
noncomputable def doubleXSuccIso : (double n d β hdβ hβd).complex.X (n + 1) ≅ X₁ :=
  doubleXIso₀ d (down_rel n)

/-- The terms of `double n d β` vanish in the degrees other than `n` and `n + 1`. -/
lemma isZero_double_complex_X {i : ℤ} (h₀ : i ≠ n) (h₁ : i ≠ n + 1) :
    IsZero ((double n d β hdβ hβd).complex.X i) :=
  isZero_double_X d (down_rel n) i h₁ h₀

/-- The differential of `double n d β` in degree `n + 1` is `d`. -/
@[reassoc]
lemma double_complex_d :
    (double n d β hdβ hβd).complex.d (n + 1) n =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ d ≫ (doubleXIso n d β hdβ hβd).inv :=
  HomologicalComplex.double_d d (down_rel n) (by simp)

/-- The operator `B` of `double n d β` in degree `n` is `β`. -/
@[reassoc]
lemma double_B :
    (double n d β hdβ hβd).B n (n + 1) =
      (doubleXIso n d β hdβ hβd).hom ≫ β ≫ (doubleXSuccIso n d β hdβ hβd).inv := by
  refine (dite_eq_left ⟨rfl, rfl⟩).trans ?_
  simp only [XIsoOfEq_rfl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id,
    doubleXIso, doubleXSuccIso]

section Desc

variable {n d β hdβ hβd} {M : MixedComplex C}

/-- Morphisms out of `double n d β` agree if they agree on `X₀` and `X₁`. -/
lemma double_hom_ext {f g : double n d β hdβ hβd ⟶ M}
    (h₀ : (doubleXIso n d β hdβ hβd).inv ≫ f.hom.f n =
      (doubleXIso n d β hdβ hβd).inv ≫ g.hom.f n)
    (h₁ : (doubleXSuccIso n d β hdβ hβd).inv ≫ f.hom.f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).inv ≫ g.hom.f (n + 1)) : f = g :=
  hom_ext (from_double_hom_ext (hi₀₁ := down_rel n)
    ((cancel_epi (doubleXSuccIso n d β hdβ hβd).inv).1 h₁)
    ((cancel_epi (doubleXIso n d β hdβ hβd).inv).1 h₀))

variable (φ₀ : X₀ ⟶ M.complex.X n) (φ₁ : X₁ ⟶ M.complex.X (n + 1))
  (hd : φ₁ ≫ M.complex.d (n + 1) n = d ≫ φ₀) (hβ : φ₀ ≫ M.B n (n + 1) = β ≫ φ₁)
  (hd₀ : ∀ k, k + 1 = n → φ₀ ≫ M.complex.d n k = 0) (hB₁ : φ₁ ≫ M.B (n + 1) (n + 1 + 1) = 0)

variable (hdβ hβd) in
/-- The morphism of mixed complexes out of `double n d β` given by `φ₀ : X₀ ⟶ M_n` and
`φ₁ : X₁ ⟶ M_{n + 1}` which commute with `b` and `B`. -/
noncomputable def doubleDesc : double n d β hdβ hβd ⟶ M where
  hom := mkHomFromDouble (down_rel n) (by simp) φ₁ φ₀ hd hd₀
  comm_B i j := by
    by_cases hij : i + 1 = j
    swap
    · rw [shape_B _ _ _ hij, shape_B _ _ _ hij, comp_zero, zero_comp]
    subst j
    have h₁ : (mkHomFromDouble (down_rel n) (by simp) φ₁ φ₀ hd hd₀).f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ φ₁ := mkHomFromDouble_f₀ ..
    by_cases hi : i = n
    · subst i
      have h₀ : (mkHomFromDouble (down_rel n) (by simp) φ₁ φ₀ hd hd₀).f n =
        (doubleXIso n d β hdβ hβd).hom ≫ φ₀ := mkHomFromDouble_f₁ ..
      rw [double_B, h₀, h₁]
      simp [hβ]
    by_cases hi' : i = n + 1
    · subst i
      rw [h₁, Category.assoc, hB₁, comp_zero,
        (isZero_double_complex_X n d β hdβ hβd (i := n + 1 + 1) (by omega) (by omega)).eq_of_tgt
          ((double n d β hdβ hβd).B _ _) 0, zero_comp]
    · exact (isZero_double_X d (down_rel n) i hi' hi).eq_of_src _ _

/-- On `X₀`, the morphism `doubleDesc` is `φ₀`. -/
@[simp]
lemma doubleDesc_hom_f :
    (doubleDesc hdβ hβd φ₀ φ₁ hd hβ hd₀ hB₁).hom.f n = (doubleXIso n d β hdβ hβd).hom ≫ φ₀ :=
  mkHomFromDouble_f₁ (down_rel n) (by simp) φ₁ φ₀ hd hd₀

/-- On `X₁`, the morphism `doubleDesc` is `φ₁`. -/
@[simp]
lemma doubleDesc_hom_f_succ :
    (doubleDesc hdβ hβd φ₀ φ₁ hd hβ hd₀ hB₁).hom.f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ φ₁ :=
  mkHomFromDouble_f₀ (down_rel n) (by simp) φ₁ φ₀ hd hd₀

end Desc

section Map

variable {Y₀ Y₁ : C} {n d β} {d' : Y₁ ⟶ Y₀} {β' : Y₀ ⟶ Y₁} (hdβ' : d' ≫ β' = 0) (hβd' : β' ≫ d' = 0)
  (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁) (hd : α₁ ≫ d' = d ≫ α₀) (hβ : α₀ ≫ β' = β ≫ α₁)

variable (n) in
/-- The morphism `double n d β ⟶ double n d' β'` given by maps `α₀ : X₀ ⟶ Y₀` and `α₁ : X₁ ⟶ Y₁`
which commute with the two operators. -/
noncomputable def doubleMap : double n d β hdβ hβd ⟶ double n d' β' hdβ' hβd' :=
  doubleDesc hdβ hβd (α₀ ≫ (doubleXIso n d' β' hdβ' hβd').inv)
    (α₁ ≫ (doubleXSuccIso n d' β' hdβ' hβd').inv) (by simp [double_complex_d, reassoc_of% hd])
    (by simp [double_B, reassoc_of% hβ])
    (fun _ _ ↦ (isZero_double_complex_X n d' β' hdβ' hβd' (by omega) (by omega)).eq_of_tgt _ _)
    ((isZero_double_complex_X n d' β' hdβ' hβd' (by omega) (by omega)).eq_of_tgt _ _)

/-- On `X₀`, the morphism `doubleMap` is `α₀`. -/
@[simp]
lemma doubleMap_hom_f :
    (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom.f n =
      (doubleXIso n d β hdβ hβd).hom ≫ α₀ ≫ (doubleXIso n d' β' hdβ' hβd').inv :=
  doubleDesc_hom_f ..

/-- On `X₁`, the morphism `doubleMap` is `α₁`. -/
@[simp]
lemma doubleMap_hom_f_succ :
    (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom.f (n + 1) =
      (doubleXSuccIso n d β hdβ hβd).hom ≫ α₁ ≫ (doubleXSuccIso n d' β' hdβ' hβd').inv :=
  doubleDesc_hom_f_succ ..

end Map

/-- The homology of `double n d β` vanishes in the degrees other than `n` and `n + 1`. -/
lemma isZero_double_homology {i : ℤ} [(double n d β hdβ hβd).complex.HasHomology i] (h₀ : i ≠ n)
    (h₁ : i ≠ n + 1) : IsZero ((double n d β hdβ hβd).complex.homology i) :=
  have : (HomologicalComplex.double d (down_rel n)).HasHomology i := ‹_›
  HomologicalComplex.isZero_double_homology d (down_rel n) i h₁ h₀

/-! ### Two-term mixed complexes of modules -/

section ModuleCat

variable {R : Type*} [Ring R] {X₀ X₁ : ModuleCat.{v} R} (n : ℤ) (d : X₁ ⟶ X₀) (β : X₀ ⟶ X₁)
  (hdβ : d ≫ β = 0) (hβd : β ≫ d = 0)

/-- Every element of `X₀` is a cycle of `double n d β`. -/
lemma exists_doubleXIso_hom_iCycles_eq (x : X₀) :
    ∃ z : (double n d β hdβ hβd).complex.cycles n,
      (doubleXIso n d β hdβ hβd).hom ((double n d β hdβ hβd).complex.iCycles n z) = x := by
  have h : (double n d β hdβ hβd).complex.d n (n - 1) = 0 :=
    (HomologicalComplex.isZero_double_X d (down_rel n) _ (by omega) (by omega)).eq_zero_of_tgt _
  refine ⟨(double n d β hdβ hβd).complex.moduleCatCyclesMk ((doubleXIso n d β hdβ hβd).inv x)
    (n - 1) (by simp) (by simp [h]), ?_⟩
  rw [iCycles_moduleCatCyclesMk, Iso.inv_hom_id_apply]

/-- The homology of `double n d β` in degree `n` is the cokernel of `d`. -/
noncomputable def doubleHomologyEquiv :
    (double n d β hdβ hβd).complex.homology n ≃ₗ[R] X₀ ⧸ LinearMap.range d.hom :=
  -- The complex of `double n d β` is `HomologicalComplex.double d`, and the point of
  -- `ModuleCat.cokernelCocone d` is the quotient by the range of `d`, by definition.
  (HomologicalComplex.doubleHomologyIso₁ (hi₀₁ := down_rel n) (by simp)
    (ModuleCat.cokernelIsColimit d)).toLinearEquiv

/-- The equivalence `doubleHomologyEquiv` sends the class of a cycle `z` to the class of the element
of `X₀` given by `z`. -/
@[simp]
lemma doubleHomologyEquiv_homologyπ (z : (double n d β hdβ hβd).complex.cycles n) :
    doubleHomologyEquiv n d β hdβ hβd ((double n d β hdβ hβd).complex.homologyπ n z) =
      Submodule.Quotient.mk
        ((doubleXIso n d β hdβ hβd).hom ((double n d β hdβ hβd).complex.iCycles n z)) :=
  -- By definition, `doubleHomologyEquiv` is the linear map of `doubleHomologyIso₁`, `doubleXIso` is
  -- `doubleXIso₁`, and the projection of `ModuleCat.cokernelCocone d` is the quotient map.
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_doubleHomologyIso₁_hom
    (hi₀₁ := down_rel n) (by simp) (ModuleCat.cokernelIsColimit d)) z

/-- The homology of `double n d β` in degree `n + 1` is the kernel of `d`. -/
noncomputable def doubleHomologySuccEquiv :
    (double n d β hdβ hβd).complex.homology (n + 1) ≃ₗ[R] LinearMap.ker d.hom :=
  -- The complex of `double n d β` is `HomologicalComplex.double d`, and the point of
  -- `ModuleCat.kernelCone d` is the kernel of `d`, by definition.
  (HomologicalComplex.doubleHomologyIso₀ (hi₀₁ := down_rel n) (by simp)
    (ModuleCat.kernelIsLimit d)).toLinearEquiv

/-- The equivalence `doubleHomologySuccEquiv` sends the class of a cycle `z` to the element of `X₁`
given by `z`. -/
@[simp]
lemma coe_doubleHomologySuccEquiv_homologyπ
    (z : (double n d β hdβ hβd).complex.cycles (n + 1)) :
    (doubleHomologySuccEquiv n d β hdβ hβd
        ((double n d β hdβ hβd).complex.homologyπ (n + 1) z) : X₁) =
      (doubleXSuccIso n d β hdβ hβd).hom ((double n d β hdβ hβd).complex.iCycles (n + 1) z) :=
  -- By definition, `doubleHomologySuccEquiv` is the linear map of `doubleHomologyIso₀`,
  -- `doubleXSuccIso` is `doubleXIso₀`, and the inclusion of `ModuleCat.kernelCone d` is that of the
  -- kernel of `d`.
  ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_doubleHomologyIso₀_hom_ι
    (hi₀₁ := down_rel n) (by simp) (ModuleCat.kernelIsLimit d)) z

/-- Connes' operator on the homology of `double n d β` sends the class of `x : X₀` to `β x`. -/
@[simp]
theorem coe_doubleHomologySuccEquiv_homologyB (x : X₀) :
    ((doubleHomologySuccEquiv n d β hdβ hβd ((double n d β hdβ hβd).homologyB n (n + 1)
      ((doubleHomologyEquiv n d β hdβ hβd).symm (Submodule.Quotient.mk x))) :
        LinearMap.ker d.hom) : X₁) = β x := by
  obtain ⟨z, hz⟩ := (double n d β hdβ hβd).complex.moduleCat_homologyπ_surjective n
    ((doubleHomologyEquiv n d β hdβ hβd).symm (Submodule.Quotient.mk x))
  have hx := (LinearEquiv.eq_symm_apply _).1 hz
  rw [doubleHomologyEquiv_homologyπ, Submodule.Quotient.eq] at hx
  obtain ⟨y, hy⟩ := hx
  have hβ : β ((doubleXIso n d β hdβ hβd).hom ((double n d β hdβ hβd).complex.iCycles n z)) =
      β x := by
    rw [← sub_eq_zero, ← map_sub, ← hy]
    exact ConcreteCategory.congr_hom hdβ y
  rw [← hz, ← hβ, ← ModuleCat.comp_apply, homologyπ_homologyB, ModuleCat.comp_apply,
    coe_doubleHomologySuccEquiv_homologyπ]
  simp only [← ModuleCat.comp_apply, cyclesB_iCycles_assoc, double_B, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

section Map

variable {n d β}
variable {Y₀ Y₁ : ModuleCat.{v} R} {d' : Y₁ ⟶ Y₀} {β' : Y₀ ⟶ Y₁} (hdβ' : d' ≫ β' = 0)
  (hβd' : β' ≫ d' = 0) (α₀ : X₀ ⟶ Y₀) (α₁ : X₁ ⟶ Y₁) (hd : α₁ ≫ d' = d ≫ α₀)
  (hβ : α₀ ≫ β' = β ≫ α₁)

/-- On the homology in degree `n`, the morphism `doubleMap` is induced by `α₀`: if `x : X₀`
represents a class, then `α₀ x` represents its image. -/
lemma doubleHomologyEquiv_homologyMap_doubleMap
    {z : (double n d β hdβ hβd).complex.homology n} {x : X₀}
    (hx : doubleHomologyEquiv n d β hdβ hβd z = Submodule.Quotient.mk x) :
    doubleHomologyEquiv n d' β' hdβ' hβd'
        (homologyMap (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom n z) =
      Submodule.Quotient.mk (α₀ x) := by
  obtain ⟨z, rfl⟩ := (double n d β hdβ hβd).complex.moduleCat_homologyπ_surjective n z
  rw [doubleHomologyEquiv_homologyπ, Submodule.Quotient.eq] at hx
  obtain ⟨y, hy⟩ := hx
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply,
    doubleHomologyEquiv_homologyπ, Submodule.Quotient.eq]
  refine ⟨α₁ y, (ConcreteCategory.congr_hom hd y).trans ((congrArg α₀ hy).trans ?_)⟩
  rw [map_sub]
  simp only [← ModuleCat.comp_apply, cyclesMap_i_assoc, doubleMap_hom_f, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- On the homology in degree `n + 1`, the morphism `doubleMap` is the restriction of `α₁`. -/
@[simp]
lemma coe_doubleHomologySuccEquiv_homologyMap_doubleMap
    (z : (double n d β hdβ hβd).complex.homology (n + 1)) :
    (doubleHomologySuccEquiv n d' β' hdβ' hβd'
        (homologyMap (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ).hom (n + 1) z) : Y₁) =
      α₁ (doubleHomologySuccEquiv n d β hdβ hβd z : X₁) := by
  obtain ⟨z, rfl⟩ := (double n d β hdβ hβd).complex.moduleCat_homologyπ_surjective (n + 1) z
  rw [← ModuleCat.comp_apply, homologyπ_naturality, ModuleCat.comp_apply,
    coe_doubleHomologySuccEquiv_homologyπ, coe_doubleHomologySuccEquiv_homologyπ]
  simp only [← ModuleCat.comp_apply, cyclesMap_i_assoc, doubleMap_hom_f_succ, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A morphism of two-term mixed complexes of modules which induces bijections between the cokernels
and between the kernels of the differentials is a quasi-isomorphism. -/
theorem quasiIso_doubleMap
    (h₀ : ∀ x, α₀ x ∈ LinearMap.range d'.hom → x ∈ LinearMap.range d.hom)
    (h₀' : ∀ y, ∃ x, y - α₀ x ∈ LinearMap.range d'.hom)
    (h₁ : ∀ x, d x = 0 → α₁ x = 0 → x = 0)
    (h₁' : ∀ y, d' y = 0 → ∃ x, d x = 0 ∧ α₁ x = y) :
    quasiIso _ (doubleMap n hdβ hβd hdβ' hβd' α₀ α₁ hd hβ) := by
  refine (mem_quasiIso_iff_isIso_homologyMap _).2 fun i ↦ ?_
  by_cases hi : i = n
  · subst i
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(injective_iff_map_eq_zero (ConcreteCategory.hom _)).2 fun z hz ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (doubleHomologyEquiv n d β hdβ hβd z)
      have h := doubleHomologyEquiv_homologyMap_doubleMap hdβ hβd hdβ' hβd' α₀ α₁ hd hβ hx.symm
      rw [hz, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero] at h
      rw [← (doubleHomologyEquiv n d β hdβ hβd).map_eq_zero_iff, ← hx,
        Submodule.Quotient.mk_eq_zero]
      exact h₀ x h
    · obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (doubleHomologyEquiv n d' β' hdβ' hβd' w)
      obtain ⟨x, hx⟩ := h₀' y
      refine ⟨(doubleHomologyEquiv n d β hdβ hβd).symm (Submodule.Quotient.mk x),
        (doubleHomologyEquiv n d' β' hdβ' hβd').injective ?_⟩
      rw [doubleHomologyEquiv_homologyMap_doubleMap hdβ hβd hdβ' hβd' α₀ α₁ hd hβ
        (LinearEquiv.apply_symm_apply _ _), ← hy, eq_comm, Submodule.Quotient.eq]
      exact hx
  by_cases hi' : i = n + 1
  · subst i
    have hE := coe_doubleHomologySuccEquiv_homologyMap_doubleMap (n := n) hdβ hβd hdβ' hβd' α₀ α₁
      hd hβ
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(injective_iff_map_eq_zero (ConcreteCategory.hom _)).2 fun z hz ↦ ?_, fun w ↦ ?_⟩
    · have h := hE z
      rw [hz, map_zero, Submodule.coe_zero] at h
      rw [← (doubleHomologySuccEquiv n d β hdβ hβd).map_eq_zero_iff]
      exact Subtype.ext (h₁ _ (doubleHomologySuccEquiv n d β hdβ hβd z).property h.symm)
    · obtain ⟨x, hx, hxw⟩ := h₁' _ (doubleHomologySuccEquiv n d' β' hdβ' hβd' w).property
      refine ⟨(doubleHomologySuccEquiv n d β hdβ hβd).symm ⟨x, hx⟩,
        (doubleHomologySuccEquiv n d' β' hdβ' hβd').injective (Subtype.ext ?_)⟩
      rw [hE, LinearEquiv.apply_symm_apply]
      exact hxw
  · exact (isZero_double_homology n d β hdβ hβd hi hi').isIso
      (isZero_double_homology n d' β' hdβ' hβd' hi hi') _

end Map

end ModuleCat

/-! ### Multiplication by scalars -/

section Scalar

variable {k : Type u} [CommRing k] (n : ℤ) {a b : k} (h : a * b = 0)

/-- The two-term mixed complex `a : k ⟶ k` in the degrees `n + 1` and `n`, with `B` the
multiplication by `b`, for elements `a`, `b` of a commutative ring `k` with `a b = 0`. -/
noncomputable abbrev scalarDouble : MixedComplex (ModuleCat.{u} k) :=
  double n (X₀ := .of k k) (X₁ := .of k k) (ModuleCat.ofHom (LinearMap.lsmul k k a))
    (ModuleCat.ofHom (LinearMap.lsmul k k b))
    (by ext; simp [mul_comm b, h]) (by ext; simp [h])

/-- The homology of `scalarDouble n h` in degree `n` is `k / a`. -/
noncomputable def scalarDoubleHomologyEquiv :
    (scalarDouble n h).complex.homology n ≃ₗ[k] k ⧸ Ideal.span {a} :=
  doubleHomologyEquiv .. ≪≫ₗ Submodule.quotEquivOfEq _ _ (by
    ext x
    simp [Ideal.mem_span_singleton', mul_comm a])

/-- The homology of `scalarDouble n h` in degree `n + 1` is the `a`-torsion of `k`. -/
noncomputable def scalarDoubleHomologySuccEquiv :
    (scalarDouble n h).complex.homology (n + 1) ≃ₗ[k] Submodule.torsionBy k k a :=
  doubleHomologySuccEquiv n (X₀ := .of k k) (X₁ := .of k k) .. ≪≫ₗ
    LinearEquiv.ofEq _ _ (by ext x; simp)

/-- The equivalence `scalarDoubleHomologyEquiv` sends the class of a cycle `z` to the class of the
element of `k` given by `z`. -/
@[simp]
lemma scalarDoubleHomologyEquiv_homologyπ (z : (scalarDouble n h).complex.cycles n) :
    scalarDoubleHomologyEquiv n h ((scalarDouble n h).complex.homologyπ n z) =
      Ideal.Quotient.mk (Ideal.span {a})
        ((doubleXIso .. : (scalarDouble n h).complex.X n ≅ .of k k).hom
          ((scalarDouble n h).complex.iCycles n z)) := by
  rw [scalarDoubleHomologyEquiv, LinearEquiv.trans_apply, doubleHomologyEquiv_homologyπ,
    Submodule.quotEquivOfEq_mk, Ideal.Quotient.mk_eq_mk]

/-- The equivalence `scalarDoubleHomologySuccEquiv` sends the class of a cycle `z` to the element of
`k` given by `z`. -/
@[simp]
lemma coe_scalarDoubleHomologySuccEquiv_homologyπ
    (z : (scalarDouble n h).complex.cycles (n + 1)) :
    (scalarDoubleHomologySuccEquiv n h ((scalarDouble n h).complex.homologyπ (n + 1) z) : k) =
      (doubleXSuccIso .. : (scalarDouble n h).complex.X (n + 1) ≅ .of k k).hom
        ((scalarDouble n h).complex.iCycles (n + 1) z) := by
  rw [scalarDoubleHomologySuccEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    coe_doubleHomologySuccEquiv_homologyπ]

/-- Connes' operator on the homology of `scalarDouble n h` is the multiplication by `b`, from
`k / a` to the `a`-torsion of `k`. -/
@[simp]
theorem coe_scalarDoubleHomologySuccEquiv_homologyB (x : k) :
    (scalarDoubleHomologySuccEquiv n h ((scalarDouble n h).homologyB n (n + 1)
      ((scalarDoubleHomologyEquiv n h).symm (Ideal.Quotient.mk _ x))) : k) = b * x := by
  have hx : (scalarDoubleHomologyEquiv n h).symm (Ideal.Quotient.mk _ x) =
      (doubleHomologyEquiv ..).symm (Submodule.Quotient.mk x) := by
    rw [LinearEquiv.symm_apply_eq, scalarDoubleHomologyEquiv, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, Submodule.quotEquivOfEq_mk, Ideal.Quotient.mk_eq_mk]
  rw [hx, scalarDoubleHomologySuccEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    coe_doubleHomologySuccEquiv_homologyB, ModuleCat.ofHom_apply, LinearMap.lsmul_apply,
    smul_eq_mul]

end Scalar

end TauCeti.MixedComplex
