/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Cosemisimple
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Isotypic
public import Mathlib.Algebra.DirectSum.Module

/-!
# Linear reductivity and the simple coefficient spaces

Let `C` be a coalgebra over a field. The distinct coefficient spaces of the simple `C`-comodules
are independent subspaces of `C`
(`TauCeti.Comodule.sSupIndep_simpleCoefficientSubmodules`). This file shows that their sum
governs complete reducibility.

* A comodule is completely reducible exactly when its matrix coefficients lie in the sum of the
  simple coefficient spaces.
* Hence `C` is linearly reductive exactly when it is cosemisimple, that is, spanned by its simple
  coefficient spaces, and then it is their internal direct sum.

No algebraic-closure assumption is needed: over a nonsplit field these are the actual coefficient
spaces, not tensors over a presumed scalar endomorphism ring. The index consists of subspaces, so
isomorphic simple comodules do not contribute duplicate summands. For a coordinate Hopf algebra
this is the coefficient-block decomposition of the algebraic regular representation, and the
criterion says that a representation of an affine group is semisimple exactly when its matrix
coefficients are sums of matrix coefficients of irreducible representations.

## Main declarations

* `TauCeti.Comodule.isCompletelyReducible_iff_matrixCoefficientSubmodule_le_sSup`: the coefficient
  criterion for complete reducibility.
* `TauCeti.Coalgebra.isLinearlyReductive_iff_sSup_simpleCoefficientSubmodules_eq_top`: a coalgebra
  is linearly reductive exactly when it is spanned by its simple coefficient spaces.
* `TauCeti.Coalgebra.isLinearlyReductive_iff_isInternal_simpleCoefficientSubmodules`: a coalgebra
  is linearly reductive exactly when it is the internal direct sum of its simple coefficient
  spaces.

## References

* M. Sweedler, *Hopf Algebras* (1969), cosemisimple coalgebras.
* S. Dăscălescu, C. Năstăsescu and S. Raianu, *Hopf Algebras: An Introduction* (2001),
  Section 3.1 (cosemisimple coalgebras).
* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public noncomputable section

namespace TauCeti

universe u v w

namespace Comodule

attribute [local instance] convolutionModule

variable {k : Type u} [Field k]
variable {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
variable {V : Type w} [AddCommGroup V] [Module k V] [Comodule k C V]

/-- The simple coefficient spaces of a coalgebra over a field lie in the sum of its simple right
coideals, regarded as submodules for the convolution dual. -/
private theorem sSup_simpleCoefficientSubmodules_le_restrictScalars_sSup :
    sSup (simpleCoefficientSubmodules k C) ≤
      (⨆ T ∈ {T : Submodule (WithConv (C →ₗ[k] k)) C |
        IsSimpleModule (WithConv (C →ₗ[k] k)) T}, T).restrictScalars k := by
  refine sSup_le fun P hP ↦ ?_
  obtain ⟨M, hM, rfl⟩ := mem_simpleCoefficientSubmodules.mp hP
  have := isSimpleModule_convolution_iff.mpr hM
  refine matrixCoefficientSubmodule_le fun φ m ↦ ?_
  -- Each coefficient map `M → C` of the simple comodule `M` is zero or an embedding, so its
  -- range is zero or a simple right coideal.
  let f := (matrixCoefficientHom (C := C) φ).toConvolutionLinearMap
  have hfm : matrixCoefficient (C := C) φ m = f m := by simp [f]
  rw [hfm, Submodule.restrictScalars_mem]
  rcases f.injective_or_eq_zero with hf | hf
  · have : IsSimpleModule (WithConv (C →ₗ[k] k)) (LinearMap.range f) :=
      IsSimpleModule.congr (LinearEquiv.ofInjective f hf).symm
    exact Submodule.mem_iSup_of_mem (LinearMap.range f) <|
      Submodule.mem_iSup_of_mem this (LinearMap.mem_range_self f m)
  · simp [hf]

/-- **Complete reducibility is detected by matrix coefficients.** A comodule over a field whose
matrix coefficients lie in the sum of the simple coefficient spaces is completely reducible. -/
theorem isCompletelyReducible_of_matrixCoefficientSubmodule_le_sSup
    (h : matrixCoefficientSubmodule (R := k) (C := C) (M := V) ≤
      sSup (simpleCoefficientSubmodules k C)) :
    IsCompletelyReducible k C V := by
  refine isCompletelyReducible_of_forall_finite fun F hF ↦ ?_
  rw [isCompletelyReducible_iff_isSemisimpleModule]
  -- The sum `T` of the simple right coideals is a semisimple module over the convolution dual.
  let T : Submodule (WithConv (C →ₗ[k] k)) C :=
    ⨆ T ∈ {T : Submodule (WithConv (C →ₗ[k] k)) C | IsSimpleModule (WithConv (C →ₗ[k] k)) T}, T
  have hT : IsSemisimpleModule (WithConv (C →ₗ[k] k)) T :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun S hS ↦
      have : IsSimpleModule (WithConv (C →ₗ[k] k)) S := hS
      inferInstance
  -- The coefficient maps of `V` against functionals extending a dual basis of the
  -- finite-dimensional subcomodule `F` embed `F` in a finite power of `T`.
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (SMulMemClass.subtype F)
    (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  let b := Module.finBasis k F
  have hmem (i : Fin (Module.finrank k F)) (x : F) :
      ((matrixCoefficientHom (C := C) (b.coord i ∘ₗ g)).comp
        (Subcomodule.subtype F)).toConvolutionLinearMap x ∈ T := by
    rw [← Submodule.restrictScalars_mem k T, Hom.toConvolutionLinearMap_apply, Hom.comp_apply,
      matrixCoefficientHom_apply]
    exact sSup_simpleCoefficientSubmodules_le_restrictScalars_sSup
      (h (matrixCoefficient_mem_submodule (R := k) (C := C) _ _))
  refine IsSemisimpleModule.of_injective (M := Fin (Module.finrank k F) → T)
    (LinearMap.pi fun i ↦ LinearMap.codRestrict T _ (hmem i)) fun x y hxy ↦
      b.ext_elem fun i ↦ ?_
  -- The counit recovers the coordinate of `x` from its coefficient.
  have hi := congrArg (fun z ↦ Coalgebra.counit (R := k) (A := C) (z i : C)) hxy
  have hgx (z : F) : g (z : V) = z := LinearMap.congr_fun hg z
  simpa [counit_matrixCoefficient, hgx] using hi

/-- The matrix coefficients of a completely reducible comodule over a field lie in the sum of the
simple coefficient spaces. -/
theorem IsCompletelyReducible.matrixCoefficientSubmodule_le_sSup
    (h : IsCompletelyReducible k C V) :
    matrixCoefficientSubmodule (R := k) (C := C) (M := V) ≤
      sSup (simpleCoefficientSubmodules k C) := by
  refine matrixCoefficientSubmodule_le fun φ m ↦ ?_
  -- The vectors whose coefficients against `φ` lie in the sum of the simple coefficient spaces
  -- form a submodule, which contains each simple subcomodule of `V`.
  have hm : m ∈ (sSup {S : Subcomodule k C V | IsAtom S}).toSubmodule := by
    rw [isCompletelyReducible_iff_sSup_atoms_eq_top.mp h]
    exact Submodule.mem_top
  rw [Subcomodule.sSup_toSubmodule] at hm
  suffices hle : ⨆ S : {S : Subcomodule k C V | IsAtom S}, S.val.toSubmodule ≤
      (sSup (simpleCoefficientSubmodules k C)).comap (matrixCoefficientHom (C := C) φ).toLinearMap
    by simpa using hle hm
  refine iSup_le fun S s hs ↦ ?_
  have := Subcomodule.isSimpleOrder_of_isAtom S.property
  have hs' : matrixCoefficient (C := C) φ s = matrixCoefficient (C := C)
      (φ ∘ₗ (Subcomodule.subtype S.val).toLinearMap) (⟨s, hs⟩ : S.val) := by
    rw [← matrixCoefficient_map, Subcomodule.subtype_apply]
  rw [Submodule.mem_comap, Hom.coe_toLinearMap, matrixCoefficientHom_apply, hs']
  exact le_sSup (matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules (C := C) (M := S.val))
    (matrixCoefficient_mem_submodule (R := k) (C := C) _ _)

/-- **A comodule over a field is completely reducible exactly when its matrix coefficients lie in
the sum of the simple coefficient spaces.** -/
theorem isCompletelyReducible_iff_matrixCoefficientSubmodule_le_sSup :
    IsCompletelyReducible k C V ↔
      matrixCoefficientSubmodule (R := k) (C := C) (M := V) ≤
        sSup (simpleCoefficientSubmodules k C) :=
  ⟨IsCompletelyReducible.matrixCoefficientSubmodule_le_sSup,
    isCompletelyReducible_of_matrixCoefficientSubmodule_le_sSup⟩

end Comodule

namespace Coalgebra

variable {k : Type u} [Field k]
  {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]

namespace IsLinearlyReductive

/-- A linearly reductive coalgebra is spanned by its distinct simple coefficient spaces. -/
theorem sSup_simpleCoefficientSubmodules_eq_top (hC : IsLinearlyReductive.{u, v, u} k C) :
    sSup (Comodule.simpleCoefficientSubmodules k C) = ⊤ := by
  rw [eq_top_iff, ← hC.iSup_matrixCoefficientSubmodule_eq_top]
  refine iSup_le fun S ↦ iSup_le fun hS ↦ ?_
  have := Subcomodule.isSimpleOrder_of_isAtom hS
  exact le_sSup Comodule.matrixCoefficientSubmodule_mem_simpleCoefficientSubmodules

/-- The distinct simple coefficient spaces give an internal direct sum decomposition
of a linearly reductive coalgebra, over an arbitrary field. -/
theorem isInternal_simpleCoefficientSubmodules (hC : IsLinearlyReductive.{u, v, u} k C) :
    DirectSum.IsInternal
      (fun P : Comodule.simpleCoefficientSubmodules k C ↦ (P.val : Submodule k C)) :=
  Comodule.isInternal_of_sSup_simpleCoefficientSubmodules_eq_top
    hC.sSup_simpleCoefficientSubmodules_eq_top

/-- **A cosemisimple coalgebra is linearly reductive:** a coalgebra over a field spanned by its
simple coefficient spaces is linearly reductive, in every carrier universe. -/
theorem of_sSup_simpleCoefficientSubmodules_eq_top
    (h : sSup (Comodule.simpleCoefficientSubmodules k C) = ⊤) :
    IsLinearlyReductive.{u, v, w} k C :=
  of_forall_isCompletelyReducible k fun V _ _ _ _ ↦
    let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
    Comodule.isCompletelyReducible_of_matrixCoefficientSubmodule_le_sSup (le_top.trans_eq h.symm)

end IsLinearlyReductive

/-- **A coalgebra over a field is linearly reductive exactly when it is cosemisimple,** that is,
exactly when it is spanned by its simple coefficient spaces. -/
theorem isLinearlyReductive_iff_sSup_simpleCoefficientSubmodules_eq_top :
    IsLinearlyReductive.{u, v, u} k C ↔
      sSup (Comodule.simpleCoefficientSubmodules k C) = ⊤ :=
  ⟨IsLinearlyReductive.sSup_simpleCoefficientSubmodules_eq_top,
    IsLinearlyReductive.of_sSup_simpleCoefficientSubmodules_eq_top⟩

/-- **A coalgebra over a field is linearly reductive exactly when it is the internal direct sum
of its distinct simple coefficient spaces.** -/
theorem isLinearlyReductive_iff_isInternal_simpleCoefficientSubmodules :
    IsLinearlyReductive.{u, v, u} k C ↔
      DirectSum.IsInternal
        (fun P : Comodule.simpleCoefficientSubmodules k C ↦ (P.val : Submodule k C)) := by
  refine ⟨IsLinearlyReductive.isInternal_simpleCoefficientSubmodules, fun h ↦
    IsLinearlyReductive.of_sSup_simpleCoefficientSubmodules_eq_top ?_⟩
  rw [sSup_eq_iSup']
  exact h.submodule_iSup_eq_top

end Coalgebra

end TauCeti
