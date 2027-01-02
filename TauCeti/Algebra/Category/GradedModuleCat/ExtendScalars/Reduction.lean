/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Reduction
public import TauCeti.RingTheory.GradedAlgebra.PositivePart
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Graded scalar extension and reduction modulo the positive part

If a graded algebra map kills the positive pieces, extension of scalars sends any morphism
that vanishes modulo the positive part to zero.

If `B` vanishes in negative degrees, a graded map between extended modules `B ⊗[A] P ⟶ B ⊗[A] P'`
with no common degree of `P` and `P'` takes values in `B₊ (B ⊗[A] P')`.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory TensorProduct

universe v uk uA uB

namespace TauCeti.GradedModuleCat

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]

/-- Scalar extension along a graded map killing all positive pieces sends a morphism with
zero positive reduction to zero. -/
theorem extendScalars_map_eq_zero_of_positiveReduction_eq_zero
    (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
    (hpos : ∀ i > 0, ∀ a ∈ 𝒜 i, algebraMap A B a = 0)
    {M N : GradedModuleCat.{v} 𝒜} (f : M ⟶ N) (h : positiveReduction f = 0) :
    (extendScalars hf).map f = 0 := by
  have hker : positivePart 𝒜 ≤ LinearMap.ker (IsScalarTower.toAlgHom k A B).toLinearMap := by
    rw [positivePart_le_iff]
    intro i hi a ha
    simpa only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply] using
      hpos i hi a ha
  refine extendScalars_hom_ext hf _ fun x ↦ ?_
  rw [extendScalars_map_tmul, hom_zero, LinearMap.zero_apply]
  have hx := (positiveReduction_eq_zero_iff f).mp h x
  rw [← positivePart_eq_iSup] at hx
  have hle : positivePart 𝒜 • (⊤ : Submodule k N) ≤
      LinearMap.ker ((TensorProduct.mk A B N 1).restrictScalars k) := by
    refine Submodule.smul_le.mpr fun a ha y _ ↦ ?_
    have ha' : algebraMap A B a = 0 := by
      simpa only [LinearMap.mem_ker, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply] using
        hker ha
    rw [LinearMap.mem_ker, LinearMap.restrictScalars_apply, TensorProduct.mk_apply]
    rw [← TensorProduct.smul_tmul, Algebra.smul_def]
    rw [ha', zero_mul, TensorProduct.zero_tmul]
  simpa only [LinearMap.restrictScalars_apply, TensorProduct.mk_apply] using
    LinearMap.mem_ker.mp (hle hx)

/-- If `B` vanishes in negative degrees and `P` in degree `d`, the piece of degree `d` of
`B ⊗[A] P` lies in `B₊ (B ⊗[A] P)`. -/
theorem extendScalarsObj_piece_le_positive_smul_top
    (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i) (hℬ : ∀ i < 0, ℬ i = ⊥)
    {P : GradedModuleCat.{v} 𝒜} {d : ℤ} (hd : P.grading.piece d = ⊥) :
    (extendScalarsObj hf P).grading.piece d ≤
      positivePart ℬ • (⊤ : Submodule k (B ⊗[A] P)) := by
  refine extendScalarsObj_piece_le_of_add_eq hf P fun p q hpq b hb m hm ↦ ?_
  obtain hp | rfl | hp := lt_trichotomy p 0
  · obtain rfl : b = 0 := by simpa [hℬ p hp] using hb
    simp
  · obtain rfl : q = d := by omega
    obtain rfl : m = 0 := by simpa [hd] using hm
    simp
  · rw [TensorProduct.tmul_eq_smul_one_tmul]
    exact Submodule.smul_mem_smul (mem_positivePart_of_mem hp hb) Submodule.mem_top

/-- **Graded maps between extended modules in disjoint degrees.** Let `B` vanish in negative
degrees. If the graded `A`-modules `P` and `P'` have no common degree, every graded map
`B ⊗[A] P ⟶ B ⊗[A] P'` takes values in `B₊ (B ⊗[A] P')`. -/
theorem extendScalars_hom_apply_mem_positive_smul_top
    (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i) (hℬ : ∀ i < 0, ℬ i = ⊥)
    {P P' : GradedModuleCat.{v} 𝒜} (h : ∀ d, P.grading.piece d = ⊥ ∨ P'.grading.piece d = ⊥)
    (f : (extendScalars hf).obj P ⟶ (extendScalars hf).obj P') (x : (extendScalars hf).obj P) :
    f.hom x ∈ positivePart ℬ •
      (⊤ : Submodule k ((extendScalars hf).obj P')) := by
  -- In each degree either the source or the target piece lies in the positive-degree action.
  -- The pieces are those of `extendScalarsObj`, which is the value of `extendScalars` by
  -- definition (`extendScalars_obj`).
  induction x using DirectSum.Decomposition.inductionOn (extendScalarsObj hf P).grading.piece with
  | zero => simp
  | add y z hy hz => rw [map_add]; exact add_mem hy hz
  | @homogeneous d x =>
    obtain hd | hd := h d
    · exact Submodule.map_mem_smul_top _ f.hom
        (extendScalarsObj_piece_le_positive_smul_top hf hℬ hd x.property)
    · exact extendScalarsObj_piece_le_positive_smul_top hf hℬ hd (map_mem f x.property)

end TauCeti.GradedModuleCat
