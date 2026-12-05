/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Basic
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated
import TauCeti.Algebra.Homology.Ext.Presentation

/-!
# Relations in a presentation of the regular head kernel

A linear resolution of the regular head forces the relations of a degree-one presentation of the
positive ideal `gradedPositiveMulIdeal 𝒜 1` to be generated in degree two. The presentation may use
any graded module generated in degree one, provided its map onto the positive ideal is injective on
the degree-one piece. The proof tests the quotient of the kernel by the submodule generated in
degree two.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Theorem 2.3.2, for the first syzygies in the quadraticity criterion.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

private theorem presentationKernel_hom_eq_zero
    {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜
      (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)).grading} (hr : r.IsLinear)
    {P N : GradedModuleCat.{uA} 𝒜} (hP : P.grading.IsGeneratedInDegree A 1)
    (f : P ⟶ kernelObj (gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜))) [Epi f]
    (h₁ : N.grading.piece 1 = ⊥) (h₂ : N.grading.piece 2 = ⊥) (φ : kernelObj f ⟶ N) :
    φ = 0 := by
  let := HasExt.standard (GradedModuleCat.{uA} 𝒜)
  have := hr.subsingleton_ext_of_piece_eq_bot 2 h₂
  have := projective_ofIdeal_span_singleton IsIdempotentElem.one
    (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, SetLike.one_mem_graded 𝒜⟩)
  let π := gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜)
  have hπ := shortExact_kernelι π (by
    simpa only [π, gradedPositiveMulQuotientπ_hom] using
      gradedPositiveMulQuotientMk_surjective (SetLike.one_mem_graded 𝒜))
  have hshift (e : Ext (kernelObj π) N 1) : e = 0 :=
    hπ.ext_X₁_eq_zero_of_ext_X₃_eq_zero (n := 0) (fun _ => Subsingleton.elim _ _) e
  have hS := shortExact_kernelι f ((epi_iff_surjective f).1 inferInstance)
  obtain ⟨g, hg⟩ := (exact_comp_homBoundaryEnd hS N φ).1 (hshift _)
  -- The first map in this short complex is the kernel inclusion by construction.
  change kernelι f ≫ g = φ at hg
  simpa only [hom_eq_zero_of_isGeneratedInDegree hP h₁ g, Limits.comp_zero] using hg.symm

/-- In a degree-one presentation of the positive ideal which is injective on
degree one, the relations are generated in internal degree two if the regular head
has a linear projective resolution. -/
theorem GradedProjectiveResolution.IsLinear.isGeneratedInDegree_two_kernelObj
    {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜
      (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)).grading} (hr : r.IsLinear)
    {P : GradedModuleCat.{uA} 𝒜} (hP : P.grading.IsGeneratedInDegree A 1)
    (f : P ⟶ kernelObj (gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜))) [Epi f]
    (hi : Set.InjOn f.hom (P.grading.piece 1)) :
    (kernelObj f).grading.IsGeneratedInDegree A 2 := by
  let K := kernelObj f
  let U := Submodule.span A (K.grading.piece 2 : Set K)
  let _ := K.gradedSMul
  have hU := InternalGrading.isHomogeneous_span_piece (G := K.grading) 𝒜 2
  let N : GradedModuleCat 𝒜 := {
    carrier := K ⧸ U
    grading := K.grading.quotient U hU
    gradedSMul := ⟨fun {_ _} a _ ha hy => by
      obtain ⟨x, hx, rfl⟩ := (K.grading.mem_quotient_piece_iff U hU).1 hy
      exact K.grading.mk_mem_quotient_piece U hU (SetLike.GradedSMul.smul_mem ha hx)⟩ }
  let q : K ⟶ N := ofHom U.mkQ (K.grading.isHomogeneous_mkQ U hU)
  have h₁ : K.grading.piece 1 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
    exact hi ((InternalGrading.mem_ker_piece P.grading f.isHomogeneous).1 hx) (Submodule.zero_mem _)
      (x.prop.trans (map_zero _).symm)
  have h₂ : N.grading.piece 2 = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (K.grading.mem_quotient_piece_iff U hU).1 hy
    exact (Submodule.Quotient.mk_eq_zero U).2 (Submodule.subset_span hx)
  have hq := presentationKernel_hom_eq_zero hr hP f (K.grading.quotient_piece_eq_bot U hU h₁) h₂ q
  refine (InternalGrading.isGeneratedInDegree_iff _ _).2 fun x => ?_
  exact (Submodule.Quotient.mk_eq_zero U).1 (LinearMap.congr_fun (congrArg Hom.hom hq) x)

end TauCeti
