/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Basic
public import TauCeti.Algebra.Homology.Ext.ProjectivePresentation.Basic
import TauCeti.Algebra.Category.GradedModuleCat.Concentrated

/-!
# Generating degrees of higher syzygies

Let a graded module have a linear projective resolution. After any chain of `n`
projective presentations of the module, present the resulting syzygy by a module
generated in degree `n`. If this last map is injective in degree `n`, its kernel
is generated in degree `n + 1`. The last presenting module need not be projective.

For the regular head this gives generation in degree two of the relations of
a degree-one presentation of the positive ideal. The proof tests the quotient
of the kernel by the submodule generated in the predicted degree.

This module is adapted from an earlier unpublished formalization by The Tau Ceti contributors.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Theorem 2.3.2, for the first syzygies in the quadraticity criterion.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian GradedModuleCat

universe uk uA v

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A}

section

variable [DirectSum.Decomposition 𝒜] {M X P : GradedModuleCat.{v} 𝒜}
  {r : GradedProjectiveResolution.{uk, uA, v, v} 𝒜 M.grading} {n : ℕ}

private theorem presentationKernel_hom_eq_zero (hr : r.IsLinear)
    (T : ProjectivePresentationChain _ n M X)
    (hP : P.grading.IsGeneratedInDegree A n) (f : P ⟶ X) [Epi f]
    {N : GradedModuleCat.{v} 𝒜} (h₁ : N.grading.piece n = ⊥)
    (h₂ : N.grading.piece (n + 1) = ⊥) (φ : kernelObj f ⟶ N) : φ = 0 := by
  let := HasExt.standard (GradedModuleCat.{v} 𝒜)
  have := hr.subsingleton_ext_of_piece_eq_bot (n + 1) (by simpa using h₂)
  have hshift : Subsingleton (Ext X N 1) :=
    (T.bijective_precomp_extension N 0 _ rfl).injective.subsingleton
  have hS := shortExact_kernelι f ((epi_iff_surjective f).1 inferInstance)
  obtain ⟨g, hg⟩ := (exact_comp_homBoundaryEnd hS N φ).1 (hshift.elim _ _)
  -- The first map in this short complex is the kernel inclusion by construction.
  change kernelι f ≫ g = φ at hg
  simpa only [hom_eq_zero_of_isGeneratedInDegree hP h₁ g, Limits.comp_zero] using hg.symm

/-- In a presentation of an `n`th syzygy of a module with a linear resolution,
generation in degree `n` and injectivity in that degree force the kernel to be
generated in degree `n + 1`. -/
theorem GradedProjectiveResolution.IsLinear.isGeneratedInDegree_succ_kernelObj
    (hr : r.IsLinear) (T : ProjectivePresentationChain _ n M X)
    (hP : P.grading.IsGeneratedInDegree A n) (f : P ⟶ X) [Epi f]
    (hi : Set.InjOn f.hom (P.grading.piece n)) :
    (kernelObj f).grading.IsGeneratedInDegree A (n + 1) := by
  let K := kernelObj f
  let U := Submodule.span A (K.grading.piece (n + 1) : Set K)
  let _ := K.gradedSMul
  have hU := InternalGrading.isHomogeneous_span_piece (G := K.grading) 𝒜 (n + 1)
  let N : GradedModuleCat 𝒜 := {
    carrier := K ⧸ U
    grading := K.grading.quotient U hU
    gradedSMul := ⟨fun {_ _} a _ ha hy => by
      obtain ⟨x, hx, rfl⟩ := (K.grading.mem_quotient_piece_iff U hU).1 hy
      exact K.grading.mk_mem_quotient_piece U hU (SetLike.GradedSMul.smul_mem ha hx)⟩ }
  let q : K ⟶ N := ofHom U.mkQ (K.grading.isHomogeneous_mkQ U hU)
  have h₁ : K.grading.piece n = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext ?_
    exact hi ((InternalGrading.mem_ker_piece P.grading f.isHomogeneous).1 hx) (Submodule.zero_mem _)
      (x.prop.trans (map_zero _).symm)
  have h₂ : N.grading.piece (n + 1) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := (K.grading.mem_quotient_piece_iff U hU).1 hy
    exact (Submodule.Quotient.mk_eq_zero U).2 (Submodule.subset_span hx)
  have hq := presentationKernel_hom_eq_zero hr T hP f (K.grading.quotient_piece_eq_bot U hU h₁) h₂ q
  refine (InternalGrading.isGeneratedInDegree_iff _ _).2 fun x => ?_
  exact (Submodule.Quotient.mk_eq_zero U).1 (LinearMap.congr_fun (congrArg Hom.hom hq) x)

end

variable [GradedAlgebra 𝒜]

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
  let π := gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜)
  have hπ := shortExact_kernelι π (by
    simpa only [π, gradedPositiveMulQuotientπ_hom] using
      gradedPositiveMulQuotientMk_surjective (SetLike.one_mem_graded 𝒜))
  exact hr.isGeneratedInDegree_succ_kernelObj
    (.snoc (.nil _) hπ inferInstance) hP f hi

end TauCeti
