/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Idempotent.Head
public import TauCeti.Algebra.Category.GradedModuleCat.LinearResolution.Basic
import TauCeti.Algebra.Category.GradedModuleCat.DegreeQuotient
import TauCeti.Algebra.Module.GradedModule.Nakayama

/-!
# Generators of the kernel of the regular head quotient

For a nonnegatively graded algebra, when the regular head has a linear resolution,
the long exact Ext sequence detects the generating degree of the kernel of the regular
quotient. Graded Nakayama then shows that this kernel is generated in degree one.

## References

* A. Beilinson, V. Ginzburg and W. Soergel, *Koszul duality patterns in representation theory*,
  Proposition 2.3.1.
-/

public noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian GradedModuleCat
open scoped Pointwise

universe uk uA

variable {k : Type uk} {A : Type uA} [CommRing k] [Ring A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

private theorem headKernel_piece_eq_bot (hneg : ∀ p < 0, 𝒜 p = ⊥) {p : ℤ} (hp : p ≤ 0) :
    (kernelObj (gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜))).grading.piece p = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have hmem := (mem_ofIdeal_piece_iff _).1 ((InternalGrading.mem_ker_piece _ _).1 hx)
  have hk := (gradedPositiveMulQuotientMk_eq_zero_iff (SetLike.one_mem_graded 𝒜) x.val).1
    (by simpa only [LinearMap.mem_ker, gradedPositiveMulQuotientπ_hom] using x.prop)
  have hz := decompose_eq_zero_of_mem_gradedPositiveMulIdeal hneg (SetLike.one_mem_graded 𝒜) hk hp
  exact Subtype.ext (Subtype.ext (by
    -- Both subtype inclusions preserve zero in the ambient algebra.
    change x.val.val = 0
    simpa only [DirectSum.decompose_of_mem_same 𝒜 hmem] using hz))

/-- If the algebra is nonnegatively graded (`hneg`) and its regular head has a linear
resolution, the kernel of the regular quotient is generated in internal degree one. -/
theorem GradedProjectiveResolution.IsLinear.isGeneratedInDegree_one_kernelObj
    (hneg : ∀ p < 0, 𝒜 p = ⊥)
    {r : GradedProjectiveResolution.{uk, uA, uA, uA} 𝒜
      (gradedPositiveMulQuotient 𝒜 (SetLike.one_mem_graded 𝒜)).grading} (hr : r.IsLinear) :
    (kernelObj (gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜))).grading.IsGeneratedInDegree
      A 1 := by
  let := HasExt.standard (GradedModuleCat.{uA} 𝒜)
  let π := gradedPositiveMulQuotientπ (SetLike.one_mem_graded 𝒜)
  let K := kernelObj π
  let _ := K.gradedSMul
  change K.grading.IsGeneratedInDegree A 1
  refine (K.grading.isGeneratedInDegree_iff_piece_le_positive_smul_top 𝒜
    hneg 0 (fun _ hp => headKernel_piece_eq_bot hneg hp.le) 1).2 fun p hp => ?_
  by_cases hp₀ : p = 0
  · subst p
    rw [headKernel_piece_eq_bot hneg le_rfl]
    exact bot_le
  apply K.piece_le_positive_smul_top_of_subsingleton_hom hneg
  let N := K.degreeQuotient p
  have hN := fun q hq => K.degreeQuotient_piece_eq_bot (p := p) (q := q) hq
  have := hr.subsingleton_ext_of_ne p hN 1 (by exact_mod_cast hp.symm)
  refine subsingleton_of_forall_eq 0 fun f => ?_
  have hS := shortExact_kernelι π (by
    simpa only [π, gradedPositiveMulQuotientπ_hom] using
      gradedPositiveMulQuotientMk_surjective (SetLike.one_mem_graded 𝒜))
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS N
    (Ext.mk₀ f) (show 1 + 0 = 1 by rfl) (Subsingleton.elim _ _)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).surjective z
  have hzero : g = 0 := by
    let e := ofIdealSpanSingletonHomEquiv IsIdempotentElem.one (SetLike.one_mem_graded 𝒜)
      (Ideal.isHomogeneous_span_singleton 𝒜 ⟨0, SetLike.one_mem_graded 𝒜⟩) N
    apply e.injective
    have h0 : (1 : A) • N.grading.piece 0 = ⊥ := by simpa only [one_smul] using hN 0 (Ne.symm hp₀)
    rw [map_zero]
    exact Subtype.ext ((Submodule.eq_bot_iff _).1 h0 _ (e g).property)
  simpa [hzero, Ext.mk₀_comp_mk₀, Ext.mk₀_eq_zero_iff] using hz.symm

end TauCeti
