/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompletelyPositiveMap.Nuclear
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.CompletelyPositive
import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Matrix
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.State.Series

/-!
# Finite-dimensional C⋆-algebras are nuclear

A finite-dimensional unital C⋆-algebra `A` is separable, so it has a faithful positive functional
(`TauCeti.CStarAlgebra.exists_faithful_positiveLinearMap`). Its
GNS representation is injective on a finite-dimensional Hilbert space, and an orthonormal basis
identifies the operators on that space with a matrix algebra, so `A` embeds unitally in some
`M_d(ℂ)` (`TauCeti.CStarAlgebra.exists_injective_starAlgHom_cstarMatrix`).

The trace-orthogonal conditional expectation `M_d(ℂ) → A` of
`TauCeti.cstarMatrixConditionalExpectation` is a completely positive contraction retracting this
embedding, so the identity of `A` factors exactly through one matrix algebra and `A` is nuclear
(`TauCeti.CStarAlgebra.isNuclear_of_finiteDimensional`). This is the first check of C6.1 in the
`CStarAlgebras` roadmap.
-/

public section

open scoped ComplexOrder

namespace TauCeti.CStarAlgebra

/-- A separable C⋆-algebra has a faithful positive linear functional: one that vanishes on
`a⋆ a` only for `a = 0`. This extends
`TauCeti.CStarAlgebra.exists_faithful_positiveContinuousLinearMap` to the zero algebra, where the
zero functional is faithful. -/
theorem exists_faithful_positiveLinearMap {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [TopologicalSpace.SeparableSpace A] :
    ∃ f : A →ₚ[ℂ] ℂ, ∀ a, f (star a * a) = 0 → a = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨0, fun a _ ↦ Subsingleton.elim a 0⟩
  · obtain ⟨ψ, -, hψ⟩ := exists_faithful_positiveContinuousLinearMap (A := A)
    refine ⟨ψ.toPositiveLinearMap, fun a ha ↦ by_contra fun ha0 ↦ ?_⟩
    have hne : star a * a ≠ 0 := by
      rwa [Ne, star_mul_self_eq_zero]
    exact (hψ _ (star_mul_self_nonneg a) hne).ne' ha

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

/-- **A finite-dimensional unital C⋆-algebra embeds unitally in a matrix algebra.** The GNS
representation of a faithful positive functional is injective, on a finite-dimensional Hilbert
space whose operators an orthonormal basis identifies with `M_d(ℂ)`. -/
theorem exists_injective_starAlgHom_cstarMatrix :
    ∃ (d : ℕ) (π : A →⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ), Function.Injective π := by
  let := _root_.CStarAlgebra.spectralOrder A
  have := _root_.CStarAlgebra.spectralOrderedRing A
  have : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
  obtain ⟨f, hf⟩ := exists_faithful_positiveLinearMap (A := A)
  have hbij := f.toGNS_bijective_of_finiteDimensional hf
  have : FiniteDimensional ℂ f.GNS := Module.Finite.of_surjective f.toGNS.toLinearMap hbij.2
  have hinj : Function.Injective f.gnsStarAlgHom := by
    refine (injective_iff_map_eq_zero _).2 fun a ha ↦ hbij.1 ?_
    have h : f.gnsNonUnitalStarAlgHom a (f.toGNS 1) = 0 :=
      congrArg (fun T : f.GNS →L[ℂ] f.GNS ↦ T (f.toGNS 1)) ha
    rwa [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_toGNS, mul_one, ← map_zero f.toGNS] at h
  let e := (stdOrthonormalBasis ℂ f.GNS).repr
  refine ⟨_, CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
    (Matrix.toEuclideanCLM.symm.toStarAlgHom.comp
      ((LinearIsometryEquiv.conjStarAlgEquiv e).toStarAlgHom.comp f.gnsStarAlgHom)), ?_⟩
  exact CStarMatrix.ofMatrixStarAlgEquiv.injective.comp
    (Matrix.toEuclideanCLM.symm.injective.comp
      ((LinearIsometryEquiv.conjStarAlgEquiv e).injective.comp hinj))

/-- **Finite-dimensional C⋆-algebras are nuclear.** A finite-dimensional unital C⋆-algebra embeds
unitally in a matrix algebra, and the trace-orthogonal conditional expectation back is a
completely positive contraction, so the identity factors exactly through one matrix algebra. -/
instance isNuclear_of_finiteDimensional [PartialOrder A] [StarOrderedRing A] : IsNuclear A := by
  obtain ⟨d, π, hπ⟩ := exists_injective_starAlgHom_cstarMatrix (A := A)
  let E := cstarMatrixConditionalExpectation π hπ
  exact .of_retract (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap π)
    (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap E)
    (NonUnitalStarAlgHom.norm_apply_le π) E.norm_map_le E.map_inclusion

end TauCeti.CStarAlgebra
