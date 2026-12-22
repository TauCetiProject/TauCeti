/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.GNS.Nondegenerate
import TauCeti.Analysis.CStarAlgebra.State.Series

/-!
# Finite-dimensional C⋆-algebras embed in matrix algebras

A finite-dimensional unital C⋆-algebra `A` is separable, so it has a faithful positive functional
(`TauCeti.CStarAlgebra.exists_faithful_positiveLinearMap`). Its GNS representation is injective
(`PositiveLinearMap.gnsNonUnitalStarAlgHom_injective`) and acts on a finite-dimensional Hilbert
space (`PositiveLinearMap.toGNS_bijective_of_finiteDimensional`), whose operators an orthonormal
basis identifies with a matrix algebra. So `A` embeds unitally in some `M_d(ℂ)`
(`TauCeti.CStarAlgebra.exists_injective_starAlgHom_cstarMatrix`).
-/

public section

namespace TauCeti.CStarAlgebra

variable {A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A]

/-- **A finite-dimensional unital C⋆-algebra embeds unitally in a matrix algebra.** -/
theorem exists_injective_starAlgHom_cstarMatrix :
    ∃ (d : ℕ) (π : A →⋆ₐ[ℂ] CStarMatrix (Fin d) (Fin d) ℂ), Function.Injective π := by
  let := _root_.CStarAlgebra.spectralOrder A
  have := _root_.CStarAlgebra.spectralOrderedRing A
  have : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
  obtain ⟨f, hf⟩ := exists_faithful_positiveLinearMap (A := A)
  have hbij := f.toGNS_bijective_of_finiteDimensional hf
  have : FiniteDimensional ℂ f.GNS := Module.Finite.of_surjective f.toGNS.toLinearMap hbij.2
  have hinj : Function.Injective f.gnsStarAlgHom := fun a b hab ↦
    f.gnsNonUnitalStarAlgHom_injective hf <| by
      rwa [PositiveLinearMap.gnsStarAlgHom_apply, PositiveLinearMap.gnsStarAlgHom_apply] at hab
  let e := (stdOrthonormalBasis ℂ f.GNS).repr
  refine ⟨_, CStarMatrix.ofMatrixStarAlgEquiv.toStarAlgHom.comp
    (Matrix.toEuclideanCLM.symm.toStarAlgHom.comp
      ((LinearIsometryEquiv.conjStarAlgEquiv e).toStarAlgHom.comp f.gnsStarAlgHom)), ?_⟩
  exact CStarMatrix.ofMatrixStarAlgEquiv.injective.comp
    (Matrix.toEuclideanCLM.symm.injective.comp
      ((LinearIsometryEquiv.conjStarAlgEquiv e).injective.comp hinj))

end TauCeti.CStarAlgebra
