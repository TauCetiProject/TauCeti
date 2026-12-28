/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Iwasawa
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Iwasawa.Basic

/-!
# Smoothness of the logarithms of the Iwasawa factors of a matrix

Let `𝕜` be `ℝ` or `ℂ`, or more generally any `RCLike` field. The logarithms
`Matrix.GeneralLinearGroup.iwasawaDiagonalLog` and
`Matrix.GeneralLinearGroup.iwasawaUnitriangularLog` of the two triangular factors of the Iwasawa
decomposition `g = k a u` of `g : GL n 𝕜` are real smooth functions of `g`; more precisely, they are
smooth along every continuous homomorphism from a real Lie group to `GL n 𝕜`. The smoothness
statement mentions no norm on matrices.

In a matrix model of a real reductive group, the unitriangular logarithm is used to show that the
exponential of a strictly upper triangular Lie subalgebra `𝔫` is a closed connected subgroup with
Lie algebra `𝔫` (`TauCeti.Lie.CartanInvolution.expSubgroup`).

## Main results

* `Matrix.GeneralLinearGroup.contMDiff_iwasawaDiagonalLog_comp` and
  `Matrix.GeneralLinearGroup.contMDiff_iwasawaUnitriangularLog_comp`: smoothness along a continuous
  homomorphism.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public noncomputable section

open TauCeti
open scoped ContDiff Manifold

namespace Matrix.GeneralLinearGroup

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

section Smooth

open scoped Matrix.Norms.Operator

-- The matrix Lie group structure used by `iwasawaDiffeomorph`.
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem contMDiff_iwasawaDiagonalLog :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (iwasawaDiagonalLog (𝕜 := 𝕜) (n := n)) := fun g ↦ by
  have h := (Lie.posDiagonalEmbeddedLieSubgroupData (n := Fin n)).contMDiff_subtypeVal.comp
    (contMDiff_fst.comp (contMDiff_snd.comp (iwasawaDiffeomorph 𝕜 n).symm.contMDiff))
  have h' := Units.contMDiff_val.comp h
  have ha := (((iwasawaHomeomorph 𝕜 n).symm g).2.1).property
  obtain ⟨d, hd, hgd⟩ := mem_posDiagonalSubgroup_iff.1 ha
  refine ((contDiffAt_triangularLog ∞ fun i ↦ ?_).contMDiffAt.comp g (h' g)).congr_of_eventuallyEq
    (.of_forall fun x ↦ ?_)
  · simp [hgd, (hd i).ne']
  · simp [iwasawaDiagonalLog_eq_triangularLog]

private theorem contMDiff_iwasawaUnitriangularLog :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) ∞
      (iwasawaUnitriangularLog (𝕜 := 𝕜) (n := n)) := fun g ↦ by
  have h := (Lie.upperUnitriangularEmbeddedLieSubgroupData (n := Fin n)
    (𝕜 := 𝕜)).contMDiff_subtypeVal.comp
    (contMDiff_snd.comp (contMDiff_snd.comp (iwasawaDiffeomorph 𝕜 n).symm.contMDiff))
  have h' := Units.contMDiff_val.comp h
  refine ((contDiffAt_triangularLog ∞ fun i ↦ ?_).contMDiffAt.comp g (h' g)).congr_of_eventuallyEq
    (.of_forall fun x ↦ ?_)
  · simp
  · simp [iwasawaUnitriangularLog_eq_triangularLog]

end Smooth

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : G →* GL (Fin n) 𝕜}

/-- **The logarithm of the diagonal Iwasawa factor is smooth**: along a continuous homomorphism `φ`
from a real Lie group to `GL n 𝕜`, every real linear function of it is smooth. -/
theorem contMDiff_iwasawaDiagonalLog_comp (hφ : Continuous φ)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] V) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ L (iwasawaDiagonalLog (φ g)) :=
  open scoped Matrix.Norms.Operator in
  Lie.contMDiff_linearMap_comp_monoidHom contMDiff_iwasawaDiagonalLog φ hφ L

/-- **The logarithm of the unitriangular Iwasawa factor is smooth**: along a continuous homomorphism
`φ` from a real Lie group to `GL n 𝕜`, every real linear function of it is smooth. -/
theorem contMDiff_iwasawaUnitriangularLog_comp (hφ : Continuous φ)
    (L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] V) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ L (iwasawaUnitriangularLog (φ g)) :=
  open scoped Matrix.Norms.Operator in
  Lie.contMDiff_linearMap_comp_monoidHom contMDiff_iwasawaUnitriangularLog φ hφ L

end Comp

end Matrix.GeneralLinearGroup
