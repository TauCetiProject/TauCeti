/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Exponential.Triangular.Log
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Iwasawa
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Geometry.Lie.AutomaticSmoothness
import TauCeti.Geometry.Lie.Iwasawa

/-!
# Logarithms of the Iwasawa factors of a real matrix

Every `g : GL n ℝ` is uniquely `k a u` with `k` orthogonal, `a` diagonal with positive entries and
`u` upper unitriangular (`TauCeti.iwasawaHomeomorph`). This file defines the matrix logarithms
`log a` and `log u` of the two triangular factors. They are characterized by
`g = k * exp X * exp Y` with `X` diagonal and `Y` strictly upper triangular, and they are smooth
functions of `g`; more precisely, they are smooth along every continuous homomorphism from a real
Lie group to `GL n ℝ`. The smoothness statement mentions no norm on matrices.

They are the coordinates used for the Iwasawa decomposition `G = KAN` of a real reductive group in a
matrix model.

## Main definitions

* `TauCeti.iwasawaDiagonalLog`: the logarithm of the positive diagonal factor.
* `TauCeti.iwasawaUnitriangularLog`: the logarithm of the unitriangular factor.

## Main results

* `TauCeti.iwasawaDiagonalLog_eq` and `TauCeti.iwasawaUnitriangularLog_eq`: if
  `g = k * exp X * exp Y` with `k` orthogonal, `X` diagonal and `Y` strictly upper triangular, the
  logarithms are `X` and `Y`.
* `TauCeti.contMDiff_iwasawaDiagonalLog_comp` and `TauCeti.contMDiff_iwasawaUnitriangularLog_comp`:
  smoothness along a continuous homomorphism.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public noncomputable section

open Matrix NormedSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ}

/-- The logarithm of the positive diagonal factor `a` of the Iwasawa decomposition `g = k a u` of an
invertible real matrix. -/
def iwasawaDiagonalLog (g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  triangularLog n (((iwasawaHomeomorph ℝ n).symm g).2.1 : GL (Fin n) ℝ)

/-- The logarithm of the unitriangular factor `u` of the Iwasawa decomposition `g = k a u` of an
invertible real matrix. -/
def iwasawaUnitriangularLog (g : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  triangularLog n (((iwasawaHomeomorph ℝ n).symm g).2.2 : GL (Fin n) ℝ)

section Formula

variable {g k : GL (Fin n) ℝ} {X Y : Matrix (Fin n) (Fin n) ℝ}

/-- The factors of `k * exp X * exp Y`, for `k` orthogonal, `X` diagonal and `Y` strictly upper
triangular, are `k`, `exp X` and `exp Y`. -/
private theorem iwasawaHomeomorph_symm_eq (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) ℝ) = k * exp X * exp Y) :
    ((((iwasawaHomeomorph ℝ n).symm g).2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = exp X ∧
      ((((iwasawaHomeomorph ℝ n).symm g).2.2 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
        exp Y := by
  have hXd : exp X = diagonal fun i ↦ Real.exp (X i i) := by
    conv_lhs => rw [← hX.diagonal_diag, Matrix.exp_diagonal]
    congr 1
    ext i
    simp [Real.exp_eq_exp_ℝ]
  let a : GL (Fin n) ℝ := (Matrix.isUnit_exp X).unit
  let u : GL (Fin n) ℝ := (Matrix.isUnit_exp Y).unit
  have ha : a ∈ posDiagonalSubgroup (Fin n) ℝ :=
    mem_posDiagonalSubgroup_iff.2 ⟨_, fun i ↦ Real.exp_pos _, hXd⟩
  have hu : u ∈ upperUnitriangularGroup (Fin n) ℝ :=
    UpperUnitriangularGroup.mem_iff.2 hY.isUpperUnitriangular_normedSpace_exp
  have h : g = iwasawaHomeomorph ℝ n (⟨k, hk⟩, ⟨a, ha⟩, ⟨u, hu⟩) := by
    refine Units.ext ?_
    rw [iwasawaHomeomorph_apply, hg]
    simp [a, u, Matrix.GeneralLinearGroup.map]
  rw [h, Homeomorph.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-- If `g = k * exp X * exp Y` with `k` orthogonal, `X` diagonal and `Y` strictly upper triangular,
the logarithm of the diagonal Iwasawa factor of `g` is `X`. -/
theorem iwasawaDiagonalLog_eq (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) ℝ) = k * exp X * exp Y) : iwasawaDiagonalLog g = X := by
  rw [iwasawaDiagonalLog, (iwasawaHomeomorph_symm_eq hk hX hY hg).1]
  exact triangularLog_exp (fun i j hij ↦ hX hij.ne') fun _ ↦ rfl

/-- If `g = k * exp X * exp Y` with `k` orthogonal, `X` diagonal and `Y` strictly upper triangular,
the logarithm of the unitriangular Iwasawa factor of `g` is `Y`. -/
theorem iwasawaUnitriangularLog_eq (hk : k ∈ unitarySubgroup (GL (Fin n) ℝ))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) ℝ) = k * exp X * exp Y) :
    iwasawaUnitriangularLog g = Y := by
  rw [iwasawaUnitriangularLog, (iwasawaHomeomorph_symm_eq hk hX hY hg).2]
  exact triangularLog_exp hY.blockTriangular fun _ ↦ rfl

end Formula

section Smooth

open scoped Matrix.Norms.Operator

-- The matrix Lie group structure used by `iwasawaDiffeomorph`.
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem contMDiff_iwasawaDiagonalLog :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (iwasawaDiagonalLog (n := n)) := fun g ↦ by
  have h := (Lie.posDiagonalEmbeddedLieSubgroupData (n := Fin n)).contMDiff_subtypeVal.comp
    (contMDiff_fst.comp (contMDiff_snd.comp (iwasawaDiffeomorph ℝ n).symm.contMDiff))
  have h' := Units.contMDiff_val.comp h
  have ha := (((iwasawaHomeomorph ℝ n).symm g).2.1).property
  obtain ⟨d, hd, hgd⟩ := mem_posDiagonalSubgroup_iff.1 ha
  refine ((contDiffAt_triangularLog ∞ fun i ↦ ?_).contMDiffAt.comp g (h' g)).congr_of_eventuallyEq
    (.of_forall fun x ↦ ?_)
  · simp [hgd, (hd i).ne']
  · simp [iwasawaDiagonalLog]

private theorem contMDiff_iwasawaUnitriangularLog :
    ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (iwasawaUnitriangularLog (n := n)) := fun g ↦ by
  have h := (Lie.upperUnitriangularEmbeddedLieSubgroupData (n := Fin n)
    (𝕜 := ℝ)).contMDiff_subtypeVal.comp
    (contMDiff_snd.comp (contMDiff_snd.comp (iwasawaDiffeomorph ℝ n).symm.contMDiff))
  have h' := Units.contMDiff_val.comp h
  refine ((contDiffAt_triangularLog ∞ fun i ↦ ?_).contMDiffAt.comp g (h' g)).congr_of_eventuallyEq
    (.of_forall fun x ↦ ?_)
  · simp
  · simp [iwasawaUnitriangularLog]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem contMDiff_linear_comp {f : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hf : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ f)
    {φ : G →* GL (Fin n) ℝ} (hφ : Continuous φ) (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] V) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ L (f (φ g)) :=
  L.toContinuousLinearMap.contDiff.contMDiff.comp
    (hf.comp (Lie.contMDiff_of_continuous_monoidHom φ hφ))

end Smooth

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : G →* GL (Fin n) ℝ}

/-- **The logarithm of the diagonal Iwasawa factor is smooth**: along a continuous homomorphism `φ`
from a real Lie group to `GL n ℝ`, every linear function of it is smooth. -/
theorem contMDiff_iwasawaDiagonalLog_comp (hφ : Continuous φ)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] V) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ L (iwasawaDiagonalLog (φ g)) :=
  contMDiff_linear_comp contMDiff_iwasawaDiagonalLog hφ L

/-- **The logarithm of the unitriangular Iwasawa factor is smooth**: along a continuous homomorphism
`φ` from a real Lie group to `GL n ℝ`, every linear function of it is smooth. -/
theorem contMDiff_iwasawaUnitriangularLog_comp (hφ : Continuous φ)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] V) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ L (iwasawaUnitriangularLog (φ g)) :=
  contMDiff_linear_comp contMDiff_iwasawaUnitriangularLog hφ L

end Comp

end TauCeti
