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
import TauCeti.Geometry.Lie.Iwasawa.Basic

/-!
# Logarithms of the Iwasawa factors of a matrix

Let `𝕜` be `ℝ` or `ℂ`, or more generally any `RCLike` field. Every `g : GL n 𝕜` is uniquely `k a u`
with `k` unitary, `a` real diagonal with positive entries and `u` upper unitriangular
(`TauCeti.iwasawaHomeomorph`). This file defines the matrix logarithms `log a` and `log u` of the
two triangular factors. They are characterized by `g = k * exp X * exp Y` with `X` real diagonal and
`Y` strictly upper triangular, and they are real smooth functions of `g`; more precisely, they are
smooth along every continuous homomorphism from a real Lie group to `GL n 𝕜`. The smoothness
statement mentions no norm on matrices.

In a matrix model of a real reductive group, the unitriangular logarithm is used to show that the
exponential of a strictly upper triangular Lie subalgebra `𝔫` is a closed connected subgroup with
Lie algebra `𝔫` (`TauCeti.Lie.CartanInvolution.expSubgroup`).

## Main definitions

* `TauCeti.iwasawaDiagonalLog`: the logarithm of the positive diagonal factor, a real matrix.
* `TauCeti.iwasawaUnitriangularLog`: the logarithm of the unitriangular factor.

## Main results

* `TauCeti.isDiag_iwasawaDiagonalLog`, `TauCeti.strictBlockTriangular_iwasawaUnitriangularLog` and
  `TauCeti.exists_eq_mul_exp_iwasawaDiagonalLog_mul_exp_iwasawaUnitriangularLog`: the first
  logarithm is diagonal, the second is strictly upper triangular, and `g = k * exp X * exp Y` for
  them and some unitary `k`.
* `TauCeti.iwasawaDiagonalLog_eq` and `TauCeti.iwasawaUnitriangularLog_eq`: if
  `g = k * exp X * exp Y` with `k` unitary, `X` real diagonal and `Y` strictly upper triangular,
  the logarithms are `X` and `Y`.
* `TauCeti.contMDiff_iwasawaDiagonalLog_comp` and `TauCeti.contMDiff_iwasawaUnitriangularLog_comp`:
  smoothness along a continuous homomorphism.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VI, §4.
-/

public noncomputable section

open Matrix NormedSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- The logarithm of the positive diagonal factor `a` of the Iwasawa decomposition `g = k a u` of an
invertible matrix. It is a real matrix. -/
def iwasawaDiagonalLog (g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) ℝ :=
  triangularLog n (((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ)

/-- The logarithm of the unitriangular factor `u` of the Iwasawa decomposition `g = k a u` of an
invertible matrix. -/
def iwasawaUnitriangularLog (g : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜 :=
  triangularLog n (((iwasawaHomeomorph 𝕜 n).symm g).2.2 : GL (Fin n) 𝕜)

section Formula

/-- The exponential of a real diagonal matrix, entrywise. -/
private theorem exp_eq_diagonal {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsDiag) :
    exp X = diagonal fun i ↦ Real.exp (X i i) := by
  conv_lhs => rw [← hX.diagonal_diag, Matrix.exp_diagonal]
  congr 1
  ext i
  simp [Real.exp_eq_exp_ℝ]

/-- The logarithm of the diagonal Iwasawa factor is diagonal. -/
theorem isDiag_iwasawaDiagonalLog (g : GL (Fin n) 𝕜) : (iwasawaDiagonalLog g).IsDiag := by
  obtain ⟨d, hd, hgd⟩ :=
    mem_posDiagonalSubgroup_iff.1 (((iwasawaHomeomorph 𝕜 n).symm g).2.1).property
  have h : diagonal d = exp (diagonal fun i ↦ Real.log (d i)) := by
    rw [exp_eq_diagonal (isDiag_diagonal _)]
    simp [Real.exp_log (hd _)]
  rw [iwasawaDiagonalLog, hgd, h, triangularLog_exp (blockTriangular_diagonal _) fun _ ↦ rfl]
  exact isDiag_diagonal _

/-- The logarithm of the unitriangular Iwasawa factor is strictly upper triangular. -/
theorem strictBlockTriangular_iwasawaUnitriangularLog (g : GL (Fin n) 𝕜) :
    (iwasawaUnitriangularLog g).StrictBlockTriangular id := fun i j hij ↦ by
  rcases (show j ≤ i from hij).lt_or_eq with h | rfl
  · exact isUpperTriangular_triangularLog n _ h
  · rw [iwasawaUnitriangularLog, triangularLog_apply_diag, UpperUnitriangularGroup.apply_diag]
    simp

/-- **The Iwasawa decomposition in logarithmic form**: every invertible matrix `g` is
`k * exp X * exp Y` with `k` unitary, for its logarithms `X = iwasawaDiagonalLog g` and
`Y = iwasawaUnitriangularLog g`. -/
theorem exists_eq_mul_exp_iwasawaDiagonalLog_mul_exp_iwasawaUnitriangularLog (g : GL (Fin n) 𝕜) :
    ∃ k ∈ unitarySubgroup (GL (Fin n) 𝕜), (g : Matrix (Fin n) (Fin n) 𝕜) =
      k * (exp (iwasawaDiagonalLog g)).map (algebraMap ℝ 𝕜) * exp (iwasawaUnitriangularLog g) := by
  set p := (iwasawaHomeomorph 𝕜 n).symm g with hp
  obtain ⟨d, hd, hpd⟩ := mem_posDiagonalSubgroup_iff.1 p.2.1.property
  have ha : exp (iwasawaDiagonalLog g) = ((p.2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
    rw [iwasawaDiagonalLog, ← hp]
    refine exp_triangularLog (hpd ▸ blockTriangular_diagonal d) (fun _ ↦ rfl) fun i ↦ ?_
    simpa [hpd] using hd i
  have hu : exp (iwasawaUnitriangularLog g) =
      ((p.2.2 : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) := by
    rw [iwasawaUnitriangularLog, ← hp]
    exact exp_triangularLog (UpperUnitriangularGroup.isUpperTriangular p.2.2)
      (fun i ↦ by simp) fun i ↦ by simp
  refine ⟨p.1, p.1.property, ?_⟩
  rw [ha, hu, ← GeneralLinearGroup.val_map_apply, ← Units.val_mul, ← Units.val_mul,
    ← iwasawaHomeomorph_apply, hp, Homeomorph.apply_symm_apply]

variable {g k : GL (Fin n) 𝕜} {X : Matrix (Fin n) (Fin n) ℝ} {Y : Matrix (Fin n) (Fin n) 𝕜}

/-- The factors of `k * exp X * exp Y`, for `k` unitary, `X` real diagonal and `Y` strictly upper
triangular, are `k`, `exp X` and `exp Y`. -/
private theorem iwasawaHomeomorph_symm_eq (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) 𝕜) = k * (exp X).map (algebraMap ℝ 𝕜) * exp Y) :
    ((((iwasawaHomeomorph 𝕜 n).symm g).2.1 : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) = exp X ∧
      ((((iwasawaHomeomorph 𝕜 n).symm g).2.2 : GL (Fin n) 𝕜) : Matrix (Fin n) (Fin n) 𝕜) =
        exp Y := by
  let a : GL (Fin n) ℝ := (Matrix.isUnit_exp X).unit
  let u : GL (Fin n) 𝕜 := (Matrix.isUnit_exp Y).unit
  have ha : a ∈ posDiagonalSubgroup (Fin n) ℝ :=
    mem_posDiagonalSubgroup_iff.2 ⟨_, fun i ↦ Real.exp_pos _, exp_eq_diagonal hX⟩
  have hu : u ∈ upperUnitriangularGroup (Fin n) 𝕜 :=
    UpperUnitriangularGroup.mem_iff.2 hY.isUpperUnitriangular_normedSpace_exp
  have h : g = iwasawaHomeomorph 𝕜 n (⟨k, hk⟩, ⟨a, ha⟩, ⟨u, hu⟩) := by
    refine Units.ext ?_
    rw [iwasawaHomeomorph_apply, hg, Units.val_mul, Units.val_mul, GeneralLinearGroup.val_map_apply]
    simp [a, u]
  rw [h, Homeomorph.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-- If `g = k * exp X * exp Y` with `k` unitary, `X` real diagonal and `Y` strictly upper
triangular, the logarithm of the diagonal Iwasawa factor of `g` is `X`. -/
theorem iwasawaDiagonalLog_eq (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) 𝕜) = k * (exp X).map (algebraMap ℝ 𝕜) * exp Y) :
    iwasawaDiagonalLog g = X := by
  rw [iwasawaDiagonalLog, (iwasawaHomeomorph_symm_eq hk hX hY hg).1]
  exact triangularLog_exp (fun i j hij ↦ hX hij.ne') fun _ ↦ rfl

/-- If `g = k * exp X * exp Y` with `k` unitary, `X` real diagonal and `Y` strictly upper
triangular, the logarithm of the unitriangular Iwasawa factor of `g` is `Y`. -/
theorem iwasawaUnitriangularLog_eq (hk : k ∈ unitarySubgroup (GL (Fin n) 𝕜))
    (hX : X.IsDiag) (hY : Y.StrictBlockTriangular id)
    (hg : (g : Matrix (Fin n) (Fin n) 𝕜) = k * (exp X).map (algebraMap ℝ 𝕜) * exp Y) :
    iwasawaUnitriangularLog g = Y := by
  rw [iwasawaUnitriangularLog, (iwasawaHomeomorph_symm_eq hk hX hY hg).2]
  exact triangularLog_exp hY.blockTriangular fun i ↦ by rw [hY (le_refl i), map_zero]

end Formula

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
  · simp [iwasawaDiagonalLog]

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
  · simp [iwasawaUnitriangularLog]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem contMDiff_linear_comp {𝕜' : Type*} [RCLike 𝕜']
    {f : GL (Fin n) 𝕜 → Matrix (Fin n) (Fin n) 𝕜'}
    (hf : ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜) 𝓘(ℝ, Matrix (Fin n) (Fin n) 𝕜') ∞ f)
    {φ : G →* GL (Fin n) 𝕜} (hφ : Continuous φ) (L : Matrix (Fin n) (Fin n) 𝕜' →ₗ[ℝ] V) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ L (f (φ g)) :=
  L.toContinuousLinearMap.contDiff.contMDiff.comp
    (hf.comp (Lie.contMDiff_of_continuous_monoidHom φ hφ))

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
  contMDiff_linear_comp contMDiff_iwasawaDiagonalLog hφ L

/-- **The logarithm of the unitriangular Iwasawa factor is smooth**: along a continuous homomorphism
`φ` from a real Lie group to `GL n 𝕜`, every real linear function of it is smooth. -/
theorem contMDiff_iwasawaUnitriangularLog_comp (hφ : Continuous φ)
    (L : Matrix (Fin n) (Fin n) 𝕜 →ₗ[ℝ] V) :
    ContMDiff I 𝓘(ℝ, V) ∞ fun g ↦ L (iwasawaUnitriangularLog (φ g)) :=
  contMDiff_linear_comp contMDiff_iwasawaUnitriangularLog hφ L

end Comp

end TauCeti
