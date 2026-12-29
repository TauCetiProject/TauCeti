/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.GroupTheory.DoubleCoset.Identity
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Quotient
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.SpecialLinear
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup

/-!
# Examples of level quotients

* For `GL₁` over `ℚ`, the level `GL₁(ℤ̂) = ℤ̂^×` and the archimedean level `K_∞ = GL₁(ℝ) = ℝ^×`,
  the level quotient `ℚ^×\𝔸_ℚ^×/ℝ^× ℤ̂^×` is a single point, since every finite idele of `ℚ` is a
  positive rational number times an everywhere-integral unit.
* For `SLₙ` over the fraction field of a Dedekind domain, every open level `U` with the
  archimedean level `K_∞ = SLₙ(K_∞)` gives a one-point level quotient, by strong approximation.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti TauCeti.AdelicPoints
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Examples.LevelQuotient

/-- The level `GL₁(ℤ̂) = ℤ̂^×` of `GL₁` over `ℚ`: the finite adelic points whose determinant, the
single entry of their matrix, is an everywhere-integral unit. -/
noncomputable def integralLevel :
    Subgroup (FiniteAdelicPoints ℤ ℚ (coordinateHopfAlgebra ℚ 1)) :=
  (integralUnits ℤ ℚ).comap
    (Matrix.GeneralLinearGroup.det.comp (GeneralLinear.pointsMulEquiv (R := ℚ) 1).toMonoidHom)

/-- **`GL₁` over `ℚ`**: the level quotient `ℚ^×\𝔸_ℚ^×/ℝ^× ℤ̂^×` is a point. -/
example : Subsingleton (LevelQuotient integralLevel
    (⊤ : Subgroup (InfinitePoints ℚ (coordinateHopfAlgebra ℚ 1)))) := by
  rw [(LevelQuotient.classSetHomeomorph integralLevel).toEquiv.subsingleton_congr]
  -- every finite adelic point `x` is `γ u` with `γ` rational and `u ∈ GL₁(ℤ̂)`
  rw [subsingleton_doubleCosetQuotient_iff, Set.eq_univ_iff_forall]
  intro x
  obtain ⟨_, hq, u, hu, hqu⟩ := Subgroup.mem_sup.1 (ideleRatPos_sup_integralUnits_eq_top ▸
    Subgroup.mem_top (Matrix.GeneralLinearGroup.det (GeneralLinear.pointsMulEquiv 1 x)))
  obtain ⟨q, -, rfl⟩ := mem_ideleRatPos_iff.1 hq
  let γ := (GeneralLinear.pointsMulEquiv (R := ℚ) (A := ℚ) 1).symm
    (Matrix.GeneralLinearGroup.scalar (Fin 1) q)
  refine Set.mem_mul.2
    ⟨_, ⟨γ, rfl⟩, (finiteDiagonal ℤ ℚ (coordinateHopfAlgebra ℚ 1) γ)⁻¹ * x, ?_, by group⟩
  -- the determinant of `γ⁻¹ x` is the integral unit `u`
  have hγ : Matrix.GeneralLinearGroup.det
      (GeneralLinear.pointsMulEquiv 1 (finiteDiagonal ℤ ℚ (coordinateHopfAlgebra ℚ 1) γ)) =
        unitEmbedding ℤ ℚ q := by
    rw [finiteDiagonal_def, GeneralLinear.pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply,
      Matrix.GeneralLinearGroup.map_det, Matrix.GeneralLinearGroup.det_scalar]
    ext
    simp [unitEmbedding_apply]
  rw [integralLevel, SetLike.mem_coe, Subgroup.mem_comap]
  simpa only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply, map_mul, map_inv,
    hγ, ← hqu, inv_mul_cancel_left] using hu

/-- **`SLₙ`**: by strong approximation, the level quotient `SLₙ(K)\SLₙ(𝔸_K)/SLₙ(K_∞)U` is a
point for every open level `U`. -/
example {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (n : ℕ)
    {U : Subgroup (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n)))) :
    Subsingleton (LevelQuotient U
      (⊤ : Subgroup (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n)))) := by
  rw [(LevelQuotient.classSetHomeomorph U).toEquiv.subsingleton_congr]
  exact (hasStrongApproximation_specialLinear R K n ∅).subsingleton_doubleCosetQuotient hU

end TauCeti.Examples.LevelQuotient
