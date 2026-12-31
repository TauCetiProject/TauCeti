/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.FunctorOfPoints
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
public import TauCeti.GroupTheory.DoubleCoset.Identity
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.SpecialLinear
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# Examples of level quotients

* For `GL₁` over `ℚ`, the level `GL₁(ℤ̂) = ℤ̂^×` and the archimedean level `K_∞ = GL₁(ℝ) = ℝ^×`,
  the level quotient `ℚ^×\𝔸_ℚ^×/ℝ^× ℤ̂^×` is a single point, since every finite idele of `ℚ` is a
  positive rational number times an everywhere-integral unit.
* For `SLₙ` over the fraction field of a Dedekind domain, every open level `U` with the
  archimedean level `K_∞ = SLₙ(K_∞)` gives a one-point level quotient, by strong approximation.
* For `SLₙ` over a number field, the level quotient of a compact level `U` and a compact archimedean
  level `K_∞` is Hausdorff. At a neat level `U` the level map from an open level `U' ≤ U` is a
  finite covering map with fibres of `[U : U']` points. For `K = ℚ`, `n = 2`, `K_∞ = SO(2)` and
  principal levels `M` and `N`, with `N ∣ M` and `N ≥ 3`, this is the covering
  `Γ(M)\ℍ → Γ(N)\ℍ`.
-/

public section

open NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing TauCeti TauCeti.AdelicPoints
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Examples.LevelQuotient

/-- **`GL₁` over `ℚ`**: the level quotient `ℚ^×\𝔸_ℚ^×/ℝ^× ℤ̂^×` is a point. The level
`GL₁(ℤ̂) = ℤ̂^×` is the range of `integralGL`, read on points through
`GeneralLinear.pointsMulEquiv`. -/
example : Subsingleton (LevelQuotient
    ((integralGL ℚ (Fin 1) (R := ℤ)).range.comap
      (GeneralLinear.pointsMulEquiv (R := ℚ) 1).toMonoidHom)
    (⊤ : Subgroup (InfinitePoints ℚ (coordinateHopfAlgebra ℚ 1)))) := by
  rw [(LevelQuotient.classSetHomeomorph _).toEquiv.subsingleton_congr]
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
  rw [SetLike.mem_coe, Subgroup.mem_comap, integralGL_def,
    Matrix.GeneralLinearGroup.mem_range_map_iff_det_mem_range,
    range_units_map_val_eq_integralUnits]
  simpa only [MulEquiv.coe_toMonoidHom, map_mul, map_inv, hγ, ← hqu, inv_mul_cancel_left] using hu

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

section SpecialLinear

/-- `SLₙ` has no nontrivial rational character. -/
theorem subsingleton_groupLike_specialLinear (k : Type*) [Field k] (n : ℕ) :
    Subsingleton (GroupLike k (SpecialLinear.coordinateHopfAlgebra k n)) :=
  ⟨fun χ ψ ↦ (SpecialLinear.groupLike_eq_one k n χ).trans
    (SpecialLinear.groupLike_eq_one k n ψ).symm⟩

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
  {U U' : Subgroup (FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n))}
  {Kinf : Subgroup (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n))}

/-- **`SLₙ`**: the level quotient of a compact level and a compact archimedean level is
Hausdorff. -/
example
    (hU : IsCompact
      (U : Set (FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hK : IsCompact (Kinf : Set (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n)))) :
    T2Space (LevelQuotient U Kinf) :=
  have := subsingleton_groupLike_specialLinear K n
  LevelQuotient.t2Space hU hK.isClosed (isCompact_levelSubgroup_bot_inf_normOne hK)
    (levelSubgroup_bot_sup_normOne_eq_top Kinf)

/-- **`SLₙ`**: at a neat compact level `U` and a compact archimedean level, the level map from an
open level `U' ≤ U` is a finite covering map of degree `[U : U']`. -/
example {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L] [CharZero L] (hn : IsNeatLevel L U)
    (h : U' ≤ U)
    (hU : IsCompact
      (U : Set (FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hU' : IsOpen (U' : Set (FiniteAdelicPoints (𝓞 K) K (SpecialLinear.coordinateHopfAlgebra K n))))
    (hK : IsCompact (Kinf : Set (InfinitePoints K (SpecialLinear.coordinateHopfAlgebra K n)))) :
    IsFiniteCover (LevelQuotient.levelMap h (le_refl Kinf)) ∧
      ∀ q, Nat.card (LevelQuotient.levelMap h (le_refl Kinf) ⁻¹' {q}) = U'.relIndex U :=
  have := subsingleton_groupLike_specialLinear K n
  ⟨LevelQuotient.isFiniteCover_levelMap hn.isMulTorsionFree h hU hU' hK.isClosed
      (isCompact_levelSubgroup_bot_inf_normOne hK) (levelSubgroup_bot_sup_normOne_eq_top Kinf),
    LevelQuotient.natCard_preimage_levelMap hn.isMulTorsionFree h hU
      (isCompact_levelSubgroup_bot_inf_normOne hK)⟩

end SpecialLinear

end TauCeti.Examples.LevelQuotient
