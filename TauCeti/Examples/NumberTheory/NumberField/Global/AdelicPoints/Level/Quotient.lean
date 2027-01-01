/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.Covering
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.NeatLevel.Basic
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.SpecialLinear
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear

/-!
# Examples of level quotients

* For `GL₁` over `ℚ`, the level `GL₁(ℤ̂) = ℤ̂^×` and the archimedean level `K_∞ = GL₁(ℝ) = ℝ^×`,
  the level quotient `ℚ^×\𝔸_ℚ^×/ℝ^× ℤ̂^×` is a single point, since its class set is in bijection
  with the class group of `ℤ`, which is trivial.
* For `SLₙ` over the fraction field of a Dedekind domain, every open level `U` with the
  archimedean level `K_∞ = SLₙ(K_∞)` gives a one-point level quotient, by strong approximation.
* For `SLₙ` over a number field, the level quotient of a compact level `U` and a compact archimedean
  level `K_∞` is Hausdorff. At a neat level `U` the level map from an open level `U' ≤ U` is a
  finite covering map with fibres of `[U : U']` points. The classical picture, not formalized here,
  is the covering `Γ(M)\ℍ → Γ(N)\ℍ` for `N ∣ M` and `N ≥ 3`, with `K = ℚ`, `n = 2`, `K_∞ = SO(2)`
  and principal levels.
-/

public section

open NumberField IsDedekindDomain TauCeti TauCeti.AdelicPoints
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Examples.LevelQuotient

/-- **`GL₁` over `ℚ`**: the level quotient `ℚ^×\𝔸_ℚ^×/ℝ^× ℤ̂^×` is a point. -/
example : Subsingleton (LevelQuotient (integralLevelGeneralLinear ℤ ℚ 1)
    (⊤ : Subgroup (InfinitePoints ℚ (coordinateHopfAlgebra ℚ 1)))) := by
  rw [(LevelQuotient.classSetHomeomorph _).toEquiv.subsingleton_congr]
  exact (classSetGeneralLinearEquiv ℤ ℚ 1).subsingleton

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
  ⟨LevelQuotient.isFiniteCover_levelMap hn.isMulTorsionFree h hU
      (hU'.preimage continuous_subtypeVal) hK.isClosed
      (isCompact_levelSubgroup_bot_inf_normOne hK) (levelSubgroup_bot_sup_normOne_eq_top Kinf),
    LevelQuotient.natCard_preimage_levelMap hn.isMulTorsionFree h hU
      (isCompact_levelSubgroup_bot_inf_normOne hK)⟩

end SpecialLinear

end TauCeti.Examples.LevelQuotient
