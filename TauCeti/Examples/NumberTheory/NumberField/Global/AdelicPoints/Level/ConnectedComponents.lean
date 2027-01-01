/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.ClassNumber.GeneralLinear
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Level.ConnectedComponents
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.StrongApproximation.SpecialLinear
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# Examples of connected components of adelic quotients

Let the rational points `G(K)` act on a connected space `E`.

* For `G = SLₙ` and every open level `U`, the quotient `SLₙ(K)\(E × SLₙ(𝔸_{K,f})/U)` is connected,
  by strong approximation.
* For `G = GLₙ` over a number field `F` and the level `GLₙ(Ô)`, with `n ≥ 1`, the quotient has as
  many connected components as the class number of `F`.
* For `G = GL₁` over `ℚ` and the level `ℤ̂^×`, the arithmetic group is `{±1}`.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField TauCeti TauCeti.AdelicPoints
open TauCeti.GeneralLinear (coordinateHopfAlgebra)

namespace TauCeti.Examples.LevelConnectedComponents

/-- **`SLₙ`**: the quotient at every open level is connected. -/
example {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (n : ℕ)
    {U : Subgroup (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))}
    (hU : IsOpen (U : Set (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n))))
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    [MulAction (WithConv (SpecialLinear.coordinateHopfAlgebra K n →ₐ[K] K)) E] :
    Subsingleton (ConnectedComponents
      (BalancedProduct (WithConv (SpecialLinear.coordinateHopfAlgebra K n →ₐ[K] K)) E
        (FiniteAdelicPoints R K (SpecialLinear.coordinateHopfAlgebra K n) ⧸ U))) := by
  rw [(connectedComponentsEquivClassSet hU).subsingleton_congr]
  exact (hasStrongApproximation_specialLinear R K n ∅).subsingleton_doubleCosetQuotient hU

/-- The level `GLₙ(R̂)`, as a subgroup of the finite adelic points of `GLₙ`. -/
noncomputable abbrev integralLevel (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (n : ℕ) :
    Subgroup (FiniteAdelicPoints R K (coordinateHopfAlgebra K n)) :=
  (integralGL K (Fin n) (R := R)).range.comap
    (GeneralLinear.pointsMulEquiv (R := K) (A := FiniteAdeleRing R K) n :
      FiniteAdelicPoints R K (coordinateHopfAlgebra K n) →* _)

/-- The level `GLₙ(R̂)` is open. -/
theorem isOpen_integralLevel (R K : Type*) [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (n : ℕ) :
    IsOpen (integralLevel R K n : Set (FiniteAdelicPoints R K (coordinateHopfAlgebra K n))) := by
  have h := (isOpenEmbedding_integralGL (R := R) K (Fin n)).isOpen_range.preimage
    (GeneralLinear.pointsContinuousMulEquiv (k := K) (R := FiniteAdeleRing R K) n).continuous
  convert h using 1
  ext x
  simp

/-- **`GLₙ`** over a number field `F`, for `n ≥ 1`: the quotient at the level `GLₙ(Ô)` has as many
connected components as the class number of `F`. -/
example (F : Type*) [Field F] [NumberField F] (n : ℕ) [NeZero n]
    {E : Type*} [TopologicalSpace E] [ConnectedSpace E]
    [MulAction (WithConv (coordinateHopfAlgebra F n →ₐ[F] F)) E] :
    Nat.card (ConnectedComponents
      (BalancedProduct (WithConv (coordinateHopfAlgebra F n →ₐ[F] F)) E
        (FiniteAdelicPoints (𝓞 F) F (coordinateHopfAlgebra F n) ⧸ integralLevel (𝓞 F) F n))) =
      classNumber F := by
  rw [Nat.card_congr (connectedComponentsEquivClassSet (isOpen_integralLevel _ _ n)),
    Nat.card_congr (classSetGeneralLinearEquiv (𝓞 F) F n), classNumber, Nat.card_eq_fintype_card]

/-- **`GL₁`** over `ℚ`: the arithmetic group of the level `ℤ̂^×` is `{±1}`. -/
example (γ : WithConv (coordinateHopfAlgebra ℚ 1 →ₐ[ℚ] ℚ)) :
    γ ∈ levelArithmetic 1 (integralLevel ℤ ℚ 1) ↔
      GeneralLinear.pointsMulEquiv (R := ℚ) 1 γ = 1 ∨
        GeneralLinear.pointsMulEquiv (R := ℚ) 1 γ = -1 := by
  rw [levelArithmetic_one, Subgroup.mem_comap, Subgroup.mem_comap, MonoidHom.coe_ofClass,
    finiteDiagonal_def, GeneralLinear.pointsMulEquiv_mapValue]
  generalize GeneralLinear.pointsMulEquiv (R := ℚ) 1 γ = g
  refine (map_algebraMap_mem_range_integralGL_iff (R := ℤ)).trans ⟨?_, ?_⟩
  · rintro ⟨δ, hδ⟩
    subst hδ
    have hdet : δ.det.val = δ.val 0 0 := Matrix.det_fin_one _
    refine (Int.units_eq_one_or δ.det).imp (fun h ↦ ?_) fun h ↦ ?_ <;>
    · ext i j
      fin_cases i, j
      simp [← hdet, h]
  · rintro (h | h)
    · exact ⟨1, by rw [map_one, h]⟩
    · refine ⟨-1, ?_⟩
      rw [h]
      ext i j
      fin_cases i, j
      simp

end TauCeti.Examples.LevelConnectedComponents
