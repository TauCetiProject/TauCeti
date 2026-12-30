/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.FiniteAdeleRing.HeckeElement
public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.Stage

/-!
# Checks for finite Hecke operators

* For `GL₂` over the finite adeles of a Dedekind domain and a place `v` outside the level `U`, the
  constant function has `T_v`-eigenvalue `q_v + 1` when `ν(U) = 1`.
* If `K ≤ J`, then `R(e_K) R(e_J) = R(e_J) = R(e_J) R(e_K)`.
-/

public section

open IsDedekindDomain LocallyConstant Representation TauCeti TauCeti.adelicSmoothFunctions
  TauCeti.HaarMeasureWithValues
open scoped ContDiff Manifold MatrixGroups Pointwise

namespace TauCeti.Examples.FiniteHecke

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M}
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G]

section General

variable {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  (ν : HaarMeasureWithValues ℂ D) (J : OpenSubgroup D) (hJ : IsCompact (J : Set D))

/-- For `K ≤ J`, `R(e_K) R(e_J) = R(e_J)`: a function of level `J` has level `K`. -/
example [T2Space D] {K : OpenSubgroup D} (hK : IsCompact (K : Set D)) (hKJ : K ≤ J)
    (h : IsUnit (ν (J.toCompactOpens hJ))) (h' : IsUnit (ν (K.toCompactOpens hK)))
    (f : adelicSmoothFunctions I G D) :
    integratedAction ν (finiteRightTranslate I G D)
        (HeckeAlgebra.normalizedIndicator ν K hK h').toCompactlySupported
        (integratedAction ν (finiteRightTranslate I G D)
          (HeckeAlgebra.normalizedIndicator ν J hJ h).toCompactlySupported f) =
      integratedAction ν (finiteRightTranslate I G D)
        (HeckeAlgebra.normalizedIndicator ν J hJ h).toCompactlySupported f :=
  (integratedAction_normalizedIndicator_eq_self_iff_mem_level ν hK h').2 <|
    integratedAction_mem_level ν _
      (le_trans hKJ (HeckeAlgebra.le_stabilizer_normalizedIndicator h)) f

/-- For `K ≤ J`, `R(e_J) R(e_K) = R(e_J)`: averaging over `K` first does not change the average
over `J`. -/
example [T2Space D] {K : OpenSubgroup D} (hK : IsCompact (K : Set D)) (hKJ : K ≤ J)
    (h : IsUnit (ν (J.toCompactOpens hJ))) (h' : IsUnit (ν (K.toCompactOpens hK)))
    (f : adelicSmoothFunctions I G D) :
    integratedAction ν (finiteRightTranslate I G D)
        (HeckeAlgebra.normalizedIndicator ν J hJ h).toCompactlySupported
        (integratedAction ν (finiteRightTranslate I G D)
          (HeckeAlgebra.normalizedIndicator ν K hK h').toCompactlySupported f) =
      integratedAction ν (finiteRightTranslate I G D)
        (HeckeAlgebra.normalizedIndicator ν J hJ h).toCompactlySupported f := by
  rw [← integratedAction_convolution, ← HeckeAlgebra.toCompactlySupported_mul,
    HeckeAlgebra.normalizedIndicator_mul_normalizedIndicator_of_ge h h' hKJ]

end General

section GL2

open IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K]
  (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R))

/-- At a place `v` outside the level `U`, the constant function `1` has `T_v`-eigenvalue `q_v + 1`,
if `U` has volume `1`. -/
example {U : OpenSubgroup (GL (Fin 2) (FiniteAdeleRing R K))} (hU : U.toSubgroup = mixedLevel K n T)
    (hUc : IsCompact (U : Set (GL (Fin 2) (FiniteAdeleRing R K))))
    (ν : HaarMeasureWithValues ℂ (GL (Fin 2) (FiniteAdeleRing R K)))
    (hν : ν (U.toCompactOpens hUc) = 1)
    {v : HeightOneSpectrum R} [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]
    (hv : n v = 0) {ϖ : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ)
    {π : (v.adicCompletion K)ˣ} (hπ : algebraMap _ (v.adicCompletion K) ϖ = π)
    [(ConjAct.toConjAct (heckeElement K v π) • U.toSubgroup).IsFiniteRelIndex U.toSubgroup]
    (p : G × GL (Fin 2) (FiniteAdeleRing R K)) :
    (integratedAction ν (finiteRightTranslate I G (GL (Fin 2) (FiniteAdeleRing R K)))
      (Subgroup.HeckeFunctionAlgebra.toCompactlySupported U hUc
        (.indicatorDoubleCoset U.toSubgroup ℂ (heckeElement K v π))) 1).val p =
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) + 1 := by
  rw [← map_one (algebraMap ℂ (adelicSmoothFunctions I G _)), integratedAction_algebraMap,
    Subgroup.HeckeFunctionAlgebra.integral_indicatorDoubleCoset, hν, one_mul, mul_one, hU,
    relIndex_heckeElement hv hϖ hπ, Nat.cast_add_one]
  simp

end GL2

end TauCeti.Examples.FiniteHecke
