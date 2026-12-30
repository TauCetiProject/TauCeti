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

* On the constant function `1` the operator of a double coset `J g J` is multiplication by `ν(J)`
  times the number of cosets `t J` in `J g J`.
* For `GL₂` over the finite adeles of a Dedekind domain and a place `v` outside the level, this
  number is `q_v + 1`, so the constant function has `T_v`-eigenvalue `q_v + 1` when `ν(J) = 1`.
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

/-- `R(1_{J g J}) 1 = ν(J) * #(J g J / J)`. -/
theorem integratedAction_indicatorDoubleCoset_one_apply {g : D}
    [(ConjAct.toConjAct g • J.toSubgroup).IsFiniteRelIndex J.toSubgroup]
    {ι : Type*} [Fintype ι] {t : ι → D} (ht : J.toSubgroup.IsCosetSystem J.toSubgroup g t)
    (p : G × D) :
    (integratedAction ν (finiteRightTranslate I G D)
      (Subgroup.HeckeFunctionAlgebra.toCompactlySupported J hJ
        (.indicatorDoubleCoset J.toSubgroup ℂ g)) 1).val p =
      ν (J.toCompactOpens hJ) * Fintype.card ι := by
  rw [integratedAction_indicatorDoubleCoset_apply ν hJ ht (one_mem _)]
  simp

/-- Shrinking the level is compatible with the projections onto the functions of fixed level. -/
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

end General

section GL2

open IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] [∀ v : HeightOneSpectrum R, Finite (R ⧸ v.asIdeal)]
  (n : HeightOneSpectrum R →₀ ℕ) (T : Set (HeightOneSpectrum R))

variable (K) in
/-- The mixed level of `GL₂` as an open subgroup. -/
noncomputable abbrev openLevel : OpenSubgroup (GL (Fin 2) (FiniteAdeleRing R K)) :=
  ⟨mixedLevel K n T, isOpen_mixedLevel K n T⟩

variable (K) in
/-- The mixed level is compact if the residue fields are finite. -/
theorem isCompact_openLevel :
    IsCompact (openLevel K n T : Set (GL (Fin 2) (FiniteAdeleRing R K))) :=
  isCompact_mixedLevel K n T

/-- At a place `v` outside the level, the constant function `1` has `T_v`-eigenvalue `q_v + 1`, if
the level has volume `1`. -/
example (ν : HaarMeasureWithValues ℂ (GL (Fin 2) (FiniteAdeleRing R K)))
    (hν : ν ((openLevel K n T).toCompactOpens (isCompact_openLevel K n T)) = 1)
    {v : HeightOneSpectrum R} (hv : n v = 0) {ϖ : v.adicCompletionIntegers K}
    (hϖ : Irreducible ϖ) {π : (v.adicCompletion K)ˣ}
    (hπ : algebraMap _ (v.adicCompletion K) ϖ = π)
    [(ConjAct.toConjAct (heckeElement K v π) •
      (openLevel K n T).toSubgroup).IsFiniteRelIndex (openLevel K n T).toSubgroup]
    (p : G × GL (Fin 2) (FiniteAdeleRing R K)) :
    (integratedAction ν (finiteRightTranslate I G (GL (Fin 2) (FiniteAdeleRing R K)))
      (Subgroup.HeckeFunctionAlgebra.toCompactlySupported (openLevel K n T)
        (isCompact_openLevel K n T)
        (.indicatorDoubleCoset (openLevel K n T).toSubgroup ℂ (heckeElement K v π))) 1).val p =
      Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) + 1 := by
  have e : (v.adicCompletionIntegers K ⧸ Ideal.span {ϖ}) ≃
      IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
    (Ideal.quotEquivOfEq
      ((IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ).symm).toEquiv
  have : Finite (v.adicCompletionIntegers K ⧸ Ideal.span {ϖ}) := .of_equiv _ e.symm
  have := Fintype.ofFinite (v.adicCompletionIntegers K ⧸ Ideal.span {ϖ})
  have hα : Function.Bijective fun q : v.adicCompletionIntegers K ⧸ Ideal.span {ϖ} ↦
      Ideal.Quotient.mk (Ideal.span {ϖ}) q.out := by
    simp only [Ideal.Quotient.mk_out]
    exact Function.bijective_id
  rw [integratedAction_indicatorDoubleCoset_one_apply ν (openLevel K n T) _
    (isCosetSystem_heckeElement (T := T) hv hϖ hπ hα) p, hν, one_mul, Fintype.card_option,
    ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.cast_add_one]

end GL2

end TauCeti.Examples.FiniteHecke
