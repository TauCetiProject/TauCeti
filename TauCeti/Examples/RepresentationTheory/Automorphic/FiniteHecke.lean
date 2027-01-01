/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GL2.FiniteAdeleRing.HeckeElement
public import TauCeti.RepresentationTheory.Automorphic.FiniteHecke.HeckeRing

/-!
# Checks for finite Hecke operators

* For `GL₂` over the finite adeles of a Dedekind domain and a place `v` outside the level `U`, the
  constant function has `T_v`-eigenvalue `q_v + 1` when `ν(U) = 1`. The double coset of `T_v` in the
  Hecke ring has the same eigenvalue, without a choice of `ν`.
* If `K ≤ J`, then `R(e_K) R(e_J) = R(e_J) = R(e_J) R(e_K)`.
* For `J` finite, the double coset `J 1 {1}` sends any function `f` to the sum of `f (x, s γ)`
  over `γ` in `J`, with no division by the order of `J`.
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
      ((OpenSubgroup.toSubgroup_le.2 hKJ).trans
        (HeckeAlgebra.le_stabilizer_normalizedIndicator h)) f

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

section Trace

variable {D : Type*} [Group D] [TopologicalSpace D] [ContinuousConstSMul (ConjAct D) D]

/-- For a finite subgroup `J`, the double coset `J 1 {1}` sends a function `f`, with no condition on
its level, to the function `(x, s) ↦ ∑ f (x, s γ)` of level `J`, the sum over all `γ` in `J`. -/
example (J : Subgroup D) [Fintype J]
    (f : invariants ((finiteRightTranslate I G D).comp (⊥ : Subgroup D).subtype)) (p : G × D) :
    ((HeckeCoset.mk J ⊥ (1 : (⊤ : Submonoid D))).invariantsHecke (finiteRightTranslate I G D) f :
      adelicSmoothFunctions I G D).val p = ∑ γ : J, f.val.val (p.1, p.2 * γ) := by
  refine val_invariantsHecke_apply _
    ((Subgroup.isCosetSystem_congr_of_mem (HeckeCoset.rep_mk_mem_doubleCoset _)).2 ?_) f p
  refine ⟨fun γ ↦ DoubleCoset.mem_doubleCoset.2 ⟨γ, γ.property, 1, one_mem _, by simp⟩,
    fun x hx ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨y, hy, z, hz, rfl⟩ := DoubleCoset.mem_doubleCoset.1 hx
    obtain rfl := Subgroup.mem_bot.1 hz
    exact Set.mem_iUnion.2 ⟨⟨y, hy⟩, (mem_leftCoset_iff _).2 (by simp)⟩
  · exact Subtype.ext (inv_mul_eq_one.1 (Subgroup.mem_bot.1 (QuotientGroup.eq.1 hab)))

end Trace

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
  rw [integratedAction_one, Subgroup.HeckeFunctionAlgebra.integral_indicatorDoubleCoset, hν,
    one_mul, hU, relIndex_heckeElement hv hϖ hπ, Nat.cast_add_one]
  simp

/-- At a place `v` outside the level `U`, the double coset of `T_v` in the Hecke ring has eigenvalue
`q_v + 1` on the constant function `1`. -/
example {U : Subgroup (GL (Fin 2) (FiniteAdeleRing R K))} (hU : U = mixedLevel K n T)
    {v : HeightOneSpectrum R} [Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers K))]
    (hv : n v = 0) {ϖ : v.adicCompletionIntegers K} (hϖ : Irreducible ϖ)
    {π : (v.adicCompletion K)ˣ} (hπ : algebraMap _ (v.adicCompletion K) ϖ = π)
    {f : invariants ((finiteRightTranslate I G (GL (Fin 2) (FiniteAdeleRing R K))).comp U.subtype)}
    (hf : f.val = 1) :
    ((HeckeCoset.mk U U ⟨heckeElement K v π, Submonoid.mem_top _⟩).invariantsHecke
      (finiteRightTranslate I G (GL (Fin 2) (FiniteAdeleRing R K))) f :
        adelicSmoothFunctions I G (GL (Fin 2) (FiniteAdeleRing R K))) =
      (Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers K)) + 1) • 1 := by
  rw [invariantsHecke_eq_degree_smul _ 1 (by rw [hf, map_one]), hf]
  congr 1
  have ht := Subgroup.isCosetSystem_out_mul U U ((HeckeCoset.mk U U
    (⟨heckeElement K v π, Submonoid.mem_top _⟩ : (⊤ : Submonoid _))).rep : GL (Fin 2) _)
  rw [← ht.natCard_eq_degree, ((Subgroup.isCosetSystem_congr_of_mem
    (HeckeCoset.rep_mk_mem_doubleCoset _)).1 ht).natCard_eq_relIndex, hU,
    relIndex_heckeElement hv hϖ hπ]

end GL2

end TauCeti.Examples.FiniteHecke
