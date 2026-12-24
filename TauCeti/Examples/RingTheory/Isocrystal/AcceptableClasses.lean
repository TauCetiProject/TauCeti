/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.LocalField

/-!
# Examples of acceptable classes in `GL_n`

Let `E` be a nonarchimedean local field with uniformizer `π`, and let `σ` be the Frobenius of the
completed maximal unramified extension `Breve E`.

* `B(GL₂, {(1, 0)})` has exactly two elements: the ordinary class, of the diagonal matrix with
  entries `π` and `1`, and the basic class, of the matrix with rows `(0, π)` and `(1, 0)`.
* `B(GL_n, {0})` consists of the class of the identity matrix.
-/

open Matrix MonoidHom TauCeti TauCeti.MaxUnramifiedCompletion ValuativeRel

variable {E : Type*} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {π : 𝒪[E]}

-- The Drinfeld case: `B(GL₂, {(1, 0)})` consists of the ordinary and the basic class.
example (hπ : Irreducible π) {b₀ b₁ : GL (Fin 2) (Breve E)}
    (h₀ : (b₀ : Matrix (Fin 2) (Fin 2) (Breve E)) = !![algebraMap E (Breve E) π, 0; 0, 1])
    (h₁ : (b₁ : Matrix (Fin 2) (Fin 2) (Breve E)) = !![0, algebraMap E (Breve E) π; 1, 0]) :
    GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E)
        (algebraMap E (Breve E) π) ![1, 0] =
      {TwistedConjClasses.mk _ b₀, TwistedConjClasses.mk _ b₁} := by
  have hvπ := discreteNormalization_algebraMap_of_irreducible hπ
  have hσπ : (frobenius E : Breve E →+* Breve E) (algebraMap E (Breve E) π) =
      algebraMap E (Breve E) π := by simp
  -- `b₀` is diagonal, with slopes `1` and `0`
  have hs₀ : (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      b₀).HasNewtonSlopes (algebraMap E (Breve E) π) ![1, 0] := by
    refine TwistedConjClasses.hasNewtonSlopes_mk.2 (LinearMap.hasNewtonSlopes_iff.2
      ⟨Pi.basisFun _ _, 1, ![1, 0], one_pos, fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_⟩)
    ext j
    fin_cases i <;> fin_cases j <;> simp [h₀, mulVecSemilinear_apply, mulVec, dotProduct]
  -- the square of `x ↦ b₁ σ(x)` multiplies the standard basis by `π`, so both slopes are `1 / 2`
  have hs₁ : (TwistedConjClasses.mk (GeneralLinearGroup.map (frobenius E : Breve E →+* Breve E))
      b₁).HasNewtonSlopes (algebraMap E (Breve E) π) ![1 / 2, 1 / 2] := by
    refine TwistedConjClasses.hasNewtonSlopes_mk.2 (LinearMap.hasNewtonSlopes_iff.2
      ⟨Pi.basisFun _ _, 2, ![1, 1], two_pos, fun i ↦ by fin_cases i <;> simp, fun i ↦ ?_⟩)
    ext j
    fin_cases i <;> fin_cases j <;>
      simp [h₁, Function.iterate_succ, mulVecSemilinear_apply, mulVec, dotProduct]
  have hanti : Antitone (![1, 0] : Fin 2 → ℤ) := by simp [antitone_vecCons]
  have hbij := bijOn_newtonVectorEquiv_acceptableClasses hπ hanti
  rw [admissibleNewtonVectors_one_zero] at hbij
  have hper (n : ℕ) (hn : n ≠ 0) := exists_minimalPeriod_frobenius_eq E hn
  ext c
  refine ⟨fun hc ↦ ?_, ?_⟩
  · have hν {ν : Fin 2 → ℚ} (h : (newtonVectorEquiv hπ 2 c : Fin 2 → ℚ) = ν) :
        c.HasNewtonSlopes (algebraMap E (Breve E) π) ν :=
      h ▸ hasNewtonSlopes_newtonVectorEquiv hπ c
    rcases hbij.mapsTo hc with h | h
    · exact .inl ((hν h).eq_of_hasNewtonSlopes hσπ hper hs₀)
    · exact .inr ((hν h).eq_of_hasNewtonSlopes hσπ hper hs₁)
  · have hmem {ν : Fin 2 → ℚ} (hν : ν ∈ admissibleNewtonVectors ![1, 0])
        (hc : c.HasNewtonSlopes (algebraMap E (Breve E) π) ν) :=
      (GeneralLinear.mem_acceptableClasses_iff_mem_admissibleNewtonVectors
        (discreteNormalization_frobenius E) hvπ hσπ hanti
        (mem_admissibleNewtonVectors.1 hν).1.antitone hc).2 hν
    rw [admissibleNewtonVectors_one_zero] at hmem
    rintro (rfl | rfl)
    · exact hmem (.inl rfl) hs₀
    · exact hmem (.inr rfl) hs₁

-- For the trivial cocharacter only the class of the identity matrix is acceptable.
example (hπ : Irreducible π) (n : ℕ) :
    GeneralLinear.acceptableClasses (frobenius E : Breve E →+* Breve E)
        (algebraMap E (Breve E) π) (fun _ : Fin n ↦ 0) = {TwistedConjClasses.mk _ 1} := by
  have hπ0 : algebraMap E (Breve E) π ≠ 0 := (Valuation.ne_zero_iff _).1
    (discreteNormalization_algebraMap_of_irreducible hπ ▸ WithZero.exp_ne_zero)
  have h1 : GeneralLinearGroup.diagonal (fun _ : Fin n ↦ (1 : (Breve E)ˣ)) = 1 := map_one _
  simpa [h1] using GeneralLinear.acceptableClasses_const (ι := Fin n) (ϖ := Units.mk0 _ hπ0)
    (σ := (frobenius E : Breve E →+* Breve E)) (by simp)
    (fun _ hn ↦ exists_minimalPeriod_frobenius_eq E hn) 0
