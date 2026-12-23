/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.UnitaryRepresentation
import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann

/-!
# The Heisenberg representation of the Bargmann space is irreducible

Let `ℬ` be the Bargmann space of entire functions on `ι → ℂ` (`TauCeti.Fock.bargmannSpace`) and
`𝔟 : 𝓕(ε) → ℬ` the Bargmann map (`TauCeti.Fock.bargmannL2`). Let `ℋ` be the completion of the
Fock space `𝓕(ε)` for `⟨·, ·⟩`, with the embedding `j : 𝓕(ε) → ℋ`, its Heisenberg representation
`ϱ_ℋ` (`TauCeti.ReproducingModel.hilbertHeisenbergRep`) and its Weil representation `ω_ℋ`
(`TauCeti.ReproducingModel.hilbertWeilRep`), and let `U : ℋ ≃ ℬ` be the unitary isomorphism that
extends `𝔟` (`TauCeti.Fock.bargmannUnitary`).

The Heisenberg representation `ϱ_ℬ` of `ℬ` (`TauCeti.Fock.bargmannHeisenbergRep`) is the
transport of `ϱ_ℋ` along `U`, so `ϱ_ℬ(y) U = U ϱ_ℋ(y)`
(`TauCeti.Fock.bargmannHeisenbergRep_bargmannUnitary`), and the Weil operators
`ω_ℬ(u)`, `u ∈ U(ε)` (`TauCeti.Fock.bargmannWeilRep`), satisfy `ω_ℬ(u) U = U ω_ℋ(u)`
(`TauCeti.Fock.bargmannWeilRep_bargmannUnitary`). The constant function `𝔟 e = 1` is a vacuum
vector of `ϱ_ℬ`: `⟪𝔟 e, ϱ_ℬ(y) (𝔟 e)⟫ = e(y)` for the Gaussian `e(y) = exp (-|y|² / 2)`
(`TauCeti.Fock.inner_bargmannL2_vacuum_bargmannHeisenbergRep`). This file shows:

* *Schur's lemma*: a bounded operator `T` of `ℬ` that commutes with every `ϱ_ℬ(y)` is the scalar
  `⟪𝔟 e, T (𝔟 e)⟫`. So `ϱ_ℬ` is irreducible, in the sense that its commutant consists of
  scalars.
* The Weil operator `ω_ℬ(u)` is the only bounded operator `A` of `ℬ` with
  `A ϱ_ℬ(y) = ϱ_ℬ(u • y) A` for every `y` and `⟪𝔟 e, A (𝔟 e)⟫ = det(u₋₋)⁻¹`, where `u₋₋` is the
  block of `u` on the coordinates of sign `-1`.

## Main results

* `TauCeti.Fock.eq_smul_one_of_commute_bargmannHeisenbergRep`: Schur's lemma on `ℬ`.
* `TauCeti.Fock.eq_bargmannWeilRep_iff`: `ω_ℬ(u)` is the only bounded operator `A` of `ℬ` with
  `A ϱ_ℬ(y) = ϱ_ℬ(u • y) A` for every `y` and `⟪𝔟 e, A (𝔟 e)⟫ = det(u₋₋)⁻¹`.

## References

* The Bargmann space, the map `𝔟` and the operators `ϱ_ℬ` and `ω_ℬ` are those of the modules
  `TauCeti.Analysis.HeisenbergModel.Fock.EntireHilbertSpace` and
  `TauCeti.Analysis.HeisenbergModel.Fock.UnitaryRepresentation`; the completion `ℋ`, its
  representations and Schur's lemma on `ℋ` are those of
  `TauCeti.Analysis.HeisenbergModel.CompletionRepresentation`, and the uniqueness of the Weil
  operators of a representation with a vacuum vector is that of
  `TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`.
-/

public noncomputable section

open scoped InnerProductSpace

namespace TauCeti.Fock

open ReproducingModel HeisenbergDatum.Representation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ}

/-! ### Schur's lemma -/

/-- **Schur's lemma on the Bargmann space**: a bounded operator `T` of `ℬ` that commutes with every
Heisenberg operator `ϱ_ℬ(y)` is the scalar `⟪𝔟 e, T (𝔟 e)⟫`, where `𝔟 e` is the constant
function `1`. -/
theorem eq_smul_one_of_commute_bargmannHeisenbergRep (T : bargmannSpace ι →L[ℂ] bargmannSpace ι)
    (hT : ∀ y, Commute T (bargmannHeisenbergRep ε y)) :
    T = ⟪bargmannL2 ε (vacuum : FockSpace ε), T (bargmannL2 ε vacuum)⟫_ℂ • 1 := by
  -- `U⁻¹ T U` commutes with every `ϱ_ℋ(y)`, so it is a scalar by Schur's lemma on `ℋ`.
  have h := eq_smul_one_of_commute_hilbertHeisenbergRep
    ((bargmannUnitary ε).symm.conjStarAlgEquiv T) fun y ↦ by
      refine ContinuousLinearMap.ext fun f ↦ ?_
      have hTy := congr($((hT y).eq) (bargmannUnitary ε f))
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        bargmannHeisenbergRep_bargmannUnitary] at hTy
      simp [ContinuousLinearMap.mul_def, hTy]
  -- So `T (U f) = U (U⁻¹ T U f) = c • U f`, with `c = ⟪j e, U⁻¹ T U (j e)⟫ = ⟪𝔟 e, T (𝔟 e)⟫`.
  refine ContinuousLinearMap.ext fun g ↦ ?_
  obtain ⟨f, rfl⟩ := (bargmannUnitary ε).surjective g
  have hf := congr(bargmannUnitary ε ($h f))
  simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_symm,
    LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.inner_map_eq_flip,
    bargmannUnitary_toHilbertCompletion] at hf
  simpa using hf

/-! ### Uniqueness of the Weil operators -/

/-- **Uniqueness of the Weil operators of the Bargmann space**: a bounded operator `A` of `ℬ` is
the Weil operator `ω_ℬ(u)` if and only if `A ϱ_ℬ(y) = ϱ_ℬ(u • y) A` for every `y` and
`⟪𝔟 e, A (𝔟 e)⟫ = det(u₋₋)⁻¹`, where `𝔟 e` is the constant function `1` and `u₋₋` is the block
of `u` on the coordinates of sign `-1`. -/
theorem eq_bargmannWeilRep_iff {u : unitaryGroup ε} {A : bargmannSpace ι →L[ℂ] bargmannSpace ι} :
    A = bargmannWeilRep ε u ↔
      (∀ y f, A (bargmannHeisenbergRep ε y f) = bargmannHeisenbergRep ε (u • y) (A f)) ∧
        ⟪bargmannL2 ε (vacuum : FockSpace ε), A (bargmannL2 ε vacuum)⟫_ℂ =
          (negBlock ε ((u : GL ι ℂ) : Matrix ι ι ℂ)).det⁻¹ := by
  -- `𝔟 e` is a vacuum vector of `ϱ_ℬ` and its commutant consists of scalars, so this is the
  -- uniqueness of the Weil operators of a representation with a vacuum vector.
  have hξ := inner_bargmannL2_vacuum_bargmannHeisenbergRep (ε := ε)
  have hϱ (T : bargmannSpace ι →L[ℂ] bargmannSpace ι)
      (hT : ∀ y, Commute T (bargmannHeisenbergRep ε y)) : ∃ c : ℂ, T = c • 1 :=
    ⟨_, eq_smul_one_of_commute_bargmannHeisenbergRep T hT⟩
  -- The unitary isomorphism `ℋ ≃ ℬ` of the vacuum vector `𝔟 e` is `U`.
  have hV : (bargmannHeisenbergRep ε).vacuumEquiv (measure ι) hξ hϱ = bargmannUnitary ε := by
    have h := (bargmannHeisenbergRep ε).eq_vacuumIsometry_of_intertwines hξ
      (μ := measure ι) (T := (bargmannUnitary ε : _ →L[ℂ] bargmannSpace ι)) (by simp) (by simp)
    exact LinearIsometryEquiv.ext fun f ↦ by simpa using congr($h f).symm
  -- `ω_ℬ(u) = U ω_ℋ(u) U⁻¹`.
  have hω : (bargmannWeilRep ε u : bargmannSpace ι →L[ℂ] bargmannSpace ι) =
      (bargmannUnitary ε).conjStarAlgEquiv
        (hilbertWeilRep (multiplier ε) cocycle_multiplier u) := by
    refine ContinuousLinearMap.ext fun g ↦ ?_
    obtain ⟨f, rfl⟩ := (bargmannUnitary ε).surjective g
    simp
  rw [hω, ← hV, eq_conjStarAlgEquiv_hilbertWeilRep_iff]
  simp [multiplier_apply]

end TauCeti.Fock
