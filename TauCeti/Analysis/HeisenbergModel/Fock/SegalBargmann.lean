/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.Schroedinger
public import TauCeti.Analysis.HeisenbergModel.Fock.UnitaryRepresentation
public import TauCeti.Analysis.HeisenbergModel.StoneVonNeumann

/-!
# The Segal–Bargmann transform

Let `ε` be signs on a finite type `ι`, and `β_ε`, `e` and `μ` the Heisenberg datum, the Gaussian
vacuum and the measure of the Fock model on `ℂ^ι`. Write `E = EuclideanSpace ℝ ι`, `ϱ` for the
Schrödinger representation of `β_ε` on `L²(E)` (`TauCeti.Fock.schroedingerRep`) and `φ_e` for its
vacuum vector (`TauCeti.Fock.schroedingerVacuum`), a unit vector with `⟪φ_e, ϱ(z) φ_e⟫ = e(z)`.
Let `ℋ` be the completion of the Fock space `𝓕(ε)` for `⟨·, ·⟩`, with the embedding
`j : 𝓕(ε) → ℋ` and the Heisenberg representation `ϱ_ℋ`
(`TauCeti.ReproducingModel.hilbertHeisenbergRep`), and `ℬ` the Bargmann space of entire functions,
with the unitary isomorphism `U : ℋ ≃ ℬ` that extends the Bargmann map `𝔟`
(`TauCeti.Fock.bargmannUnitary`) and the Heisenberg representation `ϱ_ℬ = U ϱ_ℋ U⁻¹`
(`TauCeti.Fock.bargmannHeisenbergRep`).

* *The comparison map.* Every bounded operator of `L²(E)` that commutes with all `ϱ(z)` is a
  scalar, so the Stone–von Neumann theorem
  (`TauCeti.HeisenbergDatum.Representation.vacuumEquiv`) gives a unitary isomorphism `ℋ ≃ L²(E)`
  that sends `j e` to `φ_e`. Its inverse `ℐ : L²(E) ≃ ℋ` sends `φ_e` to `j e` and intertwines `ϱ`
  with `ϱ_ℋ`. On `j v` its inverse is `∫ v(y) ϱ(y) φ_e dμ(y)`, the vector whose coefficient
  `x ↦ ⟪ϱ(x) φ_e, ℐ⁻¹ (j v)⟫` against the vacuum vector is `v`.
* *The Segal–Bargmann transform.* `B = U ℐ : L²(E) ≃ ℬ` is a unitary isomorphism that sends `φ_e`
  to the constant function `𝔟 e = 1` and intertwines `ϱ` with `ϱ_ℬ`. It is the only bounded
  operator `T : L²(E) → ℬ` with `T ϱ(y) = ϱ_ℬ(y) T` for every `y` and `T φ_e = 𝔟 e`: for such `T`,
  `B⁻¹ T` commutes with every `ϱ(y)` and fixes `φ_e`, so it is `1` by the irreducibility of `ϱ`
  (`TauCeti.Fock.eq_smul_one_of_commute_schroedingerRep`).

## Main definitions

* `TauCeti.Fock.schroedingerEquiv`: the comparison map `ℐ : L²(E) ≃ ℋ`.
* `TauCeti.Fock.bargmannTransform`: the Segal–Bargmann transform `B = U ℐ : L²(E) ≃ ℬ`.

## Main results

* `TauCeti.Fock.schroedingerEquiv_toLp_schroedingerVacuum`,
  `TauCeti.Fock.hilbertHeisenbergRep_schroedingerEquiv`: `ℐ φ_e = j e` and
  `ϱ_ℋ(y) ℐ = ℐ ϱ(y)`.
* `TauCeti.Fock.inner_schroedingerRep_schroedingerEquiv_symm`: `⟪ϱ(x) φ_e, ℐ⁻¹ (j v)⟫ = v(x)`.
* `TauCeti.Fock.inner_schroedingerRep_schroedingerRep_schroedingerVacuum`:
  `⟪ϱ(x) φ_e, ϱ(y) φ_e⟫ = (ϱ(y) e)(x)`.
* `TauCeti.Fock.bargmannTransform_toLp_schroedingerVacuum`,
  `TauCeti.Fock.bargmannHeisenbergRep_bargmannTransform`: `B φ_e = 𝔟 e` and
  `ϱ_ℬ(y) B = B ϱ(y)`.
* `TauCeti.Fock.eq_bargmannTransform_iff`: `B` is the only bounded operator `T : L²(E) → ℬ` with
  `T ϱ(y) = ϱ_ℬ(y) T` for every `y` and `T φ_e = 𝔟 e`.

## References

* The Schrödinger representation, its vacuum vector and its irreducibility are those of
  `TauCeti.Analysis.HeisenbergModel.Fock.Schroedinger`; the Stone–von Neumann theorem for a
  representation with a vacuum vector is that of `TauCeti.Analysis.HeisenbergModel.StoneVonNeumann`;
  the Bargmann space, the isomorphism `U` and the operators `ϱ_ℬ` are those of
  `TauCeti.Analysis.HeisenbergModel.Fock.Completion` and
  `TauCeti.Analysis.HeisenbergModel.Fock.UnitaryRepresentation`, and the Bargmann map `𝔟` with
  its literature is that of `TauCeti.Analysis.HeisenbergModel.Fock.Bargmann`.
-/

public noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.Fock

open ReproducingModel HeisenbergDatum.Representation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ε : ι → ℤˣ)

/-! ### The comparison map -/

/-- The *comparison map* `ℐ : L²(E) ≃ ℋ` of the Schrödinger model of the Fock datum, for
`E = EuclideanSpace ℝ ι`: the inverse of the unitary isomorphism `ℋ ≃ L²(E)` that the
Stone–von Neumann theorem (`TauCeti.HeisenbergDatum.Representation.vacuumEquiv`) attaches to the
vacuum vector `φ_e` of the irreducible representation `ϱ`. It sends `φ_e` to `j e`
(`TauCeti.Fock.schroedingerEquiv_toLp_schroedingerVacuum`) and intertwines `ϱ` with `ϱ_ℋ`
(`TauCeti.Fock.hilbertHeisenbergRep_schroedingerEquiv`). -/
def schroedingerEquiv :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ]
      HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι) :=
  ((schroedingerRep ε).vacuumEquiv (measure ι) (inner_toLp_schroedingerVacuum_schroedingerRep ε)
    fun T hT ↦ ⟨_, eq_smul_one_of_commute_schroedingerRep ε T hT⟩).symm

/-- The inverse of the comparison map is the vacuum isometry of `φ_e`, which sends `j v` to
`∫ v(y) ϱ(y) φ_e dμ(y)`
(`TauCeti.HeisenbergDatum.Representation.vacuumIsometry_toHilbertCompletion`). -/
theorem schroedingerEquiv_symm_apply
    (f : HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι)) :
    (schroedingerEquiv ε).symm f = (schroedingerRep ε).vacuumIsometry (measure ι)
      (inner_toLp_schroedingerVacuum_schroedingerRep ε) f := by
  rw [schroedingerEquiv, LinearIsometryEquiv.symm_symm, vacuumEquiv_apply]

/-- The comparison map sends the vacuum vector `φ_e` to `j e`. -/
@[simp]
theorem schroedingerEquiv_toLp_schroedingerVacuum :
    schroedingerEquiv ε ((schroedingerVacuum ι).toLp 2) = toHilbertCompletion vacuum :=
  vacuumEquiv_symm_apply_self _ _ _

/-- The comparison map intertwines the Schrödinger representation with the Heisenberg
representation of the completion: `ϱ_ℋ(y) (ℐ f) = ℐ (ϱ(y) f)`. -/
@[simp]
theorem hilbertHeisenbergRep_schroedingerEquiv (y : ι → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    hilbertHeisenbergRep _ _ _ y (schroedingerEquiv ε f) =
      schroedingerEquiv ε (schroedingerRep ε y f) :=
  hilbertHeisenbergRep_vacuumEquiv_symm _ _ _ _ _

/-- The inverse of the comparison map sends `j e` to the vacuum vector `φ_e`. -/
@[simp]
theorem schroedingerEquiv_symm_toHilbertCompletion_vacuum :
    (schroedingerEquiv ε).symm (toHilbertCompletion vacuum) = (schroedingerVacuum ι).toLp 2 := by
  rw [LinearIsometryEquiv.symm_apply_eq, schroedingerEquiv_toLp_schroedingerVacuum]

/-- The inverse of the comparison map intertwines the Heisenberg representation of the completion
with the Schrödinger representation: `ℐ⁻¹ (ϱ_ℋ(y) f) = ϱ(y) (ℐ⁻¹ f)`. -/
@[simp]
theorem schroedingerEquiv_symm_hilbertHeisenbergRep (y : ι → ℂ)
    (f : HilbertCompletion (heisenbergDatum ε) (measure ι) (gaussian ι)) :
    (schroedingerEquiv ε).symm (hilbertHeisenbergRep _ _ _ y f) =
      schroedingerRep ε y ((schroedingerEquiv ε).symm f) := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← hilbertHeisenbergRep_schroedingerEquiv,
    LinearIsometryEquiv.apply_symm_apply]

/-- The inverse of the comparison map sends `j v` to the vector whose coefficient against the
vacuum vector is `v`: `⟪ϱ(x) φ_e, ℐ⁻¹ (j v)⟫ = v(x)`. -/
theorem inner_schroedingerRep_schroedingerEquiv_symm (v : FockSpace ε) (x : ι → ℂ) :
    ⟪schroedingerRep ε x ((schroedingerVacuum ι).toLp 2),
        (schroedingerEquiv ε).symm (toHilbertCompletion v)⟫_ℂ = v x := by
  rw [schroedingerEquiv_symm_apply, vacuumIsometry_toHilbertCompletion,
    inner_apply_integrated _ (inner_toLp_schroedingerVacuum_schroedingerRep ε)]

/-- The coefficients of the translates of the vacuum vector of the Schrödinger model are the
translates of the vacuum vector of the Fock space: `⟪ϱ(x) φ_e, ϱ(y) φ_e⟫ = (ϱ(y) e)(x)`. -/
theorem inner_schroedingerRep_schroedingerRep_schroedingerVacuum (x y : ι → ℂ) :
    ⟪schroedingerRep ε x ((schroedingerVacuum ι).toLp 2),
        schroedingerRep ε y ((schroedingerVacuum ι).toLp 2)⟫_ℂ =
      heisenbergRep y (vacuum : FockSpace ε) x := by
  rw [← inner_schroedingerRep_schroedingerEquiv_symm, ← hilbertHeisenbergRep_toHilbertCompletion,
    schroedingerEquiv_symm_hilbertHeisenbergRep, schroedingerEquiv_symm_toHilbertCompletion_vacuum]

/-! ### The Segal–Bargmann transform -/

/-- The *Segal–Bargmann transform* `B = U ℐ : L²(E) ≃ ℬ`, for `E = EuclideanSpace ℝ ι`: the
comparison map `ℐ : L²(E) ≃ ℋ` (`TauCeti.Fock.schroedingerEquiv`) followed by the unitary
isomorphism `U : ℋ ≃ ℬ` that extends the Bargmann map (`TauCeti.Fock.bargmannUnitary`). It sends
the vacuum vector `φ_e` to the constant function `𝔟 e = 1` and intertwines `ϱ` with `ϱ_ℬ`, and it
is the only bounded operator with these two properties (`TauCeti.Fock.eq_bargmannTransform_iff`). -/
def bargmannTransform : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) ≃ₗᵢ[ℂ] bargmannSpace ι :=
  (schroedingerEquiv ε).trans (bargmannUnitary ε)

/-- The Segal–Bargmann transform is `U ℐ`. -/
theorem bargmannTransform_apply (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    bargmannTransform ε f = bargmannUnitary ε (schroedingerEquiv ε f) := by
  rw [bargmannTransform, LinearIsometryEquiv.trans_apply]

/-- The Segal–Bargmann transform sends the vacuum vector `φ_e` to `𝔟 e`, the constant function
`1`. -/
@[simp]
theorem bargmannTransform_toLp_schroedingerVacuum :
    bargmannTransform ε ((schroedingerVacuum ι).toLp 2) = bargmannL2 ε vacuum := by
  simp [bargmannTransform_apply]

/-- The inverse of the Segal–Bargmann transform sends `𝔟 e` to the vacuum vector `φ_e`. -/
@[simp]
theorem bargmannTransform_symm_bargmannL2_vacuum :
    (bargmannTransform ε).symm (bargmannL2 ε vacuum) = (schroedingerVacuum ι).toLp 2 := by
  rw [LinearIsometryEquiv.symm_apply_eq, bargmannTransform_toLp_schroedingerVacuum]

/-- The Segal–Bargmann transform intertwines the Schrödinger representation with the Heisenberg
representation of the Bargmann space: `ϱ_ℬ(y) (B f) = B (ϱ(y) f)`. -/
@[simp]
theorem bargmannHeisenbergRep_bargmannTransform (y : ι → ℂ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    bargmannHeisenbergRep ε y (bargmannTransform ε f) =
      bargmannTransform ε (schroedingerRep ε y f) := by
  simp [bargmannTransform_apply]

/-- The inverse of the Segal–Bargmann transform intertwines the Heisenberg representation of the
Bargmann space with the Schrödinger representation: `B⁻¹ (ϱ_ℬ(y) g) = ϱ(y) (B⁻¹ g)`. -/
@[simp]
theorem bargmannTransform_symm_bargmannHeisenbergRep (y : ι → ℂ) (g : bargmannSpace ι) :
    (bargmannTransform ε).symm (bargmannHeisenbergRep ε y g) =
      schroedingerRep ε y ((bargmannTransform ε).symm g) := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← bargmannHeisenbergRep_bargmannTransform,
    LinearIsometryEquiv.apply_symm_apply]

/-- **Uniqueness of the Segal–Bargmann transform**: a bounded operator `T : L²(E) → ℬ` is the
Segal–Bargmann transform `B` if and only if `T ϱ(y) = ϱ_ℬ(y) T` for every `y` and `T φ_e = 𝔟 e`,
the constant function `1`. -/
theorem eq_bargmannTransform_iff
    {T : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ] bargmannSpace ι} :
    T = (bargmannTransform ε : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)) →L[ℂ] _) ↔
      (∀ y f, T (schroedingerRep ε y f) = bargmannHeisenbergRep ε y (T f)) ∧
        T ((schroedingerVacuum ι).toLp 2) = bargmannL2 ε vacuum := by
  refine ⟨?_, fun ⟨hT, hTφ⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨fun y f ↦ by simp, by simp⟩
  -- `B⁻¹ T` commutes with every `ϱ(z)`, so by irreducibility it is the scalar
  -- `⟪φ_e, B⁻¹ T φ_e⟫ = ⟪φ_e, φ_e⟫ = 1`.
  have h := eq_smul_one_of_commute_schroedingerRep ε
    (((bargmannTransform ε).symm : bargmannSpace ι →L[ℂ] _) ∘L T) fun z ↦
      ContinuousLinearMap.ext fun f ↦ by simp [ContinuousLinearMap.mul_def, hT]
  refine ContinuousLinearMap.ext fun f ↦ ?_
  simpa [hTφ, norm_toLp_schroedingerVacuum] using congr(bargmannTransform ε ($h f))

end TauCeti.Fock
