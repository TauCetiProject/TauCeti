/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaDictionary

/-!
# Translation of the entire theta function by rational vectors

Let `𝒮(V)` be the space of data of signs all `+1` on `n`, and let `θ` be a bounded form on it
invariant under the rational vectors `Λ_V = Eⁿ` of the standard space `V = I_n`, for instance a
theta functional of `Λ_V`. A vector `f` is read through its entire theta function
`Θ_f(y) = θ(ϱ(realVec y) f) · exp(|y|² / 2)` (`TauCeti.WeilData.entireTheta`).

In the real and finite coordinates, the rational vector `γ ∈ Eⁿ` of the standard space is
`(u_γ, α⁻¹ γ)`, its real image and its finite image. So translating `f` by the finite vector
`α⁻¹ γ` is, up to quasi-periodicity of `θ` under `γ`, the opposite translation by the real vector
`u_γ`, and this acts on `Θ_f` by the twisted translation `T_{-γ}` of the theta datum of `𝔞₀ⁿ`:
`(T_{-γ} F)(z) = exp (u_γ* z - |u_γ|² / 2) F (z - u_γ)`.

## Main results

* `TauCeti.WeilData.rationalVectors_standard`: the rational vector `γ` of the standard space is
  `realVec(u_γ) + finVec(α⁻¹ γ)`.
* `TauCeti.WeilData.entireTheta_dataHeisenbergRep_finVec_finImage`: **the translation law**
  `Θ_{ϱ(finVec(α⁻¹ γ)) f} = T_{-γ} Θ_f`.
* `TauCeti.WeilData.entireTheta_finHeisenbergOp_finImage`: for the finite Heisenberg operators,
  `Θ_{ϱ_f(α⁻¹ γ) f} = S_{-γ} Θ_f`, with the signed translation `S_γ = semi(α⁻¹ γ) T_γ`.
* `TauCeti.WeilData.range_apply_dataHeisenbergRep_finVec`: for `f` in the finite part `𝒮_f(V)`,
  the theta values `θ(ϱ(finVec x) f)`, `x ∈ 𝔸_fⁿ`, are exactly the values `(T_γ Θ_f)(0)`,
  `γ ∈ Eⁿ`.
* `TauCeti.WeilData.entireTheta_dataVacuum_mem_thetaSpace`: `Θ_vac` is a theta function for
  `𝔞₀ⁿ`.

## Attribution

The statements adapt `New.vecAtPoint_eq_adelicSum` and `New.entireTheta_translate_finiteImage` in
`grh/src/Lib/Weil/Construction/ThetaJets.lean`, and `New.Space.entireTheta_rho`,
`New.Space.entireTheta_finHeisenbergOp`,
`New.Space.range_apply_finVec_eq_range_ratShift_entireTheta` and
`New.Space.isThetaFunction_vacElem` in `grh/src/Lib/Weil/Construction/ThetaDictionary.lean`
of grh-lean (https://github.com/lsernau/grh-lean, revision
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC). There the
vectors are read through a fixed theta functional; here the bounded form `θ` is a parameter, and
only its invariance under the rational vectors is used.

## References

* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
* D. Mumford, *Tata Lectures on Theta I*, Progress in Mathematics 28, Birkhäuser, 1983.
-/

public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix Complex
open scoped NumberField NumberField.AdeleRing ComplexConjugate

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **The rational vectors of the standard space in coordinates**: the rational vector `γ ∈ Eⁿ`
of the standard space `I_n` has real coordinates `u_γ` and finite coordinates `α⁻¹ γ`. -/
theorem rationalVectors_standard (γ : n → E) :
    (FramedHermitianSpace.standard E n).rationalVectors γ =
      W.realVec (W.realImage γ) + W.finVec (W.finImage γ) := by
  rw [FramedHermitianSpace.rationalVectors_apply, realVec_apply, finVec_finImage,
    realCoord_realImage]
  simp [Function.comp_def]

variable {W}

/-- **The translation law for the entire theta function.** For a bounded form `θ` invariant under
the rational vectors of the standard space and `γ ∈ Eⁿ`, translating `f` by the finite image
`α⁻¹ γ` translates its entire theta function by `T_{-γ}`:
`Θ_{ϱ(finVec(α⁻¹ γ)) f}(z) = exp (u_γ* z - |u_γ|² / 2) Θ_f(z - u_γ)`. -/
theorem entireTheta_dataHeisenbergRep_finVec_finImage {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (f : W.spaceOfData 1) (γ : n → E) :
    W.entireTheta θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) f) =
      (W.thetaDatum n).twistedTranslate (W.realImage (-γ)) (W.entireTheta θ f) := by
  classical
  funext y
  set u := W.realImage γ with hu
  -- `realVec y + finVec(α⁻¹ γ)` is the rational vector `γ` plus the real vector `y - u_γ`.
  have h_vec : W.dataHeisenbergRep 1 (W.realVec y)
      (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) f) = W.dataHeisenbergRep 1
        (W.realVec (y - u) + (FramedHermitianSpace.standard E n).rationalVectors γ) f := by
    rw [HeisenbergDatum.Representation.apply_apply, adelicHeisenbergDatum_realVec_finVec, one_smul,
      W.rationalVectors_standard, ← add_assoc, ← realVec_add, sub_add_cancel]
  -- Quasi-periodicity of `θ` under the rational vector `γ`.
  have h_period := hθ.apply_heisenbergRep_add γ (W.realVec (y - u)) f
  rw [← dataHeisenbergRep_eq] at h_period
  rw [entireTheta_apply, h_vec, h_period, W.rationalVectors_standard,
    HeisenbergDatum.map_add_right, adelicHeisenbergDatum_realVec_finVec,
    adelicHeisenbergDatum_realVec, AppellHumbertData.twistedTranslate_apply, form_thetaDatum,
    entireTheta_apply, map_neg, ← sub_eq_add_neg, Fock.heisenbergDatum_apply]
  have h_sign : Fock.signMatrix (Fock.blockSign (InfinitePlace E) (1 : n → ℤˣ)) = 1 := by
    simp [Fock.signMatrix_eq_diagonal]
  simp only [h_sign, one_mulVec, mul_one, Fock.starDotProductForm_apply]
  -- The exponents agree: both are `u* y - |u|² / 2 + |y - u|² / 2`. Write `‖x‖² = conj x * x`
  -- and expand.
  have h_exp : (star u ⬝ᵥ (y - u) - star (y - u) ⬝ᵥ u) / 2 + (∑ p, (‖y p‖ : ℂ) ^ 2) / 2 =
      -(star (-u) ⬝ᵥ y + star (-u) ⬝ᵥ (-u) / 2) + (∑ p, (‖(y - u) p‖ : ℂ) ^ 2) / 2 := by
    simp only [← Complex.conj_mul', dotProduct, Pi.star_apply, Pi.sub_apply, Pi.neg_apply,
      RCLike.star_def, map_sub, map_neg, mul_sub, sub_mul, neg_mul, mul_neg, neg_neg,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    ring
  have h := congrArg cexp h_exp
  rw [exp_add, exp_add] at h
  rw [← hu]
  linear_combination θ (W.dataHeisenbergRep 1 (W.realVec (y - u)) f) * h

/-- **The finite Heisenberg operators act by signed translations.** For a bounded form `θ`
invariant under the rational vectors of the standard space and `γ ∈ Eⁿ`,
`Θ_{ϱ_f(α⁻¹ γ) f} = S_{-γ} Θ_f`, where `S_γ = semi(α⁻¹ γ) T_γ`. -/
theorem entireTheta_finHeisenbergOp_finImage {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (f : W.spaceOfData 1) (γ : n → E) :
    W.entireTheta θ (W.finHeisenbergOp 1 (W.finImage γ) f) =
      (W.semichar (W.finImage (-γ)) : ℂ) •
        (W.thetaDatum n).twistedTranslate (W.realImage (-γ)) (W.entireTheta θ f) := by
  rw [← entireTheta_dataHeisenbergRep_finVec_finImage hθ, finImage_neg, semichar_neg]
  funext y
  simp only [entireTheta_apply, finHeisenbergOp_apply, map_smul, smul_eq_mul, Pi.smul_apply,
    mul_assoc]

/-- The value at `0` of the twisted translate `T_γ Θ_f` is the theta value of `f` translated by
the finite image of `-γ`: `(T_γ Θ_f)(0) = θ(ϱ(finVec(α⁻¹(-γ))) f)`. -/
theorem twistedTranslate_entireTheta_apply_zero {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (f : W.spaceOfData 1) (γ : n → E) :
    (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ f) 0 =
      θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage (-γ))) f) := by
  have h := congrFun (entireTheta_dataHeisenbergRep_finVec_finImage hθ f (-γ)) 0
  rw [neg_neg] at h
  rw [← h, entireTheta_apply, realVec_zero, HeisenbergDatum.Representation.zero_apply]
  simp

/-- **The theta values at finite vectors are values of translates.** For a bounded form `θ`
invariant under the rational vectors of the standard space and `f` in the finite part `𝒮_f(V)`,
the theta values `θ(ϱ(finVec x) f)`, `x ∈ 𝔸_fⁿ`, are exactly the values `(T_γ Θ_f)(0)`,
`γ ∈ Eⁿ`. -/
theorem range_apply_dataHeisenbergRep_finVec {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    {f : W.spaceOfData 1} (hf : f ∈ W.finitePart 1) :
    Set.range (fun x : n → 𝔸ᶠ[E] ↦ θ (W.dataHeisenbergRep 1 (W.finVec x) f)) =
      Set.range fun γ : n → E ↦
        (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ f) 0 := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    -- A rational vector translates `f` like `x` does.
    obtain ⟨γ, -, hγ⟩ := W.exists_finImage_approx hf x
    exact ⟨-γ, (twistedTranslate_entireTheta_apply_zero hθ f (-γ)).trans (by rw [neg_neg, hγ])⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨_, (twistedTranslate_entireTheta_apply_zero hθ f γ).symm⟩

/-- **The theta function of the vacuum is a theta function for `𝔞₀ⁿ`.** For a bounded form `θ`
invariant under the rational vectors of the standard space, `Θ_vac` lies in the theta space of
the theta datum of `𝔞₀ⁿ`: it is entire and `S_γ Θ_vac = Θ_vac` for every `γ ∈ 𝔞₀ⁿ`. -/
theorem entireTheta_dataVacuum_mem_thetaSpace {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ) :
    W.entireTheta θ (W.dataVacuum 1) ∈ (W.thetaDatum n).thetaSpace := by
  refine W.mem_thetaSpace_thetaDatum_iff.2
    ⟨W.differentiable_entireTheta θ (W.projReal_dataVacuum 1), fun γ hγ ↦ ?_⟩
  -- `ϱ_f(α⁻¹(-γ))` fixes the vacuum, as `α⁻¹(-γ)` is integral.
  have h := entireTheta_finHeisenbergOp_finImage hθ (W.dataVacuum 1) (-γ)
  rw [W.finHeisenbergOp_dataVacuum 1 (W.mem_idealLattice.1 (neg_mem hγ)), neg_neg] at h
  exact h.symm

end TauCeti.WeilData
