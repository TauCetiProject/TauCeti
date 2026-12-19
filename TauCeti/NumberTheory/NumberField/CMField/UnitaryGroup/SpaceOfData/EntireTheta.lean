/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.RealTheta
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaDictionary
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.FinImageApprox

/-!
# The theta dictionary on the standard space of data

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, and let `V` be the standard hermitian
space `FramedHermitianSpace.standard E n` of rank `#n` with all signs `+1` and trivial adelic
frame. For any continuous linear form `θ : W.spaceOfData 1 →L[ℂ] ℂ` invariant under the rational
vectors `Λ_V = Eⁿ` (`TauCeti.ReproducingModel.IsLatticeInvariant`), the entire theta function
`Θ_f = W.entireTheta θ f` translates rational finite shifts on `W.spaceOfData 1` into twisted
translations of `W.thetaDatum n`:

* `TauCeti.WeilData.entireTheta_dataHeisenbergRep_finVec_finImage`: for every `γ ∈ Eⁿ` and
  `f ∈ W.spaceOfData 1`, `Θ_{ϱ(finVec (α⁻¹ γ)) f} = T_{-γ} Θ_f`, where `T_γ` is the twisted
  translation `(W.thetaDatum n).twistedTranslate (W.realImage γ)`.
* `TauCeti.WeilData.entireTheta_finHeisenbergOp_finImage`: for every `γ ∈ Eⁿ` and
  `f ∈ W.spaceOfData 1`, `Θ_{ϱ_f(α⁻¹ γ) f} = S_{-γ} Θ_f`, where `S_γ = semi(α⁻¹ γ) · T_γ`.
* `TauCeti.WeilData.entireTheta_dataVacuum_mem_thetaSpace`: `Θ_vac` lies in
  `(W.thetaDatum n).thetaSpace`, the space of theta functions for `𝔞₀ⁿ`.
* `TauCeti.WeilData.range_apply_finVec_eq_range_twistedTranslate_entireTheta`: for `f` in the
  finite part `W.finitePart 1`, the values `θ(ϱ(finVec x) f)` (`x ∈ 𝔸_fⁿ`) are exactly the values
  `(T_γ Θ_f)(0)` (`γ ∈ Eⁿ`).
* `TauCeti.WeilData.mem_thetaSpace_thetaDatum_iff_exists_smul_entireTheta_dataVacuum`: when
  `Θ_vac ≠ 0` (in particular for any theta functional of `V`, by
  `TauCeti.WeilData.entireTheta_dataVacuum_ne_zero`), a function `F` on `ℂ^{Φ × n}` lies in
  `(W.thetaDatum n).thetaSpace` if and only if `F = c • Θ_vac` for some `c : ℂ`.

## Provenance

Adapted from `New.entireTheta_translate_finiteImage` in
`grh/src/Lib/Weil/Construction/ThetaJets.lean` and `New.Space.entireTheta_rho`,
`New.Space.range_apply_finVec_eq_range_ratShift_entireTheta`,
`New.Space.entireTheta_finHeisenbergOp`, `New.Space.isThetaFunction_vacElem`, and
`New.Space.isThetaFunction_iff` in `grh/src/Lib/Weil/Construction/ThetaDictionary.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC). Here `θ` is an arbitrary lattice-invariant continuous linear form
rather than a fixed theta functional, and the theta space is `(W.thetaDatum n).thetaSpace`.

## References

* A. Beauville, *Theta functions, old and new*, Theorem 3.5.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), 143–211.
-/

public section
noncomputable section

open NumberField Complex Matrix Module
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n : Type*} [Fintype n] [DecidableEq n]

/-- **Entire theta function of a rational finite translate**: for a continuous linear form `θ`
invariant under the rational vectors of the standard space, translating `f` by `finVec (α⁻¹ γ)`
applies the twisted translation `T_{-γ}` of `W.thetaDatum n` to `W.entireTheta θ f`. -/
theorem entireTheta_dataHeisenbergRep_finVec_finImage
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (γ : n → E) (f : W.spaceOfData 1) :
    W.entireTheta θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage γ)) f) =
      (W.thetaDatum n).twistedTranslate (-W.realImage γ) (W.entireTheta θ f) := by
  classical
  ext y
  set r := W.realImage γ
  set z := W.finImage γ
  have h_rat : W.coordEquiv (r, z) = (FramedHermitianSpace.standard E n).rationalVectors γ := by
    rw [W.coordEquiv_realImage_finImage, FramedHermitianSpace.rationalVectors_standard]
    simp only [Function.comp_def]
  have h_split : W.coordEquiv (y, z) =
      W.realVec (y - r) + (FramedHermitianSpace.standard E n).rationalVectors γ := by
    rw [← h_rat, realVec_eq_coordEquiv, ← map_add]
    simp [sub_add_cancel]
  have h_rhs : θ (W.dataHeisenbergRep 1 (W.coordEquiv (y, z)) f) =
      (Fock.heisenbergDatum (1 : InfinitePlace E × n → ℤˣ) y r : ℂ) *
        θ (W.dataHeisenbergRep 1 (W.realVec (y - r)) f) := by
    rw [dataHeisenbergRep_eq, h_split, hθ.apply_heisenbergRep_add, ← h_rat,
      realVec_eq_coordEquiv, W.adelicHeisenbergDatum_coordEquiv, Fock.blockSign_one,
      HeisenbergDatum.map_sub_left, HeisenbergDatum.apply_self]
    simp
  have h_exp : (Fock.heisenbergDatum (1 : InfinitePlace E × n → ℤˣ) y r : ℂ) *
      cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2) =
      cexp (-((W.thetaDatum n).form (-r) y + (W.thetaDatum n).form (-r) (-r) / 2)) *
        cexp ((∑ p, (‖(y - r) p‖ : ℂ) ^ 2) / 2) := by
    have hk := Fock.heisenbergDatum_mul_gaussian (ε := (1 : InfinitePlace E × n → ℤˣ)) r y
    have hgauss : Fock.gaussian (InfinitePlace E × n) (r - y) =
        Fock.gaussian (InfinitePlace E × n) (y - r) := by
      simp only [Fock.gaussian_apply, Pi.sub_apply, norm_sub_rev]
    have hform : cexp (-((W.thetaDatum n).form (-r) y + (W.thetaDatum n).form (-r) (-r) / 2)) =
        Fock.gaussian (InfinitePlace E × n) r * cexp (star r ⬝ᵥ y) := by
      rw [form_thetaDatum, Fock.starDotProductForm_apply, Fock.starDotProductForm_apply,
        Fock.gaussian_eq_exp_star_dotProduct, ← Complex.exp_add]
      simp only [star_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      congr 1
      ring
    simp only [hgauss, Fock.holomorphicCoord_apply_of_eq_one (Pi.one_apply _), Complex.conj_conj,
      mul_comm (y _)] at hk
    rw [hform, dotProduct]
    simp only [Pi.star_apply, RCLike.star_def]
    linear_combination
      cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2) * cexp ((∑ p, (‖(y - r) p‖ : ℂ) ^ 2) / 2) * hk -
      (Fock.heisenbergDatum (1 : InfinitePlace E × n → ℤˣ) y r : ℂ) *
        cexp ((∑ p, (‖y p‖ : ℂ) ^ 2) / 2) * Fock.cexp_mul_gaussian (y - r) +
      Fock.gaussian (InfinitePlace E × n) r * cexp (∑ p, (starRingEnd ℂ) (r p) * y p) *
        cexp ((∑ p, (‖(y - r) p‖ : ℂ) ^ 2) / 2) * Fock.cexp_mul_gaussian y
  rw [entireTheta_apply, AppellHumbertData.twistedTranslate_apply, entireTheta_apply,
    HeisenbergDatum.Representation.apply_apply, W.adelicHeisenbergDatum_realVec_finVec,
    W.realVec_add_finVec, one_smul, h_rhs]
  rw [mul_assoc, mul_comm (θ _), ← mul_assoc, h_exp, sub_eq_add_neg]
  ring

/-- **Entire theta function of a signed rational finite translate**: for a continuous linear form
`θ` invariant under the rational vectors of the standard space, `ϱ_f(α⁻¹ γ)` acts on
`W.entireTheta θ f` as the signed translation `S_{-γ} = semi(α⁻¹ (-γ)) · T_{-γ}`. -/
theorem entireTheta_finHeisenbergOp_finImage
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (γ : n → E) (f : W.spaceOfData 1) :
    W.entireTheta θ (W.finHeisenbergOp 1 (W.finImage γ) f) =
      (W.semichar (W.finImage (-γ)) : ℂ) •
        (W.thetaDatum n).twistedTranslate (-W.realImage γ) (W.entireTheta θ f) := by
  have hsemi : W.semichar (W.finImage (-γ)) = W.semichar (W.finImage γ) := by
    simp [semichar_apply, finImage_def]
  rw [← entireThetaHom_apply, finHeisenbergOp_apply, map_smul, entireThetaHom_apply,
    W.entireTheta_dataHeisenbergRep_finVec_finImage hθ γ f, hsemi]

/-- **The entire theta function of the vacuum is a theta function for `𝔞₀ⁿ`**: for any continuous
linear form `θ` invariant under the rational vectors of the standard space, `Θ_vac` lies in
`(W.thetaDatum n).thetaSpace`. -/
theorem entireTheta_dataVacuum_mem_thetaSpace
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ) :
    W.entireTheta θ (W.dataVacuum 1) ∈ (W.thetaDatum n).thetaSpace := by
  refine W.mem_thetaSpace_thetaDatum_iff.2
    ⟨W.differentiable_entireTheta θ (W.projReal_dataVacuum 1), fun γ hγ ↦ ?_⟩
  have h := W.entireTheta_finHeisenbergOp_finImage hθ (-γ) (W.dataVacuum 1)
  rw [neg_neg, map_neg, neg_neg] at h
  rw [← h, W.finHeisenbergOp_dataVacuum 1 (W.mem_idealLattice.1 (neg_mem hγ))]

/-- **Finite-point values equal twisted-translate values at `0`**: for `f ∈ W.finitePart 1` and a
continuous linear form `θ` invariant under the rational vectors of the standard space, the set of
values `θ(ϱ(finVec x) f)` (`x ∈ 𝔸_fⁿ`) equals the set of values `(T_γ Θ_f)(0)` (`γ ∈ Eⁿ`). -/
theorem range_apply_finVec_eq_range_twistedTranslate_entireTheta
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    {f : W.spaceOfData 1} (hf : f ∈ W.finitePart 1) :
    Set.range (fun x : n → 𝔸ᶠ[E] ↦ θ (W.dataHeisenbergRep 1 (W.finVec x) f)) =
      Set.range (fun γ : n → E ↦
        (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ f) 0) := by
  have hval (γ : n → E) :
      (W.thetaDatum n).twistedTranslate (W.realImage γ) (W.entireTheta θ f) 0 =
        θ (W.dataHeisenbergRep 1 (W.finVec (W.finImage (-γ))) f) := by
    have h := congrFun (W.entireTheta_dataHeisenbergRep_finVec_finImage hθ (-γ) f) 0
    rw [entireTheta_zero, map_neg, neg_neg] at h
    exact h.symm
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨γ, -, hγ⟩ := W.exists_finImage_approx hf x
    exact ⟨-γ, by dsimp only; rw [hval (-γ), neg_neg, hγ]⟩
  · rintro ⟨γ, rfl⟩
    exact ⟨W.finImage (-γ), (hval γ).symm⟩

/-- **Characterization of theta functions for `𝔞₀ⁿ`**: if `θ` is invariant under the rational
vectors of the standard space and `W.entireTheta θ (W.dataVacuum 1) ≠ 0` (for instance, when `θ`
is a theta functional, by `TauCeti.WeilData.entireTheta_dataVacuum_ne_zero`), then `F` lies in
`(W.thetaDatum n).thetaSpace` if and only if `F = c • W.entireTheta θ (W.dataVacuum 1)` for some
`c : ℂ`. -/
theorem mem_thetaSpace_thetaDatum_iff_exists_smul_entireTheta_dataVacuum
    {θ : W.spaceOfData (1 : n → ℤˣ) →L[ℂ] ℂ}
    (hθ : ReproducingModel.IsLatticeInvariant
      (FramedHermitianSpace.standard E n).rationalVectors θ)
    (hne : W.entireTheta θ (W.dataVacuum 1) ≠ 0)
    {F : (InfinitePlace E × n → ℂ) → ℂ} :
    F ∈ (W.thetaDatum n).thetaSpace ↔ ∃ c : ℂ, F = c • W.entireTheta θ (W.dataVacuum 1) := by
  have hvac : W.entireTheta θ (W.dataVacuum 1) ∈ (W.thetaDatum n).thetaSpace :=
    W.entireTheta_dataVacuum_mem_thetaSpace hθ
  rw [eq_span_singleton_of_mem_of_finrank_eq_one W.finrank_thetaSpace_thetaDatum hvac hne,
    Submodule.mem_span_singleton]
  simp only [eq_comm]

end TauCeti.WeilData
