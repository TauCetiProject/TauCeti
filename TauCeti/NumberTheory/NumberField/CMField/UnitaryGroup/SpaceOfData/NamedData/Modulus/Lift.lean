/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TameModulus
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.MatrixLift

/-!
# Matched functions modulo an ideal, on the completions at the places dividing it

Let `𝔪` be a nonzero ideal of the ring of integers of a CM field `E` and `S` the set of places that
divide it. A function of matrices over `Ô ⧸ 𝔪Ô` lifts to a function of matrices over
`∏_{v ∈ S} E_v` along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ 𝔪Ô` (`TauCeti.piIntegersQuotientLift`).

The theta datum attached to a function modulo a conjugation-free modulus is the datum attached to
its lift (`TauCeti.WeilData.modDatum_eq_localDatum`). Together with
`TauCeti.CMType.IsTameFor.areMatrixPartners_piIntegersQuotientLift`, which lifts matched functions
modulo `𝔪`, a relation between the local data of all functions matched on the completions at `S`
gives the same relation between the data of all functions matched modulo `𝔪`
(`TauCeti.WeilData.rel_modDatum_of_localDatum`).

## References

Adapted from `New.Exchange.exists_areMatched_modDatum_eq` and the last step of
`New.Exchange.exchange_theorem` in
`src/New/Determinant/Exchange/TheoremForPartners.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the lifts are shown to exist; here they
are given by the reduction.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Matrix

namespace TauCeti

open GlobalNumberFields GlobalNumberFields.HeckeCharacter

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E}

/-- The theta datum of a function `Ψ` modulo a conjugation-free modulus `𝔪` is the datum of the lift
of `Ψ` to the completions at the places dividing `𝔪`. -/
theorem WeilData.modDatum_eq_localDatum (W : WeilData Φ) {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [DecidableEq (InfinitePlace E)] (s : m × n → ℤˣ)
    {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (Ψ : Matrix m n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) s)) :
    W.modDatum h𝔪 (fun r ↦ Ψ (of (Function.curry r))) v =
      W.localDatum s h𝔪.indicatorOne_support_mul_star_eq_zero
        (readsAt_restrictAt 𝔪.support.finite_toSet)
        (piIntegersQuotientLift 𝔪.support.finite_toSet
          (fun v hv ↦ (𝔪.mem_support_iff v).2 (Ideal.dvd_iff_le.2 hv))
          𝔪.finitePart_ne_bot Ψ) v := by
  rw [W.modDatum_eq_realIntegrated, W.localDatum_def]
  congr 3
  refine Subtype.ext (funext fun x ↦ ?_)
  exact (integralBoxResidueLift_eq_matrixLift _ Ψ x).trans
    (piIntegersQuotientLift_apply _ _ 𝔪.finitePart_ne_bot Ψ (restrictAt E _ ∘ x)).symm

open ReproducingModel in
/-- **Relations between data pass from the completions to a modulus.** Let `𝔪` be a
conjugation-free modulus with set `S` of finite places and `ν` tame for `(𝔪, χ)`. If a relation
`R` holds between the local data `(x, Φ₀)` and `(y, Ψ₀)` for all `Φ₀`, `Ψ₀` matched over
`∏_{v ∈ S} 𝒪_v` for the local character of `ν`, then it holds between the data `(x, Φ₁)` and
`(y, Ψ₁)` modulo `𝔪` for all `Φ₁`, `Ψ₁` matched modulo `𝔪` for `χ`. Matching refers to the
splitting `σ` of the index set. -/
theorem WeilData.rel_modDatum_of_localDatum [DecidableEq (InfinitePlace E)] (W : WeilData Φ)
    {n a b : Type*} [Fintype n] [DecidableEq n] [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] {s : n → ℤˣ} {t : a → ℤˣ} {u : b → ℤˣ} (σ : b ⊕ a ≃ n)
    (x : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns t s)))
    (y : Fock.FockSpace (Fock.blockSign (InfinitePlace E) (pairSigns s u))) {𝔪 : Modulus E}
    (h𝔪 : 𝔪.IsConjFree)
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} {d : InfinitePlace E → ℤ}
    {χ : (𝓞 E ⧸ 𝔪.finitePart)ˣ →* Circle} (h : Φ.IsTameFor 𝔪.finitePart ν d χ)
    {R : W.spaceOfData (pairSigns t s) → W.spaceOfData (pairSigns s u) → Prop}
    (hloc : ∀ (Φ₀ : LocallyConstant.compactlySupported ℂ
          (a × n → ∀ v : (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ)
        (Ψ₀ : LocallyConstant.compactlySupported ℂ
          (n × b → ∀ v : (𝔪.support : Set (HeightOneSpectrum (𝓞 E))), v.val.adicCompletion E) ℂ),
      (piIntegers E (𝔪.support : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
        (semilocalIntegerCharacter 𝔪.support.finite_toSet ν)
        (fun z ↦ Φ₀.val fun i ↦ z i.1 (σ.symm i.2)) (fun z ↦ Ψ₀.val fun i ↦ z (σ.symm i.1) i.2) →
      R (W.localDatum (pairSigns t s) h𝔪.indicatorOne_support_mul_star_eq_zero
          (readsAt_restrictAt 𝔪.support.finite_toSet) Φ₀ x)
        (W.localDatum (pairSigns s u) h𝔪.indicatorOne_support_mul_star_eq_zero
          (readsAt_restrictAt 𝔪.support.finite_toSet) Ψ₀ y))
    {Φ₁ : Matrix a n (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    {Ψ₁ : Matrix n b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ}
    (hm : (⊤ : Subring (integralAdeles (𝓞 E) E ⧸ completedIdeal E
        𝔪.finitePart)).AreMatrixPartners
        ((quotientCompletedIdealMulChar E h.ne_bot χ).domRestrict ⊤)
      (fun z ↦ Φ₁ (z.submatrix id σ.symm)) (fun z ↦ Ψ₁ (z.submatrix σ.symm id))) :
    R (W.modDatum (ε := pairSigns t s) h𝔪 (fun r ↦ Φ₁ (of (Function.curry r))) x)
      (W.modDatum (ε := pairSigns s u) h𝔪 (fun r ↦ Ψ₁ (of (Function.curry r))) y) := by
  rw [W.modDatum_eq_localDatum, W.modDatum_eq_localDatum]
  refine hloc _ _ ?_
  have hS (v) : v ∈ 𝔪.support ↔ 𝔪.finitePart ≤ v.asIdeal :=
    (𝔪.mem_support_iff v).trans Ideal.dvd_iff_le
  convert h.areMatrixPartners_piIntegersQuotientLift hS (fun v hv ↦ h𝔪.conjPlace_notMem hv) hm
    using 1
  · ext z
    rw [piIntegersQuotientLift_apply, piIntegersQuotientLift_apply,
      Subring.matrixLift_submatrix _ _ Φ₁ Function.surjective_id σ.symm.surjective]
    refine congrArg _ (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, id]
  · ext z
    rw [piIntegersQuotientLift_apply, piIntegersQuotientLift_apply,
      Subring.matrixLift_submatrix _ _ Ψ₁ σ.symm.surjective Function.surjective_id]
    refine congrArg _ (Matrix.ext fun i j ↦ ?_)
    rw [Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply, id]

end TauCeti
