/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MatchedFunctions.Reduction
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.SemilocalCharacter.TameModulus
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.MatrixLift

/-!
# Matched functions modulo an ideal, on the completions at the ramified places

Let `𝔪` be a nonzero ideal of the ring of integers of a CM field `E` and `S` the set of places that
divide it. A function of matrices over `Ô ⧸ 𝔪Ô` lifts to a function of matrices over
`∏_{v ∈ S} E_v` along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ 𝔪Ô` (`TauCeti.piIntegersQuotientLift`).

The theta datum attached to a function modulo a conjugation-free modulus is the datum attached to
its lift (`TauCeti.WeilData.modDatum_eq_localDatum`). Let a character `ν` of the norm-one ideles
be tame for `(𝔪, χ)`, and let `S` contain no place together with its conjugate. Then the lifts of
functions matched modulo `𝔪` for `χ` are matched over `∏_{v ∈ S} 𝒪_v` for the local character of
`ν` (`TauCeti.CMType.IsTameFor.areMatrixPartners_piIntegersQuotientLift`). So an identity for
matched functions on the completions at `S` gives the same identity for matched functions modulo
`𝔪`.

## References

Adapted from `New.Exchange.exists_areMatched_modDatum_eq` in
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

variable {𝔪 : Ideal (𝓞 E)} {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle}
  {d : InfinitePlace E → ℤ} {χ : (𝓞 E ⧸ 𝔪)ˣ →* Circle}

/-- **Matched functions lift from the modulus to the completions.** Let `ν` be tame for `(𝔪, χ)`,
and let `S`, the set of places dividing `𝔪`, contain no place together with its conjugate. If `Φ₀`
and `Ψ₀` are matched modulo `𝔪` for `χ`, then their lifts are matched over `∏_{v ∈ S} 𝒪_v` for the
local character of `ν`. -/
theorem CMType.IsTameFor.areMatrixPartners_piIntegersQuotientLift (h : Φ.IsTameFor 𝔪 ν d χ)
    {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : ∀ v, v ∈ S ↔ 𝔪 ≤ v.asIdeal)
    (hconj : ∀ v ∈ S, v.conjPlace ∉ S) {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a]
    [DecidableEq b]
    {Φ₀ : Matrix a (b ⊕ a) (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪) → ℂ}
    {Ψ₀ : Matrix (b ⊕ a) b (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪) → ℂ}
    (hm : (⊤ : Subring (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪)).AreMatrixPartners
      ((quotientCompletedIdealMulChar E h.ne_bot χ).domRestrict ⊤) Φ₀ Ψ₀) :
    (piIntegers E (S : Set (HeightOneSpectrum (𝓞 E)))).AreMatrixPartners
      (semilocalIntegerCharacter S.finite_toSet ν)
      (fun x ↦ (piIntegersQuotientLift S.finite_toSet (fun v hv ↦ (hS v).2 hv) h.ne_bot Φ₀).val
        fun i ↦ x i.1 i.2)
      (fun y ↦ (piIntegersQuotientLift S.finite_toSet (fun v hv ↦ (hS v).2 hv) h.ne_bot Ψ₀).val
        fun i ↦ y i.1 i.2) := by
  have := isLocalHom_piIntegersQuotient (K := E) (S := S) (fun v hv ↦ (hS v).2 hv)
    fun v hv ↦ (hS v).1 hv
  have hχ : semilocalIntegerCharacter S.finite_toSet ν = (quotientCompletedIdealMulChar E h.ne_bot
      χ).compLocalHom (piIntegersQuotient (K := E) (S := S) fun v hv ↦ (hS v).2 hv) :=
    DFunLike.coe_injective (h.coe_semilocalIntegerCharacter hS hconj)
  rw [hχ]
  simp only [piIntegersQuotientLift_apply]
  exact hm.matrixLift_of_top _ (piIntegersQuotient_surjective _)

end TauCeti
