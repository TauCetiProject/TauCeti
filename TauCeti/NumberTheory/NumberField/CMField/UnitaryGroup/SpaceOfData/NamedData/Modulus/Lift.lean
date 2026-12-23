/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Modulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ZeroTerm.Adapted.LocalDatum
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.SchwartzBruhat.Residue.MatrixLift

/-!
# Matched functions modulo an ideal, on the completions at the places dividing it

Let `𝔪` be a nonzero ideal of the ring of integers of a CM field `E` and `S` the set of places that
divide it. A function of matrices over `Ô ⧸ 𝔪Ô` lifts to a function of matrices over
`∏_{v ∈ S} E_v` along the reduction `∏_{v ∈ S} 𝒪_v → Ô ⧸ 𝔪Ô` (`TauCeti.piIntegersQuotientLift`).

The theta datum attached to a function modulo a conjugation-free modulus is the datum attached to
its lift (`TauCeti.WeilData.modDatum_eq_localDatum`). Together with
`TauCeti.CMType.IsTameFor.areMatrixPartners_piIntegersQuotientLift`, which lifts matched functions
modulo `𝔪`, an identity for matched functions on the completions at `S` gives the same identity
for matched functions modulo `𝔪`.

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

end TauCeti
