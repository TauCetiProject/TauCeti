/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.Jet.Series
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws

/-!
# Kernels modulo an ideal at finite points as jets

Let `θ` be a linear form on the space of data of `Hom(S, T)`, with signs `(i, j) ↦ s′ᵢ sⱼ`, and
`P` a polynomial homogeneous of degree `d`. At finite points `g = (1, k)`, `h = (1, k′)` the jet
along `P` of the jet series at scale `t` of `ω_{a,b}(g, h) f` is `t ^ d θ_{a,b}(v_P ⊗ f; g, h)`,
for every datum `f`. In particular the kernel modulo `𝔪` of a function `Ψ` of residues is a jet:
`jet_P(J_t(ω_{a,b}(g, h) F_Ψ)) = t ^ d θ_{a,b}[Ψ, P](g, h)`, where `F_Ψ = lift Ψ · vac` is the
finite datum named by `Ψ`.

## Main results

* `TauCeti.WeilData.jetPairing_jetSeries_pairWeilRep_ofFinite`: the theta kernel of `v_P ⊗ f` at
  finite points as a jet of the jet series of the translated datum.
* `TauCeti.WeilData.jetPairing_jetSeries_pairWeilRep_ofFinite_eq_modKernel`: the kernel modulo
  `𝔪` at finite points as a jet.

## Attribution

Adapted from `New.Rows.jet_jetSeries_pairWeil_vacuumDatum` in
`src/New/UpperBound/Kernels/DefiniteKernelSize.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0),
where the spaces are standard definite and the characters have a weight.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MvPolynomial
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open ReproducingModel adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} (a b : normOneAutomorphicCharacters E)
  {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)
  [DecidableEq (InfinitePlace E)] (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ)
  {P : MvPolynomial (InfinitePlace E × n' × n) ℂ} {d : ℕ}
  (k : finiteAdelicUnitaryGroup E n) (k' : finiteAdelicUnitaryGroup E n')

/-- **Theta kernels at finite points are jets.** For `P` homogeneous of degree `d`, finite points
`k`, `k′`, a scale `t` and a datum `f`, the jet along `P` of the jet series at scale `t` of
`ω_{a,b}((1, k), (1, k′)) f` is `t ^ d θ_{a,b}(v_P ⊗ f; (1, k), (1, k′))`. -/
theorem jetPairing_jetSeries_pairWeilRep_ofFinite (hP : P.IsHomogeneous d) (t : ℂ)
    (f : W.spaceOfData (pairSigns s' s)) :
    jetPairing P (W.jetSeries θ t (W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        f)) =
      t ^ d * W.pairTheta a b h₄ h₇ θ (W.realIntegrated (pairSigns s' s) (Fock.polyVector _ P) f)
        (ofFinite E s k, ofFinite E s' k') := by
  rw [W.jetPairing_jetSeries_of_isHomogeneous hP, pairTheta_apply,
    pairWeilRep_ofFinite_realIntegrated]

/-- **Kernels modulo `𝔪` at finite points are jets.** For `P` homogeneous of degree `d`, finite
points `k`, `k′`, a scale `t` and a constant `c`, the jet along `P` of the jet series at scale `t`
of `ω_{a,b}((1, k), (1, k′))` applied to `c` times the finite datum named by `Ψ` is
`c t ^ d θ_{a,b}[Ψ, P]((1, k), (1, k′))`. -/
theorem jetPairing_jetSeries_pairWeilRep_ofFinite_eq_modKernel (hP : P.IsHomogeneous d)
    {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)
    (Ψ : (n' × n → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) (t c : ℂ) :
    jetPairing P (W.jetSeries θ t (W.pairWeilRep s s' a b h₄ h₇ (ofFinite E s k, ofFinite E s' k')
        (c • W.schrodingerOp (pairSigns s' s) h𝔪.indicatorOne_support_mul_star_eq_zero
          (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
            𝔪.finitePart_ne_bot Ψ)
          (W.dataVacuum (pairSigns s' s))))) =
      c * t ^ d * W.modKernel a b h₄ h₇ θ h𝔪 Ψ P (ofFinite E s k, ofFinite E s' k') := by
  rw [W.jetPairing_jetSeries_pairWeilRep_ofFinite a b h₄ h₇ θ k k' hP, modKernel_apply,
    modDatum_def, map_smul, pairTheta_smul, mul_left_comm, mul_assoc]

end TauCeti.WeilData
