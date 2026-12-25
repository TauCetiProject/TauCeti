/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.ThetaFunctional
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair

/-!
# The summation formula for theta kernels of a pair

Let `θ` be a theta functional of the rational vectors `Λ` of the space of maps `Hom(S, T)`
(`ReproducingModel.IsThetaFunctional`). The theta kernel `θ_{a,b}(f; p) = θ(ω_{a,b}(p) f)` of a
datum `f` satisfies the summation formula
`θ_{a,b}(f; p) · conj θ_{a,b}(f′; p) = Σ_{q ∈ Λ} ⟨f′, ϱ(p⁻¹ q) f⟩`, the series converging
absolutely (`TauCeti.WeilData.hasSum_innerSL_dataHeisenbergRep_onHom_inv`): the summation formula
of the theta functional, moved by the unitary `ω_{a,b}(p)`.

## Attribution

Adapted from the first step of the proof of `New.Rows.norm_mean_theta_sub_fockInner_le` in
`src/New/OneLift/ComparisonOperator/ThetaKernelEstimates.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`,
Apache 2.0; it descends from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField MeasureTheory
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open ComplexConjugate
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

open adelicUnitaryGroup

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {a b : normOneAutomorphicCharacters E}
  {ζ₄ ζ₇ : E} {h₄ : IsPrimitiveRoot ζ₄ 4} {h₇ : IsPrimitiveRoot ζ₇ 7}
  {θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
  {S : FramedHermitianSpace E s} {T : FramedHermitianSpace E s'}
  {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)}
  [MeasurableAdd (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
    (S.hom T).rationalVectors.range)] [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]

/-- **The summation formula for theta kernels**: for a theta functional `θ` of the rational vectors
`Λ` of `Hom(S, T)`, `θ_{a,b}(f; p) · conj θ_{a,b}(f′; p) = Σ_{q ∈ Λ} ⟨f′, ϱ(p⁻¹ q) f⟩`, the
series converging absolutely. -/
theorem hasSum_innerSL_dataHeisenbergRep_onHom_inv
    (hθ : ReproducingModel.IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (f f' : W.spaceOfData (pairSigns s' s))
    (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    HasSum (fun q ↦ ReproducingModel.innerSL f' (W.dataHeisenbergRep (pairSigns s' s)
        (onHom E s s' p⁻¹ • (S.hom T).rationalVectors q) f))
      (W.pairTheta a b h₄ h₇ θ f p * conj (W.pairTheta a b h₄ h₇ θ f' p)) := by
  have h := hθ.hasSum_innerSL (W.isSelfDualLattice_rationalVectors (S.hom T))
    (W.pairWeilRep s s' a b h₄ h₇ p f) (W.pairWeilRep s s' a b h₄ h₇ p f')
  rw [pairTheta_apply, pairTheta_apply]
  convert h using 1
  funext q
  -- Apply the unitary `ω_{a,b}(p)`, which moves `ϱ(p⁻¹ q)` to `ϱ(q)`.
  rw [← W.innerSL_pairWeilRep a b h₄ h₇ p, W.pairWeilRep_dataHeisenbergRep, smul_smul, ← map_mul,
    mul_inv_cancel, map_one, one_smul, dataHeisenbergRep_eq]

end TauCeti.WeilData
