/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.MovedFrame
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ThetaKernel.Pair

/-!
# Moving the frames of a pair theta kernel

The operator on the space of maps differs from the pair operator by a character. This accounts
for the inverse character in the change of frame of the theta kernel. Independently normalized
functionals introduce a single phase, uniform in the characters and the datum.

## Attribution

The ShortGRH Weil representations roadmap §6.3 adapts the compatibility of splittings from
Harris, Kudla and Sweet, *Theta dichotomy for unitary groups* (JAMS 1996), §1, to frame changes.
Compare `New.Space.pairTheta_move` in `src/Lib/Weil/DualPair/FiniteAction.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
from https://github.com/lsernau/grh-lean at `72fead1`). These proofs were derived independently
from the pair character and transport API. Here the functional is a parameter, and uniqueness
up to phase allows independent choices on the two spaces.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.IsCMField
open MeasureTheory MulOpposite
open scoped NumberField.AdeleRing
open TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter

namespace TauCeti.WeilData

open ReproducingModel

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
  {s : n → ℤˣ} {s' : n' → ℤˣ} {ζ₄ ζ₇ : E} (h₄ : IsPrimitiveRoot ζ₄ 4)
  (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- Precomposing the functional by the operator on the space of maps translates the pair
kernel on the left and removes the character of the translating element. -/
theorem pairTheta_comp_dataWeilRep (a b : normOneAutomorphicCharacters E)
    (θ : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ) (f : W.spaceOfData (pairSigns s' s))
    (p q : adelicUnitaryGroup E s × adelicUnitaryGroup E s') :
    W.pairTheta a b h₄ h₇
      (θ ∘L W.dataWeilRep (pairSigns s' s) h₄ h₇ (adelicUnitaryGroup.onHom E s s' p)) f q =
      (pairCharacter s s' a b p : ℂ)⁻¹ * W.pairTheta a b h₄ h₇ θ f (p * q) := by
  rw [pairTheta_mul, pairTheta_apply, pairTheta_apply, pairWeilRep_apply W a b h₄ h₇ p,
    map_smul, smul_eq_mul, inv_mul_cancel_left₀ (Units.ne_zero _),
    ContinuousLinearMap.comp_apply]

/-- For any choices of normalized theta functionals, moving both frames translates the kernel
up to the inverse pair character and a phase independent of the characters and the datum. -/
theorem exists_norm_eq_one_pairTheta_of_smul (S : FramedHermitianSpace E s)
    (T : FramedHermitianSpace E s') (p : adelicUnitaryGroup E s × adelicUnitaryGroup E s')
    {ν : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      (S.hom T).rationalVectors.range)} [IsProbabilityMeasure ν] [ν.IsAddRightInvariant]
    {ν' : Measure (((n' × n → InfiniteAdeleRing E) × (n' × n → 𝔸ᶠ[E])) ⧸
      ((op p.1 • S).hom (op p.2 • T)).rationalVectors.range)}
    [IsProbabilityMeasure ν'] [ν'.IsAddRightInvariant]
    {θ θ' : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ}
    (hθ : IsThetaFunctional (S.hom T).rationalVectors ν θ)
    (hθ' : IsThetaFunctional ((op p.1 • S).hom (op p.2 • T)).rationalVectors ν' θ') :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ (a b : normOneAutomorphicCharacters E)
      (f : W.spaceOfData (pairSigns s' s)) (q : adelicUnitaryGroup E s × adelicUnitaryGroup E s'),
      W.pairTheta a b h₄ h₇ θ' f q =
        c * ((pairCharacter s s' a b p : ℂ)⁻¹ * W.pairTheta a b h₄ h₇ θ f (p * q)) := by
  -- The element acting on the space of maps moves both frames at once.
  have h := W.isThetaFunctional_comp_dataWeilRep h₄ h₇ (S.hom T) hθ
    (adelicUnitaryGroup.onHom E s s' p)
  rw [FramedHermitianSpace.smul_onHom_hom] at h
  obtain ⟨c, hc, rfl⟩ := ((h ν').isThetaFunctional_iff_exists_smul
    (W.isSelfDualLattice_rationalVectors _)).mp hθ'
  refine ⟨c, hc, fun a b f q ↦ ?_⟩
  rw [← pairTheta_comp_dataWeilRep, pairTheta_apply, pairTheta_apply,
    _root_.smul_apply, smul_eq_mul]

end TauCeti.WeilData
