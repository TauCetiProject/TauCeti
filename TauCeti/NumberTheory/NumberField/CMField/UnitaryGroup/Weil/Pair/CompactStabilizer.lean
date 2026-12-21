/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.HeisenbergModel.Fock.DualPair.PlaceProduct.FrameStabilizer
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.FockUnitary.SinglePlace
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Weil.Pair.Laws
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Vacuum.Projection

/-!
# Invariant functionals of the Weil representation of a pair at one infinite place

Let the adelic pair `G(s) × G(s')` act on the space of data by the Weil representation, and let `w`
be an infinite place. The compact stabilizer of a frame in `U(s')`, acting at `w` alone, has no
nonzero invariant bounded functional, after the frame is moved by a suitable element of `U(s')`,
if the Gram matrix of the frame is not negative semidefinite, the archimedean weight at `w` is small
and `s'` has enough negative signs.

## Main results

* `TauCeti.WeilData.exists_forall_pairWeilRep_ofFockUnitaryAt_apply_eq_imp_eq_zero`: the vanishing
  of the invariant functionals.

## Attribution

Adapted from the part of `New.Exchange.integral_theta_pairWeil_stabilizer_eq_zero` on functionals of
the space of data in
`src/New/Determinant/Exchange/NegativeIndices.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix NumberField TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped NumberField.AdeleRing ComplexOrder

namespace TauCeti.WeilData

open FramedHermitianSpace

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n n' p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype p] {s : n → ℤˣ} {s' : n' → ℤˣ}
  {Φ : CMType E} (W : WeilData Φ) (a b : normOneAutomorphicCharacters E) {ζ₄ ζ₇ : E}
  (h₄ : IsPrimitiveRoot ζ₄ 4) (h₇ : IsPrimitiveRoot ζ₇ 7)

/-- Let `X` be a frame at the infinite place `w` whose Gram matrix for the form `diag(s')` is not
negative semidefinite, and let the negative signs of `s'` be at least as many as the columns of `X`
and the negative signs of `s` together. Let the archimedean weight `γ w` of the character `a` be
less than the number of positive signs of `s`. Then there is `u ∈ U(s')` such that a bounded
functional on the space of data is zero as soon as it is invariant under the compact stabilizer of
`u X`, acting through the second member of the pair at the place `w` alone. -/
theorem exists_forall_pairWeilRep_ofFockUnitaryAt_apply_eq_imp_eq_zero
    [DecidableEq (InfinitePlace E)] {γ : InfinitePlace E → ℤ}
    (ha : ∀ u : normOneIdeles (maximalRealSubfield E) E,
      IdeleGroup.toFiniteIdele (𝓞 E) E u.val = 1 → (a.val u : ℂ) = Φ.normOneWeightCharacter γ u)
    {w : InfinitePlace E} (hγ : γ w < (Fintype.card {i // s i = 1} : ℤ)) (X : Matrix n' p ℂ)
    (hX : ¬ (-(Xᴴ * Fock.signMatrix s' * X)).PosSemidef)
    (hcard : Fintype.card p + Fintype.card {i // s i = -1} ≤ Fintype.card {i // s' i = -1}) :
    ∃ u : Fock.unitaryGroup s', ∀ l : W.spaceOfData (pairSigns s' s) →L[ℂ] ℂ,
      (∀ g ∈ Fock.compactFrameStabilizer s' (((u : GL n' ℂ) : Matrix n' n' ℂ) * X), ∀ f,
        l (W.pairWeilRep s s' a b h₄ h₇ (1, adelicUnitaryGroup.ofFockUnitaryAt Φ w s' g) f) =
          l f) → l = 0 := by
  obtain ⟨u, hu⟩ := Fock.exists_forall_piPairWeil_mulSingle_left_apply_eq_imp_eq_zero
    γ (-0) w hγ X hX hcard
  refine ⟨u, fun l hl ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  refine W.map_eq_zero_of_map_realIntegrated_polyVector_eq_zero (S := ∅)
    (by rw [projOn_empty]; rfl) fun P y _ ↦ ?_
  -- For fixed `φ`, the functional `v ↦ l (v ⊗ φ)` on Fock space is invariant.
  set φ := W.finHeisenbergOp (pairSigns s' s) y (W.dataVacuum (pairSigns s' s))
  have h_zero : l.comp ((W.realIntegrated (pairSigns s' s)).flip φ) = 0 := by
    refine hu _ fun g hg v ↦ ?_
    have h_real : (fun w' ↦ fockUnitaryAt Φ w' s'
        ((fockUnitaryEquiv Φ s').symm (Pi.mulSingle w g))) = Pi.mulSingle w g :=
      funext fun w' ↦ by
        rw [← fockUnitaryEquiv_apply, ContinuousMulEquiv.apply_symm_apply]
    have h := W.pairWeilRep_ofInfinite_realIntegrated (s := s) (s' := s') (γ := γ) (γ' := 0) a 1
      h₄ h₇ ha (fun x _ ↦ by simp) 1 ((fockUnitaryEquiv Φ s').symm (Pi.mulSingle w g)) v φ
    have hl' := hl g hg (W.realIntegrated (pairSigns s' s) v φ)
    rw [adelicUnitaryGroup.ofFockUnitaryAt_apply] at hl'
    rw [pairWeilRep_apply] at h hl'
    simp only [realPairWeil_apply, map_one, pairCharacter_apply, inv_one, mul_one, h_real]
      at h hl'
    rw [h] at hl'
    exact hl'
  exact DFunLike.congr_fun h_zero _

end TauCeti.WeilData
