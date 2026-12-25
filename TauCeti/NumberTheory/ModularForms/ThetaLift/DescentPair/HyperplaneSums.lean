/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.ThetaLift.DescentPair.TypeProjection
public import TauCeti.RepresentationTheory.GroupAlgebra.HyperplaneSum

/-!
# The hyperplane sums annihilating a form of a descent pair

Let `O` be a descent pair (`TauCeti.ThetaLift.DescentPair`), with chosen places `C`, residue fields
`k_w`, and tame characters `ψ_w = O.chosenTamePart w` at the chosen places. The group
`G_O = ∏_{w ∈ C} GL_r(k_w)` acts on the forms `O.formsV` through `O.formsAction`, and its group
algebra acts by `TauCeti.Representation.asAlgebraHom`.

For a row `λ_w : r → k_w`, the **hyperplane sum** `∑_s ψ_w(det s)⁻¹ s` (`TauCeti.hyperplaneSum`)
runs over the invertible matrices `s = 1 + v λ_w` that fix the hyperplane `{x | λ_w ⬝ᵥ x = 0}`
pointwise. This file defines the predicate that these sums, over all the chosen places, annihilate a
form: for every family of rows `λ` that is nonzero at some chosen place, the external tensor product
`TauCeti.piHyperplaneSum` of the hyperplane sums annihilates the form. The forms of good lifts
satisfy it, and it is one of the hypotheses under which the theta descents of a false lift vanish on
the whole tower of hyperbolic planes.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.chosenTameUnitChar`: the `ℂˣ`-valued tame character at a chosen
  place.
* `TauCeti.ThetaLift.DescentPair.HyperplaneSumsAnnihilate`: the hyperplane sums annihilate the form.

## Main results

* `TauCeti.ThetaLift.DescentPair.hyperplaneSumsAnnihilate_iff`: the condition is equivalent to the
  annihilation, at each chosen place separately, by the weighted sum of the actions of the matrices
  fixing a nonzero hyperplane.
* `TauCeti.ThetaLift.DescentPair.hyperplaneSumsAnnihilate_of_mem_range_charIdempotentOne`: when the
  tame characters at the chosen places are all nontrivial, every form in the image of the averaging
  idempotent `e_1` of `G_O` is annihilated by the hyperplane sums, since each hyperplane sum kills
  `e_1`.

## Attribution

Adapted from `New.DescentPair.HyperplaneSumsAnnihilate` and
`New.DescentPair.sum_formAction_mulSingle_eq_zero` in `New/OneLift/FalseLifts/BottomOfTower.lean`,
and `New.Rows.hyperplaneSum_apply_eq_zero_of_rank_one` in
`New/OneLift/FalseLifts/PeriodsOfFalseLifts.lean`, of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The
group-algebra content is `TauCeti.hyperplaneSum`; here it is transferred to the action of `G_O` on
the forms of a descent pair.
-/

public noncomputable section

open IsDedekindDomain NumberField Representation TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti.ThetaLift

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

/-- The residue field of `E` at a finite place `w`. -/
local notation "𝔽" w => IsLocalRing.ResidueField (HeightOneSpectrum.adicCompletionIntegers E w)

/-- The residue field at a finite place is finite, hence carries a `Fintype`; needed to form the
hyperplane sums, which sum over the finite general linear group of the residue field. -/
local instance instFintypeResidue (w : HeightOneSpectrum (𝓞 E)) : Fintype (𝔽 w) :=
  Fintype.ofFinite _

/-- The residue field at a finite place has decidable equality; needed to form the hyperplane
sums. -/
noncomputable local instance instDecidableEqResidue (w : HeightOneSpectrum (𝓞 E)) :
    DecidableEq (𝔽 w) := Classical.decEq _

/-- The finite places carry decidable equality; needed to index the external tensor product of the
hyperplane sums over the chosen places. -/
noncomputable local instance instDecidableEqHeightOneSpectrum :
    DecidableEq (HeightOneSpectrum (𝓞 E)) := Classical.decEq _

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The tame character `ψ_w` at a chosen place `w`, valued in `ℂˣ`: the composite of
`O.chosenTamePart w` with the inclusion `Circle → ℂˣ`. -/
def chosenTameUnitChar (w : O.chosen) : (𝔽 w.val)ˣ →* ℂˣ :=
  Circle.toUnits.comp (O.chosenTamePart w)

/-- The character `ψ_w` at a chosen place is nontrivial as a `ℂˣ`-valued character exactly when it
is nontrivial as a `Circle`-valued character. -/
theorem chosenTameUnitChar_ne_one_iff (w : O.chosen) :
    O.chosenTameUnitChar w ≠ 1 ↔ O.chosenTamePart w ≠ 1 := by
  have hinj : Function.Injective Circle.toUnits := fun a b hab ↦
    Circle.coe_injective (by simpa using congrArg Units.val hab)
  simp only [chosenTameUnitChar, ne_eq, not_iff_not]
  refine ⟨fun h ↦ MonoidHom.ext fun x ↦ hinj ?_, fun h ↦ by rw [h, MonoidHom.comp_one]⟩
  rw [← MonoidHom.comp_apply, h]
  simp

/-- The **hyperplane sums annihilate** the form `y`: for every family of rows `λ_w : r → k_w` at the
chosen places that is nonzero at some place, the external tensor product of the hyperplane sums
`∑_s ψ_w(det s)⁻¹ s` acts on `y` as zero through `O.formsAction`. -/
def HyperplaneSumsAnnihilate (y : O.formsV) : Prop :=
  ∀ (i : O.chosen) (l : ∀ w : O.chosen, r → 𝔽 w.val), l i ≠ 0 →
    O.formsAction.asAlgebraHom (piHyperplaneSum O.chosenTameUnitChar l) y = 0

/-- The hyperplane sums annihilate `y` exactly when, at each chosen place `w` and for each nonzero
row `l : r → k_w`, the weighted sum over the matrices fixing the hyperplane of `l` acts on `y` as
zero. This is the one-place form of `HyperplaneSumsAnnihilate`. -/
theorem hyperplaneSumsAnnihilate_iff (y : O.formsV) :
    O.HyperplaneSumsAnnihilate y ↔
      ∀ (i : O.chosen) (l : r → 𝔽 i.val), l ≠ 0 →
        ∑ s : hyperplaneFixingSubgroup l,
          (((O.chosenTameUnitChar i
              (Matrix.GeneralLinearGroup.det (s : GL r (𝔽 i.val))))⁻¹ : ℂˣ) : ℂ) •
            O.formsAction (Pi.mulSingle i (s : GL r (𝔽 i.val))) y = 0 :=
  O.formsAction.forall_asAlgebraHom_piHyperplaneSum_apply_eq_zero_iff O.chosenTameUnitChar y

/-- When the tame characters at the chosen places are all nontrivial, every form in the image of the
averaging idempotent `e_1 = charIdempotent 1` of `G_O` is annihilated by the hyperplane sums: each
hyperplane sum with a nonzero row kills `e_1`
(`TauCeti.piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero`). -/
theorem hyperplaneSumsAnnihilate_of_mem_range_charIdempotentOne
    (hψ : ∀ w : O.chosen, O.chosenTamePart w ≠ 1) {y : O.formsV}
    (hy : y ∈ LinearMap.range (O.formsAction.asAlgebraHom
      (charIdempotent (1 : ((w : O.chosen) → GL r (𝔽 w.val)) →* ℂˣ)))) :
    O.HyperplaneSumsAnnihilate y := by
  obtain ⟨z, rfl⟩ := hy
  intro i l hl
  have hψi : O.chosenTameUnitChar i ≠ 1 := (O.chosenTameUnitChar_ne_one_iff i).2 (hψ i)
  have hkill := piHyperplaneSum_mul_charIdempotent_one_eq_zero_of_ne_zero
    O.chosenTameUnitChar l hl hψi
  rw [← mul_apply_eq_comp, ← map_mul, hkill, map_zero, LinearMap.zero_apply]

end DescentPair

end TauCeti.ThetaLift
