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
algebra acts by `Representation.asAlgebraHom`.

For a row `λ_w : r → k_w`, the **hyperplane sum** `∑_s ψ_w(det s)⁻¹ s` (`TauCeti.hyperplaneSum`)
runs over the invertible matrices `s = 1 + v λ_w` that fix the hyperplane `{x | λ_w ⬝ᵥ x = 0}`
pointwise. This file defines the predicate that these sums, over all the chosen places, annihilate a
form: for every family of rows `λ` that is nonzero at some chosen place, the external tensor product
`TauCeti.piHyperplaneSum` of the hyperplane sums annihilates the form. When the tame characters
at the chosen places are nontrivial, every form in the image of the averaging idempotent `e_1` of
`G_O` satisfies it.

## Main definitions

* `TauCeti.ThetaLift.DescentPair.HyperplaneSumsAnnihilate`: the hyperplane sums annihilate the form.

## Main results

* `TauCeti.ThetaLift.DescentPair.hyperplaneSumsAnnihilate_def`: the defining form of the condition,
  through `TauCeti.piHyperplaneSum`.
* `TauCeti.ThetaLift.DescentPair.hyperplaneSumsAnnihilate_iff`: the condition is equivalent to the
  annihilation, at each chosen place separately, by the weighted sum of the actions of the matrices
  fixing pointwise the hyperplane of a nonzero row.
* `TauCeti.ThetaLift.DescentPair.hyperplaneSumsAnnihilate_of_mem_range_charIdempotent_one`: when the
  tame characters at the chosen places are all nontrivial, every form in the image of the averaging
  idempotent `e_1` of `G_O` is annihilated by the hyperplane sums, since each hyperplane sum
  with a nonzero row kills `e_1`.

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

namespace DescentPair

variable {Φ : CMType E} {r : Type*} [Fintype r] [DecidableEq r] {n : ℕ} (O : DescentPair Φ r n)

/-- The **hyperplane sums annihilate** the form `y`: for every family of rows `λ_w : r → k_w` at the
chosen places that is nonzero at some place, the external tensor product of the hyperplane sums
`∑_s ψ_w(det s)⁻¹ s` acts on `y` as zero through `O.formsAction`. -/
def HyperplaneSumsAnnihilate (y : O.formsV) : Prop :=
  ∀ (i : O.chosen) (l : ∀ w : O.chosen, r → 𝔽 w.val), l i ≠ 0 →
    O.formsAction.asAlgebraHom (piHyperplaneSum O.chosenTameUnitChar l) y = 0

/-- The defining form of `HyperplaneSumsAnnihilate`: every external tensor product of hyperplane
sums with a nonzero row acts on `y` as zero. The finiteness and decidability instances on the
residue fields are arbitrary. -/
theorem hyperplaneSumsAnnihilate_def [∀ w : O.chosen, Fintype (𝔽 w.val)]
    [∀ w : O.chosen, DecidableEq (𝔽 w.val)] (y : O.formsV) :
    O.HyperplaneSumsAnnihilate y ↔
      ∀ (i : O.chosen) (l : ∀ w : O.chosen, r → 𝔽 w.val), l i ≠ 0 →
        O.formsAction.asAlgebraHom (piHyperplaneSum O.chosenTameUnitChar l) y = 0 := by
  rw [HyperplaneSumsAnnihilate]
  convert Iff.rfl

/-- The hyperplane sums annihilate `y` exactly when, at each chosen place `w` and for each nonzero
row `l : r → k_w`, the weighted sum over the matrices fixing the hyperplane of `l` pointwise acts on
`y` as zero. This is the one-place form of `HyperplaneSumsAnnihilate`. -/
theorem hyperplaneSumsAnnihilate_iff [DecidableEq O.chosen]
    [∀ (i : O.chosen) (l : r → 𝔽 i.val), Fintype (hyperplaneFixingSubgroup l)] (y : O.formsV) :
    O.HyperplaneSumsAnnihilate y ↔
      ∀ (i : O.chosen) (l : r → 𝔽 i.val), l ≠ 0 →
        ∑ s : hyperplaneFixingSubgroup l,
          (((O.chosenTameUnitChar i
              (Matrix.GeneralLinearGroup.det (s : GL r (𝔽 i.val))))⁻¹ : ℂˣ) : ℂ) •
            O.formsAction (Pi.mulSingle i (s : GL r (𝔽 i.val))) y = 0 := by
  rw [HyperplaneSumsAnnihilate,
    O.formsAction.forall_asAlgebraHom_piHyperplaneSum_apply_eq_zero_iff O.chosenTameUnitChar y]
  convert Iff.rfl

/-- When the tame characters at the chosen places are all nontrivial, every form in the image of the
averaging idempotent `e_1 = charIdempotent 1` of `G_O` is annihilated by the hyperplane sums: each
hyperplane sum with a nonzero row and a nontrivial character kills `e_1`. -/
theorem hyperplaneSumsAnnihilate_of_mem_range_charIdempotent_one
    [Fintype ((w : O.chosen) → GL r (𝔽 w.val))]
    (hψ : ∀ w : O.chosen, O.chosenTamePart w ≠ 1) {y : O.formsV}
    (hy : y ∈ LinearMap.range (O.formsAction.asAlgebraHom
      (charIdempotent (1 : ((w : O.chosen) → GL r (𝔽 w.val)) →* ℂˣ)))) :
    O.HyperplaneSumsAnnihilate y := fun i l hl ↦
  O.formsAction.asAlgebraHom_piHyperplaneSum_apply_eq_zero_of_mem_range_charIdempotent_one
    O.chosenTameUnitChar l hl ((O.chosenTameUnitChar_eq_one_iff i).not.2 (hψ i)) hy

end DescentPair

end TauCeti.ThetaLift
