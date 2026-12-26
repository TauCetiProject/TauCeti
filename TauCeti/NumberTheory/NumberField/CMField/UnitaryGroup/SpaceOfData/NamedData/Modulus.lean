/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.ConjFreeModulus
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SpaceOfData.NamedData.Residue

/-!
# Data modulo an ideal

Let `E` be a CM field with a CM type `Φ` and Weil data `W`, `𝔪` a conjugation-free modulus
(`TauCeti.GlobalNumberFields.Modulus.IsConjFree`) with support `A` and residues
`R_𝔪 = Ô / 𝔪 Ô`, and `ε` signs on a finite type `ι`. A function `Ψ` on `R_𝔪^ι` lifts to a
Schwartz–Bruhat function `lift Ψ` above `A` (`TauCeti.integralBoxResidueLift`), which names an
operator `lift Ψ ·` on the space of data, linearly in `Ψ`
(`TauCeti.WeilData.integralBoxResidueLiftRange`). For a vector `v` of the Fock space of the real
coordinates, the **datum modulo `𝔪`** is `v ⊗ (lift Ψ · vac)`, the real insertion
(`TauCeti.WeilData.realIntegrated`) of `v` into `lift Ψ` applied to the vacuum. It is complex
bilinear in `(Ψ, v)`, since the lift, the naming of operators and the real insertion are linear.

## Main definitions

* `TauCeti.WeilData.modDatum`: the datum `v ⊗ (lift Ψ · vac)` modulo `𝔪`.

## Main results

* `TauCeti.WeilData.modDatum_def`: the datum modulo `𝔪` unfolded, and
  `TauCeti.WeilData.modDatum_eq_realIntegrated`: it is named by the lift of `Ψ`.
* `TauCeti.WeilData.modDatum_one_left`: the datum modulo `𝔪` of the constant function `1` is the
  real insertion of the Fock vector into the vacuum, so the vacuum is a datum modulo every `𝔪`.
* `TauCeti.WeilData.modDatum_of_isEmpty`: on the zero space the datum modulo `𝔪` of `Ψ` and `v` is
  `v(0) Ψ(0) vac`.
* `TauCeti.WeilData.modDatum_add_left`, `TauCeti.WeilData.modDatum_smul_left`,
  `TauCeti.WeilData.modDatum_add_right`, `TauCeti.WeilData.modDatum_smul_right`: the datum modulo
  `𝔪` is complex bilinear in `(Ψ, v)`, and `TauCeti.WeilData.modDatum_eq_sum_single`: it is the
  combination of the data of the point masses with the values of `Ψ` as coefficients.
* `TauCeti.WeilData.modDatum_zero_left`, `TauCeti.WeilData.modDatum_zero_right`: the datum
  modulo `𝔪` vanishes when `Ψ` or `v` does.
* `TauCeti.WeilData.exists_continuousLinearMap_modDatum`: the datum modulo `𝔪` is a continuous
  linear function of `v`.

## Attribution

`TauCeti.WeilData.modDatum` is ported from `New.modDatum` in `src/Lib/Weil/DualPair/Defs.lean` of
the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0; it
descends from https://github.com/lsernau/grh-lean). There the residues are taken in `𝒪_E / 𝔪`
through a chosen reduction `Ô → 𝒪_E / 𝔪`; here they are `Ô / 𝔪 Ô`, as in
`TauCeti.integralBoxResidueLift`.
-/

public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open TauCeti.GlobalNumberFields
open scoped NumberField.AdeleRing

namespace TauCeti.WeilData

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {Φ : CMType E} (W : WeilData Φ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ε : ι → ℤˣ} [DecidableEq (InfinitePlace E)]
  {𝔪 : Modulus E} (h𝔪 : 𝔪.IsConjFree)

/-- The **datum modulo `𝔪`** `v ⊗ (lift Ψ · vac)` of a function `Ψ` of residues modulo `𝔪 Ô`
and a vector `v` of the Fock space of the real coordinates, for a conjugation-free modulus `𝔪`
and signs `ε`: the real insertion of `v` into the datum named by the lift of `Ψ` above the
support of `𝔪`, applied to the vacuum. -/
def modDatum (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) : W.spaceOfData ε :=
  W.realIntegrated ε v
    (W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
      (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
        𝔪.finitePart_ne_bot Ψ)
      (W.dataVacuum ε))

/-- The datum modulo `𝔪` is the real insertion of `v` into the lift of `Ψ` applied to the vacuum,
by definition. -/
theorem modDatum_def (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = W.realIntegrated ε v
      (W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
        (W.integralBoxResidueLiftRange h𝔪.indicatorOne_support_mul_star_eq_zero
          𝔪.finitePart_ne_bot Ψ)
        (W.dataVacuum ε)) :=
  (rfl)

/-- The datum modulo `𝔪` is the real insertion of `v` into the datum named by the lift of `Ψ`, a
Schwartz–Bruhat function above the support of `𝔪`. -/
theorem modDatum_eq_realIntegrated
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = W.realIntegrated ε v
      (W.schrodingerOp ε h𝔪.indicatorOne_support_mul_star_eq_zero
        ⟨integralBoxResidueLift (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) 𝔪.finitePart Ψ,
          W.mem_range_schrodingerCombination h𝔪.indicatorOne_support_mul_star_eq_zero
            (isSchwartzBruhatAbove_integralBoxResidueLift _ 𝔪.finitePart_ne_bot Ψ)⟩
        (W.dataVacuum ε)) := by
  rw [modDatum_def]
  congr 3
  exact Subtype.ext (W.coe_integralBoxResidueLiftRange _ 𝔪.finitePart_ne_bot Ψ)

/-- The datum modulo `𝔪` of the constant function `1` and a Fock vector `v` is the real insertion of
`v` into the vacuum. -/
@[simp]
theorem modDatum_one_left (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (1 : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) v =
      W.realIntegrated ε v (W.dataVacuum ε) := by
  have hc := h𝔪.indicatorOne_support_mul_star_eq_zero
  -- The lift of `1` is the indicator of the box, which names the vacuum projection above `𝔪`.
  have h : (integralBox (K := E) (ι := ι) (𝔪.support : Set (HeightOneSpectrum (𝓞 E))) :
      Set (ι → 𝔸ᶠ[E])).indicator (fun _ ↦ (1 : ℂ)) ∈
        LinearMap.range (W.schrodingerCombination 𝔪.support) := by
    simpa only [OpenAddSubgroup.coe_toAddSubgroup] using
      W.mem_range_schrodingerCombination hc (isSchwartzBruhatAbove_integralBox (K := E) (ι := ι) _)
  have h₁ : W.schrodingerOp ε hc (W.integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot 1) =
      W.projOn ε 𝔪.support := by
    rw [← W.schrodingerOp_indicator hc h]
    congr 1
    exact Subtype.ext ((W.coe_integralBoxResidueLiftRange hc 𝔪.finitePart_ne_bot 1).trans
      (integralBoxResidueLift_one _ _))
  rw [modDatum_def, h₁, projOn_dataVacuum]

/-- On the zero space the datum modulo `𝔪` of `Ψ` and `v` is `v(0) Ψ(0)` times the vacuum. -/
@[simp]
theorem modDatum_of_isEmpty [IsEmpty ι]
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = (v 0 * Ψ 0) • W.dataVacuum ε := by
  rw [modDatum_def, schrodingerOp_of_isEmpty, realIntegrated_of_isEmpty, smul_smul,
    coe_integralBoxResidueLiftRange, integralBoxResidueLift_of_mem _ _ _ (by simp)]
  exact congrArg (fun r ↦ (v 0 * Ψ r) • W.dataVacuum ε) (funext isEmptyElim)

/-- The datum modulo `𝔪` is additive in the function of residues. -/
theorem modDatum_add_left (Ψ Ψ' : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (Ψ + Ψ') v = W.modDatum h𝔪 Ψ v + W.modDatum h𝔪 Ψ' v := by
  -- `Ψ ↦ lift Ψ` is linear, and so are the naming of operators and the real insertion.
  simp only [modDatum_def, map_add, _root_.add_apply]

/-- The datum modulo `𝔪` is homogeneous in the function of residues. -/
theorem modDatum_smul_left (c : ℂ)
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (c • Ψ) v = c • W.modDatum h𝔪 Ψ v := by
  -- `Ψ ↦ lift Ψ` is linear, and so are the naming of operators and the real insertion.
  simp only [modDatum_def, map_smul, _root_.smul_apply]

/-- The datum modulo `𝔪` of `Ψ` is the combination `∑_a Ψ(a) · modDatum (δ_a) v` of the data of
the point masses `δ_a`, by linearity in `Ψ`. -/
theorem modDatum_eq_sum_single
    [Fintype (integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    [DecidableEq (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart)]
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ v = ∑ a, Ψ a • W.modDatum h𝔪 (Pi.single a 1) v := by
  conv_lhs => rw [pi_eq_sum_univ' Ψ]
  simp only [modDatum_def, map_sum, map_smul, _root_.sum_apply, _root_.smul_apply]

/-- The datum modulo `𝔪` is additive in the Fock vector. -/
theorem modDatum_add_right (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (v v' : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ (v + v') = W.modDatum h𝔪 Ψ v + W.modDatum h𝔪 Ψ v' := by
  rw [modDatum_def, modDatum_def, modDatum_def, map_add, _root_.add_apply]

/-- The datum modulo `𝔪` is homogeneous in the Fock vector. -/
theorem modDatum_smul_right (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ)
    (c : ℂ) (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 Ψ (c • v) = c • W.modDatum h𝔪 Ψ v := by
  rw [modDatum_def, modDatum_def, map_smul, smul_apply]

/-- The datum modulo `𝔪` of the zero function of residues is zero. -/
@[simp]
theorem modDatum_zero_left (v : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε)) :
    W.modDatum h𝔪 (0 : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) v =
      0 := by
  simpa using W.modDatum_smul_left h𝔪 0 0 v

/-- The datum modulo `𝔪` of the zero Fock vector is zero. -/
@[simp]
theorem modDatum_zero_right
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    W.modDatum (ε := ε) h𝔪 Ψ 0 = 0 := by
  simpa using W.modDatum_smul_right (ε := ε) h𝔪 Ψ 0 0

/-- The datum modulo `𝔪` is a continuous linear function of the Fock vector. -/
theorem exists_continuousLinearMap_modDatum
    (Ψ : (ι → integralAdeles (𝓞 E) E ⧸ completedIdeal E 𝔪.finitePart) → ℂ) :
    ∃ D : Fock.FockSpace (Fock.blockSign (InfinitePlace E) ε) →L[ℂ] W.spaceOfData ε,
      ∀ v, D v = W.modDatum h𝔪 Ψ v :=
  ⟨(W.realIntegrated ε).flip _, fun v ↦ (W.modDatum_def h𝔪 Ψ v).symm⟩

end TauCeti.WeilData
