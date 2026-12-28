/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Chain.Lower.Space
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Host.Different
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel.Levi
import TauCeti.RingTheory.DedekindDomain.Different.Basic

/-!
# The grading of the lower spaces of the theta chain

The lower space `Y_j` of the theta chain has the Gram matrix `lowerChainGram`: the identity on a
definite block and a string of length `m - 1 - j`. For `j < m` the definite block is the upper
space `X_j`; for `j ≥ m` it is the whole basis of `Y_j`, and the string is empty. This file presents
`Y_j` as a **graded hermitian space** (`Matrix.Grading`): its basis splits into the definite block,
of grade `0`, and the string. This presentation is what the unfolding of the chain of theta lifts
rests on: it gives the Bessel (Fourier–Jacobi) subgroup `R_j` of `Y_j`
(`TauCeti.FramedHermitianSpace.besselGroup`) along which one pair of lifts is unfolded, and the
string from which the string map and the constant term are built.

A grading also carries the constant `c` of a generic character. For the Weil data `W`, the constant
used for `Y_j` with `j ≤ m - 1`, where `m = 2 ^ D.e`, is `c_Y = -(W.j * M * δ_E)⁻¹`
(`lowerChainConst`), the same at all these stages. Here `M = p₀ * p₁` is the product of the two
auxiliary primes and `δ_E` is a purely imaginary generator of the absolute different of `E`. The
terminal space `Y_m` is graded with the constant `1`. The gradings of this file take an arbitrary
`c`, and `lowerChainConst` is the value to supply at the stages `j ≤ m - 1`. Since `W.j α (conj α)`
generates the inverse different, `c_Y` has the valuations of `a ā` at every finite place, where `a`
is the chain idele (`TauCeti.OneSidedBound.AdmissibleData.chainIdele`).

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.lowerChainConst`: the constant
  `c_Y = -(W.j * (p₀ * p₁) * δ_E)⁻¹`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGrading`: the grading of `Y_j`, presenting its
  basis as the definite block (grade `0`) and the string of length `m - 1 - j`. The constant `c` of
  the generic character is an arbitrary parameter.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainGluedGrading`: the same grading with the last
  coordinate of the definite block split off, in the layout of `gradedGluedBasis`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_lowerChainConst_eq`: the defining formula of `c_Y`,
  with the properties of `δ_E`.
* `TauCeti.OneSidedBound.AdmissibleData.valued_neg_inv_mul_mul_eq_chainIdele_mul_star`: for any
  generator `δ` of the absolute different of `E`, `-(W.j * (p₀ * p₁ * δ))⁻¹` has the valuations of
  `a ā`.
* `TauCeti.OneSidedBound.AdmissibleData.lowerChainConst_ne_zero`,
  `TauCeti.OneSidedBound.AdmissibleData.complexConj_lowerChainConst`,
  `TauCeti.OneSidedBound.AdmissibleData.valued_lowerChainConst`: `c_Y` is nonzero, fixed by complex
  conjugation, and has the valuations of `a ā`.
* `TauCeti.OneSidedBound.AdmissibleData.grade_lowerChainGrading`: the grade of an index of `Y_j` is
  `TauCeti.gradedGrade`, `0` on the definite block and `m - 1 - j - 1 - 2a` on the `a`-th
  string vector.
* `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGrading_eq`: the Bessel subgroup of
  `Y_j` does not depend on the constant `c` of the grading.
* `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGrading_eq_top_of_le`: from the
  penultimate stage on (`m - 1 ≤ j`), where the string of `Y_j` is empty, the Bessel subgroup of
  `Y_j` is the whole adelic unitary group.
* `TauCeti.OneSidedBound.AdmissibleData.grade_lowerChainGluedGrading`,
  `TauCeti.OneSidedBound.AdmissibleData.besselGroup_lowerChainGluedGrading`,
  `TauCeti.OneSidedBound.AdmissibleData.besselLeviSection_lowerChainGluedGrading`: the two gradings
  of `Y_j` have the same grades, the same Bessel subgroup, and the same Levi embedding up to
  reindexing the definite block along `lowerChainDefiniteEquiv`.

## References

Follows `New.Data.gradingY` and `New.Data.lastGrading` in
`New/UpperBound/Seesaw/EdgePairEvaluation.lean` of [lsernau/grh-lean][short-proof] (Apache 2.0,
Copyright 2026 Anthropic, PBC). There the gradings carry fixed constants: `gradingY`, for
`j ≤ m - 1`, has `c_Y` (`lowerChainConst`), and `lastGrading`, for `Y_m`, has the constant `1`. Here
`c` is an arbitrary parameter, since neither the identity of Gram matrices nor the Bessel subgroup
depends on it (`besselGroup_lowerChainGrading_eq`). The valuations of `c_Y` follow
`New.Data.v_gradingY_genericConst_eq_ideleA_mul_star` in `New/UpperBound/Seesaw/LevelIdeles.lean`
of the same repository.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Seesaw/EdgePairEvaluation.lean
-/

public section

open IsDedekindDomain Matrix NumberField NumberField.IsCMField TauCeti TauCeti.adelicUnitaryGroup
open scoped NNReal NumberField NumberField.AdeleRing

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "E" => P.hostField (22 * D.e)

/-! ### The constant of the gradings -/

/-- For any generator `δ` of the absolute different of `E`, the element
`-(W.j * (p₀ * p₁ * δ))⁻¹` has the same valuation as `a ā` at every finite place `w`. -/
theorem valued_neg_inv_mul_mul_eq_chainIdele_mul_star (W : WeilData (P.hostCMType (22 * D.e)))
    {δ : 𝓞 E} (hδ : differentIdeal ℤ (𝓞 E) = Ideal.span {δ}) (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v (algebraMap E 𝔸ᶠ[E] (-(W.j * ((D.p₀ : E) * D.p₁ * (δ : E)))⁻¹) w) =
      Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) := by
  have hlhs : Valued.v (algebraMap E 𝔸ᶠ[E] (-(W.j * ((D.p₀ : E) * D.p₁ * (δ : E)))⁻¹) w) =
      (w.valuation E W.j * (w.valuation E ((D.p₀ : E) * D.p₁) * w.valuation E (δ : E)))⁻¹ := by
    rw [FiniteAdeleRing.algebraMap_apply, HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      Valuation.map_neg, map_inv₀, map_mul, map_mul]
  rw [hlhs]
  refine inv_eq_of_mul_eq_one_right ?_
  calc
    w.valuation E W.j * (w.valuation E ((D.p₀ : E) * D.p₁) * w.valuation E (δ : E)) *
        Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w)
      = w.valuation E W.j *
          (Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) *
            w.valuation E ((D.p₀ : E) * D.p₁)) * w.valuation E (δ : E) := by
          ac_rfl
    _ = w.valuation E W.j * Valued.v (((W.α : 𝔸ᶠ[E]) * star (W.α : 𝔸ᶠ[E])) w) *
          w.valuation E (δ : E) := by
          rw [D.valued_weilData_α_mul_star W w]
    _ = Valued.v ((W.scaleIdele : 𝔸ᶠ[E]) w) * w.valuation E (δ : E) := by
          simp [WeilData.coe_scaleIdele, FiniteAdeleRing.mul_apply, map_mul,
            FiniteAdeleRing.algebraMap_apply, mul_assoc]
    _ = 1 := W.valued_scaleIdele_mul_valuation_eq_one hδ w

/-- **The grading constant `c_Y = -(W.j * M * δ_E)⁻¹`** of the lower spaces `Y_j` with `j ≤ m - 1`,
the same for all these stages, where `m = 2 ^ D.e`, `M = p₀ p₁` and `δ_E` is a purely imaginary
generator of the absolute different of `E`. The terminal space `Y_m` is graded with the constant `1`
instead. This is the value of `c` to supply to `lowerChainGrading` and `lowerChainGluedGrading`,
which take an arbitrary constant, at the stages `j ≤ m - 1`.

The generator `δ_E` is a choice, whose properties are recorded with the defining formula in
`exists_lowerChainConst_eq`. -/
noncomputable def lowerChainConst (W : WeilData (P.hostCMType (22 * D.e))) : E :=
  -(W.j * ((D.p₀ : E) * D.p₁ *
    ((P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose : E)))⁻¹

/-- **The defining formula of `c_Y`**: there is a generator `δ` of the absolute different of `E`,
the same for all Weil data `W`, with `c_Y = -(W.j * (p₀ * p₁ * δ))⁻¹`. It is negated by complex
conjugation, and equals `u · Φ′(ζ) · √-d` with `u · conj u = 1`, which gives its absolute values at
the infinite places. -/
theorem exists_lowerChainConst_eq :
    ∃ δ : 𝓞 E, differentIdeal ℤ (𝓞 E) = Ideal.span {δ} ∧ complexConj E (δ : E) = -(δ : E) ∧
      (∃ u : E, u * complexConj E u = 1 ∧
        (δ : E) = u * (Polynomial.cyclotomic (P.q₁ (22 * D.e)) E).derivative.eval
          (P.hostRoot (22 * D.e)) * algebraMap P.baseField E P.baseRoot) ∧
      ∀ W : WeilData (P.hostCMType (22 * D.e)),
        D.lowerChainConst W = -(W.j * ((D.p₀ : E) * D.p₁ * (δ : E)))⁻¹ :=
  have h := (P.exists_differentIdeal_hostField_eq_span (22 * D.e)).choose_spec
  ⟨_, h.1, h.2.1, h.2.2, fun _ ↦ rfl⟩

/-- The grading constant `c_Y` is nonzero. -/
theorem lowerChainConst_ne_zero (W : WeilData (P.hostCMType (22 * D.e))) :
    D.lowerChainConst W ≠ 0 := by
  obtain ⟨δ, hδ, -, -, hc⟩ := D.exists_lowerChainConst_eq
  have hδ_ne : (δ : E) ≠ 0 := algebraMap_ne_zero_of_differentIdeal_eq_span (K := ℚ) (L := E) hδ
  rw [hc]
  simp [W.j_ne_zero, D.prime_p₀.ne_zero, D.prime_p₁.ne_zero, hδ_ne]

/-- The grading constant `c_Y` is fixed by complex conjugation, since `W.j` and `δ_E` are both
purely imaginary. -/
@[simp]
theorem complexConj_lowerChainConst (W : WeilData (P.hostCMType (22 * D.e))) :
    complexConj E (D.lowerChainConst W) = D.lowerChainConst W := by
  obtain ⟨δ, -, hconj, -, hc⟩ := D.exists_lowerChainConst_eq
  have hj : complexConj E W.j = -W.j := by rw [← star_eq_complexConj, W.star_j]
  simp [hc, hconj, hj]

/-- At every finite place `w`, the grading constant `c_Y` has the valuation of `a ā`. -/
theorem valued_lowerChainConst (W : WeilData (P.hostCMType (22 * D.e)))
    (w : HeightOneSpectrum (𝓞 E)) :
    Valued.v (algebraMap E 𝔸ᶠ[E] (D.lowerChainConst W) w) =
      Valued.v (((D.chainIdele W : 𝔸ᶠ[E]) * star (D.chainIdele W : 𝔸ᶠ[E])) w) := by
  obtain ⟨δ, hδ, -, -, hc⟩ := D.exists_lowerChainConst_eq
  rw [hc]
  exact D.valued_neg_inv_mul_mul_eq_chainIdele_mul_star W hδ w

/-! ### The grading of `Y_j` -/

/-- **The grading of `Y_j`**: the lower space `Y_j` of the theta chain, presented as its definite
block (of grade `0`) and a string of length `m - 1 - j`, under which its Gram matrix is the graded
Gram matrix. The block is the upper space `X_j` for `j < m`, and the whole basis of `Y_j`, with an
empty string, for `j ≥ m`.

The constant `c` of the generic character is arbitrary. The gradings used in the chain are the case
`c = c_Y` (`lowerChainConst`) for `j ≤ m - 1` and `c = 1` for `Y_m`; statements that
need `c ≠ 0` or `star c = c` have to assume it. -/
noncomputable def lowerChainGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainSpace W j).gram.Grading (Fin (D.lowerChainDefiniteRank j))
      (D.lowerChainStringLength j) (D.N : E) c where
  indexEquiv := Equiv.refl _
  gram_eq := by
    simp only [D.gram_lowerChainSpace W j, D.lowerChainGram_def E j, Equiv.coe_refl,
      Matrix.submatrix_id_id]

@[simp]
theorem lowerChainGrading_indexEquiv (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainGrading W j c).indexEquiv = Equiv.refl _ :=
  (rfl)

/-- The grade of an index of `Y_j` is `TauCeti.gradedGrade`: `0` on the definite block and
`m - 1 - j - 1 - 2a` on the `a`-th string vector. -/
@[simp]
theorem grade_lowerChainGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainGrading W j c).grade =
      gradedGrade (Fin (D.lowerChainDefiniteRank j)) (D.lowerChainStringLength j) := by
  rw [Matrix.Grading.grade_def, lowerChainGrading_indexEquiv, Equiv.coe_refl, Function.comp_id]

/-- **The Bessel subgroup `R_j` of `Y_j` does not depend on the constant `c` of the grading**: the
gradings at two constants share the identity identification, and the Bessel subgroup sees the
grading only through it (`TauCeti.FramedHermitianSpace.besselGroup_congr`). -/
theorem besselGroup_lowerChainGrading_eq (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c c' : E) :
    (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c) =
      (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c') :=
  (D.lowerChainSpace W j).besselGroup_congr (D.lowerChainGrading W j c)
    (D.lowerChainGrading W j c')
    (by rw [lowerChainGrading_indexEquiv, lowerChainGrading_indexEquiv])

/-- **From the penultimate stage on the Bessel subgroup is everything.** For `m - 1 ≤ j` the string
of `Y_j` is empty, so the Bessel subgroup `R_j` of `Y_j` is the whole adelic unitary group. -/
theorem besselGroup_lowerChainGrading_eq_top_of_le (W : WeilData (P.hostCMType (22 * D.e))) {j : ℕ}
    (c : E) (hj : m - 1 ≤ j) :
    (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c) = ⊤ :=
  (D.lowerChainSpace W j).besselGroup_eq_top_of_eq_zero _
    (D.lowerChainStringLength_eq_zero_iff.mpr hj)

/-! ### The grading with the last definite coordinate split off -/

/-- **The glued grading of `Y_j`**: the lower space `Y_j` presented with the last coordinate of
the definite block split off (`lowerChainGluedEquiv`), in the layout of `gradedGluedBasis`. It is
`lowerChainGrading` with the definite block relabelled along `lowerChainDefiniteEquiv`: the grades
(`grade_lowerChainGluedGrading`), the Bessel subgroup (`besselGroup_lowerChainGluedGrading`) and the
Levi embedding (`besselLeviSection_lowerChainGluedGrading`) are the same. As there, the constant `c`
is arbitrary. -/
noncomputable def lowerChainGluedGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) :
    (D.lowerChainSpace W j).gram.Grading
      (Fin (D.lowerChainDefiniteRank j - 1) ⊕ Unit) (D.lowerChainStringLength j) (D.N : E) c where
  indexEquiv := D.lowerChainGluedEquiv j
  gram_eq := by
    rw [D.gram_lowerChainSpace W j, D.lowerChainGram_eq_submatrix E j]

/-- The identification of the glued grading is `lowerChainGluedEquiv`. -/
@[simp]
theorem lowerChainGluedGrading_indexEquiv (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) : (D.lowerChainGluedGrading W j c).indexEquiv = D.lowerChainGluedEquiv j :=
  (rfl)

/-- The identification of the glued grading is that of `lowerChainGrading`, followed by
`lowerChainDefiniteEquiv` on the definite block. -/
private theorem lowerChainGluedGrading_indexEquiv_eq_trans (W : WeilData (P.hostCMType (22 * D.e)))
    (j : ℕ) (c : E) :
    (D.lowerChainGluedGrading W j c).indexEquiv = (D.lowerChainGrading W j c).indexEquiv.trans
      ((D.lowerChainDefiniteEquiv j).sumCongr (Equiv.refl _)) := by
  ext (i | i) <;> simp

/-- The glued grading of `Y_j` has the grades of `lowerChainGrading`. -/
@[simp]
theorem grade_lowerChainGluedGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ) (c : E) :
    (D.lowerChainGluedGrading W j c).grade = (D.lowerChainGrading W j c).grade := by
  ext (i | i) <;> simp [Matrix.Grading.grade_def]

/-- The glued grading of `Y_j` has the Bessel subgroup of `lowerChainGrading`. -/
@[simp]
theorem besselGroup_lowerChainGluedGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) :
    (D.lowerChainSpace W j).besselGroup (D.lowerChainGluedGrading W j c) =
      (D.lowerChainSpace W j).besselGroup (D.lowerChainGrading W j c) :=
  (D.lowerChainSpace W j).besselGroup_eq_of_indexEquiv_eq_trans _ _
    (D.lowerChainGluedGrading_indexEquiv_eq_trans W j c)

/-- The Levi embedding of the glued grading of `Y_j`, at a point `a` of the definite group reindexed
along `lowerChainDefiniteEquiv`, is the Levi embedding of `lowerChainGrading` at `a`. -/
@[simp]
theorem besselLeviSection_lowerChainGluedGrading (W : WeilData (P.hostCMType (22 * D.e))) (j : ℕ)
    (c : E) (a : adelicUnitaryGroup E (1 : Fin (D.lowerChainDefiniteRank j) → ℤˣ)) :
    (D.lowerChainSpace W j).besselLeviSection (D.lowerChainGluedGrading W j c)
        (reindexEquivOfEq E (D.lowerChainDefiniteEquiv j) (Pi.one_comp _) a) =
      (D.lowerChainSpace W j).besselLeviSection (D.lowerChainGrading W j c) a :=
  (D.lowerChainSpace W j).besselLeviSection_reindexEquivOfEq _ _
    (D.lowerChainGluedGrading_indexEquiv_eq_trans W j c) a

end TauCeti.OneSidedBound.AdmissibleData
