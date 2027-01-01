/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Probability.RandomSums.CoefficientLaw
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.CopyOfL1
import TauCeti.Analysis.Normed.Module.TypeCotype.Duality
import TauCeti.Analysis.Normed.Module.TypeCotype.MissingBlocks
import TauCeti.Analysis.Normed.Module.TypeCotype.Sum
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Data.ENNReal.Holder

/-!
# Duality of nontrivial type

A normed space has nontrivial type if its type constant is finite at some exponent greater than
one. A real or complex normed space has nontrivial type if and only if its dual does. The
coefficients are independent with a unit law: random signs over `ℝ`, uniform phases over `ℂ`.
Completeness and reflexivity are not needed.

Type is not inherited by duals at a fixed exponent, and the dual of a space of cotype `q` need not
have nontrivial type: `ℓ¹` has cotype two and its dual `ℓ∞` has only type one. The
invariance of nontrivial type comes from its description by finite `ℓ¹` spaces. A type bound at
an exponent `p > 1` excludes copies of `ℓ¹_n` with distortion three from the space, for some `n`.
By `TauCeti.exists_forall_continuousLinearMap_piLp_one_of_strongDual` it then excludes copies of
`ℓ¹_m` with distortion two from the dual, for some `m`, and a missing copy of `ℓ¹_m` gives a type
bound. Every step is quantitative, so the exponent obtained for the dual depends only on the
scalar field and the type bound for the space.

Dualizing twice shows that nontrivial type implies finite cotype, again with an exponent that
depends only on the type bound.

## Main results

* `TauCeti.TypeCotype.exists_forall_tau_strongDual_le_five`: a uniform type bound for the duals of
  all spaces with a given type bound.
* `TauCeti.TypeCotype.exists_tau_strongDual_lt_top_iff`: a space has nontrivial type if and only
  if its dual does.
* `TauCeti.TypeCotype.exists_forall_cot_le_five_of_tau_le`: a uniform cotype bound for all spaces
  with a given type bound.

## References

* D. P. Giesy, *On a convexity condition in normed linear spaces*, Trans. Amer. Math. Soc. 125
  (1966), 114–146.
* B. Maurey and G. Pisier, *Séries de variables aléatoires vectorielles indépendantes et
  propriétés géométriques des espaces de Banach*, Studia Math. 58 (1976), 45–90.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.3, pp. 96–98, and §7.4, pp. 124–129.
-/

public section

open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal NNReal

namespace TauCeti.TypeCotype

universe u

variable {𝕜 : Type*} [RCLike 𝕜] {ν : Measure 𝕜} [IsProbabilityMeasure ν] {p s C : ℝ≥0∞}

/-- A type bound at an exponent `p > 1` excludes copies of `ℓ¹_n` with a given distortion, for
some `n` that depends only on `p`, the distortion and the bound. -/
private theorem exists_forall_not_exists_continuousLinearMap_piLp_one (hν : IsUnitLaw ν)
    (hp : 1 < p) (hs : s ≠ 0) (hC : C ≠ ∞) (D : ℝ≥0) :
    ∃ n : ℕ, ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E], tau E ν p s ≤ C →
      ¬ ∃ (T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →L[𝕜] E) (b : ℝ), 0 < b ∧
        ∀ x, b * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ D * b * ‖x‖ := by
  -- Lower the exponents to real numbers, which does not increase the type constant.
  obtain ⟨p', hp', hpp'⟩ : ∃ p' : ℝ, 1 < p' ∧ ENNReal.ofReal p' ≤ p := by
    obtain ⟨t, ht, htp⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp
    exact ⟨t, by exact_mod_cast ht, by simpa using htp.le⟩
  obtain ⟨s', hs', hss'⟩ : ∃ s' : ℝ, 0 < s' ∧ ENNReal.ofReal s' ≤ s := by
    obtain ⟨t, ht, hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hs)
    exact ⟨t, by exact_mod_cast ht, by simpa using hts.le⟩
  have : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.2 hp'.le⟩
  have hexp : 0 < 1 - 1 / p' := sub_pos.2 ((div_lt_one (one_pos.trans hp')).2 hp')
  obtain ⟨n, hn, hn₀⟩ := (((tendsto_rpow_atTop hexp).comp
    tendsto_natCast_atTop_atTop).eventually_gt_atTop (D * C).toReal |>.and
      (eventually_gt_atTop 0)).exists
  refine ⟨n, fun E _ _ hE ⟨T, b, hb, hT⟩ ↦ ?_⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn₀⟩⟩
  have hlow := ofReal_rpow_le_tau_piLp_one (κ := Fin n) (𝕜 := 𝕜) hν.ae_norm_eq_one
    (one_pos.trans hp') hs'
  have hup : tau (PiLp 1 (fun _ : Fin n ↦ 𝕜)) ν (.ofReal p') (.ofReal s') ≤ D * C :=
    ((T : PiLp 1 (fun _ : Fin n ↦ 𝕜) →ₗ[𝕜] E).tau_le_of_distortion (b := ⟨b, hb.le⟩) hb
      (fun x ↦ (hT x).1) fun x ↦ (hT x).2).trans <| mul_le_mul_right
        (((tau_mono_moment hss').trans (tau_mono_sequence_exponent
          (ENNReal.ofReal_pos.2 (one_pos.trans hp')).ne' hpp')).trans hE) _
  rw [Fintype.card_fin] at hlow
  exact ((ENNReal.lt_ofReal_iff_toReal_lt (ENNReal.mul_ne_top ENNReal.coe_ne_top hC)).2
    hn).not_ge (hlow.trans hup)

/-- **Nontrivial type passes to the dual.** For a unit law, a type bound at an exponent `p > 1` and
any nonzero random moment gives an exponent `1 < r ≤ 2`, depending only on the scalar field, the
exponents and the bound, such that the dual of every space satisfying the bound has type constant
at most five at `r`. -/
theorem exists_forall_tau_strongDual_le_five (hν : IsUnitLaw ν) (hp : 1 < p) (hs : s ≠ 0)
    (hC : C ≠ ∞) :
    ∃ r : ℝ≥0∞, 1 < r ∧ r ≤ 2 ∧ ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E],
      tau E ν p s ≤ C → tau (StrongDual 𝕜 E) ν r r ≤ 5 := by
  obtain ⟨n, hn⟩ := exists_forall_not_exists_continuousLinearMap_piLp_one.{u} hν hp hs hC 3
  obtain ⟨m, hm⟩ := exists_forall_continuousLinearMap_piLp_one_of_strongDual.{u} 𝕜 n
    (D := 1 + 1) (D' := (3 : ℝ≥0)) (by norm_num)
  rcases m.eq_zero_or_pos with rfl | hm₀
  · -- Every space contains `ℓ¹_0`, so here no space satisfies the type bound.
    exact ⟨2, ENNReal.one_lt_two, le_rfl, fun E _ _ hE ↦ (hn E hE (hm E
      ⟨0, 1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩)).elim⟩
  have ha : (1 / (50 * m : ℝ)) ^ (m + 1) ≤ 1 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm₀
    exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  refine ⟨.ofReal (1 + (1 / (50 * m)) ^ (m + 1)), ?_, ?_, fun E _ _ hE ↦
    tau_le_five_of_not_exists_continuousLinearMap_l1 hν one_pos le_rfl
      (fun h ↦ hn E hE (hm E h)) le_rfl⟩
  · rw [ENNReal.one_lt_ofReal]
    exact lt_add_of_pos_right _ (by positivity)
  · exact (ENNReal.ofReal_le_ofReal (by linarith)).trans_eq (ENNReal.ofReal_ofNat 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Nontrivial type is invariant under duality.** For a unit law, the dual of a real or complex
normed space has finite type constant at some exponent in `(1, 2]` if and only if the space does.
The two exponents need not be equal. -/
theorem exists_tau_strongDual_lt_top_iff (hν : IsUnitLaw ν) :
    (∃ r : ℝ≥0∞, 1 < r ∧ r ≤ 2 ∧ tau (StrongDual 𝕜 E) ν r r < ∞) ↔
      ∃ r : ℝ≥0∞, 1 < r ∧ r ≤ 2 ∧ tau E ν r r < ∞ := by
  constructor <;> rintro ⟨r, hr, -, hE⟩ <;>
    obtain ⟨t, ht, ht₂, h⟩ := exists_forall_tau_strongDual_le_five hν hr
      (one_pos.trans hr).ne' hE.ne
  · exact ⟨t, ht, ht₂, ((NormedSpace.inclusionInDoubleDualLi 𝕜).tau_le.trans
      (h _ le_rfl)).trans_lt ENNReal.ofNat_lt_top⟩
  · exact ⟨t, ht, ht₂, (h E le_rfl).trans_lt ENNReal.ofNat_lt_top⟩

/-- **Nontrivial type implies finite cotype.** For a unit law, a type bound at an exponent `p > 1`
and any nonzero random moment gives an exponent `2 ≤ q < ∞`, depending only on the scalar field,
the exponents and the bound, such that every space satisfying the bound has cotype constant at
most five at `q`. -/
theorem exists_forall_cot_le_five_of_tau_le (hν : IsUnitLaw ν) (hp : 1 < p) (hs : s ≠ 0)
    (hC : C ≠ ∞) :
    ∃ q : ℝ≥0∞, 2 ≤ q ∧ q < ∞ ∧ ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace 𝕜 E],
      tau E ν p s ≤ C → cot E ν q q ≤ 5 := by
  obtain ⟨r, hr, hr₂, h⟩ := exists_forall_tau_strongDual_le_five.{u} hν hp hs hC
  have hrq : r.HolderConjugate r.conjExponent := .conjExponent hr.le
  refine ⟨r.conjExponent, ?_, ?_, fun E _ _ hE ↦ ?_⟩
  · exact ENNReal.two_le_conjExponent hr₂
  · exact (ENNReal.conjExponent_ne_top hr).lt_top
  · exact (NormedSpace.inclusionInDoubleDualLi 𝕜).cot_le.trans
      ((cot_dual_le_tau_of_unit hν.map_star_eq hν.ae_norm_eq_one hν.integral_id).trans (h E hE))

end TauCeti.TypeCotype
