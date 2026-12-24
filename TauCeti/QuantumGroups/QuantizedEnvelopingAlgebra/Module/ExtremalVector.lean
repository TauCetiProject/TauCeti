/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Coxeter
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.RankOneString

/-!
# Extremal vectors of integrable modules

Let `M` be an integrable module over the quantized enveloping algebra of a Cartan datum, where every
`qᵢ = q^dᵢ` is generic. The set of weights of `M` is stable under the Weyl group. Suppose that all
weights of `M` lie in `λ - Q⁺`, and let `u ∈ M_λ`. For a reduced word `ω = i₁ ⋯ i_r` with product
`w`, the **extremal vector** `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r) u`, with
`a_k = ⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩`, has weight `wλ` and is nonzero if `u ≠ 0`. It is killed
by `Eᵢ` if `sᵢ w > w`, and by `Fᵢ` if `sᵢ w < w`: otherwise `λ + w⁻¹ αᵢ` in the first case, or
`λ - w⁻¹ αᵢ` in the second, would be a weight, but it is not in `λ - Q⁺`, by the sign criterion for
the Weyl group.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.extremalMonomial`: the product `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_weightAction_ne_bot_iff`: the weights
  of an integrable module are stable under the Weyl group.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.pairing_weightAction_nonneg`: `⟨wλ, hᵢ⟩ ≥ 0` if
  `λ` is a weight and `sᵢ w > w`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.extremalMonomial_smul_ne_zero`: the extremal
  vectors are nonzero if `u ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.e_smul_eq_zero_of_not_isLeftDescent`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.f_smul_eq_zero_of_isLeftDescent`: `M_(wλ)` is
  killed by `Eᵢ` or by `Fᵢ`. The same for the extremal vectors is
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.e_smul_extremalMonomial_smul_eq_zero` and
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.f_smul_extremalMonomial_smul_eq_zero`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.weightSpace_weightAction_eq_span`: they span
  their weight spaces if `u` spans `M_λ`.

## References

* M. Kashiwara, *The crystal base and Littelmann's refined Demazure character formula*, Duke Math.
  J. 71 (1993), 839--858.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 5.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]

/-- For a word `ω = i₁ ⋯ i_r` and a weight `λ`, the product `F_(i₁)^(a₁) ⋯ F_(i_r)^(a_r)` of
divided powers with `a_k = ⟨s_(i_(k+1)) ⋯ s_(i_r) λ, h_(i_k)⟩`, where a negative exponent is
replaced by zero. -/
noncomputable def extremalMonomial (D : CartanDatum ι X Y) (q : K) (lam : X) :
    List ι → QuantizedEnvelopingAlgebra D q
  | [] => 1
  | i :: ω => quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat *
        extremalMonomial D q lam ω

variable {D : CartanDatum ι X Y} {q : K}

@[simp]
theorem extremalMonomial_nil (lam : X) : extremalMonomial D q lam [] = 1 := by
  rw [extremalMonomial]

theorem extremalMonomial_cons (lam : X) (i : ι) (ω : List ι) :
    extremalMonomial D q lam (i :: ω) = quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i)).toNat *
        extremalMonomial D q lam ω := by
  rw [extremalMonomial]

variable {M : Type*} [AddCommGroup M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-! ### The weights of an integrable module -/

/-- **The weights of an integrable module are stable under the Weyl group**, if all `qᵢ` are
generic. -/
theorem IsIntegrable.weightSpace_weightAction_ne_bot_iff (hM : IsIntegrable D q M)
    (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i)) (w : D.weylGroup) {mu : X} :
    weightSpace D q M (D.weightAction w mu) ≠ ⊥ ↔ weightSpace D q M mu ≠ ⊥ := by
  have key (w : D.weylGroup) {mu : X} (h : weightSpace D q M mu ≠ ⊥) :
      weightSpace D q M (D.weightAction w mu) ≠ ⊥ := by
    induction w using D.weylCoxeterSystem.simple_induction_left with
    | one => simpa using h
    | mul_simple_left w i ih =>
      rw [map_mul, mul_apply_eq_comp, D.weightAction_weylCoxeterSystem_simple]
      exact hM.weightSpace_reflection_ne_bot i (hgen i) ih
  exact ⟨fun h => by simpa [← mul_apply_eq_comp, ← map_mul] using key w⁻¹ h, key w⟩

/-! ### Extremal vectors -/

/-- If the word `i ω` is reduced, then `sᵢ w > w` for the product `w` of `ω`. -/
private theorem not_isLeftDescent_wordProd_of_isReduced_cons {i : ι} {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced (i :: ω)) :
    ¬D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i := by
  have hω' : D.weylCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
  rw [D.weylCoxeterSystem.not_isLeftDescent_iff, ← CoxeterSystem.wordProd_cons, hω.eq, hω'.eq,
    List.length_cons]

section Extremal

variable (hM : IsIntegrable D q M) (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {lam : X} (hwt : ∀ mu, weightSpace D q M mu ≠ ⊥ →
    lam - mu ∈ AddSubmonoid.closure (Set.range D.root)) {u : M} (hu : u ∈ weightSpace D q M lam)

include hM hgen hwt

/-- If all weights of `M` lie in `λ - Q⁺` and `wλ + δ` is a weight, then `-w⁻¹δ ∈ Q⁺`. -/
private theorem IsIntegrable.neg_weightAction_inv_mem_closure {w : D.weylGroup} {δ : X}
    (h : weightSpace D q M (D.weightAction w lam + δ) ≠ ⊥) :
    -D.weightAction w⁻¹ δ ∈ AddSubmonoid.closure (Set.range D.root) := by
  have h1 := hwt _ ((hM.weightSpace_weightAction_ne_bot_iff hgen w⁻¹).mpr h)
  have h2 : D.weightAction w⁻¹ (D.weightAction w lam) = lam := by
    simp [← mul_apply_eq_comp]
  rwa [map_add, h2, sub_add_cancel_left] at h1

/-- If all weights of `M` lie in `λ - Q⁺` and `sᵢ w > w`, then `wλ + αᵢ` is not a weight. -/
theorem IsIntegrable.weightSpace_weightAction_add_root_eq_bot {w : D.weylGroup} {i : ι}
    (h : ¬D.weylCoxeterSystem.IsLeftDescent w i) :
    weightSpace D q M (D.weightAction w lam + D.root i) = ⊥ := by
  by_contra hne
  have h1 := hM.neg_weightAction_inv_mem_closure hgen hwt hne
  rw [D.neg_weightAction_root_mem_closure_iff, D.weylCoxeterSystem.isRightDescent_inv_iff] at h1
  exact h h1

/-- If all weights of `M` lie in `λ - Q⁺` and `sᵢ w < w`, then `wλ - αᵢ` is not a weight. -/
theorem IsIntegrable.weightSpace_weightAction_sub_root_eq_bot {w : D.weylGroup} {i : ι}
    (h : D.weylCoxeterSystem.IsLeftDescent w i) :
    weightSpace D q M (D.weightAction w lam - D.root i) = ⊥ := by
  by_contra hne
  rw [sub_eq_add_neg] at hne
  have h1 := hM.neg_weightAction_inv_mem_closure hgen hwt hne
  rw [map_neg, neg_neg, D.weightAction_root_mem_closure_iff,
    D.weylCoxeterSystem.isRightDescent_inv_iff] at h1
  exact h1 h

/-- If all weights of `M` lie in `λ - Q⁺` and `sᵢ w > w`, then `Eᵢ` kills `M_(wλ)`. -/
theorem IsIntegrable.e_smul_eq_zero_of_not_isLeftDescent {w : D.weylGroup} {i : ι}
    (h : ¬D.weylCoxeterSystem.IsLeftDescent w i) {x : M}
    (hx : x ∈ weightSpace D q M (D.weightAction w lam)) : e D q i • x = 0 := by
  simpa [hM.weightSpace_weightAction_add_root_eq_bot hgen hwt h] using e_smul_mem_weightSpace hx i

/-- If all weights of `M` lie in `λ - Q⁺` and `sᵢ w < w`, then `Fᵢ` kills `M_(wλ)`. -/
theorem IsIntegrable.f_smul_eq_zero_of_isLeftDescent {w : D.weylGroup} {i : ι}
    (h : D.weylCoxeterSystem.IsLeftDescent w i) {x : M}
    (hx : x ∈ weightSpace D q M (D.weightAction w lam)) : f D q i • x = 0 := by
  simpa [hM.weightSpace_weightAction_sub_root_eq_bot hgen hwt h] using f_smul_mem_weightSpace hx i

/-- If `λ` is a weight, all weights of `M` lie in `λ - Q⁺` and `sᵢ w > w`, then
`⟨wλ, hᵢ⟩ ≥ 0`. -/
theorem IsIntegrable.pairing_weightAction_nonneg (h0 : weightSpace D q M lam ≠ ⊥)
    {w : D.weylGroup} {i : ι} (h : ¬D.weylCoxeterSystem.IsLeftDescent w i) :
    0 ≤ D.pairing (D.weightAction w lam) (D.coroot i) := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((hM.weightSpace_weightAction_ne_bot_iff hgen w).mpr h0)
  exact not_lt.mp fun hp => hx0 (eq_zero_of_e_smul_eq_zero_of_pairing_neg i (hgen i) hx
    (hM.e_smul_eq_zero_of_not_isLeftDescent hgen hwt h hx) (hM.exists_pow_f_smul_eq_zero i x) hp)

include hu

/-- Along a reduced word `i ω`, let `w` be the product of `ω` and `y` the extremal vector for `ω`.
Then `y` has weight `wλ`, and `y ≠ 0` if `u ≠ 0`. -/
private theorem IsIntegrable.extremalMonomial_aux {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) :
    extremalMonomial D q lam ω • u ∈
        weightSpace D q M (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) ∧
      (u ≠ 0 → extremalMonomial D q lam ω • u ≠ 0) := by
  induction ω with
  | nil => simpa using hu
  | cons i ω ih =>
    have hω' : D.weylCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
    obtain ⟨hy, hy0⟩ := ih hω'
    have hd := not_isLeftDescent_wordProd_of_isReduced_cons hω
    have he := hM.e_smul_eq_zero_of_not_isLeftDescent hgen hwt hd hy
    rw [extremalMonomial_cons, mul_smul, CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      D.weightAction_weylCoxeterSystem_simple]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    have hp := hM.pairing_weightAction_nonneg hgen hwt
      ((Submodule.ne_bot_iff _).mpr ⟨u, hu, hu0⟩) hd
    refine ⟨?_, fun _ => ?_⟩
    · rw [D.reflection_apply, ← Int.toNat_of_nonneg hp, natCast_zsmul, Int.toNat_natCast]
      exact quantumDividedPower_f_smul_mem_weightSpace hy i _ _
    · rw [quantumDividedPower_def, smul_assoc]
      exact smul_ne_zero (inv_ne_zero (quantumFactorial_ne_zero (hgen i) _))
        (f_pow_smul_ne_zero i (hgen i) hy he (hy0 hu0) (Int.toNat_of_nonneg hp).le)

/-- The extremal vector for a reduced word with product `w` has weight `wλ`. -/
theorem IsIntegrable.extremalMonomial_smul_mem_weightSpace {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) :
    extremalMonomial D q lam ω • u ∈
      weightSpace D q M (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) :=
  (hM.extremalMonomial_aux hgen hwt hu hω).1

/-- The extremal vector for a reduced word is nonzero if `u ≠ 0`. -/
theorem IsIntegrable.extremalMonomial_smul_ne_zero {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) (hu0 : u ≠ 0) : extremalMonomial D q lam ω • u ≠ 0 :=
  (hM.extremalMonomial_aux hgen hwt hu hω).2 hu0

/-- `Eᵢ` kills the extremal vector for `w` if `sᵢ w > w`. -/
theorem IsIntegrable.e_smul_extremalMonomial_smul_eq_zero {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {i : ι}
    (hi : ¬D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    e D q i • extremalMonomial D q lam ω • u = 0 :=
  hM.e_smul_eq_zero_of_not_isLeftDescent hgen hwt hi
    (hM.extremalMonomial_smul_mem_weightSpace hgen hwt hu hω)

/-- `Fᵢ` kills the extremal vector for `w` if `sᵢ w < w`. -/
theorem IsIntegrable.f_smul_extremalMonomial_smul_eq_zero {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {i : ι}
    (hi : D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    f D q i • extremalMonomial D q lam ω • u = 0 :=
  hM.f_smul_eq_zero_of_isLeftDescent hgen hwt hi
    (hM.extremalMonomial_smul_mem_weightSpace hgen hwt hu hω)

omit hu in
/-- **The weight space of weight `wλ` is spanned by the extremal vector** for every reduced word
with product `w`, if `M_λ` is spanned by `u`. In particular the extremal vectors for two reduced
words of `w` are proportional. -/
theorem IsIntegrable.weightSpace_weightAction_eq_span (hspan : weightSpace D q M lam = K ∙ u)
    {ω : List ι} (hω : D.weylCoxeterSystem.IsReduced ω) :
    weightSpace D q M (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) =
      K ∙ (extremalMonomial D q lam ω • u) := by
  have hu : u ∈ weightSpace D q M lam := hspan ▸ Submodule.mem_span_singleton_self u
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2
    (hM.extremalMonomial_smul_mem_weightSpace hgen hwt hu hω))
  rcases eq_or_ne u 0 with rfl | hu0
  · refine (le_of_eq ?_).trans bot_le
    by_contra h
    rw [← ne_eq, hM.weightSpace_weightAction_ne_bot_iff hgen, hspan] at h
    exact h (Submodule.span_zero_singleton K)
  induction ω with
  | nil => simp [hspan]
  | cons i ω ih =>
    have hω' : D.weylCoxeterSystem.IsReduced ω := by simpa using hω.drop 1
    have hd := not_isLeftDescent_wordProd_of_isReduced_cons hω
    intro y hy
    rw [CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      D.weightAction_weylCoxeterSystem_simple] at hy
    obtain ⟨x, hx, rfl⟩ := hM.exists_quantumDividedPower_f_smul_eq i (hgen i)
      (hM.pairing_weightAction_nonneg hgen hwt ((Submodule.ne_bot_iff _).mpr ⟨u, hu, hu0⟩) hd) hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (ih hω' hx)
    rw [extremalMonomial_cons, mul_smul, smul_comm _ c]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

end Extremal

end TauCeti.QuantizedEnvelopingAlgebra
