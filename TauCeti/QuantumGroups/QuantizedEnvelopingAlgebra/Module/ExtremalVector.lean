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
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.exists_quantumDividedPower_f_smul_eq`: if
  `p = ⟨μ, hᵢ⟩ ≥ 0`, then `Fᵢ^(p)` maps `M_μ` onto the weight space of weight `sᵢ μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.extremalMonomial_smul_ne_zero`: the extremal
  vectors are nonzero if `u ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.e_smul_extremalMonomial_smul_eq_zero`,
  `TauCeti.QuantizedEnvelopingAlgebra.IsIntegrable.f_smul_extremalMonomial_smul_eq_zero`: they are
  killed by `Eᵢ` or by `Fᵢ`.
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

/-- If `M` is integrable and `qᵢ` is generic, then `M_λ ≠ 0` implies `M_(sᵢλ) ≠ 0`. -/
private theorem IsIntegrable.weightSpace_reflection_ne_bot (hM : IsIntegrable D q M) (i : ι)
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {lam : X}
    (h : weightSpace D q M lam ≠ ⊥) : weightSpace D q M (D.reflection i lam) ≠ ⊥ := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨us, hus, -⟩ := hM.existsUnique_isStringDecomposition_f i hgen hu
  -- one of the highest vectors `uₙ` in `u = ∑ Fᵢ^(n) uₙ` is nonzero; go down its string
  obtain ⟨n, hn⟩ : ∃ n, us n ≠ 0 := by
    by_contra! h0
    have h1 : us = 0 := Finsupp.ext (by simpa using h0)
    exact hu0 (by rw [hus.eq_sum, h1, Finsupp.sum_zero_index])
  have hle := hus.le_pairing hn
  have hp := D.pairing_add_nsmul_root_coroot_self lam i n
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (a : ℤ) = D.pairing lam (D.coroot i) + n :=
    ⟨(D.pairing lam (D.coroot i) + n).toNat, by omega⟩
  have hmem := f_pow_smul_mem_weightSpace (hus.mem_weightSpace n) i a
  have hwt : lam + n • D.root i - a • D.root i = D.reflection i lam := by
    rw [D.reflection_apply, ← natCast_zsmul (D.root i) a, ha, add_smul, natCast_zsmul]
    abel
  rw [hwt] at hmem
  exact fun hbot => f_pow_smul_ne_zero i hgen (hus.mem_weightSpace n) (hus.e_smul_eq_zero n) hn
    (by omega) ((Submodule.mem_bot K).mp (hbot ▸ hmem))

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

/-- If `p = ⟨μ, hᵢ⟩ ≥ 0`, then `Fᵢ^(p)` maps the weight space `M_μ` of an integrable module onto the
weight space of weight `sᵢ μ`. -/
theorem IsIntegrable.exists_quantumDividedPower_f_smul_eq (hM : IsIntegrable D q M) {i : ι}
    (hgen : IsGenericQuantumParameter (q ^ D.symmetrizer i)) {mu : X}
    (h : 0 ≤ D.pairing mu (D.coroot i)) {y : M}
    (hy : y ∈ weightSpace D q M (D.reflection i mu)) :
    ∃ x ∈ weightSpace D q M mu, quantumDividedPower (q ^ D.symmetrizer i) (f D q i)
      (D.pairing mu (D.coroot i)).toNat • x = y := by
  obtain ⟨us, hus, -⟩ := hM.existsUnique_isStringDecomposition_f i hgen hy
  obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le h
  have hwt (n : ℕ) : D.reflection i mu + n • D.root i = mu + ((n : ℤ) - p) • D.root i := by
    rw [D.reflection_apply, hp, sub_smul, natCast_zsmul, natCast_zsmul]
    abel
  -- Only the components of index at least `p` are nonzero.
  have hle (n : ℕ) (hn : us n ≠ 0) : p ≤ n := by
    have h1 := hus.le_pairing hn
    rw [hwt, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply,
      D.pairing_root_coroot_self, smul_eq_mul, hp] at h1
    omega
  rw [hp, Int.toNat_natCast]
  let c (n : ℕ) : K := (quantumFactorial (q ^ D.symmetrizer i) n)⁻¹ *
    quantumFactorial (q ^ D.symmetrizer i) p
  refine ⟨us.sum fun n u => c n • f D q i ^ (n - p) • u, sum_mem fun n hn => ?_, ?_⟩
  · have hn := hle n (Finsupp.mem_support_iff.1 hn)
    have h2 := f_pow_smul_mem_weightSpace (hus.mem_weightSpace n) i (n - p)
    rw [hwt, ← natCast_zsmul, Nat.cast_sub hn, add_sub_cancel_right] at h2
    exact Submodule.smul_mem _ _ h2
  · rw [hus.eq_sum, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun n hn => ?_
    have hn := hle n (Finsupp.mem_support_iff.1 hn)
    rw [quantumDividedPower_def, quantumDividedPower_def, smul_assoc, smul_assoc,
      smul_comm _ (c n), smul_smul, ← mul_smul, ← pow_add, Nat.add_sub_cancel' hn, mul_comm,
      mul_assoc, mul_inv_cancel₀ (quantumFactorial_ne_zero hgen p), mul_one]

section Extremal

variable (hM : IsIntegrable D q M) (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))
  {lam : X} (hwt : ∀ mu, weightSpace D q M mu ≠ ⊥ →
    lam - mu ∈ AddSubmonoid.closure (Set.range D.root)) {u : M} (hu : u ∈ weightSpace D q M lam)

include hM hgen hwt

/-- If all weights of `M` lie in `λ - Q⁺` and `sᵢ w > w`, then `wλ + αᵢ` is not a weight. -/
theorem IsIntegrable.weightSpace_weightAction_add_root_eq_bot {w : D.weylGroup} {i : ι}
    (h : ¬D.weylCoxeterSystem.IsLeftDescent w i) :
    weightSpace D q M (D.weightAction w lam + D.root i) = ⊥ := by
  by_contra hne
  rw [← ne_eq, ← hM.weightSpace_weightAction_ne_bot_iff hgen w⁻¹] at hne
  have h1 := hwt _ hne
  have h2 : lam - D.weightAction w⁻¹ (D.weightAction w lam + D.root i) =
      -D.weightAction w⁻¹ (D.root i) := by
    rw [map_add, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    abel
  rw [h2, D.neg_weightAction_root_mem_closure_iff, D.weylCoxeterSystem.isRightDescent_inv_iff] at h1
  exact h h1

/-- If all weights of `M` lie in `λ - Q⁺` and `sᵢ w < w`, then `wλ - αᵢ` is not a weight. -/
theorem IsIntegrable.weightSpace_weightAction_sub_root_eq_bot {w : D.weylGroup} {i : ι}
    (h : D.weylCoxeterSystem.IsLeftDescent w i) :
    weightSpace D q M (D.weightAction w lam - D.root i) = ⊥ := by
  by_contra hne
  rw [← ne_eq, ← hM.weightSpace_weightAction_ne_bot_iff hgen w⁻¹] at hne
  have h1 := hwt _ hne
  have h2 : lam - D.weightAction w⁻¹ (D.weightAction w lam - D.root i) =
      D.weightAction w⁻¹ (D.root i) := by
    rw [map_sub, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    abel
  rw [h2, D.weightAction_root_mem_closure_iff, D.weylCoxeterSystem.isRightDescent_inv_iff] at h1
  exact h1 h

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
    have hd : ¬D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i := by
      rw [D.weylCoxeterSystem.not_isLeftDescent_iff, ← CoxeterSystem.wordProd_cons, hω.eq,
        hω'.eq, List.length_cons]
    have he : e D q i • extremalMonomial D q lam ω • u = 0 := by
      have h := e_smul_mem_weightSpace hy i
      rwa [hM.weightSpace_weightAction_add_root_eq_bot hgen hwt hd, Submodule.mem_bot] at h
    rw [extremalMonomial_cons, mul_smul, CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      D.weightAction_weylCoxeterSystem_simple]
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    have hp : 0 ≤ D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i) :=
      not_lt.mp fun h => hy0 hu0 (eq_zero_of_e_smul_eq_zero_of_pairing_neg i (hgen i) hy he
        (hM.exists_pow_f_smul_eq_zero i _) h)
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
    e D q i • extremalMonomial D q lam ω • u = 0 := by
  have h := e_smul_mem_weightSpace (hM.extremalMonomial_smul_mem_weightSpace hgen hwt hu hω) i
  rwa [hM.weightSpace_weightAction_add_root_eq_bot hgen hwt hi, Submodule.mem_bot] at h

/-- `Fᵢ` kills the extremal vector for `w` if `sᵢ w < w`. -/
theorem IsIntegrable.f_smul_extremalMonomial_smul_eq_zero {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {i : ι}
    (hi : D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    f D q i • extremalMonomial D q lam ω • u = 0 := by
  have h := f_smul_mem_weightSpace (hM.extremalMonomial_smul_mem_weightSpace hgen hwt hu hω) i
  rwa [hM.weightSpace_weightAction_sub_root_eq_bot hgen hwt hi, Submodule.mem_bot] at h

/-- `⟨wλ, hᵢ⟩ ≥ 0` if `sᵢ w > w` and `M_λ` contains a vector `u ≠ 0`. -/
theorem IsIntegrable.pairing_weightAction_nonneg (hu0 : u ≠ 0) {ω : List ι}
    (hω : D.weylCoxeterSystem.IsReduced ω) {i : ι}
    (hi : ¬D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i) :
    0 ≤ D.pairing (D.weightAction (D.weylCoxeterSystem.wordProd ω) lam) (D.coroot i) :=
  not_lt.mp fun h => hM.extremalMonomial_smul_ne_zero hgen hwt hu hω hu0
    (eq_zero_of_e_smul_eq_zero_of_pairing_neg i (hgen i)
      (hM.extremalMonomial_smul_mem_weightSpace hgen hwt hu hω)
      (hM.e_smul_extremalMonomial_smul_eq_zero hgen hwt hu hω hi)
      (hM.exists_pow_f_smul_eq_zero i _) h)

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
    have hd : ¬D.weylCoxeterSystem.IsLeftDescent (D.weylCoxeterSystem.wordProd ω) i := by
      rw [D.weylCoxeterSystem.not_isLeftDescent_iff, ← CoxeterSystem.wordProd_cons, hω.eq,
        hω'.eq, List.length_cons]
    intro y hy
    rw [CoxeterSystem.wordProd_cons, map_mul, mul_apply_eq_comp,
      D.weightAction_weylCoxeterSystem_simple] at hy
    obtain ⟨x, hx, rfl⟩ := hM.exists_quantumDividedPower_f_smul_eq (hgen i)
      (hM.pairing_weightAction_nonneg hgen hwt hu hu0 hω' hd) hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (ih hω' hx)
    rw [extremalMonomial_cons, mul_smul, smul_comm _ c]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _)

end Extremal

end TauCeti.QuantizedEnvelopingAlgebra
