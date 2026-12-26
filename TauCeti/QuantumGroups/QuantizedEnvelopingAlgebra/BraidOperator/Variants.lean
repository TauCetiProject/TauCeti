/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.BraidOperator.Saito
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Bar
public import TauCeti.GroupTheory.Coxeter.Artin

/-!
# Lusztig's other braid operators

The braid operators in the literature differ from the automorphisms `Tᵢ` (`braidOperator`) by the
conjugation `Ad(Kᵢ)`, by the sign automorphism `Eⱼ, Fⱼ ↦ (-1)^(aᵢⱼ) Eⱼ, (-1)^(aᵢⱼ) Fⱼ`, or by
inversion. This file shows that each such family satisfies the braid relations if and only if the
`Tᵢ` do.

The first two are cases of one construction. For units `cᵢ`, let `Rᵢ` be the rescaling
`Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ`, `Fⱼ ↦ cᵢ^(-aᵢⱼ) Fⱼ`; so `cᵢ = qᵢ` gives `Ad(Kᵢ)` and `cᵢ = -1` gives the signs.
Let `R` be the rescaling `Eⱼ ↦ cⱼ Eⱼ`, `Fⱼ ↦ cⱼ⁻¹ Fⱼ`. If an automorphism `S` maps every weight
space `U_β` into `U_(sᵢβ)`, then

`S Rᵢ = R⁻¹ S R`, `Rᵢ S = R S R⁻¹`.

The automorphism `R` does not depend on `i`, so it conjugates all the operators of a family at
once, and a relation between words holds for one family if and only if it holds for the other. There
is no condition on the units `cᵢ`.

The bar involution leads to the same operators: `bar Tᵢ bar = Sᵢ Ad(Kᵢ) Tᵢ⁻¹`, with `Sᵢ` the sign
automorphism. The braid relations themselves are not proved here.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.mul_rescale_eq_conj`,
  `TauCeti.QuantizedEnvelopingAlgebra.rescale_mul_eq_conj`: the two displayed identities.
* `TauCeti.QuantizedEnvelopingAlgebra.isLiftable_mul_rescale_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isLiftable_rescale_mul_iff`: the braid relations for the
  rescaled operators.
* `TauCeti.QuantizedEnvelopingAlgebra.isLiftable_braidOperator_mul_rescale_iff`,
  `TauCeti.QuantizedEnvelopingAlgebra.isLiftable_braidOperator_symm_iff`: the case of the `Tᵢ`, and
  the braid relations for the `Tᵢ⁻¹`.
* `TauCeti.QuantizedEnvelopingAlgebra.lusztigBar_braidOperator_lusztigBar`:
  `bar Tᵢ bar = Sᵢ Ad(Kᵢ) Tᵢ⁻¹`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraBar_saitoBraidOperator_kashiwaraBar`: the same for
  Saito's braid automorphisms and Kashiwara's bar involution.
* `isLiftable_rescale_mul_conjK_mul_braidOperator_symm_iff`, in the same namespace: the braid
  relations for the operators `Sᵢ Ad(Kᵢ) Tᵢ⁻¹`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §37.1.3 and Chapter 39.
-/

public section

open Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q

/-! ### Rescalings and reflections of the weights -/

omit [DecidableEq ι] in
private theorem rescaleChar_zpow_cartan (u : Kˣ) (i : ι) (β : ι →₀ ℤ) :
    GradedAlgebra.rescaleChar (fun j ↦ u ^ D.cartan i j) β =
      (u : K) ^ Finsupp.linearCombination ℤ (D.cartan i) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [AddChar.map_add_eq_mul, ha, hb, map_add, zpow_add₀ u.ne_zero]
  | single j n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single, AddChar.map_zsmul_eq_zpow,
      GradedAlgebra.rescaleChar_single, map_smul, Finsupp.linearCombination_single, one_smul,
      smul_eq_mul, mul_comm, zpow_mul, Units.val_zpow_eq_zpow_val]

omit [DecidableEq ι] in
private theorem rescaleChar_rootLatticeReflection (c : ι → Kˣ) (i : ι) (β : ι →₀ ℤ) :
    GradedAlgebra.rescaleChar c (D.rootLatticeReflection i β) =
      GradedAlgebra.rescaleChar c β *
        (c i : K) ^ (-Finsupp.linearCombination ℤ (D.cartan i) β) := by
  rw [D.rootLatticeReflection_apply, sub_eq_add_neg, ← neg_smul, AddChar.map_add_eq_mul,
    AddChar.map_zsmul_eq_zpow, GradedAlgebra.rescaleChar_single]

private theorem rescale_eq_smul (c : ι → Kˣ) {β : ι →₀ ℤ} {x : U} (hx : x ∈ gradedPiece D q β) :
    rescale D q c x = GradedAlgebra.rescaleChar c β • x := by
  rw [← gradedAlgebraRescale_apply, GradedAlgebra.rescale_of_mem _ _ hx]

/-- Two automorphisms which agree on every weight space are equal. -/
private theorem algEquiv_ext_of_gradedPiece {S T : U ≃ₐ[K] U}
    (h : ∀ β, ∀ x ∈ gradedPiece D q β, S x = T x) : S = T :=
  AlgEquiv.coe_toAlgHom_injective <| hom_ext (fun i ↦ h _ _ (e_mem_gradedPiece i))
    (fun i ↦ h _ _ (f_mem_gradedPiece i)) fun y ↦ h _ _ (k_mem_gradedPiece y)

section Reflection

variable {i : ι} {S : QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q}
  (hS : ∀ β, ∀ x ∈ gradedPiece D q β, S x ∈ gradedPiece D q (D.rootLatticeReflection i β))
include hS

/-- Let `S` be an automorphism of `U` with `S(U_β) ⊆ U_(sᵢβ)` for every `β`, and let `cⱼ` be units.
Then `S` composed with the rescaling `Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ` is `R⁻¹ S R`, for the rescaling `R` with
`Eⱼ ↦ cⱼ Eⱼ`. -/
theorem mul_rescale_eq_conj (c : ι → Kˣ) :
    S * rescale D q (fun j ↦ c i ^ D.cartan i j) = (rescale D q c)⁻¹ * S * rescale D q c := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  refine algEquiv_ext_of_gradedPiece fun β x hx ↦ ?_
  simp only [AlgEquiv.mul_apply, rescale_eq_smul _ hx, map_smul, rescale_eq_smul c (hS β x hx),
    smul_smul, rescaleChar_zpow_cartan, rescaleChar_rootLatticeReflection]
  rw [mul_left_comm, ← zpow_add₀ (c i).ne_zero, add_neg_cancel, zpow_zero, mul_one]

/-- Let `S` be an automorphism of `U` with `S(U_β) ⊆ U_(sᵢβ)` for every `β`, and let `cⱼ` be units.
Then the rescaling `Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ` composed with `S` is `R S R⁻¹`, for the rescaling `R` with
`Eⱼ ↦ cⱼ Eⱼ`. -/
theorem rescale_mul_eq_conj (c : ι → Kˣ) :
    rescale D q (fun j ↦ c i ^ D.cartan i j) * S = rescale D q c * S * (rescale D q c)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  refine algEquiv_ext_of_gradedPiece fun β x hx ↦ ?_
  simp only [AlgEquiv.mul_apply, rescale_eq_smul _ hx, map_smul, rescale_eq_smul _ (hS β x hx),
    smul_smul, rescaleChar_zpow_cartan (c i), D.linearCombination_cartan_rootLatticeReflection]
  rw [rescaleChar_rootLatticeReflection]

end Reflection

/-! ### Words in rescaled operators -/

section Words

variable {S : ι → QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q}
  (hS : ∀ i β, ∀ x ∈ gradedPiece D q β, S i x ∈ gradedPiece D q (D.rootLatticeReflection i β))
include hS

/-- Let `Sᵢ` be automorphisms of `U` with `Sᵢ(U_β) ⊆ U_(sᵢβ)`, and let `Rᵢ` be the rescaling
`Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ` for units `cᵢ`. Two words in the `Sᵢ Rᵢ` agree if and only if the same words in
the `Sᵢ` agree. -/
theorem prod_map_mul_rescale_eq_iff (c : ι → Kˣ) (ω ω' : List ι) :
    (ω.map fun i ↦ S i * rescale D q (fun j ↦ c i ^ D.cartan i j)).prod =
        (ω'.map fun i ↦ S i * rescale D q (fun j ↦ c i ^ D.cartan i j)).prod ↔
      (ω.map S).prod = (ω'.map S).prod := by
  have h (ω : List ι) : (ω.map fun i ↦ S i * rescale D q (fun j ↦ c i ^ D.cartan i j)).prod =
      MulAut.conj (rescale D q c)⁻¹ (ω.map S).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod <| List.map_congr_left fun i _ ↦ by
      rw [mul_rescale_eq_conj (hS i), Function.comp_apply, MulAut.conj_apply, inv_inv]
  rw [h, h, EmbeddingLike.apply_eq_iff_eq]

/-- Let `Sᵢ` be automorphisms of `U` with `Sᵢ(U_β) ⊆ U_(sᵢβ)`, and let `Rᵢ` be the rescaling
`Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ` for units `cᵢ`. Two words in the `Rᵢ Sᵢ` agree if and only if the same words in
the `Sᵢ` agree. -/
theorem prod_map_rescale_mul_eq_iff (c : ι → Kˣ) (ω ω' : List ι) :
    (ω.map fun i ↦ rescale D q (fun j ↦ c i ^ D.cartan i j) * S i).prod =
        (ω'.map fun i ↦ rescale D q (fun j ↦ c i ^ D.cartan i j) * S i).prod ↔
      (ω.map S).prod = (ω'.map S).prod := by
  have h (ω : List ι) : (ω.map fun i ↦ rescale D q (fun j ↦ c i ^ D.cartan i j) * S i).prod =
      MulAut.conj (rescale D q c) (ω.map S).prod := by
    rw [map_list_prod, List.map_map]
    exact congrArg List.prod <| List.map_congr_left fun i _ ↦ by
      rw [rescale_mul_eq_conj (hS i), Function.comp_apply, MulAut.conj_apply]
  rw [h, h, EmbeddingLike.apply_eq_iff_eq]

/-- Let `Sᵢ` be automorphisms of `U` with `Sᵢ(U_β) ⊆ U_(sᵢβ)`, and let `Rᵢ` be the rescaling
`Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ` for units `cᵢ`. The `Sᵢ Rᵢ` satisfy the braid relations of a Coxeter matrix if
and only if the `Sᵢ` do. -/
theorem isLiftable_mul_rescale_iff (M : CoxeterMatrix ι) (c : ι → Kˣ) :
    ArtinGroup.IsLiftable M (fun i ↦ S i * rescale D q (fun j ↦ c i ^ D.cartan i j)) ↔
      ArtinGroup.IsLiftable M S := by
  simp only [ArtinGroup.isLiftable_iff, prod_map_mul_rescale_eq_iff hS]

/-- Let `Sᵢ` be automorphisms of `U` with `Sᵢ(U_β) ⊆ U_(sᵢβ)`, and let `Rᵢ` be the rescaling
`Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ` for units `cᵢ`. The `Rᵢ Sᵢ` satisfy the braid relations of a Coxeter matrix if
and only if the `Sᵢ` do. -/
theorem isLiftable_rescale_mul_iff (M : CoxeterMatrix ι) (c : ι → Kˣ) :
    ArtinGroup.IsLiftable M (fun i ↦ rescale D q (fun j ↦ c i ^ D.cartan i j) * S i) ↔
      ArtinGroup.IsLiftable M S := by
  simp only [ArtinGroup.isLiftable_iff, prod_map_rescale_mul_eq_iff hS]

end Words

/-! ### The braid operators and their inverses -/

variable (hgen : ∀ i, IsGenericQuantumParameter (q ^ D.symmetrizer i))

/-- For every `qᵢ` generic and units `cᵢ`, the operators `Tᵢ Rᵢ`, with `Rᵢ` the rescaling
`Eⱼ ↦ cᵢ^(aᵢⱼ) Eⱼ`, satisfy the braid relations of a Coxeter matrix if and only if the `Tᵢ` do. -/
theorem isLiftable_braidOperator_mul_rescale_iff (M : CoxeterMatrix ι) (c : ι → Kˣ) :
    ArtinGroup.IsLiftable M
        (fun i ↦ braidOperator hgen i * rescale D q (fun j ↦ c i ^ D.cartan i j)) ↔
      ArtinGroup.IsLiftable M (braidOperator hgen) :=
  isLiftable_mul_rescale_iff (fun i _ _ hx ↦ braidOperator_mem_gradedPiece hgen i hx) M c

/-- For every `qᵢ` generic, two words in the `Tᵢ⁻¹` agree if and only if the same words in the `Tᵢ`
agree. -/
theorem prod_map_braidOperator_symm_eq_iff (ω ω' : List ι) :
    (ω.map fun i ↦ (braidOperator hgen i).symm).prod =
        (ω'.map fun i ↦ (braidOperator hgen i).symm).prod ↔
      (ω.map (braidOperator hgen)).prod = (ω'.map (braidOperator hgen)).prod := by
  have h (ω : List ι) (x : U) : (ω.map fun i ↦ (braidOperator hgen i).symm).prod x =
      reverse D q ((ω.map (braidOperator hgen)).prod (reverse D q x)) := by
    induction ω generalizing x with
    | nil => simp
    | cons i ω ih =>
      simp only [List.map_cons, List.prod_cons, AlgEquiv.mul_apply, ih, braidOperator_symm_apply,
        reverse_reverse]
  refine ⟨fun H ↦ AlgEquiv.ext fun x ↦ ?_, fun H ↦ AlgEquiv.ext fun x ↦ by rw [h, h, H]⟩
  have hx := congrArg (reverse D q) (DFunLike.congr_fun H (reverse D q x))
  simpa only [h, reverse_reverse] using hx

/-- For every `qᵢ` generic, the `Tᵢ⁻¹` satisfy the braid relations of a Coxeter matrix if and only
if the `Tᵢ` do. -/
theorem isLiftable_braidOperator_symm_iff (M : CoxeterMatrix ι) :
    ArtinGroup.IsLiftable M (fun i ↦ (braidOperator hgen i).symm) ↔
      ArtinGroup.IsLiftable M (braidOperator hgen) := by
  simp only [ArtinGroup.isLiftable_iff, prod_map_braidOperator_symm_eq_iff]

/-! ### Conjugation by the bar involution -/

/-- `Ad(Kᵢ)` followed by the signs `Eⱼ ↦ (-1)^(aᵢⱼ) Eⱼ` is the rescaling `Eⱼ ↦ (-qᵢ)^(aᵢⱼ) Eⱼ`. -/
theorem rescale_mul_conjK_simpleTorus (hq : q ≠ 0) (i : ι) :
    rescale D q (fun j ↦ (-1) ^ D.cartan i j) * conjK D q (D.simpleTorus i) =
      rescale D q (fun j ↦ (-Units.mk0 q hq ^ D.symmetrizer i) ^ D.cartan i j) := by
  have hz (n : ℤ) : (-q ^ D.symmetrizer i) ^ n = (-1) ^ n * (q ^ D.symmetrizer i) ^ n := by
    rw [← mul_zpow, neg_one_mul]
  refine AlgEquiv.coe_toAlgHom_injective (hom_ext (fun j ↦ ?_) (fun j ↦ ?_) fun y ↦ ?_)
  · simp [AlgEquiv.mul_apply, k_mul_e_mul_k_neg, zpow_pairing_simpleTorus, smul_smul, hz, mul_comm]
  · simp [AlgEquiv.mul_apply, k_mul_f_mul_k_neg, zpow_pairing_simpleTorus, smul_smul, hz, mul_comm]
  · simp [AlgEquiv.mul_apply]

/-- For every `qᵢ` generic, the operators `Sᵢ Ad(Kᵢ) Tᵢ⁻¹`, with `Sᵢ` the sign automorphism
`Eⱼ ↦ (-1)^(aᵢⱼ) Eⱼ`, satisfy the braid relations of a Coxeter matrix if and only if the `Tᵢ` do. -/
theorem isLiftable_rescale_mul_conjK_mul_braidOperator_symm_iff (M : CoxeterMatrix ι) :
    ArtinGroup.IsLiftable M (fun i ↦ rescale D q (fun j ↦ (-1) ^ D.cartan i j) *
        conjK D q (D.simpleTorus i) * (braidOperator hgen i).symm) ↔
      ArtinGroup.IsLiftable M (braidOperator hgen) := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simp [ArtinGroup.isLiftable_iff]
  have hq : q ≠ 0 := fun h ↦ (hgen i₀).ne_zero <| by rw [h, zero_pow (D.symmetrizer_pos i₀).ne']
  simp only [rescale_mul_conjK_simpleTorus hq]
  rw [isLiftable_rescale_mul_iff (fun i _ _ hx ↦ braidOperator_symm_mem_gradedPiece hgen i hx) M
    fun i ↦ -Units.mk0 q hq ^ D.symmetrizer i, isLiftable_braidOperator_symm_iff]

section Bar

variable {σ : K →+* K} (hq : q ≠ 0) (hσ : σ q = q⁻¹) (hσ₂ : Function.Involutive σ)

include hq in
/-- `Sᵢ Ad(Kᵢ) Tᵢ⁻¹` is `(-qᵢ)^(-⟨β, hᵢ⟩) Tᵢ⁻¹` on `U_β`. -/
private theorem rescale_conjK_braidOperator_symm (i : ι) {β : ι →₀ ℤ} {x : U}
    (hx : x ∈ gradedPiece D q β) :
    rescale D q (fun j ↦ (-1) ^ D.cartan i j)
        (conjK D q (D.simpleTorus i) ((braidOperator hgen i).symm x)) =
      (-q ^ D.symmetrizer i) ^ (-Finsupp.linearCombination ℤ (D.cartan i) β) •
        (braidOperator hgen i).symm x := by
  rw [← AlgEquiv.mul_apply, rescale_mul_conjK_simpleTorus hq,
    rescale_eq_smul _ (braidOperator_symm_mem_gradedPiece hgen i hx), rescaleChar_zpow_cartan,
    D.linearCombination_cartan_rootLatticeReflection]
  simp

private theorem lusztigBar_braidOperator_e_of_ne {i j : ι} (hij : i ≠ j) :
    lusztigBar D hq hσ hσ₂ (braidOperator hgen i (e D q j)) =
      rescale D q (fun j ↦ (-1) ^ D.cartan i j)
        (conjK D q (D.simpleTorus i) ((braidOperator hgen i).symm (e D q j))) := by
  have hqi : q ^ D.symmetrizer i ≠ 0 := pow_ne_zero _ hq
  rw [rescale_conjK_braidOperator_symm hgen hq i (e_mem_gradedPiece j),
    braidOperator_symm_e_of_ne hgen hij, braidOperator_e_of_ne hgen hij, adStringE_def,
    qCommString_def, map_sum, smul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun r hr ↦ ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hr))
  have ha : D.cartan i j = -((r + m : ℕ) : ℤ) := by
    rw [← hm, D.natCast_toNat_neg_cartan hij, neg_neg]
  have h₁ : r + m + 1 - 1 - r = m := by lia
  have h₂ : r + m - m = r := by lia
  have h₃ : ((m : ℤ) * (D.cartan i j + (r + m : ℕ) - 1)) = -m := by rw [ha]; ring
  rw [hm, h₁, h₂, h₃, Nat.add_sub_cancel_left, lusztigBar_smul,
    map_mul (lusztigBar D hq hσ hσ₂), map_mul (lusztigBar D hq hσ hσ₂),
    lusztigBar_quantumDividedPower_e, lusztigBar_quantumDividedPower_e, lusztigBar_e, smul_smul]
  congr 1
  have hs : (-1 : K) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; simp
  have hr' := mul_inv_cancel₀ (pow_ne_zero r hqi)
  rw [Finsupp.linearCombination_single, one_smul, ha, neg_neg, zpow_natCast, pow_add,
    neg_pow (q ^ D.symmetrizer i) r, neg_pow (q ^ D.symmetrizer i) m]
  simp only [map_mul, map_pow, map_neg, map_one, map_inv₀, hσ, inv_pow, inv_inv, zpow_neg,
    zpow_natCast]
  linear_combination
    (-(-1) ^ m * (q ^ D.symmetrizer i) ^ m) *
      (((q ^ D.symmetrizer i) ^ r * ((q ^ D.symmetrizer i) ^ r)⁻¹) * hs + hr')

private theorem lusztigBar_braidOperator_f_of_ne {i j : ι} (hij : i ≠ j) :
    lusztigBar D hq hσ hσ₂ (braidOperator hgen i (f D q j)) =
      rescale D q (fun j ↦ (-1) ^ D.cartan i j)
        (conjK D q (D.simpleTorus i) ((braidOperator hgen i).symm (f D q j))) := by
  have hn := D.natCast_toNat_neg_cartan hij
  rw [rescale_conjK_braidOperator_symm hgen hq i (f_mem_gradedPiece j),
    braidOperator_symm_f_of_ne hgen hij, braidOperator_f_of_ne hgen hij, adStringF_def,
    qCommString_def, lusztigBar_smul, map_sum, smul_sum, smul_sum]
  refine sum_congr rfl fun r _ ↦ ?_
  have h₃ : ((r : ℤ) * (D.cartan i j + (-D.cartan i j).toNat - 1)) = -r := by rw [hn]; ring
  rw [h₃, lusztigBar_smul, map_mul (lusztigBar D hq hσ hσ₂), map_mul (lusztigBar D hq hσ hσ₂),
    lusztigBar_quantumDividedPower_f, lusztigBar_quantumDividedPower_f, lusztigBar_f, smul_smul,
    smul_smul]
  congr 1
  have hz : (-q ^ D.symmetrizer i) ^ D.cartan i j =
      ((-q ^ D.symmetrizer i) ^ (-D.cartan i j).toNat)⁻¹ := by
    rw [← zpow_natCast _ (-D.cartan i j).toNat, ← zpow_neg, hn, neg_neg]
  rw [map_neg, Finsupp.linearCombination_single, one_smul, neg_neg, hz]
  simp only [map_mul, map_pow, map_neg, map_one, map_inv₀, hσ, inv_pow, inv_inv, zpow_neg,
    zpow_natCast, ← inv_neg]

/-- **Lusztig's braid operators and the bar involution**: `bar Tᵢ bar = Sᵢ Ad(Kᵢ) Tᵢ⁻¹`, for every
`qᵢ` generic. Here `Sᵢ` is the sign automorphism `Eⱼ ↦ (-1)^(aᵢⱼ) Eⱼ`, `Fⱼ ↦ (-1)^(aᵢⱼ) Fⱼ`,
`Ad(Kᵢ)` is the conjugation `x ↦ Kᵢ x Kᵢ⁻¹`, and the bar is semilinear for an involution `σ` of `K`
with `σ(q) = q⁻¹`. -/
theorem lusztigBar_braidOperator_lusztigBar (i : ι) (x : U) :
    lusztigBar D hq hσ hσ₂ (braidOperator hgen i (lusztigBar D hq hσ hσ₂ x)) =
      rescale D q (fun j ↦ (-1) ^ D.cartan i j)
        (conjK D q (D.simpleTorus i) ((braidOperator hgen i).symm x)) := by
  induction x using QuantizedEnvelopingAlgebra.induction with
  | algebraMap' c => simp only [lusztigBar_algebraMap, AlgEquiv.commutes, hσ₂ c]
  | e j =>
    rw [lusztigBar_e]
    rcases eq_or_ne i j with rfl | hij
    · simp [simpleK_def, simpleKInv_def]
    · exact lusztigBar_braidOperator_e_of_ne hgen hq hσ hσ₂ hij
  | f j =>
    rw [lusztigBar_f]
    rcases eq_or_ne i j with rfl | hij
    · simp [simpleK_def, simpleKInv_def, mul_assoc]
    · exact lusztigBar_braidOperator_f_of_ne hgen hq hσ hσ₂ hij
  | k y => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul a b ha hb => simp only [map_mul, ha, hb]

/-- **Saito's braid automorphisms and Kashiwara's bar involution**:
`bar Tᵢ^S bar = Sᵢ Ad(Kᵢ) (Tᵢ^S)⁻¹`, for every `qᵢ` generic. Here `Sᵢ` is the sign automorphism
`eⱼ ↦ (-1)^(aᵢⱼ) eⱼ`, `fⱼ ↦ (-1)^(aᵢⱼ) fⱼ`, `Ad(Kᵢ)` is the conjugation `x ↦ Kᵢ x Kᵢ⁻¹`, and the bar
is semilinear for an involution `σ` of `K` with `σ(q) = q⁻¹`. -/
theorem kashiwaraBar_saitoBraidOperator_kashiwaraBar (i : ι) (x : U) :
    kashiwaraBar D hq hσ hσ₂ (saitoBraidOperator hgen i (kashiwaraBar D hq hσ hσ₂ x)) =
      rescale D q (fun j ↦ (-1) ^ D.cartan i j)
        (conjK D q (D.simpleTorus i) ((saitoBraidOperator hgen i).symm x)) := by
  have hΦ : kashiwaraEquiv D q * (rescale D q (fun j ↦ (-1) ^ D.cartan i j) *
        conjK D q (D.simpleTorus i)) =
      rescale D q (fun j ↦ (-1) ^ D.cartan i j) * conjK D q (D.simpleTorus i) *
        kashiwaraEquiv D q := by
    rw [rescale_mul_conjK_simpleTorus hq]
    refine AlgEquiv.coe_toAlgHom_injective (hom_ext (fun j ↦ ?_) (fun j ↦ ?_) fun y ↦ ?_)
    · simp [AlgEquiv.mul_apply, normalizedE_def, simpleKInv_def]
    · simp [AlgEquiv.mul_apply, normalizedF_def, simpleK_def]
    · simp [AlgEquiv.mul_apply]
  obtain ⟨x, rfl⟩ := (kashiwaraEquiv D q).surjective x
  rw [kashiwaraBar_kashiwaraEquiv, saitoBraidOperator_kashiwaraEquiv, kashiwaraBar_kashiwaraEquiv,
    lusztigBar_braidOperator_lusztigBar, saitoBraidOperator_symm_kashiwaraEquiv]
  simpa only [AlgEquiv.mul_apply] using DFunLike.congr_fun hΦ ((braidOperator hgen i).symm x)

end Bar

end TauCeti.QuantizedEnvelopingAlgebra
