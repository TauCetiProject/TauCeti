/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Verma

import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Dominant
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.BraidOperator
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Integrable
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.LowDegree

/-!
# The multiplicities of Verma modules and simple reflections

For a Cartan datum `D` and a parameter `q`, let `P ξ = dim M(0)_(-ξ)` for `ξ ∈ X`. For generic `q`
this is the dimension of the component of degree `ξ` of Lusztig's algebra `f` when `ξ ∈ Q⁺`, and `0`
otherwise. For `q ≠ 0`, `dim M(λ)_μ = P (λ - μ)` for every `λ`. The quantum analogue of the product
formula for Kostant's partition function would show that `P ξ - P (ξ - αᵢ)` is invariant under the
simple reflection `sᵢ`. We prove this without a product formula, for generic `q` and every
symmetrizable datum with finitely many simple roots.

Choose a dominant `λ` with `⟨λ, hᵢ⟩ = 0` and with `⟨λ, hⱼ⟩` large for `j ≠ i`. Then
`dim V(λ)_(λ - ξ) = P ξ - P (ξ - αᵢ)`, since in this degree the only relation of `V(λ)` is
`Fᵢ u_λ = 0`. The weight multiplicities of the integrable module `V(λ)` are invariant under `sᵢ`,
by Lusztig's operator `Tᵢ`, and `sᵢ λ = λ`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.vermaMultiplicity D q ξ`: the function `P`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.vermaMultiplicity_linearCombination`: `P γ = dim f_γ` for
  `γ ∈ Q⁺` and generic `q`.
* `TauCeti.QuantizedEnvelopingAlgebra.VermaModule.finrank_weightSpace_eq_vermaMultiplicity`:
  `dim M(λ)_μ = P (λ - μ)` for `q ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.vermaMultiplicity_reflection_add`: for generic `q` and
  finitely many simple roots, `P ξ - P (ξ - αᵢ)` is invariant under `sᵢ`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapters 5 and 33.
* V. G. Kac, *Infinite-Dimensional Lie Algebras*, 3rd ed., Cambridge University Press, 1990,
  Chapter 10.
-/

public section

open _root_.Module

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "𝒢" => halfGradedPiece (cartanBraiding D q) (cartanBraiding_symm D q)

variable (D q) in
/-- The dimension of the weight space of weight `-ξ` of the Verma module `M(0)`, or `0` if
this space is infinite-dimensional. For `q ≠ 0`, `dim M(λ)_μ` is its value at `λ - μ`
(`VermaModule.finrank_weightSpace_eq_vermaMultiplicity`). -/
noncomputable def vermaMultiplicity (ξ : X) : ℕ :=
  finrank K (weightSpace D q (VermaModule D q 0) (-ξ))

theorem vermaMultiplicity_def (ξ : X) :
    vermaMultiplicity D q ξ = finrank K (weightSpace D q (VermaModule D q 0) (-ξ)) := (rfl)

/-- `P γ = dim f_γ` for `γ ∈ Q⁺` and generic `q`. -/
theorem vermaMultiplicity_linearCombination (hq : IsGenericQuantumParameter q) (γ : ι →₀ ℕ) :
    vermaMultiplicity D q (Finsupp.linearCombination ℕ D.root γ) = finrank K (𝒢 γ) := by
  rw [vermaMultiplicity_def, VermaModule.finrank_weightSpace hq (neg_add_cancel _)]

/-- For generic `q`, `P` is supported on `Q⁺`. -/
theorem exists_linearCombination_eq_of_vermaMultiplicity_ne_zero
    (hq : IsGenericQuantumParameter q) {ξ : X} (h : vermaMultiplicity D q ξ ≠ 0) :
    ∃ γ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root γ = ξ := by
  obtain ⟨γ, hγ⟩ := exists_add_eq_of_weightSpace_ne_bot hq vermaVector_mem_weightSpace
    e_smul_vermaVector span_vermaVector (mu := -ξ) fun hbot => h (by
      rw [vermaMultiplicity, hbot, finrank_bot])
  exact ⟨γ, by rwa [neg_add_eq_zero, eq_comm] at hγ⟩

/-- The linear equivalence `M(λ) ≃ M(0)`, `x⁻ m_λ ↦ x⁻ m_0` for `x ∈ f`, when `q ≠ 0`. -/
private noncomputable def vermaEquivZero (hq : q ≠ 0) (lam : X) :
    VermaModule D q lam ≃ₗ[K] VermaModule D q 0 :=
  (VermaModule.negativeHalfEquiv hq lam).symm.trans (VermaModule.negativeHalfEquiv hq 0)

private theorem vermaEquivZero_negativeHalf_smul (hq : q ≠ 0) (lam : X)
    (x : Half (cartanBraiding D q) (cartanBraiding_symm D q)) :
    vermaEquivZero hq lam (negativeHalf D q x • vermaVector D q lam) =
      negativeHalf D q x • vermaVector D q 0 := by
  rw [vermaEquivZero, LinearEquiv.trans_apply, ← VermaModule.negativeHalfEquiv_apply hq,
    LinearEquiv.symm_apply_apply, VermaModule.negativeHalfEquiv_apply]

/-- For `q ≠ 0`, `M(λ) ≃ M(0)` shifts the action of `K_y` by the factor `q^⟨λ, y⟩`. -/
private theorem vermaEquivZero_k_smul (hq : q ≠ 0) (lam : X) (y : Y) (m : VermaModule D q lam) :
    vermaEquivZero hq lam (k D q y • m) =
      q ^ D.pairing lam y • k D q y • vermaEquivZero hq lam m := by
  classical
  obtain ⟨x, rfl⟩ := (VermaModule.negativeHalfEquiv hq lam).surjective m
  induction x using DirectSum.Decomposition.inductionOn 𝒢 with
  | zero => simp
  | add a b ha hb => simp only [map_add, smul_add, ha, hb]
  | @homogeneous γ x =>
    have h (mu : X) : k D q y • negativeHalf D q (x : Half _ _) • vermaVector D q mu =
        q ^ D.pairing (mu - Finsupp.linearCombination ℕ D.root γ) y •
          negativeHalf D q (x : Half _ _) • vermaVector D q mu :=
      mem_weightSpace.mp (negativeHalf_smul_mem_weightSpace vermaVector_mem_weightSpace x.property
        (sub_add_cancel mu _)) y
    rw [VermaModule.negativeHalfEquiv_apply, h, map_smul, vermaEquivZero_negativeHalf_smul, h,
      smul_smul, ← zpow_add₀ hq, zero_sub, sub_eq_add_neg, map_add, LinearMap.add_apply]

/-- **The weight multiplicities of all Verma modules**: `dim M(λ)_μ = P (λ - μ)` for `q ≠ 0`. -/
theorem VermaModule.finrank_weightSpace_eq_vermaMultiplicity (hq : q ≠ 0) (lam mu : X) :
    finrank K (weightSpace D q (VermaModule D q lam) mu) = vermaMultiplicity D q (lam - mu) := by
  have h (m : VermaModule D q lam) : m ∈ weightSpace D q (VermaModule D q lam) mu ↔
      vermaEquivZero hq lam m ∈ weightSpace D q (VermaModule D q 0) (-(lam - mu)) := by
    simp only [mem_weightSpace]
    refine forall_congr' fun y => ?_
    have hy : q ^ D.pairing mu y • vermaEquivZero hq lam m = q ^ D.pairing lam y •
        q ^ D.pairing (-(lam - mu)) y • vermaEquivZero hq lam m := by
      rw [smul_smul, ← zpow_add₀ hq, neg_sub, map_sub, LinearMap.sub_apply, add_sub_cancel]
    rw [← (vermaEquivZero hq lam).injective.eq_iff, vermaEquivZero_k_smul, map_smul, hy,
      smul_right_inj (zpow_ne_zero _ hq)]
  have hmap : (weightSpace D q (VermaModule D q lam) mu).map (vermaEquivZero hq lam).toLinearMap =
      weightSpace D q (VermaModule D q 0) (-(lam - mu)) := by
    ext m
    rw [Submodule.mem_map_equiv, h, LinearEquiv.apply_symm_apply]
  rw [vermaMultiplicity, ← hmap, LinearEquiv.finrank_map_eq]

/-- `P 0 = 1` for generic `q`. -/
@[simp]
theorem vermaMultiplicity_zero (hq : IsGenericQuantumParameter q) :
    vermaMultiplicity D q 0 = 1 := by
  rw [← map_zero (Finsupp.linearCombination ℕ D.root), vermaMultiplicity_linearCombination hq,
    halfGradedPiece_zero, finrank_span_singleton one_ne_zero]

omit [DecidableEq ι] in
private theorem linearCombination_injective :
    Function.Injective (Finsupp.linearCombination ℕ D.root) :=
  (D.linearIndependent_root.restrict_scalars' ℕ).finsuppLinearCombination_injective

/-- `dim V(λ)_(λ - ξ) + P (ξ - αᵢ) = P ξ` for generic `q`, when `⟨λ, hᵢ⟩ = 0`
and, if `ξ ∈ Q⁺`, the `⟨λ, hⱼ⟩` with `j ≠ i` are at least the coordinates of `ξ`. -/
private theorem finrank_weightSpace_add_vermaMultiplicity (hq : IsGenericQuantumParameter q)
    {lam ξ : X} {i : ι} (hi : D.coweight lam i = 0)
    (hξ : ∀ γ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root γ = ξ →
      ∀ j ≠ i, (γ j : ℤ) ≤ D.coweight lam j) :
    finrank K (weightSpace D q (IrreducibleIntegrable D q lam) (lam - ξ)) +
      vermaMultiplicity D q (ξ - D.root i) = vermaMultiplicity D q ξ := by
  have hsub {γ : ι →₀ ℕ} (h : Finsupp.linearCombination ℕ D.root γ = ξ - D.root i) :
      Finsupp.linearCombination ℕ D.root (γ + Finsupp.single i 1) = ξ := by
    rw [map_add, h, Finsupp.linearCombination_single, one_smul, sub_add_cancel]
  by_cases h : ∃ γ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root γ = ξ
  · obtain ⟨γ, rfl⟩ := h
    have hγ := hξ γ rfl
    have hlam : D.IsDominant lam := D.isDominant_iff.mpr fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact hi.ge
      · exact (Nat.cast_nonneg _).trans (hγ j hj)
    rcases Nat.eq_zero_or_pos (γ i) with h0 | h0
    · have hP : vermaMultiplicity D q
          (Finsupp.linearCombination ℕ D.root γ - D.root i) = 0 := by
        by_contra hne
        obtain ⟨δ, hδ⟩ := exists_linearCombination_eq_of_vermaMultiplicity_ne_zero hq hne
        have h1 := DFunLike.congr_fun (linearCombination_injective (hsub hδ)) i
        simp [h0] at h1
      rw [hP, add_zero, vermaMultiplicity_linearCombination hq,
        finrank_weightSpace_irreducibleIntegrable_of_le hq (fun j => ?_) (sub_add_cancel lam _)]
      rcases eq_or_ne j i with rfl | hj
      · rw [h0, hi, Nat.cast_zero]
      · exact hγ j hj
    · have hδ : γ - Finsupp.single i 1 + Finsupp.single i 1 = γ :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h0)
      have hroot : Finsupp.linearCombination ℕ D.root γ - D.root i =
          Finsupp.linearCombination ℕ D.root (γ - Finsupp.single i 1) := by
        rw [sub_eq_iff_eq_add]
        conv_lhs => rw [← hδ]
        rw [map_add, Finsupp.linearCombination_single, one_smul]
      rw [hroot, vermaMultiplicity_linearCombination hq, vermaMultiplicity_linearCombination hq]
      exact finrank_weightSpace_irreducibleIntegrable_add hq hlam hγ
        (by rw [hi, Int.toNat_zero, zero_add, hδ]) (sub_add_cancel lam _)
  · have h1 : weightSpace D q (IrreducibleIntegrable D q lam) (lam - ξ) = ⊥ := by
      by_contra hbot
      obtain ⟨γ, hγ⟩ := exists_add_eq_of_weightSpace_ne_bot hq highestVector_mem_weightSpace
        e_smul_highestVector span_highestVector hbot
      exact h ⟨γ, by rwa [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj] at hγ⟩
    have h2 : vermaMultiplicity D q (ξ - D.root i) = 0 := by
      by_contra hne
      obtain ⟨γ, hγ⟩ := exists_linearCombination_eq_of_vermaMultiplicity_ne_zero hq hne
      exact h ⟨_, hsub hγ⟩
    have h3 : vermaMultiplicity D q ξ = 0 := by
      by_contra hne
      exact h (exists_linearCombination_eq_of_vermaMultiplicity_ne_zero hq hne)
    rw [h1, h2, h3, finrank_bot]

omit [DecidableEq ι] in
/-- The coordinates of a weight in terms of the simple roots, if it lies in `Q⁺`, are bounded. -/
private theorem exists_nat_forall_le (ξ : X) :
    ∃ N : ℕ, ∀ γ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root γ = ξ → ∀ j, γ j ≤ N := by
  by_cases h : ∃ γ : ι →₀ ℕ, Finsupp.linearCombination ℕ D.root γ = ξ
  · obtain ⟨γ, rfl⟩ := h
    refine ⟨γ.degree, fun δ hδ j => ?_⟩
    rw [linearCombination_injective hδ]
    exact Finsupp.le_degree j γ
  · exact ⟨0, fun γ hγ => absurd ⟨γ, hγ⟩ h⟩

/-- **The multiplicities of Verma modules and simple reflections**: for generic `q` and finitely
many simple roots, `P ξ - P (ξ - αᵢ)` is invariant under `sᵢ`. -/
theorem vermaMultiplicity_reflection_add [Finite ι] (hq : IsGenericQuantumParameter q) (i : ι)
    (ξ : X) :
    vermaMultiplicity D q (D.reflection i ξ) + vermaMultiplicity D q (ξ - D.root i) =
      vermaMultiplicity D q ξ + vermaMultiplicity D q (D.reflection i ξ - D.root i) := by
  obtain ⟨N₁, h₁⟩ := exists_nat_forall_le (D := D) ξ
  obtain ⟨N₂, h₂⟩ := exists_nat_forall_le (D := D) (D.reflection i ξ)
  obtain ⟨lam, -, hi, hN⟩ := D.exists_mem_dominantWeights_coweight_eq_zero i (max N₁ N₂)
  have e₁ := finrank_weightSpace_add_vermaMultiplicity hq hi fun γ hγ j hj =>
    (Nat.cast_le.mpr ((h₁ γ hγ j).trans (le_max_left _ _))).trans (hN j hj)
  have e₂ := finrank_weightSpace_add_vermaMultiplicity hq hi fun γ hγ j hj =>
    (Nat.cast_le.mpr ((h₂ γ hγ j).trans (le_max_right _ _))).trans (hN j hj)
  have hrefl : D.reflection i (lam - ξ) = lam - D.reflection i ξ := by
    rw [map_sub, D.reflection_apply i lam, ← D.coweight_def, hi, zero_smul, sub_zero]
  have hfin := finrank_weightSpace_reflection
    ((isIntegrable_irreducibleIntegrable (lam := lam) hq).isIntegrableAlong {i})
    (hq.pow (D.symmetrizer_pos i)) (lam - ξ)
  rw [hrefl] at hfin
  omega

end TauCeti.QuantizedEnvelopingAlgebra
