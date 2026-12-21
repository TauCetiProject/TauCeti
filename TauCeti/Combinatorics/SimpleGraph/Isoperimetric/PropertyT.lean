/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import TauCeti.Combinatorics.SimpleGraph.Isoperimetric
public import TauCeti.GroupTheory.PropertyT.KazhdanPair
public import TauCeti.RepresentationTheory.Continuous.Unitary.Permutation

/-!
# Property (T) gives expanders

Let `Γ` be a group with Kazhdan's property (T) and `S` a finite generating set. For each finite
quotient of `Γ` with at least two elements, the Cayley graph with respect to the image of `S` has
isoperimetric constant bounded below by the same `ε > 0` (Lubotzky, Proposition 3.3.1).

Property (T) gives a Kazhdan pair `(F, δ)` for `Γ`, and since `S` generates `Γ` a Kazhdan pair
`(S, δ)` for some `δ > 0` (`Subgroup.IsKazhdanPair.exists_isKazhdanPair_of_subset_closure`). For a
surjection `f : Γ →* Q` onto a finite group, `Γ` acts unitarily on `ℓ²(Q)` by right translation
through `f`, and the invariant vectors are the constant functions. For a vertex set `A` with
`2|A| ≤ |Q|`, the indicator vector `1_A` has distance at least `√(|A| / 2)` from the constants, so
by the quantitative form of the Kazhdan pair some `s ∈ S` moves it by at least `δ √(|A| / 2)`. On
the other hand `‖s · 1_A - 1_A‖²` counts the `x` with exactly one of `x`, `x f(s)` in `A`, at most
twice the number of boundary edges of `A` in the Cayley graph. Hence `|∂A| / |A| ≥ δ² / 4`.

## Main results

* `TauCeti.sq_div_four_le_isoperimetricConstant_mulCayley`: for a Kazhdan pair `(S, δ)` of `Γ`
  with `δ ≥ 0` and a surjection `f : Γ →* Q` onto a finite group with at least two elements, the
  Cayley graph of `Q` with respect to `f(S)` has isoperimetric constant at least `δ² / 4`.
* `TauCeti.exists_pos_le_isoperimetricConstant_of_propertyT`: the uniform lower bound for the
  finite quotients of `Γ` with at least two elements.

## References

* A. Lubotzky, *Discrete Groups, Expanding Graphs and Invariant Measures*, Progress in
  Mathematics 125, Birkhäuser (1994), Proposition 3.3.1, p. 30.
* B. Braams, `lean-ASGT` (<https://github.com/bjbraams/lean-ASGT>),
  `ASGT/ExpanderGraphs/Constructions.lean`, states
  `exists_pos_le_isoperimetricConstant_of_propertyT` without proof.
-/

public section

open ContRepresentation Finset SimpleGraph

namespace TauCeti

universe u v

variable {Γ : Type v} {Q : Type u} [Monoid Γ] [Group Q]

/-- Right translation through `f`: the element `g` acts on `Q` by `x ↦ x * (f g)⁻¹`. -/
private def rightMulPerm (f : Γ →* Q) : Γ →* Equiv.Perm Q :=
  (MulAction.toPermHom Qᵐᵒᵖ Q).comp ((MulEquiv.inv' Q).toMonoidHom.comp f)

@[simp]
private theorem rightMulPerm_apply (f : Γ →* Q) (g : Γ) (x : Q) :
    rightMulPerm f g x = x * (f g)⁻¹ := by
  simp [rightMulPerm]

@[simp]
private theorem rightMulPerm_symm_apply (f : Γ →* Q) (g : Γ) (x : Q) :
    (rightMulPerm f g).symm x = x * f g := by
  simp [rightMulPerm]

variable [DecidableEq Q]

omit [Group Q] in
/-- The indicator vector of a set of vertices. -/
private noncomputable def indicatorVec (A : Finset Q) : EuclideanSpace ℂ Q :=
  WithLp.toLp 2 fun x ↦ if x ∈ A then 1 else 0

omit [Group Q] in
@[simp]
private theorem indicatorVec_apply (A : Finset Q) (x : Q) :
    indicatorVec A x = if x ∈ A then 1 else 0 :=
  (rfl)

variable [Fintype Q]

omit [Group Q] in
/-- An indicator vector of a set `A` with `2|A| ≤ |Q|` has squared distance at least `|A| / 2`
from every constant vector `c`: as `‖1 - c‖ + ‖c‖ ≥ 1`, `‖1 - c‖² + ‖c‖² ≥ 1 / 2`. -/
private theorem card_div_two_le_sum_norm_sq (A : Finset Q) (hA : 2 * #A ≤ Fintype.card Q)
    (c : ℂ) : (#A : ℝ) / 2 ≤ ∑ x, ‖(if x ∈ A then 1 else 0 : ℂ) - c‖ ^ 2 := by
  have h1 : ∑ x, ‖(if x ∈ A then 1 else 0 : ℂ) - c‖ ^ 2 =
      #A * ‖1 - c‖ ^ 2 + #Aᶜ * ‖c‖ ^ 2 := by
    have hx (x : Q) : ‖(if x ∈ A then 1 else 0 : ℂ) - c‖ ^ 2 =
        if x ∈ A then ‖1 - c‖ ^ 2 else ‖c‖ ^ 2 := by
      split_ifs <;> simp
    have hin : ({x | x ∈ A} : Finset Q) = A := filter_univ_mem A
    have hout : ({x | x ∉ A} : Finset Q) = Aᶜ := by
      rw [filter_not, hin, compl_eq_univ_sdiff]
    simp only [hx, sum_ite, hin, hout, sum_const, nsmul_eq_mul]
  have hc : (#A : ℝ) ≤ #Aᶜ := by
    have h2 : (2 : ℝ) * #A ≤ Fintype.card Q := by exact_mod_cast hA
    rw [card_compl, Nat.cast_sub (card_le_univ A)]
    linarith
  have htri : 1 ≤ ‖1 - c‖ + ‖c‖ := by simpa using norm_add_le (1 - c) c
  have hsq : 1 / 2 ≤ ‖1 - c‖ ^ 2 + ‖c‖ ^ 2 := by
    nlinarith [sq_nonneg (‖1 - c‖ - ‖c‖), norm_nonneg c, norm_nonneg (1 - c)]
  rw [h1]
  nlinarith [mul_nonneg (sub_nonneg.2 hc) (sq_nonneg ‖c‖),
    mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) #A)]

/-- Right translation by `f s` for `s ∈ S` moves the indicator vector of `A` by at most twice
the number of boundary edges of `A` in the Cayley graph of `f(S)`, in squared norm: each `x` with
exactly one of `x`, `x f(s)` in `A` gives a boundary edge, and each boundary edge arises from at
most two such `x`. -/
private theorem norm_sq_le_two_mul_card_edgeBoundary (f : Γ →* Q) (S : Set Γ)
    [DecidableRel (mulCayley (f '' S)).Adj] (A : Finset Q) {s : Γ} (hs : s ∈ S) :
    ‖ofPerm ℂ (rightMulPerm f) s (indicatorVec A) - indicatorVec A‖ ^ 2 ≤
      2 * #((mulCayley (f '' S)).edgeBoundary A) := by
  rw [EuclideanSpace.norm_sq_eq]
  have hterm (x : Q) :
      ‖(ofPerm ℂ (rightMulPerm f) s (indicatorVec A) - indicatorVec A) x‖ ^ 2 ≤
        (if x ∈ A ∧ x * f s ∉ A then 1 else 0) + (if x ∉ A ∧ x * f s ∈ A then 1 else 0) := by
    simp only [PiLp.sub_apply, ofPerm_apply, rightMulPerm_symm_apply, indicatorVec_apply]
    by_cases hx : x ∈ A <;> by_cases hy : x * f s ∈ A <;> simp [hx, hy]
  have hadj (x : Q) (hx : x ≠ x * f s) : (mulCayley (f '' S)).Adj x (x * f s) :=
    (mulCayley_adj' _ _ _).2 ⟨hx, f s, ⟨s, hs, rfl⟩, Or.inl rfl⟩
  have h1 : #{x | x ∈ A ∧ x * f s ∉ A} ≤ #((mulCayley (f '' S)).edgeBoundary A) :=
    card_le_card_of_injOn (fun x ↦ (x, x * f s))
      (fun x hx ↦ by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
        exact mem_edgeBoundary.2 ⟨hx.1, hx.2, hadj x fun h ↦ hx.2 (h ▸ hx.1)⟩)
      (fun x _ y _ h ↦ (Prod.ext_iff.1 h).1)
  have h2 : #{x | x ∉ A ∧ x * f s ∈ A} ≤ #((mulCayley (f '' S)).edgeBoundary A) :=
    card_le_card_of_injOn (fun x ↦ (x * f s, x))
      (fun x hx ↦ by
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
        exact mem_edgeBoundary.2 ⟨hx.2, hx.1, (hadj x fun h ↦ hx.1 (h ▸ hx.2)).symm⟩)
      (fun x _ y _ h ↦ (Prod.ext_iff.1 h).2)
  calc ∑ x, ‖(ofPerm ℂ (rightMulPerm f) s (indicatorVec A) - indicatorVec A) x‖ ^ 2
      ≤ ∑ x : Q, ((if x ∈ A ∧ x * f s ∉ A then 1 else 0) +
          (if x ∉ A ∧ x * f s ∈ A then (1 : ℝ) else 0)) := sum_le_sum fun x _ ↦ hterm x
    _ = #{x | x ∈ A ∧ x * f s ∉ A} + #{x | x ∉ A ∧ x * f s ∈ A} := by
        rw [sum_add_distrib, sum_boole, sum_boole]
    _ ≤ 2 * #((mulCayley (f '' S)).edgeBoundary A) := by
        have := add_le_add h1 h2
        rw [← two_mul] at this
        exact_mod_cast this

/-- **Kazhdan pairs bound the isoperimetric constants of quotients.** Let `(S, δ)` with `δ ≥ 0` be
a Kazhdan pair for the whole group `Γ`, for representations in the universe of `Q`, and let
`f : Γ →* Q` be a surjection onto a finite group with at least two elements. Then the Cayley graph
of `Q` with respect to `f(S)` has isoperimetric constant at least `δ² / 4`. -/
theorem sq_div_four_le_isoperimetricConstant_mulCayley {Γ : Type v} [Group Γ] {S : Finset Γ} {δ : ℝ}
    (hK : (⊤ : Subgroup Γ).IsKazhdanPair.{u} S δ) (hδ : 0 ≤ δ) (f : Γ →* Q)
    (hf : Function.Surjective f) [DecidableRel (mulCayley (f '' (S : Set Γ))).Adj]
    (hQ : 2 ≤ Fintype.card Q) :
    δ ^ 2 / 4 ≤ (mulCayley (f '' (S : Set Γ))).isoperimetricConstant := by
  refine le_isoperimetricConstant _ hQ fun A hA hA2 ↦ ?_
  set ρ := ofPerm ℂ (rightMulPerm f)
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  -- Some `s ∈ S` moves the indicator vector of `A` by at least `δ √(|A| / 2)`: otherwise it lies
  -- within `√(|A| / 2)` of an invariant vector, which is constant.
  obtain ⟨s, hs, hmove⟩ :
      ∃ s ∈ S, δ * √(#A / 2) ≤ ‖ρ s (indicatorVec A) - indicatorVec A‖ := by
    by_contra! h
    obtain ⟨η, hη, hclose⟩ := hK.exists_mem_invariants_norm_sub_lt
      (isUnitary_ofPerm (rightMulPerm f)) (by positivity : 0 < √((#A : ℝ) / 2)) h
    have hconst (x : Q) : η x = η 1 := by
      obtain ⟨g, rfl⟩ := hf x
      rw [invariants_restrict_top] at hη
      simpa using (mem_invariants_ofPerm_iff.1 hη g (f g)).symm
    have h1 := card_div_two_le_sum_norm_sq A hA2 (η 1)
    have h2 : ‖indicatorVec A - η‖ ^ 2 < (#A : ℝ) / 2 := by
      calc ‖indicatorVec A - η‖ ^ 2 < √((#A : ℝ) / 2) ^ 2 := by gcongr
        _ = (#A : ℝ) / 2 := Real.sq_sqrt (by positivity)
    rw [EuclideanSpace.norm_sq_eq] at h2
    simp only [PiLp.sub_apply, indicatorVec_apply, hconst] at h2
    linarith
  have h3 := norm_sq_le_two_mul_card_edgeBoundary f (S : Set Γ) A hs
  have h4 : δ ^ 2 * (#A / 2) ≤ ‖ρ s (indicatorVec A) - indicatorVec A‖ ^ 2 := by
    calc δ ^ 2 * (#A / 2) = (δ * √(#A / 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ _ := by gcongr
  rw [le_div_iff₀ hApos]
  linarith

open scoped Classical in
/-- **Property (T) gives expanders** (Lubotzky, Proposition 3.3.1). For a group `Γ` with Kazhdan's
property (T) and a finite generating set `S`, the Cayley graphs of all finite quotients of `Γ`
with at least two elements, with respect to the image of `S`, have isoperimetric constants
bounded below by one `ε > 0`. -/
theorem exists_pos_le_isoperimetricConstant_of_propertyT {Γ : Type} [Group Γ]
    (hT : (⊤ : Subgroup Γ).RelativePropertyT.{0, 0}) (S : Finset Γ)
    (hS : Subgroup.closure (S : Set Γ) = ⊤) :
    ∃ ε > 0, ∀ (N : Subgroup Γ) [N.Normal] [Fintype (Γ ⧸ N)], 2 ≤ Fintype.card (Γ ⧸ N) →
      ε ≤ isoperimetricConstant
        (mulCayley ((QuotientGroup.mk : Γ → Γ ⧸ N) '' (S : Set Γ))) := by
  obtain ⟨F, δ, hδ, hK⟩ := (Subgroup.relativePropertyT_iff_exists_isKazhdanPair.{0, 0} ⊤).1 hT
  obtain ⟨δ', hδ', hK'⟩ :=
    hK.exists_isKazhdanPair_of_subset_closure hδ S fun g _ ↦ hS ▸ Subgroup.mem_top g
  exact ⟨δ' ^ 2 / 4, by positivity, fun N _ _ hN ↦ sq_div_four_le_isoperimetricConstant_mulCayley
    hK' hδ'.le (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N) hN⟩

end TauCeti
